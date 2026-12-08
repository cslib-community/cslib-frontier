/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.ExpandMemory
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Complete native expansion of one query prefix

The program decodes the actual output digit, then pushes exactly the existing ordered
child family. This theorem covers all native setup, branch, descriptor and stack-store
instructions. It preserves older pending tasks and every word outside the new records.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

private theorem output_digit_nine_iff (z : OutVar) :
    (PrunedQuery.outputDigits.symm z).val = 9 ↔ z.IsInner := by decide +revert

/-- Native division and remainder read the existing output-coordinate digit exactly. -/
theorem query_digit_at {L k : ℕ} (η : OutStr L) (hk : k < L) :
    (PrunedQuery.queryIndex η).val / 10 ^ k % 10 =
      (PrunedQuery.outputDigits.symm (outAt η k)).val := by
  have hd := finFunctionFinEquiv_symm_apply_val (PrunedQuery.queryIndex η) (⟨k, hk⟩ : Fin L)
  simpa [PrunedQuery.queryIndex, Encoding.leafIndex, privateLeaf, outAt, hk,
    PrunedQuery.outputDigits] using hd.symm

/-- Registers that may change while computing and pushing the complete child family. -/
@[expose] def ExpandLocal (i : Fin registers) : Prop :=
  ExpandSetupLocal i ∨ IndexedPushLocal i

instance (i : Fin registers) : Decidable (ExpandLocal i) :=
  inferInstanceAs (Decidable (ExpandSetupLocal i ∨ IndexedPushLocal i))

/-- The actual internal-node code prepends exactly its genuine children, with no layout oracle. -/
theorem exec_expand {w L t F : ℕ} (η : OutStr L) (xs : List Term)
    (rest : List (List Term)) (x : Data registers)
    (hx : Good η t xs) (hk : xs.length < L)
    (hrest : StackMemory η F rest x.mem)
    (hF : x.regs Reg.stack = F) (hn : x.regs Reg.top = rest.length)
    (hq : x.regs Reg.query = (PrunedQuery.queryIndex η).val)
    (ht : x.regs BoxTable.Reg.threshold = t)
    (hdepth : x.regs Reg.depth = xs.length) (hc : x.regs Reg.code = prefixCode xs)
    (hu : x.regs Reg.used = usedFrom η 0 xs) (he : x.regs Reg.stars = starsFrom η 0 xs)
    (hp : x.regs Reg.power = 10 ^ xs.length)
    (h5 : x.regs Reg.five = 5) (h1 : x.regs BoxTable.Reg.one = 1)
    (h10 : x.regs BoxTable.Reg.ten = 10) (h9 : x.regs BoxTable.Reg.nine = 9)
    (h0 : x.regs BoxTable.Reg.nil = 0)
    (hfit : Fits w (F + 5 * (rest.length + 11) + 10 ^ (xs.length + 1) + xs.length +
      t + (PrunedQuery.queryIndex η).val + 32)) :
    ∃ y, ExecWithin w expand x y 178 ∧
      y.regs Reg.top = rest.length + (children η t xs).length ∧
      StackMemory η F (children η t xs ++ rest) y.mem ∧
      (∀ q, ¬(F + rest.length * 5 ≤ q ∧
        q < F + (rest.length + (children η t xs).length) * 5) → y.mem q = x.mem q) ∧
      (∀ i, ¬ExpandLocal i → y.regs i = x.regs i) := by
  have hused := hx.2.2
  have hstars := starsFrom_le η 0 xs
  have hcode := prefixCode_lt xs
  have hcode' : prefixCode xs + 9 * 10 ^ xs.length ≤ 10 ^ (xs.length + 1) := by
    rw [pow_succ]; omega
  refine WP.exists_execWithin ?_
  unfold expand
  wram_call (exec_expandSetup x ..) [pow_succ] with a ⟨ad, ak, ap, am, af⟩
  have adigit : a.regs Reg.digit = (PrunedQuery.outputDigits.symm (outAt η xs.length)).val :=
    ad.trans (query_digit_at η hk)
  have apow : a.regs Reg.childPower = 10 ^ (xs.length + 1) := by simpa only [pow_succ] using ap
  have arest : StackMemory η F rest a.mem := am.symm ▸ hrest
  refine WP.branch_eq adigit (by regs_frame) (fun h9 => ?_) (fun h9 => ?_)
  · have hi : (outAt η xs.length).IsInner := (output_digit_nine_iff _).mp h9
    refine WP.seq (WP.branch_lt (by regs_frame) (by regs_frame) (fun hsp => ?_) (fun hsp => ?_))
    · wram_call (exec_nineChildren a ..) with b ⟨bn, bm, bf⟩
      wram_call (exec_p0Child b ..) with y ⟨yn, ym, yf⟩
      have hch : children η t xs = (xs ++ [.P0]) ::
          List.ofFn (fun d : Fin 9 => xs ++ [Encoding.termDigits ⟨d.val, by omega⟩]) := by
        simp only [children, hi, hsp, ↓reduceIte]
      have hs := arest.indexedChildren xs hi (List.ofFn fun i : Fin 9 => ⟨8 - i.val, by omega⟩)
      rw [reverse_nineChildren] at hs
      refine ⟨by omega, by simp only [hch, List.length_cons, List.length_ofFn, yn],
        by simpa only [ym, bm, hch, List.cons_append, List.length_append, List.length_ofFn,
          Nat.add_comm 9] using hs.p0Child xs hi,
        fun q hq => by
          rw [hch, List.length_cons, List.length_ofFn] at hq
          rw [ym, writeTask_frame _ _ _ _ _ _ _ _ _ (by omega), bm,
            writeIndexedChildren_frame _ _ _ _ _ _ _ _ _ _ _
              (by simp only [List.length_ofFn]; omega), am],
        fun i h => (yf i (mt Or.inr h)).trans ((bf i (mt Or.inr h)).trans (af i (mt Or.inl h)))⟩
    · wram_exec
      rw [Data.set_eq_self]
      wram_call (exec_p0Child a ..) with y ⟨yn, ym, yf⟩
      have hch : children η t xs = [xs ++ [.P0]] := by simp only [children, hi, hsp, ↓reduceIte]
      refine ⟨by omega, by simpa only [hch, List.length_singleton] using yn,
        by simpa only [ym, hch, List.singleton_append] using arest.p0Child xs hi,
        fun q hq => by
          rw [hch, List.length_singleton] at hq
          rw [ym, writeTask_frame _ _ _ _ _ _ _ _ _ (by omega), am],
        fun i h => (yf i (mt Or.inr h)).trans (af i (mt Or.inl h))⟩
  · have hi : ¬(outAt η xs.length).IsInner := mt (output_digit_nine_iff _).mpr h9
    have hd : (PrunedQuery.outputDigits.symm (outAt η xs.length)).val ≤ 9 :=
      Nat.le_of_lt_succ (PrunedQuery.outputDigits.symm _).isLt
    wram_call (exec_privateChild a hd ..) with y ⟨yn, ym, yf⟩
    refine ⟨by omega, by simp only [children, hi, ↓reduceIte, List.length_singleton, yn],
      by simpa only [ym, children, ite_eq_right hi, List.singleton_append] using
        arest.privateChild xs hi,
      fun q hq => by
        rw [ym, writeTask_frame, am]
        simp only [children, ite_eq_right hi, List.length_singleton] at hq
        omega,
      fun i h => (yf i (mt Or.inr h)).trans (af i (mt Or.inl h))⟩

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery
