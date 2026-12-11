/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.Resources
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Reusable native sparse box-query kernel

Verifies stack-push child expansion (`exec_nineChildren`, `exec_expand`), root task setup
(`exec_setup`), one worklist iteration (`exec_step`), the complete charged traversal loop
(`exec_loop`), and the reusable sparse box-query kernel `exec_queryProgram`.

## Main definitions

* `BoxQuery.writeIndexedChildren`: memory effect of pushing a list of indexed child tasks.
* `BoxQuery.ExpandLocal`: local scratch register predicate for `expand`.

## Main results

* `BoxQuery.exec_expand`: pushes all permitted child prefixes of a non-leaf task.
* `BoxQuery.exec_step`: executes one pop/expand/leaf iteration decreasing `frontierWork`.
* `BoxQuery.exec_loop`: drains the worklist and produces the encoded `queryValue`.
* `BoxQuery.exec_queryProgram`: complete reusable native query from table readback.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery

section

open Cslib.WordRAM

/-- Registers changed while computing one child descriptor. -/
@[expose] def ChildSetupLocal (i : Fin registers) : Prop :=
  i = Reg.temporary ∨ i = Reg.childCode ∨ i = Reg.childUsed ∨ i = Reg.childStars

instance (i : Fin registers) : Decidable (ChildSetupLocal i) :=
  inferInstanceAs (Decidable (i = Reg.temporary ∨ i = Reg.childCode ∨
    i = Reg.childUsed ∨ i = Reg.childStars))

private theorem exec_childSetup {w T : ℕ} {code : Code .standard registers}
    {x : Data registers} {cc cu cs : ℕ}
    (hpres : ∀ i, ¬ChildSetupLocal i → code.Preserves i)
    (h : ∃ y, ExecWithin w code x y T ∧ y.regs Reg.childCode = cc ∧
      y.regs Reg.childUsed = cu ∧ y.regs Reg.childStars = cs ∧ y.mem = x.mem) :
    ∃ y, ExecWithin w code x y T ∧ y.regs Reg.childCode = cc ∧
      y.regs Reg.childUsed = cu ∧ y.regs Reg.childStars = cs ∧ y.mem = x.mem ∧
      (∀ i, ¬ChildSetupLocal i → y.regs i = x.regs i) := by
  obtain ⟨y, hy, hcc, hcu, hcs, hm⟩ := h
  exact ⟨y, hy, hcc, hcu, hcs, hm, fun i hi => hy.regs_eq (hpres i hi)⟩

/-- Compute one indexed child's fields within five native instructions. -/
theorem exec_indexedSetup {w c u e p : ℕ} (d : Fin 9) (x : Data registers)
    (hc : x.regs Reg.code = c) (hu : x.regs Reg.used = u)
    (he : x.regs Reg.stars = e) (hp : x.regs Reg.power = p)
    (h1 : x.regs BoxTable.Reg.one = 1) (hfit : Fits w (c + 9 * p + u + 16)) :
    ∃ y, ExecWithin w (indexedSetup d) x y 5 ∧
      y.regs Reg.childCode = c + d.val * p ∧ y.regs Reg.childUsed = u + 1 ∧
      y.regs Reg.childStars = e ∧ y.mem = x.mem ∧
      (∀ i, ¬ChildSetupLocal i → y.regs i = x.regs i) := by
  refine exec_childSetup (by revert d; decide) ?_
  have hdm : d.val * p ≤ 9 * p := Nat.mul_le_mul_right p (by omega)
  wram_exec * [indexedSetup]
  wram_simp

/-- P0 extends the initial star count precisely before any indexed inner term was chosen. -/
theorem exec_p0Setup {w c u e p : ℕ} (x : Data registers)
    (hc : x.regs Reg.code = c) (hu : x.regs Reg.used = u)
    (he : x.regs Reg.stars = e) (hp : x.regs Reg.power = p)
    (h1 : x.regs BoxTable.Reg.one = 1) (h9 : x.regs BoxTable.Reg.nine = 9)
    (h0 : x.regs BoxTable.Reg.nil = 0) (hfit : Fits w (c + 9 * p + u + e + 16)) :
    ∃ y, ExecWithin w p0Setup x y 6 ∧ y.regs Reg.childCode = c + 9 * p ∧
      y.regs Reg.childUsed = u ∧ y.regs Reg.childStars = (if u = 0 then e + 1 else e) ∧
      y.mem = x.mem ∧ (∀ i, ¬ChildSetupLocal i → y.regs i = x.regs i) := by
  refine exec_childSetup (by decide) ?_
  have hcode := hc
  wram_exec [p0Setup, *] <;> wram_simp [hcode, hc, *]

/-- The private term at an outer coordinate leaves both inner counters unchanged. -/
theorem exec_privateSetup {w c u e p d : ℕ} (x : Data registers) (hd : d ≤ 9)
    (hc : x.regs Reg.code = c) (hu : x.regs Reg.used = u)
    (he : x.regs Reg.stars = e) (hp : x.regs Reg.power = p)
    (hdigit : x.regs Reg.digit = d) (hfit : Fits w (c + 9 * p + 16)) :
    ∃ y, ExecWithin w privateSetup x y 4 ∧ y.regs Reg.childCode = c + d * p ∧
      y.regs Reg.childUsed = u ∧ y.regs Reg.childStars = e ∧ y.mem = x.mem ∧
      (∀ i, ¬ChildSetupLocal i → y.regs i = x.regs i) := by
  have hdm : d * p ≤ 9 * p := Nat.mul_le_mul_right p hd
  refine exec_childSetup (by decide) ?_
  wram_exec * [privateSetup]
  wram_simp

/-- Registers modified by actual output-digit decoding and child-depth/power setup. -/
@[expose] def ExpandSetupLocal (i : Fin registers) : Prop :=
  i = Reg.digit ∨ i = Reg.depth ∨ i = Reg.childPower

instance (i : Fin registers) : Decidable (ExpandSetupLocal i) :=
  inferInstanceAs (Decidable (i = Reg.digit ∨ i = Reg.depth ∨ i = Reg.childPower))

/-- Decode the real next output digit with native division/remainder, then prepare the child. -/
theorem exec_expandSetup {w q k p : ℕ} (x : Data registers)
    (hq : x.regs Reg.query = q) (hk : x.regs Reg.depth = k)
    (hp : x.regs Reg.power = p) (h1 : x.regs BoxTable.Reg.one = 1)
    (h10 : x.regs BoxTable.Reg.ten = 10) (hfit : Fits w (q + k + 10 * p + 16)) :
    ∃ y, ExecWithin w expandSetup x y 4 ∧
      y.regs Reg.digit = q / p % 10 ∧ y.regs Reg.depth = k + 1 ∧
      y.regs Reg.childPower = p * 10 ∧ y.mem = x.mem ∧
      (∀ i, ¬ExpandSetupLocal i → y.regs i = x.regs i) := by
  have hdiv : q / p ≤ q := Nat.div_le_self _ _
  suffices ∃ y, ExecWithin w expandSetup x y 4 ∧
      y.regs Reg.digit = q / p % 10 ∧ y.regs Reg.depth = k + 1 ∧
      y.regs Reg.childPower = p * 10 ∧ y.mem = x.mem by
    obtain ⟨y, hy, hd, hdp, hcp, hm⟩ := this
    exact ⟨y, hy, hd, hdp, hcp, hm,
      fun i hi => hy.regs_eq (by unfold ExpandSetupLocal at hi; decide +revert)⟩
  wram_exec * [expandSetup]
  wram_simp

/-- Registers changed by descriptor computation and actual indexed-child stores. -/
@[expose] def IndexedPushLocal (i : Fin registers) : Prop := ChildSetupLocal i ∨ PushLocal i

instance (i : Fin registers) : Decidable (IndexedPushLocal i) :=
  inferInstanceAs (Decidable (ChildSetupLocal i ∨ PushLocal i))

/-- The actual consecutive stores of a fixed indexed-child dispatch. -/
@[expose] def writeIndexedChildren (F k c u e p cp : ℕ) : ℕ → List (Fin 9) →
    (ℕ → ℕ) → (ℕ → ℕ)
  | _, [], μ => μ
  | n, d :: ds, μ => writeIndexedChildren F k c u e p cp (n + 1) ds
      (writeTask F n k (c + d.val * p) (u + 1) e cp μ)

/-- The fixed finite dispatch charges seventeen instructions per indexed child and one exit copy. -/
theorem exec_indexedChildren {w F n k c u e p cp : ℕ} (ds : List (Fin 9))
    (x : Data registers) (hF : x.regs Reg.stack = F) (hn : x.regs Reg.top = n)
    (hk : x.regs Reg.depth = k) (hc : x.regs Reg.code = c)
    (hu : x.regs Reg.used = u) (he : x.regs Reg.stars = e)
    (hp : x.regs Reg.power = p) (hcp : x.regs Reg.childPower = cp)
    (h5 : x.regs Reg.five = 5) (h1 : x.regs BoxTable.Reg.one = 1)
    (hfit : Fits w (F + 5 * (n + ds.length + 1) + c + 9 * p + u + e + 32)) :
    ∃ y, ExecWithin w (indexedChildren ds) x y (17 * ds.length + 1) ∧
      y.regs Reg.top = n + ds.length ∧
      y.mem = writeIndexedChildren F k c u e p cp n ds x.mem ∧
      (∀ i, ¬IndexedPushLocal i → y.regs i = x.regs i) := by
  induction ds generalizing n x with
  | nil =>
    exact ⟨x, ExecWithin.copy_self, by simpa using hn, rfl, fun _ _ => rfl⟩
  | cons d ds ih =>
    simp only [List.length_cons] at hfit ⊢
    refine WP.exists_execWithin ?_
    dsimp only [indexedChildren, indexedChild]
    wram_call (exec_indexedSetup d x ..) with a ⟨ac, au, ae, am, af⟩
    wram_call (exec_push a ..) with b ⟨bn, bm, bf⟩
    wram_call (ih b ..) with y ⟨yn, ym, yf⟩
    exact ⟨by omega, by omega, by simpa only [writeIndexedChildren, bm, am] using ym,
      fun i hi => (yf i hi).trans ((bf i (mt Or.inr hi)).trans (af i (mt Or.inl hi)))⟩

/-- The actual nine indexed children require at most 154 native instructions. -/
theorem exec_nineChildren {w F n k c u e p cp : ℕ} (x : Data registers)
    (hF : x.regs Reg.stack = F) (hn : x.regs Reg.top = n)
    (hk : x.regs Reg.depth = k) (hc : x.regs Reg.code = c)
    (hu : x.regs Reg.used = u) (he : x.regs Reg.stars = e)
    (hp : x.regs Reg.power = p) (hcp : x.regs Reg.childPower = cp)
    (h5 : x.regs Reg.five = 5) (h1 : x.regs BoxTable.Reg.one = 1)
    (hfit : Fits w (F + 5 * (n + 10) + c + 9 * p + u + e + 32)) :
    ∃ y, ExecWithin w nineChildren x y 154 ∧ y.regs Reg.top = n + 9 ∧
      y.mem = writeIndexedChildren F k c u e p cp n
        (List.ofFn fun i : Fin 9 => ⟨8 - i.val, by omega⟩) x.mem ∧
      (∀ i, ¬IndexedPushLocal i → y.regs i = x.regs i) := by
  simpa only [nineChildren, List.length_ofFn] using exec_indexedChildren
    (List.ofFn fun i : Fin 9 => ⟨8 - i.val, by omega⟩) x hF hn hk hc hu he hp hcp h5 h1
    (by simpa only [List.length_ofFn] using hfit)

/-- Consecutive child stores preserve every word outside their actual written interval. -/
theorem writeIndexedChildren_frame (F k c u e p cp n : ℕ) (ds : List (Fin 9))
    (μ : ℕ → ℕ) (q : ℕ)
    (hq : ¬(F + n * 5 ≤ q ∧ q < F + (n + ds.length) * 5)) :
    writeIndexedChildren F k c u e p cp n ds μ q = μ q := by
  induction ds generalizing n μ with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.length_cons] at hq
    rw [writeIndexedChildren, ih _ _ (by omega)]
    exact writeTask_frame _ _ _ _ _ _ _ _ _ (by omega)

/-- Each indexed task is read back at its actual consecutive stack position, in push order. -/
theorem writeIndexedChildren_read (F k c u e p cp n : ℕ) (ds : List (Fin 9))
    (μ : ℕ → ℕ) {j : ℕ} (hj : j < ds.length) :
    let ν := writeIndexedChildren F k c u e p cp n ds μ
    let a := F + (n + j) * 5
    ν a = k ∧ ν (a + 1) = c + (ds[j]).val * p ∧ ν (a + 2) = u + 1 ∧
      ν (a + 3) = e ∧ ν (a + 4) = cp := by
  dsimp only
  induction ds generalizing n μ j with
  | nil => simp at hj
  | cons d ds ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals
        rw [writeIndexedChildren, writeIndexedChildren_frame]
        · simp [writeTask]
        · omega
    | succ j =>
      have hj' : j < ds.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hj
      simpa only [writeIndexedChildren, List.getElem_cons_succ,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (n + 1) (writeTask F n k (c + d.val * p) (u + 1) e cp μ) hj'

/-- The complete P0 child stores its computed descriptor, with no old-memory premise. -/
theorem exec_p0Child {w F n k c u e p cp : ℕ} (x : Data registers)
    (hF : x.regs Reg.stack = F) (hn : x.regs Reg.top = n)
    (hk : x.regs Reg.depth = k) (hc : x.regs Reg.code = c)
    (hu : x.regs Reg.used = u) (he : x.regs Reg.stars = e)
    (hp : x.regs Reg.power = p) (hcp : x.regs Reg.childPower = cp)
    (h5 : x.regs Reg.five = 5) (h1 : x.regs BoxTable.Reg.one = 1)
    (h9 : x.regs BoxTable.Reg.nine = 9) (h0 : x.regs BoxTable.Reg.nil = 0)
    (hfit : Fits w (F + 5 * (n + 1) + c + 9 * p + u + e + 32)) :
    ∃ y, ExecWithin w p0Child x y 18 ∧ y.regs Reg.top = n + 1 ∧
      y.mem = writeTask F n k (c + 9 * p) u (if u = 0 then e + 1 else e) cp x.mem ∧
      (∀ i, ¬IndexedPushLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  unfold p0Child
  wram_call (exec_p0Setup x ..) with a ⟨ac, au, ae, am, af⟩
  wram_call (exec_push a ..) with y ⟨yn, ym, yf⟩
  exact ⟨le_rfl, yn, am ▸ ym, fun i hi => (yf i (mt Or.inr hi)).trans (af i (mt Or.inl hi))⟩

/-- The sole private child at an outer coordinate is computed and stored in sixteen steps. -/
theorem exec_privateChild {w F n k c u e p cp d : ℕ} (x : Data registers) (hd : d ≤ 9)
    (hF : x.regs Reg.stack = F) (hn : x.regs Reg.top = n)
    (hk : x.regs Reg.depth = k) (hc : x.regs Reg.code = c)
    (hu : x.regs Reg.used = u) (he : x.regs Reg.stars = e)
    (hp : x.regs Reg.power = p) (hcp : x.regs Reg.childPower = cp)
    (hdigit : x.regs Reg.digit = d)
    (h5 : x.regs Reg.five = 5) (h1 : x.regs BoxTable.Reg.one = 1)
    (hfit : Fits w (F + 5 * (n + 1) + c + 9 * p + u + e + 32)) :
    ∃ y, ExecWithin w privateChild x y 16 ∧ y.regs Reg.top = n + 1 ∧
      y.mem = writeTask F n k (c + d * p) u e cp x.mem ∧
      (∀ i, ¬IndexedPushLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  unfold privateChild
  wram_call (exec_privateSetup x hd ..) with a ⟨ac, au, ae, am, af⟩
  wram_call (exec_push a ..) with y ⟨yn, ym, yf⟩
  exact ⟨le_rfl, yn, am ▸ ym, fun i hi => (yf i (mt Or.inr hi)).trans (af i (mt Or.inl hi))⟩

end

section

open Cslib.Algorithms.MatrixMultiplication.Schonhage

private theorem indexed_ne_P0 (d : Fin 9) :
    DigitCodes.termDigits ⟨d.val, by omega⟩ ≠ Term.P0 := by decide +revert

/-- Actual indexed stores prepend exactly the reverse of their push-order child list. -/
theorem StackMemory.indexedChildren {L F : ℕ} {η : OutStr L} {rest : List (List Term)}
    {μ : ℕ → ℕ} (h : StackMemory η F rest μ) (xs : List Term)
    (hi : (outAt η xs.length).IsInner) (ds : List (Fin 9)) :
    StackMemory η F
      ((ds.map fun d => xs ++ [DigitCodes.termDigits ⟨d.val, by omega⟩]).reverse ++ rest)
      (writeIndexedChildren F (xs.length + 1) (prefixCode xs) (usedFrom η 0 xs)
        (starsFrom η 0 xs) (10 ^ xs.length) (10 ^ (xs.length + 1)) rest.length ds μ) := by
  induction ds generalizing rest μ with
  | nil => simpa only [List.map_nil, List.reverse_nil, List.nil_append,
      writeIndexedChildren] using h
  | cons d ds ih =>
    let lam := DigitCodes.termDigits (⟨d.val, by omega⟩ : Fin 10)
    have hp : lam ≠ .P0 := indexed_ne_P0 d
    have hu : usedFrom η 0 (xs ++ [lam]) = usedFrom η 0 xs + 1 := by
      rw [usedFrom_append_one]
      simp [hi, hp]
    have he : starsFrom η 0 (xs ++ [lam]) = starsFrom η 0 xs := by
      rw [starsFrom_append_one]
      simp [hp]
    have hpush' : StackMemory η F ((xs ++ [lam]) :: rest)
        (writeTask F rest.length (xs.length + 1) (prefixCode xs + d.val * 10 ^ xs.length)
          (usedFrom η 0 xs + 1) (starsFrom η 0 xs) (10 ^ (xs.length + 1)) μ) := by
      simpa only [List.length_append, List.length_singleton, prefixCode_append, lam,
        Equiv.symm_apply_apply, hu, he] using h.push (xs ++ [lam])
    simpa only [writeIndexedChildren, List.length_cons, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, lam] using ih hpush'

/-- The fixed reverse digit list is exactly the desired zero-through-eight logical frontier. -/
theorem reverse_nineChildren (xs : List Term) :
    (((List.ofFn fun i : Fin 9 => (⟨8 - i.val, by omega⟩ : Fin 9)).map
      fun d => xs ++ [DigitCodes.termDigits ⟨d.val, by omega⟩]).reverse) =
      List.ofFn (fun d : Fin 9 => xs ++ [DigitCodes.termDigits ⟨d.val, by omega⟩]) := by
  rfl

/-- The actual P0 descriptor has the exact prefix counters needed by the finite traversal. -/
theorem StackMemory.p0Child {L F : ℕ} {η : OutStr L} {rest : List (List Term)}
    {μ : ℕ → ℕ} (h : StackMemory η F rest μ) (xs : List Term)
    (hi : (outAt η xs.length).IsInner) :
    StackMemory η F ((xs ++ [.P0]) :: rest)
      (writeTask F rest.length (xs.length + 1) (prefixCode xs + 9 * 10 ^ xs.length)
        (usedFrom η 0 xs) (if usedFrom η 0 xs = 0 then starsFrom η 0 xs + 1
          else starsFrom η 0 xs) (10 ^ (xs.length + 1)) μ) := by
  have hd : (DigitCodes.termDigits.symm Term.P0).val = 9 := by decide
  have hu : usedFrom η 0 (xs ++ [.P0]) = usedFrom η 0 xs := by simp [usedFrom_append_one]
  have he : starsFrom η 0 (xs ++ [.P0]) =
      if usedFrom η 0 xs = 0 then starsFrom η 0 xs + 1 else starsFrom η 0 xs := by
    rw [starsFrom_append_one]
    split <;> simp_all
  simpa only [List.length_append, List.length_singleton, prefixCode_append, hd, hu, he] using
    h.push (xs ++ [Term.P0])

/-- The actual private-term descriptor preserves both inner counters. -/
theorem StackMemory.privateChild {L F : ℕ} {η : OutStr L} {rest : List (List Term)}
    {μ : ℕ → ℕ} (h : StackMemory η F rest μ) (xs : List Term)
    (hi : ¬(outAt η xs.length).IsInner) :
    StackMemory η F ((xs ++ [(outAt η xs.length).privateTerm]) :: rest)
      (writeTask F rest.length (xs.length + 1)
        (prefixCode xs + (DigitCodes.outputDigits.symm (outAt η xs.length)).val *
          10 ^ xs.length) (usedFrom η 0 xs) (starsFrom η 0 xs)
        (10 ^ (xs.length + 1)) μ) := by
  have hu : usedFrom η 0 (xs ++ [(outAt η xs.length).privateTerm]) = usedFrom η 0 xs := by
    simp [usedFrom_append_one, hi]
  have he : starsFrom η 0 (xs ++ [(outAt η xs.length).privateTerm]) = starsFrom η 0 xs := by
    simp [starsFrom_append_one, hi]
  have hc : (DigitCodes.termDigits.symm (outAt η xs.length).privateTerm).val =
      (DigitCodes.outputDigits.symm (outAt η xs.length)).val := rfl
  simpa only [List.length_append, List.length_singleton, prefixCode_append, hc, hu, he] using
    h.push (xs ++ [(outAt η xs.length).privateTerm])

end

section

open Cslib.WordRAM Cslib.Algorithms.MatrixMultiplication.Schonhage

private theorem output_digit_nine_iff (z : OutVar) :
    (DigitCodes.outputDigits.symm z).val = 9 ↔ z.IsInner := by decide +revert

/-- Native division and remainder read the existing output-coordinate digit exactly. -/
theorem query_digit_at {L k : ℕ} (η : OutStr L) (hk : k < L) :
    (PrunedQuery.queryIndex η).val / 10 ^ k % 10 =
      (DigitCodes.outputDigits.symm (outAt η k)).val := by
  have hd := finFunctionFinEquiv_symm_apply_val (PrunedQuery.queryIndex η) (⟨k, hk⟩ : Fin L)
  simpa [PrunedQuery.queryIndex, Encoding.leafIndex, privateLeaf, outAt, hk,
    DigitCodes.outputDigits] using hd.symm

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
  have adigit : a.regs Reg.digit = (DigitCodes.outputDigits.symm (outAt η xs.length)).val :=
    ad.trans (query_digit_at η hk)
  have apow : a.regs Reg.childPower = 10 ^ (xs.length + 1) := by simpa only [pow_succ] using ap
  have arest : StackMemory η F rest a.mem := am.symm ▸ hrest
  refine WP.branch_eq adigit (by regs_frame) (fun h9 => ?_) (fun h9 => ?_)
  · have hi : (outAt η xs.length).IsInner := (output_digit_nine_iff _).mp h9
    refine WP.seq (WP.branch_lt (by regs_frame) (by regs_frame) (fun hsp => ?_) (fun hsp => ?_))
    · wram_call (exec_nineChildren a ..) with b ⟨bn, bm, bf⟩
      wram_call (exec_p0Child b ..) with y ⟨yn, ym, yf⟩
      have hch : children η t xs = (xs ++ [.P0]) ::
          List.ofFn (fun d : Fin 9 => xs ++ [DigitCodes.termDigits ⟨d.val, by omega⟩]) := by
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
    have hd : (DigitCodes.outputDigits.symm (outAt η xs.length)).val ≤ 9 :=
      Nat.le_of_lt_succ (DigitCodes.outputDigits.symm _).isLt
    wram_call (exec_privateChild a hd ..) with y ⟨yn, ym, yf⟩
    refine ⟨by omega, by simp only [children, hi, ↓reduceIte, List.length_singleton, yn],
      by simpa only [ym, children, ite_eq_right hi, List.singleton_append] using
        arest.privateChild xs hi,
      fun q hq => by
        rw [ym, writeTask_frame, am]
        simp only [children, ite_eq_right hi, List.length_singleton] at hq
        omega,
      fun i h => (yf i (mt Or.inr h)).trans (af i (mt Or.inl h))⟩

/-- Complete actual query setup with a real initialized root and exact memory frame. -/
theorem exec_setup {w L t Q AA BB D V K : ℕ} (x : Data registers) (η : OutStr L)
    (hL : x.regs BoxTable.Reg.levels = L) (ht : x.regs BoxTable.Reg.threshold = t)
    (hT : x.regs BoxTable.Reg.span = 10 ^ L) (hQ : x.regs Reg.query = Q)
    (hA : x.regs BoxTable.Reg.arrayA = AA) (hB : x.regs BoxTable.Reg.arrayB = BB)
    (hD : x.regs BoxTable.Reg.directory = D) (hV : x.regs BoxTable.Reg.values = V)
    (hK : x.regs BoxTable.Reg.count = K) (hfit : Fits w (V + K + 20)) :
    ∃ y, ExecWithin w setup x y 26 ∧ Parameters L t Q AA BB D V K (V + K) y ∧
      y.regs Reg.top = 1 ∧ y.regs Reg.answer = Signed.encode 0 ∧
      StackMemory η (V + K) [[]] y.mem ∧
      y.mem = writeTask (V + K) 0 0 0 0 0 1 x.mem := by
  refine WP.exists_execWithin ?_
  unfold setup setupScalars
  wram_call (BoxTable.exec_constants x (by fits)) with u ⟨u0, u1, u10, u9, _, um, uf⟩
  obtain ⟨uV, uK⟩ : u.regs BoxTable.Reg.values = V ∧ u.regs BoxTable.Reg.count = K := by regs_frame
  wram_exec [*]
  wram_call ((WordStack.push_exec (baseAddr := V + K) (cap := 1) (prefixTaskSpec η)
    Reg.stack Reg.top Reg.cursor Reg.five BoxTable.Reg.one pushFields [] [] _
    (by decide) (by decide) (by decide) (by decide)
    (by wram_simp) (by wram_simp; rfl) (by wram_simp) (by regs_frame)
    (fun
      | 0 | 2 | 3 | 4 => by simp +decide [pushFields, usedFrom, starsFrom]
      | 1 => by simp +decide [pushFields, prefixCode_nil])
    trivial (by decide) (by fits)).imp fun y h => ⟨h.1.within, h.2⟩)
    with y ⟨hyt, hstack, hym, _, hyf⟩
  refine ⟨by omega, by regs_frame, hyt, ?_, hstack, ?_⟩
  · rw [show Signed.encode 0 = 0 from rfl]
    regs_frame
  · dsimp only [RecordSpec.write, prefixTaskSpec] at hym
    simpa only [writeTask, List.length_nil, prefixCode_nil, usedFrom, starsFrom, pow_zero,
      Data.set_mem, um] using hym

/-- Execute one complete real frontier iteration, without a runtime or timing oracle. -/
theorem exec_step {w L m t AA BB D V K F A B : ℕ} (x : Data registers)
    (η : OutStr L) (hη : (innerSetO η).card = m) (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (finished : List (Leaf L)) (xs : List Term) (rest : List (List Term))
    (hx : Ready η m t AA BB D V K F a b finished (xs :: rest) x)
    (hK : K = (boxes L m t).card) (hF : F = V + K)
    (hAA : AA + 10 ^ L ≤ F) (hBB : BB + 10 ^ L ≤ F)
    (hD : D + (m - t + 1) * 10 ^ L ≤ F)
    (hfit : Fits (w + 2) (queryAddressBound L t AA BB D V K))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    ∃ y finished' tasks', ExecWithin (w + 2) body x y 256 ∧
      Ready η m t AA BB D V K F a b finished' tasks' y ∧
      frontierWork η t tasks' < frontierWork η t (xs :: rest) ∧
      (∀ q, ¬(F ≤ q ∧ q < F + 5 * stackCapacity L) → y.mem q = x.mem q) := by
  have hp := hx.parameters
  have hxs : Good η t xs := hx.frontier.good xs (by simp)
  have hpending := hx.pending_le hη
  simp only [List.length_cons] at hpending
  have hTpos : 0 < 10 ^ L := by positivity
  have hL : L ≤ (L + 1) * 10 ^ L := (Nat.le_succ L).trans (Nat.le_mul_of_pos_right _ hTpos)
  have hT : 10 ^ L ≤ (L + 1) * 10 ^ L := Nat.le_mul_of_pos_left _ (by omega)
  have hquery := (PrunedQuery.queryIndex η).isLt
  have hVK : V + (boxes L m t).card ≤ F := by rw [← hK]; omega
  obtain ⟨u, hu, un, ustack, uk, uc, uu, ue, upow, um, uf⟩ :=
    hx.stack.exec_pop hp.stack (by simpa only [List.length_cons] using hx.top)
      hp.five hp.one (hfit.of_le (by unfold queryAddressBound; omega))
  have up := hp.after_pop hu
  have utable : Readback m t D V AA BB a b u.mem := by simpa only [um] using hx.table
  have uanswer : u.regs Reg.answer = Signed.encode
      ((finished.map (leafQueryValue m t η a b)).sum) := by regs_frame
  by_cases hk : xs.length < L
  · have hpowle : 10 ^ (xs.length + 1) ≤ 10 ^ L :=
      Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨y, hy, yn, ystack, yframe, yf⟩ := exec_expand η xs rest u hxs hk ustack
      up.stack un up.query up.threshold uk uc uu ue upow up.five up.one up.ten up.nine up.nil
      (hfit.of_le (by unfold queryAddressBound; omega))
    have he : ExecWithin (w + 2) body x y 256 := (hu.seq (hy.branch_pos
      (by simpa only [Cond.holds_lt, uk, up.levels] using hk))).mono (by omega)
    have hframe (q : ℕ) (hq : ¬(F ≤ q ∧ q < F + 5 * stackCapacity L)) : y.mem q = x.mem q := by
      have hc := children_length_le η t xs
      rw [yframe q (by unfold stackCapacity at hq; omega), um]
    have hready : Ready η m t AA BB D V K F a b finished
        (children η t xs ++ rest) y := by
      refine ⟨hp.after_body he, hx.frontier.expand hk, ?_, ystack, ?_, ?_⟩
      · simpa only [List.length_append, Nat.add_comm] using yn
      · regs_frame
      · exact hx.table.transport hAA hBB hD hVK (fun q hq => hframe q (by omega))
    refine ⟨y, finished, children η t xs ++ rest, he, hready, ?_, hframe⟩
    exact frontierWork_expand_lt hxs hk rest
  · have hlen : xs.length = L := by have := hxs.1; omega
    let τ := completeLeaf xs hlen
    let z := (finished.map (leafQueryValue m t η a b)).sum
    obtain ⟨y, hy, yanswer, ym, yf⟩ := exec_fullLeaf u η hη xs hxs hlen a b ha hb up uc uu ue
      utable z uanswer (hx.answer_natAbs_le hη ha hb)
      (hfit.of_le (by unfold queryAddressBound; omega)) hmag
    have he : ExecWithin (w + 2) body x y 256 := (hu.seq (hy.branch_neg
      (by simpa only [Cond.holds_lt, uk, up.levels] using hk))).mono (by omega)
    have hyμ : y.mem = x.mem := ym.trans um
    have hτ : Good η t (List.ofFn τ) := by simpa only [τ, ofFn_completeLeaf] using hxs
    have hfront : FrontierInvariant η t (leafQueryValue m t η a b) (finished ++ [τ]) rest :=
      (by simpa only [τ, ofFn_completeLeaf] using hx.frontier :
        FrontierInvariant η t (leafQueryValue m t η a b) finished (List.ofFn τ :: rest)).finish
    have hready : Ready η m t AA BB D V K F a b (finished ++ [τ]) rest y := by
      refine ⟨hp.after_body he, hfront, ?_, ?_, ?_, ?_⟩
      · regs_frame
      · simpa only [ym] using ustack
      · simpa only [List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, τ, z] using yanswer
      · simpa only [hyμ] using hx.table
    refine ⟨y, finished ++ [τ], rest, he, hready, ?_, fun q _ => congrFun hyμ q⟩
    have hwork := frontierWork_finish τ hτ rest
    rw [ofFn_completeLeaf] at hwork
    omega

/-- Complete actual query traversal, charging every real controller iteration and loop exit. -/
theorem exec_loop {w L m t AA BB D V K F A B : ℕ} (x : Data registers)
    (η : OutStr L) (hη : (innerSetO η).card = m) (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hx : Ready η m t AA BB D V K F a b [] [[]] x)
    (hK : K = (boxes L m t).card) (hF : F = V + K)
    (hAA : AA + 10 ^ L ≤ F) (hBB : BB + 10 ^ L ≤ F)
    (hD : D + (m - t + 1) * 10 ^ L ≤ F)
    (hfit : Fits (w + 2) (queryAddressBound L t AA BB D V K))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    ∃ y, ExecWithin (w + 2) (.loop (.lt BoxTable.Reg.nil Reg.top) body) x y
        (258 * (L + 1) * (queryLeaves m t η).card + 2) ∧
      Parameters L t (PrunedQuery.queryIndex η).val AA BB D V K F y ∧
      y.regs Reg.top = 0 ∧ y.regs Reg.answer = Signed.encode (queryValue m t η a b) ∧
      Readback m t D V AA BB a b y.mem ∧
      (∀ q, ¬(F ≤ q ∧ q < F + 5 * stackCapacity L) → y.mem q = x.mem q) := by
  let I (tasks : List (List Term)) (y : Data registers) : Prop :=
    ∃ finished, Ready η m t AA BB D V K F a b finished tasks y ∧
      ∀ q, ¬(F ≤ q ∧ q < F + 5 * stackCapacity L) → y.mem q = x.mem q
  obtain ⟨tasks, y, hy, ⟨finished, hready, hframe⟩, hstop⟩ :=
    ExecWithin.loop_invariant_state (cond := .lt BoxTable.Reg.nil Reg.top) (body := body)
      (w := w + 2) (T := 256) I (frontierWork η t) (by
        rintro (_ | ⟨xs, tasks⟩) y ⟨finished, ready, frame⟩ hc
        · simp [Cond.holds_lt, ready.parameters.nil, ready.top] at hc
        obtain ⟨z, fs, ts, hz, hr, ht, hf⟩ :=
          exec_step y η hη a b ha hb finished xs tasks ready hK hF hAA hBB hD hfit hmag
        exact ⟨ts, z, hz, ⟨fs, hr, fun q hq => (hf q hq).trans (frame q hq)⟩, ht⟩)
      (s := [[]]) (x := x) ⟨[], hx, fun _ _ => rfl⟩
  have htop : y.regs Reg.top = 0 := by
    simp only [Cond.holds_lt, hready.parameters.nil, not_lt] at hstop
    omega
  obtain rfl : tasks = [] := List.length_eq_zero_iff.mp (hready.top.symm.trans htop)
  have hvalue : (finished.map (leafQueryValue m t η a b)).sum = queryValue m t η a b := by
    have hv := hready.frontier.finished_value
    rwa [possibleLeaves_root_eq_queryLeaves η hη] at hv
  refine ⟨y, ?_, hready.parameters, htop, hready.answer.trans
    (congrArg Signed.encode hvalue), hready.table, hframe⟩
  simpa only [frontierWork_root, possibleLeaves_root_eq_queryLeaves η hη,
    Nat.reduceAdd, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hy

/-- Complete actual native query from original arguments and real constructed-table readback. -/
theorem exec_queryProgram {w L m t AA BB D V K A B : ℕ} (x : Data registers)
    (η : OutStr L) (hη : (innerSetO η).card = m) (a b : Leaf L → ℤ)
    (ha : ∀ τ, (a τ).natAbs ≤ A) (hb : ∀ τ, (b τ).natAbs ≤ B)
    (hL : x.regs BoxTable.Reg.levels = L) (ht : x.regs BoxTable.Reg.threshold = t)
    (hT : x.regs BoxTable.Reg.span = 10 ^ L)
    (hQ : x.regs Reg.query = (PrunedQuery.queryIndex η).val)
    (hA : x.regs BoxTable.Reg.arrayA = AA) (hB : x.regs BoxTable.Reg.arrayB = BB)
    (hD : x.regs BoxTable.Reg.directory = D) (hV : x.regs BoxTable.Reg.values = V)
    (hcount : x.regs BoxTable.Reg.count = K) (hK : K = (boxes L m t).card)
    (hAA : AA + 10 ^ L ≤ V + K) (hBB : BB + 10 ^ L ≤ V + K)
    (hDir : D + (m - t + 1) * 10 ^ L ≤ V + K)
    (hread : Readback m t D V AA BB a b x.mem)
    (hfit : Fits (w + 2) (queryAddressBound L t AA BB D V K))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound L A B : ℕ)) :
    ∃ y, ExecWithin (w + 2) queryProgram x y (queryTime m t η) ∧
      Parameters L t (PrunedQuery.queryIndex η).val AA BB D V K (V + K) y ∧
      y.regs Reg.top = 0 ∧ y.regs Reg.answer = Signed.encode (queryValue m t η a b) ∧
      Readback m t D V AA BB a b y.mem ∧
      (∀ q, ¬(V + K ≤ q ∧ q < V + K + 5 * stackCapacity L) → y.mem q = x.mem q) := by
  obtain ⟨u, hu, up, utop, uanswer, ustack, umem⟩ :=
    exec_setup (L := L) (t := t) (Q := (PrunedQuery.queryIndex η).val)
      (AA := AA) (BB := BB) (D := D) (V := V) (K := K)
      x η hL ht hT hQ hA hB hD hV hcount
      (hfit.of_le (by unfold queryAddressBound; omega))
  have uframe (q : ℕ) (hq : ¬(V + K ≤ q ∧ q < V + K + 5 * stackCapacity L)) :
      u.mem q = x.mem q := by
    rw [umem]
    exact writeTask_frame _ _ _ _ _ _ _ _ q (by unfold stackCapacity at hq; omega)
  have uread : Readback m t D V AA BB a b u.mem :=
    hread.transport hAA hBB hDir (by rw [← hK])
      (fun q hq => uframe q (by omega))
  have uready : Ready η m t AA BB D V K (V + K) a b [] [[]] u := by
    exact ⟨up, FrontierInvariant.initial η t _, utop, ustack, uanswer, uread⟩
  obtain ⟨y, hy, yp, ytop, yanswer, yread, yframe⟩ :=
    exec_loop u η hη a b ha hb uready hK rfl hAA hBB hDir hfit hmag
  refine ⟨y, (hu.seq hy).mono (by unfold queryTime; omega),
    yp, ytop, yanswer, yread, ?_⟩
  exact fun q hq => (yframe q hq).trans (uframe q hq)

end

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery
