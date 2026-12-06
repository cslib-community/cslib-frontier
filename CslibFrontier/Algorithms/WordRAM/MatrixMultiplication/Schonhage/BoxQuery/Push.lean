/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery.Stack
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Native computation of query-prefix children

The real scalar programs calculate each child descriptor from the popped prefix.
All arithmetic fits follow from the original prefix, power and small alphabet bound;
there is no child-layout or execution certificate in these interfaces.
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery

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

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxQuery
