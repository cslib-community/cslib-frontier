/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.WordRAM.Fold
import CslibFrontier.Computability.WordRAM.WordStack
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Mapping a rope on the word RAM

`mapCode s res` copies a rope stored in memory, as described in `Rope.WordRAM.Encoding`, and
replaces each element `a` by `f a`. The step `s` computes `f a`: it runs on its own bank of
registers with the contract `Step.Spec` of `Rope.WordRAM.Fold`, and it leaves `f a` in its register
`res`. Its state may live in its registers and in its memory block, so a step can, for example,
look `a` up in a table.

Records may be shared, so the program builds a fresh copy with the same shape, like `Rope.map`,
instead of changing the source in place. The word at `A` receives the address of the copy's root,
and the copy's records follow it. A task stack at `T` holds pairs of a source record and the word
that receives the address of its copy. Each iteration pops a task, allocates the copy's record at
the free pointer and writes its address to the task's word. A node pushes the tasks for its
children, whose words are its last two. A leaf calls the step once for each element.

## Main definitions

* `Rope.WordRAM.words`, in `Rope.WordRAM.Encoding`: the number of words of a rope's records.
* `Rope.WordRAM.mapCode`: the map over `Basis.standard`, with `16 + r` registers for an
  `r`-register step. The step's bank is `MapReg.bank`, and the root, the first free word and the
  stack base are in `MapReg.rRoot`, `MapReg.rFree` and `MapReg.rStack`.

## Main results

* `Rope.WordRAM.mapCode_spec`: the copy at `A + 1` encodes `t.map f`, the word at `A` points at
  it, and the step's state moves from `z` to `t.foldl g z`. The source is unchanged. The bound is
  `42 * records t + (c + 6) * t.toList.length + 14` for a step bounded by `c`.

The proof treats one subtree at a time. `copy_spec` shows, by induction on the subtree, that the
loop from the state with the subtree's task on top reaches a state where the task is popped and
its copy is stored, and that any run of the loop from there extends to a run from the start.
-/

public section

namespace Cslib.DataStructure.Rope.WordRAM

open Cslib.WordRAM

namespace MapLocal
/-- The root of the rope. -/
private def rCur : Fin 16 := 0
/-- The free pointer. -/
private def rFree : Fin 16 := 1
/-- The base of the task stack. -/
private def rStack : Fin 16 := 2
/-- The number of pending tasks. -/
private def rTop : Fin 16 := 3
/-- The stack's cursor. -/
private def rCursor : Fin 16 := 4
/-- The constant `1`. -/
private def rOne : Fin 16 := 5
/-- The constant `2`, also the width of a task. -/
private def rTwo : Fin 16 := 6
/-- The constant `0`. -/
private def rZero : Fin 16 := 7
/-- The word that receives the address of the new record. -/
private def rSlot : Fin 16 := 8
/-- The tag of the source record. -/
private def rTag : Fin 16 := 9
/-- An address. -/
private def rTmp : Fin 16 := 10
/-- A word read from the source record. -/
private def rVal : Fin 16 := 11
/-- The next source element. -/
private def rPos : Fin 16 := 12
/-- The end of the source elements. -/
private def rEnd : Fin 16 := 13
/-- The next destination element. -/
private def rDst : Fin 16 := 14
/-- The length word of the source record. -/
private def rLen : Fin 16 := 15
end MapLocal

open MapLocal

/-- A copy task. -/
private structure CopyTask where
  /-- The address of the source record. -/
  src : ℕ
  /-- The word that receives the address of the copy. -/
  slot : ℕ

/-- A task as two words: its source and its word. -/
private def taskSpec : RecordSpec CopyTask 2 where
  toWords v := ![v.src, v.slot]

/-- Point the task's word at the free pointer and copy the tag and length words. -/
private def header : Code .standard 16 := ram[
  *rSlot ← rFree;
  rTag ← *rCur;
  *rFree ← rTag;
  rTmp ← rCur + rOne;
  rLen ← *rTmp;
  rTmp ← rFree + rOne;
  *rTmp ← rLen ]

/-- Pop a task and start its copy. -/
private def fetch : Code .standard 16 :=
  .seq (WordStack.pop rStack rTop rCursor rTwo rOne ![rCur, rSlot]) header

/-- Copy a node's height and push the tasks for its children, the left one on top. -/
private def nodeCode : Code .standard 16 := ram[
  rTmp ← rCur + rTwo;
  rVal ← *rTmp;
  rTmp ← rFree + rTwo;
  *rTmp ← rVal;
  rTmp ← #4;
  rTmp ← rCur + rTmp;
  rVal ← *rTmp;
  rSlot ← #4;
  rSlot ← rFree + rSlot;
  ⟪WordStack.push rStack rTop rCursor rTwo rOne ![rVal, rSlot]⟫;
  rTmp ← rTmp - rOne;
  rVal ← *rTmp;
  rSlot ← rSlot - rOne;
  ⟪WordStack.push rStack rTop rCursor rTwo rOne ![rVal, rSlot]⟫;
  rTmp ← #5;
  rFree ← rFree + rTmp ]

/-- Initialize the constants, keep the first free word for the root's address and push the root's
task. -/
private def setup : Code .standard 16 := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rTop ← #0;
  rSlot ← rFree;
  rFree ← rFree + rOne;
  ⟪WordStack.push rStack rTop rCursor rTwo rOne ![rCur, rSlot]⟫ ]

/-! ### The fixed registers -/

private theorem taskPush_spec {w T cap : ℕ} {ts : List (CopyTask)} {v : CopyTask} {x : Data 16}
    (fields : Fin 2 → Fin 16) (hcur : ∀ i, fields i ≠ rCursor)
    (hfields : ∀ i, x.regs (fields i) = taskSpec.toWords v i) (hT : x.regs rStack = T)
    (htop : x.regs rTop = ts.length) (htwo : x.regs rTwo = 2) (hone : x.regs rOne = 1)
    (hs : WordStack.Holds taskSpec T ts x.mem) (hcap : ts.length < cap)
    (hfit : Fits w (T + cap * 2)) :
    ∃ y, ExecWithin w (WordStack.push rStack rTop rCursor rTwo rOne fields) x y 6 ∧
      y.regs rTop = ts.length + 1 ∧ WordStack.Holds taskSpec T (v :: ts) y.mem ∧
      (∀ b, b < T ∨ T + cap * 2 ≤ b → y.mem b = x.mem b) ∧
      ∀ i, i ≠ rTop → i ≠ rCursor → y.regs i = x.regs i := by
  obtain ⟨y, hy, htop', hs', -, hmod, hregs⟩ := WordStack.push_exec taskSpec rStack rTop rCursor
    rTwo rOne fields ts v x (by decide) (by decide) (by decide) hcur hT htop htwo hone hfields hs
    hcap hfit
  exact ⟨y, hy.within, htop', hs', Modifies.block_iff.mp hmod,
    fun i h₁ h₂ => hregs i (by simp only [WordStack.PushLocal]; tauto)⟩

private theorem fetch_spec {w T cap a p F : ℕ} {rest : List (CopyTask)} {x : Data 16}
    (hfit : Fits w (T + cap * 2)) (hcap : rest.length < cap)
    (hs : WordStack.Holds taskSpec T (⟨a, p⟩ :: rest) x.mem) (hT : x.regs rStack = T)
    (htop : x.regs rTop = rest.length + 1) (htwo : x.regs rTwo = 2) (hone : x.regs rOne = 1)
    (hF : x.regs rFree = F) (hap : a + 2 ≤ p) (hpF : p < F) (hFT : F + 2 ≤ T) :
    ∃ y, ExecWithin w fetch x y 13 ∧ y.regs rTop = rest.length ∧
      WordStack.Holds taskSpec T rest y.mem ∧ y.regs rCur = a ∧ y.regs rTag = x.mem a ∧
      y.regs rLen = x.mem (a + 1) ∧ y.mem p = F ∧ y.mem F = x.mem a ∧
      y.mem (F + 1) = x.mem (a + 1) ∧
      (∀ m, m ≠ p → m ≠ F → m ≠ F + 1 → y.mem m = x.mem m) ∧
      ∀ i, i ≠ rTop → i ≠ rCursor → i ≠ rCur → i ≠ rSlot → i ≠ rTag → i ≠ rTmp → i ≠ rLen →
        y.regs i = x.regs i := by
  obtain ⟨y₁, hy₁, htop₁, hs₁, hfv, hm₁, hr₁⟩ := WordStack.pop_exec taskSpec rStack rTop rCursor
    rTwo rOne ![rCur, rSlot] rest ⟨a, p⟩ x (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hT htop htwo hone hs
    (hfit.of_le (by omega))
  have c₁ : y₁.regs rCur = a := by simpa [taskSpec] using hfv 0
  have s₁ : y₁.regs rSlot = p := by simpa [taskSpec] using hfv 1
  have hr : ∀ i, ¬WordStack.PopLocal rTop rCursor ![rCur, rSlot] i → y₁.regs i = x.regs i := hr₁
  have f₁ : y₁.regs rFree = F := by rw [hr _ (by decide), hF]
  have o₁ : y₁.regs rOne = 1 := by rw [hr _ (by decide), hone]
  have fa : Fits w (a + 1) := hfit.of_le (by omega)
  have fF : Fits w (F + 1) := hfit.of_le (by omega)
  have ma : y₁.mem a = x.mem a := by rw [hm₁]
  have ma1 : y₁.mem (a + 1) = x.mem (a + 1) := by rw [hm₁]
  have hpa : a ≠ p := by omega
  have hpa1 : a + 1 ≠ p := by omega
  have hFa1 : a + 1 ≠ F := by omega
  have hh : ExecWithin w header y₁ (((((((y₁.write p F).set rTag (x.mem a)).write F
      (x.mem a)).set rTmp (a + 1)).set rLen (x.mem (a + 1))).set rTmp (F + 1)).write (F + 1)
      (x.mem (a + 1))) 7 := by
    wram_exec [header, c₁, s₁, f₁, o₁, ma, ma1, fa, fF, hpa, hpa1, hFa1]
  have hpF1 : p ≠ F + 1 := by omega
  have hFF1 : F ≠ F + 1 := by omega
  have hpF' : p ≠ F := by omega
  refine ⟨_, (hy₁.within.seq hh).mono (by omega), by wram_simp [htop₁],
    hs₁.frame fun b hb _ => ?_, by wram_simp [c₁], by wram_simp, by wram_simp,
    by wram_simp [hpF1, hpF', hm₁], by wram_simp [hFF1, hm₁], by wram_simp,
    fun m h₁ h₂ h₃ => by wram_simp [h₁, h₂, h₃, hm₁],
    fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_⟩
  · have : b ≠ p := by omega
    have : b ≠ F := by omega
    have : b ≠ F + 1 := by omega
    wram_simp [*]
  · wram_simp [h₅, h₆, h₇]
    exact hr i (by simp only [WordStack.PopLocal, LoadRecordLocal]; decide +revert)

private theorem nodeCode_spec {w T cap a F : ℕ} {rest : List (CopyTask)} {x : Data 16}
    (hfit : Fits w (T + cap * 2)) (hcap : rest.length + 2 ≤ cap)
    (hs : WordStack.Holds taskSpec T rest x.mem) (hT : x.regs rStack = T)
    (htop : x.regs rTop = rest.length) (htwo : x.regs rTwo = 2) (hone : x.regs rOne = 1)
    (hF : x.regs rFree = F) (hcur : x.regs rCur = a) (haF : a + 5 ≤ F) (hFT : F + 5 ≤ T) :
    ∃ y, ExecWithin w nodeCode x y 26 ∧ y.regs rTop = rest.length + 2 ∧
      WordStack.Holds taskSpec T (⟨x.mem (a + 3), F + 3⟩ :: ⟨x.mem (a + 4), F + 4⟩ :: rest)
        y.mem ∧
      y.regs rFree = F + 5 ∧ y.mem (F + 2) = x.mem (a + 2) ∧
      (∀ m, m ≠ F + 2 → m < T ∨ T + cap * 2 ≤ m → y.mem m = x.mem m) ∧
      ∀ i, i ≠ rTop → i ≠ rCursor → i ≠ rSlot → i ≠ rTmp → i ≠ rVal → i ≠ rFree →
        y.regs i = x.regs i := by
  have fa : Fits w (a + 4) := hfit.of_le (by omega)
  have fF : Fits w (F + 5) := hfit.of_le (by omega)
  have f4 : Fits w 4 := hfit.of_le (by omega)
  have f5 : Fits w 5 := hfit.of_le (by omega)
  have m3 : x.mem (a + 3) = x.mem (a + 3) := rfl
  have ha2 : a + 2 ≠ F + 2 := by omega
  have ha4 : a + 4 ≠ F + 2 := by omega
  unfold nodeCode
  wram_exec [hcur, htwo, hF, fa, fF, f4, ha4]
  wram_call (taskPush_spec (w := w) (cap := cap) (v := ⟨x.mem (a + 4), F + 4⟩) (ts := rest)
    (x := _) ![rVal, rSlot] (by decide) (fun i => by fin_cases i <;> wram_simp [taskSpec] <;> rfl)
    (by wram_simp [hT]) (by wram_simp [htop]) (by wram_simp [htwo]) (by wram_simp [hone])
    (hs.frame fun b hb _ => by wram_simp [show b ≠ F + 2 by omega]) (by omega) hfit)
    with y₁ ⟨htop₁, hs₁, hm₁, hr₁⟩
  have t₁ : y₁.regs rTmp = a + 4 := by regs_frame
  have l₁ : y₁.regs rSlot = F + 4 := by regs_frame
  have o₁ : y₁.regs rOne = 1 := by regs_frame
  have m₁ : y₁.mem (a + 3) = x.mem (a + 3) := by
    rw [hm₁ _ (.inl (by omega))]; wram_simp [show a + 3 ≠ F + 2 by omega]
  wram_exec [t₁, l₁, o₁, m₁, show a + 4 - 1 = a + 3 by omega, show F + 4 - 1 = F + 3 by omega]
  wram_call (taskPush_spec (w := w) (cap := cap) (v := ⟨x.mem (a + 3), F + 3⟩)
    (ts := ⟨x.mem (a + 4), F + 4⟩ :: rest) (x := _) ![rVal, rSlot] (by decide)
    (fun i => by fin_cases i <;> wram_simp [taskSpec] <;> rfl) (by wram_simp *)
    (by wram_simp [htop₁]; rfl) (by wram_simp *) (by wram_simp [o₁]) hs₁ (by simp; omega) hfit)
    with y₂ ⟨htop₂, hs₂, hm₂, hr₂⟩
  have hF₂ : y₂.regs rFree = F := by regs_frame
  wram_exec [hF₂, f5, fF]
  have hm : ∀ b, b < T ∨ T + cap * 2 ≤ b → y₂.mem b = (x.write (F + 2) (x.mem (a + 2))).mem b :=
    fun b hb => by rw [hm₂ b hb]; wram_simp; rw [hm₁ b hb]; rfl
  refine ⟨by wram_simp [htop₂]; rfl, hs₂, by wram_simp, ?_, fun m h₁ h₂ => ?_,
    fun i h₁ h₂ h₃ h₄ h₅ h₆ => by regs_frame⟩
  · wram_simp; rw [hm _ (.inl (by omega))]; wram_simp
  · wram_simp; rw [hm _ h₂]; wram_simp [h₁]

private theorem setup_spec {w T cap a A : ℕ} {x : Data 16} (hfit : Fits w (T + cap * 2))
    (hcap : 1 ≤ cap) (hAT : A + 1 ≤ T) (hcur : x.regs rCur = a) (hF : x.regs rFree = A)
    (hT : x.regs rStack = T) :
    ∃ y, ExecWithin w setup x y 12 ∧ y.regs rTop = 1 ∧
      WordStack.Holds taskSpec T [⟨a, A⟩] y.mem ∧ y.regs rFree = A + 1 ∧ y.regs rStack = T ∧
      y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rZero = 0 ∧
      ∀ m, m < T ∨ T + cap * 2 ≤ m → y.mem m = x.mem m := by
  have f1 : Fits w 1 := hfit.of_le (by omega)
  have f2 : Fits w 2 := hfit.of_le (by omega)
  have fA : Fits w (A + 1) := hfit.of_le (by omega)
  have f0 : Fits w 0 := hfit.of_le (by omega)
  unfold setup
  wram_exec [hF, f1, f2, fA, f0]
  wram_call (taskPush_spec (w := w) (cap := cap) (v := ⟨a, A⟩) (ts := []) (x := _)
    ![rCur, rSlot] (by decide)
    (fun i => by fin_cases i <;> wram_simp [taskSpec] <;> first | rfl | exact hcur)
    (by wram_simp [hT]) (by wram_simp; rfl) (by wram_simp) (by wram_simp) trivial
    (by simp; omega) hfit) with y ⟨htop, hs, hm, hr⟩
  exact ⟨by omega, by simpa using htop, hs, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, fun m hm' => hm m hm'⟩

/-! ### The full register file -/

namespace MapReg
/-- The registers of the copy, below the step's bank. -/
private def own {r : ℕ} (k : Fin 16) : Fin (16 + r) := Fin.castAdd r k
/-- The step's bank. -/
@[expose] def bank {r : ℕ} : Fin r → Fin (16 + r) := Fin.natAdd 16
/-- The root of the source rope. -/
@[expose] def rRoot {r : ℕ} : Fin (16 + r) := Fin.castAdd r 0
/-- The first free word: it receives the address of the copy's root, and the records follow. -/
@[expose] def rFree {r : ℕ} : Fin (16 + r) := Fin.castAdd r 1
/-- The base of the task stack. -/
@[expose] def rStack {r : ℕ} : Fin (16 + r) := Fin.castAdd r 2
private def pos {r : ℕ} : Fin (16 + r) := own MapLocal.rPos
private def dst {r : ℕ} : Fin (16 + r) := own MapLocal.rDst
private def fin {r : ℕ} : Fin (16 + r) := own MapLocal.rEnd
private def one {r : ℕ} : Fin (16 + r) := own MapLocal.rOne
private def two {r : ℕ} : Fin (16 + r) := own MapLocal.rTwo
private def cur {r : ℕ} : Fin (16 + r) := own MapLocal.rCur
private def lng {r : ℕ} : Fin (16 + r) := own MapLocal.rLen
private def free {r : ℕ} : Fin (16 + r) := own MapLocal.rFree
private def top {r : ℕ} : Fin (16 + r) := own MapLocal.rTop
private def tag {r : ℕ} : Fin (16 + r) := own MapLocal.rTag
private def zero {r : ℕ} : Fin (16 + r) := own MapLocal.rZero
private def stk {r : ℕ} : Fin (16 + r) := own MapLocal.rStack
end MapReg

open MapReg

private def leafPre {r : ℕ} : Code .standard (16 + r) := ram[
  pos ← cur + two;
  dst ← free + two;
  fin ← pos + lng ]

/-- Map the element at `pos` into the word at `dst`. -/
private def leafBody {r : ℕ} (s : Step r) (res : Fin r) : Code .standard (16 + r) :=
  .seq (.seq (.op (.load (bank s.arg) pos)) (s.code.rename bank)) <|
    .seq (.op (.store dst (bank res))) (ram[ pos ← pos + one; dst ← dst + one ])

private def leafLoop {r : ℕ} (s : Step r) (res : Fin r) : Code .standard (16 + r) :=
  .loop (.lt pos fin) (leafBody s res)

private def leafCode {r : ℕ} (s : Step r) (res : Fin r) : Code .standard (16 + r) :=
  .seq leafPre (.seq (leafLoop s res) (ram[ free ← dst ]))

private def dispatch {r : ℕ} (s : Step r) (res : Fin r) : Code .standard (16 + r) :=
  .branch (.lt one tag) (nodeCode.rename own)
    (.branch (.eq tag one) (leafCode s res) (ram[ free ← free + two ]))

private def mapLoop {r : ℕ} (s : Step r) (res : Fin r) : Code .standard (16 + r) :=
  .loop (.lt zero top) (.seq (fetch.rename own) (dispatch s res))

/-- `Rope.map` with the step `s`: copy the rope at `rRoot` from the word at `rFree`, replacing each
element by the value that `s` leaves in `res`. The task stack is at `rStack`. -/
def mapCode {r : ℕ} (s : Step r) (res : Fin r) : Code .standard (16 + r) :=
  .seq (setup.rename own) (mapLoop s res)

private theorem own_injective {r : ℕ} : (own : Fin 16 → Fin (16 + r)).Injective :=
  fun i j h => by simpa [own, Fin.ext_iff] using h

private theorem bank_injective {r : ℕ} : (bank : Fin r → Fin (16 + r)).Injective :=
  fun i j h => by simpa [bank, Fin.ext_iff] using h

private theorem own_ne_bank {r : ℕ} (k : Fin 16) (j : Fin r) : own k ≠ bank j := fun h => by
  simp [own, bank, Fin.ext_iff] at h; omega

private theorem own_ne {r : ℕ} {k k' : Fin 16} (h : k ≠ k') : (own k : Fin (16 + r)) ≠ own k' :=
  fun e => h (own_injective e)

private theorem own_eq_own {r : ℕ} {k k' : Fin 16} :
    (own k : Fin (16 + r)) = own k' ↔ k = k' := own_injective.eq_iff

/-- Lift a program on the copy's registers to the full register file. -/
private theorem lift {r w c : ℕ} {P : Code .standard 16} {x : Data (16 + r)}
    {Post : Data 16 → Prop} (h : ∃ y, ExecWithin w P (x.comap own) y c ∧ Post y) :
    ∃ y, ExecWithin w (P.rename own) x y c ∧ Post (y.comap own) ∧
      ∀ j, y.regs (bank j) = x.regs (bank j) := by
  obtain ⟨y, hy, hp, hfr⟩ := ExecWithin.rename_post own_injective h
  exact ⟨y, hy, hp, fun j => hfr _ fun k => own_ne_bank k j⟩

section Copy

variable {r w c S len : ℕ} {σ : Type*} {g : σ → ℕ → σ} {R : σ → Data r → Prop}
  {Q : ℕ → Prop} {f : ℕ → ℕ} {s : Step r} {res : Fin r}

private theorem dst_ne_pos : (dst : Fin (16 + r)) ≠ pos := own_ne (by decide)

private theorem one_ne_pos : (one : Fin (16 + r)) ≠ pos := own_ne (by decide)

private theorem fin_ne_pos : (fin : Fin (16 + r)) ≠ pos := own_ne (by decide)

private theorem own_free (k : Fin 16) : ∀ j, j ≠ s.arg → bank j ≠ (own k : Fin (16 + r)) :=
  fun j _ h => own_ne_bank k j h.symm

/-- One element of a leaf: load it, call the step, store `f v` and advance both pointers. -/
private theorem elem_spec (hs : s.Spec w g R Q c S len)
    (hread : ∀ b a (y : Data r), R (g b a) y → y.regs res = f a) {p d v : ℕ} {b : σ}
    {x : Data (16 + r)} (hpos : x.regs pos = p) (hdst : x.regs dst = d) (hone : x.regs one = 1)
    (hv : x.mem p = v) (hQ : Q v) (hb : R b (x.comap bank)) (fp : Fits w (p + 1))
    (fd : Fits w (d + 1)) (hdS : d < S) :
    ∃ y, ExecWithin w (leafBody s res) x y (c + 4) ∧ R (g b v) (y.comap bank) ∧
      y.regs pos = p + 1 ∧ y.regs dst = d + 1 ∧ y.mem d = f v ∧
      (∀ m, m ≠ d → m < S ∨ S + len ≤ m → y.mem m = x.mem m) ∧
      ∀ k : Fin 16, k ≠ MapLocal.rPos → k ≠ MapLocal.rDst → y.regs (own k) = x.regs (own k) := by
  obtain ⟨y₁, h₁, hR₁, hm₁, hr₁⟩ := hs.load_call bank_injective hpos hv hb hQ
  have hy₁ : ∀ k : Fin 16, y₁.regs (own k) = x.regs (own k) := fun k =>
    hr₁ _ fun j h => own_ne_bank k j h.symm
  have d₁ : y₁.regs dst = d := (hy₁ _).trans hdst
  have p₁ : y₁.regs pos = p := (hy₁ _).trans hpos
  have o₁ : y₁.regs one = 1 := (hy₁ _).trans hone
  have v₁ : y₁.regs (bank res) = f v := hread b v _ hR₁
  have hst : ExecWithin w (Code.op (B := .standard) (.store dst (bank res))) y₁
      (y₁.write d (f v)) 1 := by
    wram_exec [d₁, v₁]
  have hadv : ExecWithin w (ram[ pos ← pos + one; dst ← dst + one ]) (y₁.write d (f v))
      (((y₁.write d (f v)).set pos (p + 1)).set dst (d + 1)) 2 := by
    wram_exec [p₁, o₁, d₁, fp, fd]
  have hm₃ : ∀ m, m ≠ d → (((y₁.write d (f v)).set pos (p + 1)).set dst (d + 1)).mem m =
      y₁.mem m := fun m hm => by
    simp only [Data.set_mem, Data.write_mem]; exact Function.update_of_ne hm _ _
  refine ⟨_, (h₁.seq (hst.seq hadv)).mono (by omega), hs.frame hR₁ (fun i => ?_)
    fun m h₁ _ => hm₃ m (by omega), by simp [Data.set_regs, Function.update_of_ne
      dst_ne_pos.symm], by simp [Data.set_regs], by simp [Data.set_mem, Data.write_mem],
    fun m h₁ h₂ => by rw [hm₃ m h₁, hm₁ m h₂], fun k h₁ h₂ => ?_⟩
  · simp only [Data.set_regs]
    rw [Function.update_of_ne (show bank i ≠ dst from (own_ne_bank _ i).symm),
      Function.update_of_ne (show bank i ≠ pos from (own_ne_bank _ i).symm)]; rfl
  · simp only [Data.set_regs]
    rw [Function.update_of_ne (show own k ≠ dst from own_ne h₂),
      Function.update_of_ne (show own k ≠ pos from own_ne h₁)]
    exact hy₁ k

private theorem leafLoop_spec (hs : s.Spec w g R Q c S len)
    (hread : ∀ b a (y : Data r), R (g b a) y → y.regs res = f a) {a F : ℕ} {xs : List ℕ}
    (hQ : ∀ v ∈ xs, Q v) (hfit : Fits w (F + 2 + xs.length)) (haF : a + 2 + xs.length ≤ F)
    (hFS : F + 2 + xs.length ≤ S) :
    ∀ j (x : Data (16 + r)) b, j ≤ xs.length → x.regs pos = a + 2 + j →
      x.regs fin = a + 2 + xs.length → x.regs dst = F + 2 + j → x.regs one = 1 →
      R b (x.comap bank) → (∀ k (hk : k < xs.length), x.mem (a + 2 + k) = xs[k]) →
      ∃ y, ExecWithin w (leafLoop s res) x y ((xs.length - j) * (c + 6) + 2) ∧
        R ((xs.drop j).foldl g b) (y.comap bank) ∧ y.regs dst = F + 2 + xs.length ∧
        (∀ k (hk : k < xs.length), j ≤ k → y.mem (F + 2 + k) = f xs[k]) ∧
        (∀ m, m < F + 2 + j ∨ F + 2 + xs.length ≤ m → m < S ∨ S + len ≤ m →
          y.mem m = x.mem m) ∧
        ∀ k : Fin 16, k ≠ MapLocal.rPos → k ≠ MapLocal.rDst → y.regs (own k) = x.regs (own k) := by
  intro j x b hj
  induction h : xs.length - j generalizing j x b with
  | zero =>
    intro hpos hend hdst _ hb _
    have hjn : j = xs.length := by omega
    subst hjn
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), by simpa using hb, hdst,
      fun k hk hk' => by omega, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    simp [Cond.holds_lt, hpos, hend]
  | succ k ih =>
    intro hpos hend hdst hone hb hsrc
    have hj' : j < xs.length := by omega
    obtain ⟨x₃, h₃, hR₃, p₃, d₃, w₃, hm₃, hr₃⟩ := elem_spec (res := res) hs hread hpos hdst hone
      (hsrc j hj') (hQ _ (List.getElem_mem hj')) hb (hfit.of_le (by omega))
      (hfit.of_le (by omega)) (by omega)
    obtain ⟨z, hz, hRz, hdz, hwz, hmz, hrz⟩ := ih (j + 1) x₃ (g b xs[j]) (by omega) (by omega)
      (by rw [p₃]; omega) ((hr₃ _ (by decide) (by decide)).trans hend) (by rw [d₃]; omega)
      ((hr₃ _ (by decide) (by decide)).trans hone) hR₃ fun k hk => by
        rw [hm₃ _ (by omega) (.inl (by omega))]; exact hsrc k hk
    refine ⟨z, (h₃.loop_iter (by simp [Cond.holds_lt, hpos, hend]; omega) hz).mono
      (by rw [Nat.succ_mul]; omega), ?_, hdz, fun k hk hjk => ?_, fun m h₁ h₂ => ?_,
      fun k h₁ h₂ => (hrz k h₁ h₂).trans (hr₃ k h₁ h₂)⟩
    · rwa [List.drop_eq_getElem_cons hj', List.foldl_cons]
    · rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · rw [hmz _ (.inl (by omega)) (.inl (by omega))]; exact w₃
      · exact hwz k hk hlt
    · rw [hmz m (by omega) h₂, hm₃ m (by omega) h₂]

/-- The instructions that the copy loop spends on a subtree. -/
private def mapTime (c : ℕ) : Rope ℕ → ℕ
  | .empty => 20
  | .leaf xs => (c + 6) * xs.length + 24
  | .node _ _ l r => mapTime c l + mapTime c r + 42

/-- The constant registers of the copy. -/
private structure Fixed (T : ℕ) (x : Data (16 + r)) : Prop where
  stack : x.regs stk = T
  one : x.regs one = 1
  two : x.regs two = 2
  zero : x.regs zero = 0

private theorem Fixed.of {T : ℕ} {x y : Data (16 + r)} (h : Fixed T x)
    (hy : ∀ k : Fin 16, k = MapLocal.rStack ∨ k = MapLocal.rOne ∨ k = MapLocal.rTwo ∨
      k = MapLocal.rZero → y.regs (own k) = x.regs (own k)) : Fixed T y :=
  ⟨(hy _ (by decide)).trans h.stack, (hy _ (by decide)).trans h.one,
    (hy _ (by decide)).trans h.two, (hy _ (by decide)).trans h.zero⟩

/-- The state before the task `⟨a, p⟩` for the subtree `u` is popped, with the free pointer at
`F`. -/
private structure Ready (L A T cap a p F : ℕ) (rest : List (CopyTask)) (u : Rope ℕ)
    (x : Data (16 + r)) : Prop where
  fixed : Fixed T x
  stack : WordStack.Holds taskSpec T (⟨a, p⟩ :: rest) x.mem
  top : x.regs top = rest.length + 1
  room : rest.length + u.structuralHeight + 1 ≤ cap
  free : x.regs free = F
  enc : Encodes L x.mem a u
  LA : L ≤ A
  Ap : A ≤ p
  pF : p < F
  FT : F + words u ≤ T

/-- The state after the copy of `u`: its task is popped, the copy starts at `F` and the word `p`
points at it, and the step's state is `b`. -/
private structure Copied (f : ℕ → ℕ) (R : σ → Data r → Prop) (T cap S len p F : ℕ)
    (rest : List (CopyTask)) (u : Rope ℕ) (b : σ) (x x' : Data (16 + r)) : Prop where
  fixed : Fixed T x'
  top : x'.regs top = rest.length
  stack : WordStack.Holds taskSpec T rest x'.mem
  free : x'.regs free = F + words u
  state : R b (x'.comap bank)
  slot : x'.mem p = F
  enc : ∀ L' (m : ℕ → ℕ), F + words u ≤ L' → (∀ q, F ≤ q → q < F + words u → m q = x'.mem q) →
    Encodes L' m F (u.map f)
  frame : ∀ m, m ≠ p → m < F ∨ F + words u ≤ m ∧ m < T ∨ T + cap * 2 ≤ m → m < S ∨ S + len ≤ m →
    x'.mem m = x.mem m

/-- One iteration of the copy loop, followed by the rest of the loop. -/
private theorem iter {T n k : ℕ} {x x' : Data (16 + r)} (hx : Fixed T x)
    (htop : x.regs top = n + 1)
    (h : ExecWithin w (.seq (fetch.rename own) (dispatch s res)) x x' k) :
    ∀ y τ, ExecWithin w (mapLoop s res) x' y τ → ExecWithin w (mapLoop s res) x y (τ + (k + 2)) :=
  fun _ _ hy => (h.loop_iter (by simp [Cond.holds_lt, hx.zero, htop]) hy).mono (by omega)

private theorem fetch_full (hs : s.Spec w g R Q c S len) {L A T cap a p F : ℕ}
    {rest : List (CopyTask)} {u : Rope ℕ} {x : Data (16 + r)} {b : σ}
    (hfit : Fits w (T + cap * 2)) (hTS : T + cap * 2 ≤ S) (hI : Ready L A T cap a p F rest u x)
    (hb : R b (x.comap bank)) :
    ∃ x₁, ExecWithin w (fetch.rename own) x x₁ 13 ∧ Fixed T x₁ ∧ x₁.regs top = rest.length ∧
      WordStack.Holds taskSpec T rest x₁.mem ∧ x₁.regs cur = a ∧ x₁.regs tag = x.mem a ∧
      x₁.regs lng = x.mem (a + 1) ∧ x₁.regs free = F ∧ x₁.mem p = F ∧ x₁.mem F = x.mem a ∧
      x₁.mem (F + 1) = x.mem (a + 1) ∧
      (∀ m, m ≠ p → m ≠ F → m ≠ F + 1 → x₁.mem m = x.mem m) ∧ R b (x₁.comap bank) := by
  have hw := words_pos u
  have hle := hI.enc.le
  have := hI.room
  have := hI.LA
  have := hI.Ap
  have := hI.pF
  have := hI.FT
  obtain ⟨x₁, h₁, ⟨htop, hs₁, hcur, htag, hlen, hp, hF, hF1, hm, hr⟩, hbank⟩ :=
    lift (fetch_spec (x := x.comap own) hfit (by omega) hI.stack hI.fixed.stack hI.top
      hI.fixed.two hI.fixed.one hI.free (by omega) hI.pF (by omega))
  refine ⟨x₁, h₁, hI.fixed.of fun k hk => hr k ?_ ?_ ?_ ?_ ?_ ?_ ?_, htop, hs₁, hcur, htag, hlen,
    (hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hI.free, hp, hF, hF1, hm, hs.frame hb hbank fun m h₁ _ => hm m ?_ ?_ ?_⟩
  all_goals first
    | (rcases hk with rfl | rfl | rfl | rfl <;> decide)
    | omega
private theorem free_ne (k : Fin 16) (hk : k ≠ MapLocal.rFree) : (own k : Fin (16 + r)) ≠ free :=
  own_ne hk

private theorem empty_case (hs : s.Spec w g R Q c S len) {L A T cap a p F : ℕ}
    {rest : List (CopyTask)} {x : Data (16 + r)} {b : σ}
    (hfit : Fits w (T + cap * 2)) (hTS : T + cap * 2 ≤ S)
    (hI : Ready L A T cap a p F rest .empty x) (hb : R b (x.comap bank)) :
    ∃ x', Copied f R T cap S len p F rest .empty b x x' ∧
      ∀ y τ, ExecWithin w (mapLoop s res) x' y τ →
        ExecWithin w (mapLoop s res) x y (τ + mapTime c .empty) := by
  obtain ⟨x₁, h₁, hx₁, htop, hs₁, -, htag, hlen, hfree, hp, hF, hF1, hm, hb₁⟩ :=
    fetch_full hs hfit hTS hI hb
  obtain ⟨-, h0, h1⟩ := hI.enc
  have hFT : F + 2 ≤ T := hI.FT
  have := hI.pF
  have fF : Fits w (F + 2) := hfit.of_le (by omega)
  have hop : ExecWithin w (ram[ free ← free + two ]) x₁ (x₁.set free (F + 2)) 1 := by
    wram_exec [hfree, hx₁.two, fF]
  have hd : ExecWithin w (dispatch s res) x₁ (x₁.set free (F + 2)) 5 :=
    ExecWithin.branch_neg (by simp [Cond.holds_lt, hx₁.one, htag, h0])
      (ExecWithin.branch_neg (by simp [Cond.holds_eq, hx₁.one, htag, h0]) hop)
  refine ⟨x₁.set free (F + 2), ⟨hx₁.of fun k hk => ?_, ?_, hs₁, by simp [Data.set_regs, words],
    hs.set hb₁ (fun j _ => (own_ne_bank _ j).symm) _, hp, fun L' m hL hm' => ?_,
    fun m h₁ h₂ _ => ?_⟩, fun y τ hy => (iter hI.fixed hI.top (h₁.seq hd) y τ hy).mono ?_⟩
  · rw [Data.set_regs, Function.update_of_ne (free_ne k (by rcases hk with rfl | rfl | rfl | rfl
      <;> decide))]
  · rw [Data.set_regs, Function.update_of_ne (show (top : Fin (16 + r)) ≠ free from
      own_ne (by decide))]; exact htop
  · simp only [words] at hL hm'
    refine ⟨by omega, ?_, ?_⟩
    · rw [hm' F le_rfl (by omega)]; simpa [Data.set_mem, hF] using h0
    · rw [hm' (F + 1) (by omega) (by omega)]; simpa [Data.set_mem, hF1] using h1
  · simp only [words] at h₂
    exact hm m h₁ (by omega) (by omega)
  · simp [mapTime]
/-- The body of a leaf's copy, after its tag and length words. -/
private theorem leafCode_spec (hs : s.Spec w g R Q c S len)
    (hread : ∀ b a (y : Data r), R (g b a) y → y.regs res = f a) {a F : ℕ} {xs : List ℕ}
    {x₁ : Data (16 + r)} {b : σ} (hQ : ∀ v ∈ xs, Q v) (hfit : Fits w (F + 2 + xs.length))
    (haF : a + 2 + xs.length ≤ F) (hFS : F + 2 + xs.length ≤ S) (hcur : x₁.regs cur = a)
    (hfree : x₁.regs free = F) (hlen : x₁.regs lng = xs.length) (htwo : x₁.regs two = 2)
    (hone : x₁.regs one = 1) (hb : R b (x₁.comap bank))
    (hxs : ∀ k (hk : k < xs.length), x₁.mem (a + 2 + k) = xs[k]) :
    ∃ y, ExecWithin w (leafCode s res) x₁ y ((c + 6) * xs.length + 6) ∧
      R (xs.foldl g b) (y.comap bank) ∧ y.regs free = F + 2 + xs.length ∧
      (∀ k (hk : k < xs.length), y.mem (F + 2 + k) = f xs[k]) ∧
      (∀ m, m < F + 2 ∨ F + 2 + xs.length ≤ m → m < S ∨ S + len ≤ m → y.mem m = x₁.mem m) ∧
      ∀ k : Fin 16, k ≠ MapLocal.rFree → k ≠ MapLocal.rPos → k ≠ MapLocal.rDst →
        k ≠ MapLocal.rEnd → y.regs (own k) = x₁.regs (own k) := by
  have fa : Fits w (a + 2 + xs.length) := hfit.of_le (by omega)
  have hpre : ExecWithin w leafPre x₁ (((x₁.set pos (a + 2)).set dst (F + 2)).set fin
      (a + 2 + xs.length)) 3 := by
    wram_exec [leafPre, hcur, htwo, hfree, hlen, hfit.of_le (by omega : F + 2 ≤ _),
      fa.of_le (by omega : a + 2 ≤ _), fa]
  set x₂ := ((x₁.set pos (a + 2)).set dst (F + 2)).set fin (a + 2 + xs.length) with hx₂
  have hreg : ∀ (k k' : Fin 16) (v : ℕ) (y : Data (16 + r)), k ≠ k' →
      (y.set (own k') v).regs (own k) = y.regs (own k) := fun k k' v y h => by
    rw [Data.set_regs, Function.update_of_ne (own_ne h)]
  have hr₂ : ∀ k : Fin 16, k ≠ MapLocal.rPos → k ≠ MapLocal.rDst → k ≠ MapLocal.rEnd →
      x₂.regs (own k) = x₁.regs (own k) := fun k h₁ h₂ h₃ =>
    (hreg _ _ _ _ h₃).trans ((hreg _ _ _ _ h₂).trans (hreg _ _ _ _ h₁))
  obtain ⟨x₃, h₃, hR₃, hd₃, hw₃, hm₃, hr₃⟩ := leafLoop_spec (res := res) (a := a) (F := F) hs
    hread hQ hfit haF hFS 0 x₂ b (Nat.zero_le _)
    ((hreg MapLocal.rPos MapLocal.rEnd _ _ (by decide)).trans
      ((hreg MapLocal.rPos MapLocal.rDst _ _ (by decide)).trans (by simp [Data.set_regs, pos])))
    (by simp [hx₂, Data.set_regs])
    ((hreg MapLocal.rDst MapLocal.rEnd _ _ (by decide)).trans (by simp [Data.set_regs, dst]))
    ((hr₂ _ (by decide) (by decide) (by decide)).trans hone)
    (hs.set (hs.set (hs.set hb (own_free _) _) (own_free _) _) (own_free _) _) hxs
  have hpost : ExecWithin w (Code.op (B := .standard) (.copy free dst)) x₃
      (x₃.set free (F + 2 + xs.length)) 1 := by
    wram_exec [hd₃]
  refine ⟨_, (hpre.seq (h₃.seq hpost)).mono (by rw [Nat.sub_zero, Nat.mul_comm]; omega),
    hs.set (by simpa using hR₃) (fun j _ => (own_ne_bank _ j).symm) _,
    by simp [Data.set_regs], fun k hk => hw₃ k hk (Nat.zero_le _),
    fun m h₁ h₂ => hm₃ m (by omega) h₂, fun k h₀ h₁ h₂ h₃ => ?_⟩
  exact (hreg _ _ _ _ h₀).trans ((hr₃ k h₁ h₂).trans (hr₂ k h₁ h₂ h₃))

private theorem leaf_case (hs : s.Spec w g R Q c S len)
    (hread : ∀ b a (y : Data r), R (g b a) y → y.regs res = f a) {L A T cap a p F : ℕ}
    {rest : List (CopyTask)} {xs : List ℕ} {x : Data (16 + r)} {b : σ}
    (hfit : Fits w (T + cap * 2)) (hTS : T + cap * 2 ≤ S)
    (hI : Ready L A T cap a p F rest (.leaf xs) x) (hb : R b (x.comap bank))
    (hQ : ∀ v ∈ xs, Q v) :
    ∃ x', Copied f R T cap S len p F rest (.leaf xs) ((Rope.leaf xs).foldl g b) x x' ∧
      ∀ y τ, ExecWithin w (mapLoop s res) x' y τ →
        ExecWithin w (mapLoop s res) x y (τ + mapTime c (.leaf xs)) := by
  obtain ⟨x₁, h₁, hx₁, htop, hs₁, hcur, htag, hlen, hfree, hp, hF, hF1, hm, hb₁⟩ :=
    fetch_full hs hfit hTS hI hb
  obtain ⟨hle, h0, h1, hxs⟩ := hI.enc
  have hFT : F + (xs.length + 2) ≤ T := hI.FT
  have := hI.pF
  have := hI.room
  have := hI.LA
  have := hI.Ap
  obtain ⟨y, hy, hR, hfree', hw, hm₄, hr₄⟩ := leafCode_spec (res := res) hs hread hQ
    (hfit.of_le (by omega)) (by omega) (by omega) hcur hfree (hlen.trans h1) hx₁.two hx₁.one hb₁
    fun k hk => by rw [hm _ (by omega) (by omega) (by omega)]; exact hxs k hk
  have hd : ExecWithin w (dispatch s res) x₁ y ((c + 6) * xs.length + 6 + 1 + 2) :=
    ExecWithin.branch_neg (by simp [Cond.holds_lt, hx₁.one, htag, h0])
      (ExecWithin.branch_pos (by simp [Cond.holds_eq, hx₁.one, htag, h0]) hy)
  refine ⟨y, ⟨hx₁.of fun k hk => hr₄ k ?_ ?_ ?_ ?_,
    (hr₄ _ (by decide) (by decide) (by decide) (by decide)).trans htop,
    hs₁.frame fun m h₁ h₂ => hm₄ m (by omega) (by omega), by rw [hfree']; simp [words]; omega,
    hR, (hm₄ p (by omega) (by omega)).trans hp, fun L' m hL hm' => ?_, fun m h₁ h₂ h₃ => ?_⟩,
    fun y τ hy => (iter hI.fixed hI.top (h₁.seq hd) y τ hy).mono (by simp only [mapTime]; omega)⟩
  all_goals try (rcases hk with rfl | rfl | rfl | rfl <;> decide)
  · simp only [words] at hL hm'
    refine ⟨by simp; omega, ?_, ?_, fun k hk => ?_⟩
    · rw [hm' F le_rfl (by omega), hm₄ F (by omega) (by omega), hF]; exact h0
    · rw [hm' (F + 1) (by omega) (by omega), hm₄ _ (by omega) (by omega), hF1, h1]; simp
    · simp only [List.length_map] at hk
      rw [hm' _ (by omega) (by omega), List.getElem_map]
      exact hw k hk
  · simp only [words] at h₂
    rw [hm₄ m (by omega) h₃]
    exact hm m h₁ (by omega) (by omega)

/-- The first iteration on a node: copy its first three words and push its children's tasks. -/
private theorem node_step (hs : s.Spec w g R Q c S len) {L A T cap a p F n h : ℕ}
    {rest : List (CopyTask)} {tl tr : Rope ℕ} {x : Data (16 + r)} {b : σ}
    (hfit : Fits w (T + cap * 2)) (hTS : T + cap * 2 ≤ S)
    (hI : Ready L A T cap a p F rest (.node n h tl tr) x) (hb : R b (x.comap bank)) :
    ∃ x₂, ExecWithin w (.seq (fetch.rename own) (dispatch s res)) x x₂ 40 ∧
      Ready L A T cap (x.mem (a + 3)) (F + 3) (F + 5) (⟨x.mem (a + 4), F + 4⟩ :: rest) tl x₂ ∧
      R b (x₂.comap bank) ∧ x₂.mem p = F ∧ x₂.mem F = 2 ∧ x₂.mem (F + 1) = n ∧
      x₂.mem (F + 2) = h ∧
      ∀ m, m ≠ p → m ≠ F → m ≠ F + 1 → m ≠ F + 2 → m < T ∨ T + cap * 2 ≤ m →
        x₂.mem m = x.mem m := by
  obtain ⟨x₁, h₁, hx₁, htop, hs₁, hcur, htag, hlen, hfree, hp, hF, hF1, hm, hb₁⟩ :=
    fetch_full hs hfit hTS hI hb
  obtain ⟨hle, h0, h1, h2, hl, -⟩ := hI.enc
  have hFT : F + (words tl + words tr + 5) ≤ T := hI.FT
  have hroom : rest.length + (max tl.structuralHeight tr.structuralHeight + 1) + 1 ≤ cap :=
    hI.room
  have := hI.pF
  have hLA := hI.LA
  have := hI.Ap
  have := words_pos tl
  have := words_pos tr
  have := le_max_left tl.structuralHeight tr.structuralHeight
  obtain ⟨x₂, h₂, ⟨htop₂, hs₂, hfree₂, hF2, hm₂, hr₂⟩, hbank⟩ :=
    lift (nodeCode_spec (x := x₁.comap own) hfit (by omega) hs₁ hx₁.stack htop hx₁.two hx₁.one
      hfree hcur (by omega) (by omega))
  have htop₂ : x₂.regs top = rest.length + 2 := htop₂
  have hs₂ : WordStack.Holds taskSpec T
      (⟨x₁.mem (a + 3), F + 3⟩ :: ⟨x₁.mem (a + 4), F + 4⟩ :: rest) x₂.mem := hs₂
  have hF2 : x₂.mem (F + 2) = x₁.mem (a + 2) := hF2
  have hm₂ : ∀ m, m ≠ F + 2 → m < T ∨ T + cap * 2 ≤ m → x₂.mem m = x₁.mem m := hm₂
  have hx₂ : ∀ m, m ≠ p → m ≠ F → m ≠ F + 1 → m ≠ F + 2 → m < T ∨ T + cap * 2 ≤ m →
      x₂.mem m = x.mem m := fun m h₁ h₂ h₃ h₄ h₅ => (hm₂ m h₄ h₅).trans (hm m h₁ h₂ h₃)
  have ma : ∀ k, k < L → x₂.mem k = x.mem k := fun k hk => hx₂ k (by omega) (by omega)
    (by omega) (by omega) (.inl (by omega))
  refine ⟨x₂, (h₁.seq (ExecWithin.branch_pos (by simp [Cond.holds_lt, hx₁.one, htag, h0])
    h₂)).mono le_rfl, ⟨hx₁.of fun k hk => hr₂ k ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_, hfree₂, ?_, hLA,
    by omega, by omega, by omega⟩, hs.frame hb₁ hbank fun m h₁ _ => hm₂ m (by omega) (by omega),
    ?_, ?_, ?_, ?_, hx₂⟩
  all_goals try (rcases hk with rfl | rfl | rfl | rfl <;> decide)
  · rw [hm _ (by omega) (by omega) (by omega), hm _ (by omega) (by omega) (by omega)] at hs₂
    exact hs₂
  · rw [htop₂]; rfl
  · simp only [List.length_cons]; omega
  · exact hl.congr fun k hk => (ma k hk).symm
  · exact (hm₂ p (by omega) (.inl (by omega))).trans hp
  · rw [hm₂ F (by omega) (.inl (by omega)), hF, h0]
  · rw [hm₂ (F + 1) (by omega) (.inl (by omega)), hF1, h1]
  · rw [hF2, hm _ (by omega) (by omega) (by omega), h2]
/-- The copy of one subtree, from the state before its task is popped. -/
private abbrev CopySpec (w c S len : ℕ) (g : σ → ℕ → σ) (R : σ → Data r → Prop) (s : Step r)
    (f : ℕ → ℕ) (res : Fin r) (L A T cap : ℕ) (u : Rope ℕ) : Prop :=
  ∀ a p F (rest : List (CopyTask)) (b : σ) (x : Data (16 + r)), Ready L A T cap a p F rest u x →
    R b (x.comap bank) →
    ∃ x', Copied f R T cap S len p F rest u (u.foldl g b) x x' ∧
      ∀ y τ, ExecWithin w (mapLoop s res) x' y τ →
        ExecWithin w (mapLoop s res) x y (τ + mapTime c u)

private theorem node_case (hs : s.Spec w g R Q c S len) {L A T cap n h : ℕ}
    {tl tr : Rope ℕ} (hfit : Fits w (T + cap * 2)) (hTS : T + cap * 2 ≤ S)
    (ihl : CopySpec w c S len g R s f res L A T cap tl)
    (ihr : CopySpec w c S len g R s f res L A T cap tr) :
    CopySpec w c S len g R s f res L A T cap (.node n h tl tr) := by
  intro a p F rest b x hI hb
  obtain ⟨x₂, h₂, hI₂, hb₂, hp₂, hF₂, hF1₂, hF2₂, hm₂⟩ := node_step (res := res) hs hfit hTS hI hb
  obtain ⟨x₃, hC₃, hc₃⟩ := ihl _ _ _ _ _ _ hI₂ hb₂
  obtain ⟨-, -, -, -, -, hr⟩ := hI.enc
  have hFT : F + (words tl + words tr + 5) ≤ T := hI.FT
  have := hI.pF
  have := hI.LA
  have := hI.Ap
  have := hI.room
  have := words_pos tl
  have := words_pos tr
  have := le_max_right tl.structuralHeight tr.structuralHeight
  have hroom : rest.length + (max tl.structuralHeight tr.structuralHeight + 1) + 1 ≤ cap :=
    hI.room
  have m₃ : ∀ k, k ≠ F + 3 → k < F + 5 ∨ F + 5 + words tl ≤ k ∧ k < T → x₃.mem k = x₂.mem k :=
    fun k h₁ h₂ => hC₃.frame k h₁ (by omega) (.inl (by omega))
  have hI₃ : Ready L A T cap (x.mem (a + 4)) (F + 4) (F + 5 + words tl) rest tr x₃ :=
    ⟨hC₃.fixed, hC₃.stack, hC₃.top, by omega, hC₃.free, hr.congr fun k hk => by
      rw [m₃ k (by omega) (.inl (by omega)), hm₂ k (by omega) (by omega) (by omega) (by omega)
        (.inl (by omega))], hI.LA, by omega, by omega, by omega⟩
  obtain ⟨x₄, hC₄, hc₄⟩ := ihr _ _ _ _ _ _ hI₃ hC₃.state
  have m₄ : ∀ k, k ≠ F + 4 → k < F + 5 + words tl ∨ F + 5 + words tl + words tr ≤ k ∧ k < T →
      x₄.mem k = x₃.mem k := fun k h₁ h₂ => hC₄.frame k h₁ (by omega) (.inl (by omega))
  refine ⟨x₄, ⟨hC₄.fixed, hC₄.top, hC₄.stack, by rw [hC₄.free]; simp only [words]; omega,
    hC₄.state, ?_, fun L' m hL hm' => ?_, fun k h₁ h₂ h₃ => ?_⟩,
    fun y τ hy => (iter hI.fixed hI.top h₂ y _ (hc₃ y _ (hc₄ y τ hy))).mono ?_⟩
  · rw [m₄ p (by omega) (.inl (by omega)), m₃ p (by omega) (.inl (by omega)), hp₂]
  · simp only [words] at hL hm'
    have e : ∀ q, F ≤ q → q < F + words tl + words tr + 5 → m q = x₄.mem q :=
      fun q h₁ h₂ => hm' q h₁ (by omega)
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e F le_rfl (by omega), m₄ F (by omega) (.inl (by omega)),
        m₃ F (by omega) (.inl (by omega)), hF₂]
    · rw [e (F + 1) (by omega) (by omega), m₄ _ (by omega) (.inl (by omega)),
        m₃ _ (by omega) (.inl (by omega)), hF1₂]
    · rw [e (F + 2) (by omega) (by omega), m₄ _ (by omega) (.inl (by omega)),
        m₃ _ (by omega) (.inl (by omega)), hF2₂]
    · rw [e (F + 3) (by omega) (by omega), m₄ _ (by omega) (.inl (by omega)), hC₃.slot]
      exact hC₃.enc L' m (by omega) fun q h₁ h₂ => by
        rw [e q (by omega) (by omega), m₄ q (by omega) (.inl (by omega))]
    · rw [e (F + 4) (by omega) (by omega), hC₄.slot]
      exact hC₄.enc L' m (by omega) fun q h₁ h₂ => e q (by omega) (by omega)
  · simp only [words] at h₂
    rw [hC₄.frame k (by omega) (by omega) h₃, hC₃.frame k (by omega) (by omega) h₃,
      hm₂ k h₁ (by omega) (by omega) (by omega) (by omega)]
  · simp only [mapTime]; omega

private theorem copy_spec (hs : s.Spec w g R Q c S len)
    (hread : ∀ b a (y : Data r), R (g b a) y → y.regs res = f a) {L A T cap : ℕ}
    (hfit : Fits w (T + cap * 2)) (hTS : T + cap * 2 ≤ S) :
    ∀ u : Rope ℕ, (∀ v ∈ u.toList, Q v) → CopySpec w c S len g R s f res L A T cap u
  | .empty, _ => fun _ _ _ _ _ _ hI hb => empty_case hs hfit hTS hI hb
  | .leaf xs, hQ => fun _ _ _ _ _ _ hI hb => leaf_case hs hread hfit hTS hI hb (by simpa using hQ)
  | .node _ _ tl tr, hQ => node_case hs hfit hTS
      (copy_spec hs hread hfit hTS tl fun v hv => hQ v (by simp [hv]))
      (copy_spec hs hread hfit hTS tr fun v hv => hQ v (by simp [hv]))
private theorem mapTime_le (c : ℕ) :
    ∀ t : Rope ℕ, mapTime c t ≤ 42 * records t + (c + 6) * t.toList.length
  | .empty => by simp [mapTime, records]
  | .leaf xs => by simp [mapTime, records]; omega
  | .node _ _ tl tr => by
    have := mapTime_le c tl
    have := mapTime_le c tr
    simp only [mapTime, records, toList_node, List.length_append, Nat.mul_add]
    omega

/-- On any encoded rope whose elements satisfy `Q`, `mapCode s res` stores `t.map f` from the
word after `A`, writes its address to the word at `A`, and moves the step's state from `z` to
`t.foldl g z`, within `42 * records t + (c + 6) * t.toList.length + 14` instructions. The step
must leave `f a` in `res` for the element `a`. -/
theorem mapCode_spec {L A T cap a : ℕ} {z : σ} {t : Rope ℕ} {x : Data (16 + r)}
    (hs : s.Spec w g R Q c S len) (hread : ∀ b a (y : Data r), R (g b a) y → y.regs res = f a)
    (hLA : L ≤ A) (hAT : A + 1 + words t ≤ T) (hcap : t.structuralHeight + 1 ≤ cap)
    (hTS : T + cap * 2 ≤ S) (hfit : Fits w (T + cap * 2)) (he : Encodes L x.mem a t)
    (hQ : ∀ v ∈ t.toList, Q v) (hroot : x.regs rRoot = a) (hfree : x.regs rFree = A)
    (hstack : x.regs rStack = T) (hz : R z (x.comap bank)) :
    ∃ y, ExecWithin w (mapCode s res) x y
        (42 * records t + (c + 6) * t.toList.length + 14) ∧
      y.mem A = A + 1 ∧ Encodes (A + 1 + words t) y.mem (A + 1) (t.map f) ∧
      R (t.foldl g z) (y.comap bank) ∧ Encodes L y.mem a t ∧
      ∀ m, m < A ∨ A + 1 + words t ≤ m ∧ m < T ∨ T + cap * 2 ≤ m → m < S ∨ S + len ≤ m →
        y.mem m = x.mem m := by
  have := words_pos t
  have hle := he.le
  obtain ⟨x₁, h₁, ⟨htop, hs₁, hfree₁, hT₁, hone, htwo, hzero, hm₁⟩, hbank⟩ :=
    lift (setup_spec (x := x.comap own) hfit (by omega) (by omega) hroot hfree hstack)
  have hm₁ : ∀ m, m < T ∨ T + cap * 2 ≤ m → x₁.mem m = x.mem m := hm₁
  have hI : Ready L A T cap a A (A + 1) [] t x₁ :=
    ⟨⟨hT₁, hone, htwo, hzero⟩, hs₁, htop, by simpa using hcap, hfree₁,
      he.congr fun k hk => (hm₁ k (.inl (by omega))).symm, hLA, le_rfl, by omega, by omega⟩
  obtain ⟨y, hC, hc⟩ := copy_spec (res := res) hs hread hfit hTS t hQ a A (A + 1) [] z x₁ hI
    (hs.frame hz hbank fun m h₁ _ => hm₁ m (.inr (by omega)))
  have hexit : ExecWithin w (mapLoop s res) y y 2 :=
    ExecWithin.loop_exit (by simp [Cond.holds_lt, hC.fixed.zero, hC.top])
  have hm : ∀ m, m ≠ A → m < A + 1 ∨ A + 1 + words t ≤ m ∧ m < T ∨ T + cap * 2 ≤ m →
      m < S ∨ S + len ≤ m → y.mem m = x.mem m := fun m h₁ h₂ h₃ => by
    rw [hC.frame m h₁ h₂ h₃]; exact hm₁ m (by omega)
  refine ⟨y, (h₁.seq (hc y 2 hexit)).mono (by have := mapTime_le c t; omega), hC.slot,
    hC.enc _ y.mem le_rfl fun _ _ _ => rfl, hC.state,
    he.congr fun k hk => (hm k (by omega) (.inl (by omega)) (.inl (by omega))).symm,
    fun m h₁ h₂ => hm m (by omega) (by omega) h₂⟩
end Copy

end Cslib.DataStructure.Rope.WordRAM
