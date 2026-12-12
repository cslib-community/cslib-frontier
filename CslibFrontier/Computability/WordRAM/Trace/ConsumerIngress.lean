/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Native expansion of padded circuit rows into active consumer records

Each checked gate or designated output supplies its arity and up to two word
indices for operands. The native loop copies exactly the active wire numbers
and computes their distinct receiving ports, in original row and operand order.
The loop treats every arity word above one as a two-operand row. The destination
must follow the source for the output agreement theorem.

* `code_exec`: the fixed loop takes at most 23 ticks per circuit row and two to finish.
* `final_words`: the output agrees with the expansion of the original rows into wire and port pairs.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.ConsumerIngress

namespace IngressReg

/-- Address of the next padded gate or output record. -/
abbrev source : Fin 11 := 0
/-- Address of the next emitted two-word consumer record. -/
abbrev target : Fin 11 := 1
/-- First raw port of the next consuming vertex. -/
abbrev owner : Fin 11 := 2
/-- Number of padded rows left to read. -/
abbrev remaining : Fin 11 := 3
/-- Literal zero for tests. -/
abbrev zero : Fin 11 := 4
/-- Literal one for address arithmetic. -/
abbrev one : Fin 11 := 5
/-- Literal three to advance to the next vertex. -/
abbrev three : Fin 11 := 6
/-- Loaded number of actual operands. -/
abbrev mode : Fin 11 := 7
/-- Loaded first operand wire. -/
abbrev firstArg : Fin 11 := 8
/-- Loaded second operand wire. -/
abbrev secondArg : Fin 11 := 9
/-- The second consuming port. -/
abbrev secondPort : Fin 11 := 10

end IngressReg

open IngressReg

private def bump (r : Fin 11) : Code .exact 11 := .op (.exactBin .add r r one)

private def nextWord (r : Fin 11) : Code .exact 11 :=
  .seq (.op (.load r source)) (bump source)

private def readRow : Code .exact 11 :=
  .seq (nextWord mode) (.seq (nextWord firstArg) (nextWord secondArg))

private def emitPair (wire port : Fin 11) : Code .exact 11 :=
  .seq (.op (.store target wire)) <|
    .seq (bump target) <|
      .seq (.op (.store target port)) (bump target)

private def idle : Code .exact 11 := .op (.copy owner owner)

private def emitSecond : Code .exact 11 :=
  .seq (.op (.exactBin .add secondPort owner one)) (emitPair secondArg secondPort)

private def emitRow : Code .exact 11 :=
  .branch (.eq mode zero) idle
    (.seq (emitPair firstArg owner) (.branch (.eq mode one) idle emitSecond))

private def advance : Code .exact 11 :=
  .seq (.op (.exactBin .add owner owner three)) (.op (.exactBin .sub remaining remaining one))

/-- Read one padded circuit row, emit each actual operand and advance to the next vertex. -/
def body : Code .exact 11 := .seq readRow (.seq emitRow advance)

/-- The fixed expansion loop consumes padded rows in their original circuit order. -/
def code : Code .exact 11 := .loop (.lt zero remaining) body

private def readRowData (x : Data 11) : Data 11 :=
  let a := x.regs source
  (((((x.set mode (x.mem a)).set source (a + 1)).set firstArg (x.mem (a + 1))).set source
    (a + 2)).set secondArg (x.mem (a + 2))).set source (a + 3)

private def emitPairData (wire port : Fin 11) (x : Data 11) : Data 11 :=
  let a := x.regs target
  (((x.write a (x.regs wire)).set target (a + 1)).write (a + 1) (x.regs port)).set target (a + 2)

private def emitRowData (x : Data 11) : Data 11 :=
  if x.regs mode = 0 then x else
    let y := emitPairData firstArg owner x
    if x.regs mode = 1 then y else
      emitPairData secondArg secondPort (y.set secondPort (x.regs owner + 1))

private def advanceData (x : Data 11) : Data 11 :=
  (x.set owner (x.regs owner + 3)).set remaining (x.regs remaining - 1)

/-- State just after one padded circuit row has been expanded. -/
def stepData (x : Data 11) : Data 11 := advanceData (emitRowData (readRowData x))

private theorem readRow_exec (w : ℕ) (x : Data 11) (hone : x.regs one = 1)
    (hsrc : Fits w (x.regs source + 3)) :
    Exec w readRow x (readRowData x) 6 := by
  have h₁ := hsrc.of_le (show x.regs source + 1 ≤ x.regs source + 3 by omega)
  have h₂ := hsrc.of_le (show x.regs source + 2 ≤ x.regs source + 3 by omega)
  have next (i j : ℕ) : i + j + 1 = i + (j + 1) := by omega
  refine WP.Exact.exec ?_
  wram_exec [readRow, nextWord, bump, hone, hsrc, h₁, h₂, next]
  rfl

private theorem firstPair_exec (w : ℕ) (x : Data 11) (hone : x.regs one = 1)
    (hd : Fits w (x.regs target + 2)) :
    Exec w (emitPair firstArg owner) x (emitPairData firstArg owner x) 4 := by
  have h₁ := hd.of_le (show x.regs target + 1 ≤ x.regs target + 2 by omega)
  have h₂ : x.regs target + 1 + 1 = x.regs target + 2 := by omega
  refine WP.Exact.exec ?_
  wram_exec [emitPair, bump, hone, hd, h₁, h₂]
  rfl

private theorem secondPair_exec (w : ℕ) (x : Data 11) (hone : x.regs one = 1)
    (hd : Fits w (x.regs target + 2)) :
    Exec w (emitPair secondArg secondPort) x (emitPairData secondArg secondPort x) 4 := by
  have h₁ := hd.of_le (show x.regs target + 1 ≤ x.regs target + 2 by omega)
  have h₂ : x.regs target + 1 + 1 = x.regs target + 2 := by omega
  refine WP.Exact.exec ?_
  wram_exec [emitPair, bump, hone, hd, h₁, h₂]
  rfl

private theorem emitRow_exec (w : ℕ) (x : Data 11) (hone : x.regs one = 1)
    (hz : x.regs zero = 0) (hd : Fits w (x.regs target + 4))
    (ho : Fits w (x.regs owner + 1)) :
    ExecWithin w emitRow x (emitRowData x) 13 := by
  by_cases hn : x.regs mode = 0
  · rw [emitRowData, ite_eq_left hn]
    exact (ExecWithin.branch_pos (by simpa [Cond.Holds, hz] using hn)
      (ExecWithin.copy_self (w := w) (d := owner) (x := x))).mono (by decide)
  · let y := emitPairData firstArg owner x
    have hcopy₁ := (firstPair_exec w x hone (hd.of_le (by omega))).within
    have hm : y.regs mode = x.regs mode := by wram_simp [y, emitPairData]
    have hy₁ : y.regs one = 1 := by wram_simp [y, emitPairData, hone]
    by_cases h1 : x.regs mode = 1
    · have hin : (Cond.eq mode one).Holds y := by simp [Cond.Holds, hm, hy₁, h1]
      have he := hcopy₁.seq (ExecWithin.branch_pos hin (neg := emitSecond)
        (ExecWithin.copy_self (w := w) (d := owner) (x := y)))
      have hall := ExecWithin.branch_neg
        (neg := .seq (emitPair firstArg owner) (.branch (.eq mode one) idle emitSecond))
        (pos := idle) (cond := .eq mode zero) (by simpa [Cond.Holds, hz] using hn) he
      rw [emitRowData, ite_eq_right hn, ite_eq_left h1]
      exact hall.mono (by decide)
    · let z := y.set secondPort (x.regs owner + 1)
      have hy : y.regs owner = x.regs owner := by wram_simp [y, emitPairData]
      have hf : Exec w (.op (.exactBin .add secondPort owner one)) y z 1 := by
        refine WP.Exact.exec ?_
        wram_exec [hy, hy₁, ho]
        rfl
      have hz₁ : z.regs one = 1 := by wram_simp [z, hy₁]
      have hzt : z.regs target + 2 = x.regs target + 4 := by wram_simp [z, y, emitPairData]
      have hcopy₂ := (secondPair_exec w z hz₁ (hzt ▸ hd)).within
      have hnot : ¬ (Cond.eq mode one).Holds y := by simp [Cond.Holds, hm, hy₁, h1]
      have hin := hcopy₁.seq (ExecWithin.branch_neg hnot (pos := idle) (hf.within.seq hcopy₂))
      have hall := ExecWithin.branch_neg
        (pos := idle) (cond := .eq mode zero) (by simpa [Cond.Holds, hz] using hn) hin
      rw [emitRowData, ite_eq_right hn, ite_eq_right h1]
      exact hall.mono (by decide)

private theorem advance_exec (w : ℕ) (x : Data 11) (h1 : x.regs one = 1)
    (h3 : x.regs three = 3) (ho : Fits w (x.regs owner + 3))
    (hr : Fits w (x.regs remaining)) (hpos : 0 < x.regs remaining) :
    Exec w advance x (advanceData x) 2 := by
  have hsub := hr.of_le (Nat.sub_le (x.regs remaining) 1)
  refine WP.Exact.exec ?_
  wram_exec [advance, h1, h3, ho, hsub, hpos]
  rfl

private theorem emitted_regs (x : Data 11) :
    (emitRowData x).regs source = x.regs source ∧
    (emitRowData x).regs owner = x.regs owner ∧
    (emitRowData x).regs remaining = x.regs remaining ∧
    (emitRowData x).regs zero = x.regs zero ∧
    (emitRowData x).regs one = x.regs one ∧
    (emitRowData x).regs three = x.regs three := by
  unfold emitRowData
  split
  · simp
  · split <;> wram_simp [emitPairData]

/-- Constant native cost and word bounds for expansion of one padded gate or output row. -/
private theorem body_exec (w : ℕ) (x : Data 11) (h₀ : x.regs zero = 0) (h₁ : x.regs one = 1)
    (h₃ : x.regs three = 3) (hs : Fits w (x.regs source + 3)) (hd : Fits w (x.regs target + 4))
    (ho : Fits w (x.regs owner + 3)) (hr : Fits w (x.regs remaining))
    (hpos : 0 < x.regs remaining) :
    ExecWithin w body x (stepData x) 21 := by
  let y := readRowData x
  let z := emitRowData y
  obtain ⟨_, hzo, hzr, _, hzo₁, hzo₃⟩ := emitted_regs y
  have bs : y.regs zero = 0 := by wram_simp [y, readRowData, h₀]
  have bo₁ : y.regs one = 1 := by wram_simp [y, readRowData, h₁]
  have bo₃ : y.regs three = 3 := by wram_simp [y, readRowData, h₃]
  have bd : y.regs target = x.regs target := by wram_simp [y, readRowData]
  have bo : y.regs owner = x.regs owner := by wram_simp [y, readRowData]
  have br : y.regs remaining = x.regs remaining := by wram_simp [y, readRowData]
  have ho₁ : Fits w (y.regs owner + 1) := ho.of_le (by
    rw [bo]
    omega)
  have ha : Exec w advance z (advanceData z) 2 := by
    apply advance_exec w z (hzo₁.trans bo₁) (hzo₃.trans bo₃)
    · rwa [hzo, bo]
    · rwa [hzr, br]
    · rwa [hzr, br]
  exact (readRow_exec w x h₁ hs).within.seq
    ((emitRow_exec w y bo₁ bs (by rwa [bd]) ho₁).seq ha.within)

/-- The operand arity controls the number of consecutive emitted words. -/
@[expose] def wordCount (arity : ℕ) : ℕ := if arity = 0 then 0 else if arity = 1 then 2 else 4

private theorem loaded_mode (x : Data 11) : (readRowData x).regs mode = x.mem (x.regs source) := by
  wram_simp [readRowData]

/-- Registers and memory after one row, with both effects determined by its arity. -/
private theorem step_spec (x : Data 11) :
    ((stepData x).regs source = x.regs source + 3 ∧
    (stepData x).regs target = x.regs target + wordCount (x.mem (x.regs source)) ∧
    (stepData x).regs owner = x.regs owner + 3 ∧
    (stepData x).regs remaining = x.regs remaining - 1 ∧
    (stepData x).regs zero = x.regs zero ∧
    (stepData x).regs one = x.regs one ∧
    (stepData x).regs three = x.regs three) ∧
    (let a := x.regs source
     let d := x.regs target
     let v := x.regs owner
     let first := Function.update (Function.update x.mem d (x.mem (a + 1))) (d + 1) v
     (stepData x).mem = if x.mem a = 0 then x.mem else if x.mem a = 1 then first else
       Function.update (Function.update first (d + 2) (x.mem (a + 2))) (d + 3) (v + 1)) := by
  unfold stepData emitRowData
  split
  · rename_i h
    have hz : x.mem (x.regs source) = 0 := by simpa only [loaded_mode] using h
    wram_simp [advanceData, readRowData, wordCount, hz]
  · rename_i h
    have hz : x.mem (x.regs source) ≠ 0 := by simpa only [loaded_mode] using h
    split
    · rename_i hh
      have h₁ : x.mem (x.regs source) = 1 := by simpa only [loaded_mode] using hh
      wram_simp [advanceData, readRowData, emitPairData, wordCount, hz, h₁]
    · rename_i hh
      have h₁ : x.mem (x.regs source) ≠ 1 := by simpa only [loaded_mode] using hh
      wram_simp [advanceData, readRowData, emitPairData, wordCount, hz, h₁]

/-- Start the source and destination cursors at the supplied regions and the owner
port at the first non-input vertex. -/
@[expose] def initial (src dst first count : ℕ) (m : ℕ → ℕ) : Data 11 :=
  ⟨![src, dst, 3 * first, count, 0, 1, 3, 0, 0, 0, 0], m⟩

/-- State after the specified number of padded source rows. -/
def afterRows : ℕ → Data 11 → Data 11
  | 0, x => x
  | k + 1, x => stepData (afterRows k x)

/-- Every row produces at most two wire and port pairs. -/
theorem wordCount_le (k : ℕ) : wordCount k ≤ 4 := by
  unfold wordCount
  split
  · decide
  · split <;> decide

private theorem prefix_regs (k : ℕ) (x : Data 11) :
    (afterRows k x).regs source = x.regs source + 3 * k ∧
    (afterRows k x).regs owner = x.regs owner + 3 * k ∧
    (afterRows k x).regs remaining = x.regs remaining - k ∧
    (afterRows k x).regs zero = x.regs zero ∧
    (afterRows k x).regs one = x.regs one ∧
    (afterRows k x).regs three = x.regs three ∧
    x.regs target ≤ (afterRows k x).regs target ∧
    (afterRows k x).regs target ≤ x.regs target + 4 * k := by
  induction k with
  | zero => simp [afterRows]
  | succ k ih =>
    obtain ⟨hu, hd, ho, hr, hz, h₁, h₃⟩ := (step_spec (afterRows k x)).1
    obtain ⟨hu', ho', hr', hz', h₁', h₃', hlo, hhi⟩ := ih
    have hw := wordCount_le ((afterRows k x).mem ((afterRows k x).regs source))
    rw [hu'] at hw
    simp only [afterRows, hu, hd, ho, hr, hz, h₁, h₃, hu', ho', hr', hz', h₁', h₃']
    exact ⟨by omega, by omega, by omega, trivial, trivial, trivial, by omega, by omega⟩

/-- The whole fixed ingress pass has a linear native time bound and only needs the
ends of the source words, raw owner indices, and worst-case destination words to fit. -/
theorem code_exec (w src dst first count : ℕ) (m : ℕ → ℕ)
    (hs : Fits w (src + 3 * count)) (hd : Fits w (dst + 4 * count))
    (hv : Fits w (3 * (first + count))) :
    ExecWithin w code (initial src dst first count m)
      (afterRows count (initial src dst first count m)) (23 * count + 2) := by
  let x := initial src dst first count m
  rw [Nat.mul_comm 23 count]
  refine ExecWithin.loop (fun i => afterRows i x) count 21 ?_ ?_ ?_
  · intro i hi
    obtain ⟨_, _, hrem, hz, _, _, _, _⟩ := prefix_regs i x
    change _ = count - i at hrem
    change _ = 0 at hz
    simp [Cond.Holds, hrem, hz, hi]
  · obtain ⟨_, _, hrem, hz, _, _, _, _⟩ := prefix_regs count x
    change _ = count - count at hrem
    change _ = 0 at hz
    simp [Cond.Holds, hrem, hz]
  · intro i hi
    obtain ⟨hu, ho, hr, hz, h₁, h₃, _, hspan⟩ := prefix_regs i x
    change _ = src + 3 * i at hu
    change _ = 3 * first + 3 * i at ho
    change _ = count - i at hr
    change _ ≤ dst + 4 * i at hspan
    refine body_exec w _ (hz.trans rfl) (h₁.trans rfl) (h₃.trans rfl)
      (hs.of_le ?_) (hd.of_le (by omega)) (hv.of_le ?_) (hs.of_le ?_) ?_
    · rw [hu]
      omega
    · rw [ho]
      omega
    · rw [hr]
      omega
    · rw [hr]
      omega

private theorem frame_step (x : Data 11) (a : ℕ)
    (h : a < x.regs target ∨ x.regs target + wordCount (x.mem (x.regs source)) ≤ a) :
    (stepData x).mem a = x.mem a := by
  rw [(step_spec x).2]
  by_cases h₀ : x.mem (x.regs source) = 0
  · simp [h₀]
  · by_cases h₁ : x.mem (x.regs source) = 1
    · simp only [wordCount, ite_eq_right h₀, ite_eq_left h₁] at h
      simp only [ite_eq_right h₀, ite_eq_left h₁,
        Function.update_of_ne (by omega : a ≠ x.regs target + 1),
        Function.update_of_ne (by omega : a ≠ x.regs target)]
    · simp only [wordCount, ite_eq_right h₀, ite_eq_right h₁] at h
      simp only [ite_eq_right h₀, ite_eq_right h₁,
        Function.update_of_ne (by omega : a ≠ x.regs target + 3),
        Function.update_of_ne (by omega : a ≠ x.regs target + 2),
        Function.update_of_ne (by omega : a ≠ x.regs target + 1),
        Function.update_of_ne (by omega : a ≠ x.regs target)]

/-- All source words below the separate destination stream survive every ingress prefix. -/
theorem prefix_protected (k : ℕ) (x : Data 11) (a : ℕ) (ha : a < x.regs target) :
    (afterRows k x).mem a = x.mem a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := (prefix_regs k x).2.2.2.2.2.2.1
    exact (frame_step _ a (Or.inl (ha.trans_le h))).trans ih

/-- Number of active wire/port words emitted by a prefix of the original padded rows. -/
@[expose] def emittedLength (m : ℕ → ℕ) (src : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => emittedLength m src k + wordCount (m (src + 3 * k))

/-- The final output cursor charges exactly the active operands of the original circuit rows. -/
theorem prefix_emitted (src dst first count : ℕ) (m : ℕ → ℕ)
    (hsep : src + 3 * count ≤ dst) (k : ℕ) (hk : k ≤ count) :
    (afterRows k (initial src dst first count m)).regs target =
      dst + emittedLength m src k := by
  let x := initial src dst first count m
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsrc := (prefix_regs k x).1
    change (afterRows k x).regs source = src + 3 * k at hsrc
    have hw : (afterRows k x).mem (src + 3 * k) = m (src + 3 * k) :=
      prefix_protected k x (src + 3 * k) (by
        change src + 3 * k < dst
        omega)
    have hz := (step_spec (afterRows k x)).1.2.1
    change (stepData (afterRows k x)).regs target = _
    rw [hz, hsrc, hw, emittedLength, ih (by omega)]
    omega

/-- The emitted record words are the two operands and their distinct gate ports. -/
@[expose] def recordWords (mem : ℕ → ℕ) (a v : ℕ) : Fin 4 → ℕ :=
  ![mem (a + 1), v, mem (a + 2), v + 1]

private theorem step_word (x : Data 11) (q : Fin 4)
    (hq : q.val < wordCount (x.mem (x.regs source))) :
    (stepData x).mem (x.regs target + q.val) =
      recordWords x.mem (x.regs source) (x.regs owner) q := by
  by_cases h₀ : x.mem (x.regs source) = 0
  · simp [wordCount, h₀] at hq
  · rw [(step_spec x).2, ite_eq_right h₀]
    by_cases h₁ : x.mem (x.regs source) = 1
    · rw [ite_eq_left h₁]
      simp only [wordCount, ite_eq_right h₀, ite_eq_left h₁] at hq
      fin_cases q <;> norm_num at hq
      all_goals norm_num
      · change Function.update x.mem (x.regs target) (x.mem (x.regs source + 1))
          (x.regs target) = _
        rw [Function.update_self]
        rfl
      · rfl
    · rw [ite_eq_right h₁]
      fin_cases q <;> simp only [recordWords, Nat.add_zero, Function.update_self,
        Function.update_of_ne (by omega : x.regs target + 2 ≠ x.regs target + 3),
        Function.update_of_ne (by omega : x.regs target + 1 ≠ x.regs target + 3),
        Function.update_of_ne (by omega : x.regs target + 1 ≠ x.regs target + 2),
        Function.update_of_ne (by omega : x.regs target ≠ x.regs target + 3),
        Function.update_of_ne (by omega : x.regs target ≠ x.regs target + 2),
        Function.update_of_ne (by omega : x.regs target ≠ x.regs target + 1)] <;> rfl

private theorem emittedLength_mono (m : ℕ → ℕ) (src : ℕ) : Monotone (emittedLength m src) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right ..

private theorem native_row (src dst first count : ℕ) (m : ℕ → ℕ)
    (hsep : src + 3 * count ≤ dst) (i : ℕ) (hi : i < count) (j : Fin 4)
    (hj : j.val < wordCount (m (src + 3 * i))) :
    (afterRows (i + 1) (initial src dst first count m)).mem
        (dst + emittedLength m src i + j.val) =
      recordWords m (src + 3 * i) (3 * (first + i)) j := by
  let x := initial src dst first count m
  let before := afterRows i x
  obtain ⟨hs, hv, _, _, _, _, _, _⟩ := prefix_regs i x
  change before.regs source = src + 3 * i at hs
  change before.regs owner = 3 * first + 3 * i at hv
  have hv' : before.regs owner = 3 * (first + i) := by
    rw [hv]
    omega
  have ht : before.regs target = dst + emittedLength m src i :=
    prefix_emitted src dst first count m hsep i hi.le
  have hm (k : ℕ) (hk : k ≤ 2) : before.mem (src + 3 * i + k) = m (src + 3 * i + k) :=
    prefix_protected i x _ (by
      change src + 3 * i + k < dst
      omega)
  have hmode : before.mem (src + 3 * i) = m (src + 3 * i) := hm 0 (by decide)
  have hb : j.val < wordCount (before.mem (before.regs source)) := by
    rwa [hs, hmode]
  have he := step_word before j hb
  dsimp only [afterRows]
  rw [hs, hv', ht] at he
  convert he using 1
  fin_cases j <;> simp only [recordWords, hm 1 (by decide), hm 2 (by decide)]

/-- Every physically stored word is the corresponding wire or receiving port from the
original padded rows, in active-operand order, even after all later rows are processed. -/
private theorem final_word (src dst first count : ℕ) (m : ℕ → ℕ)
    (hsep : src + 3 * count ≤ dst) (i : Fin count) (j : Fin 4)
    (hj : j.val < wordCount (m (src + 3 * i.val))) :
    (afterRows count (initial src dst first count m)).mem
        (dst + emittedLength m src i.val + j.val) =
      recordWords m (src + 3 * i.val) (3 * (first + i.val)) j := by
  let x := initial src dst first count m
  let a := dst + emittedLength m src i.val + j.val
  have h (k : ℕ) (hi : i.val < k) (hk : k ≤ count) :
      (afterRows k x).mem a = recordWords m (src + 3 * i.val) (3 * (first + i.val)) j := by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain he | he := Nat.lt_or_eq_of_le (show i.val ≤ k by omega)
      · have ht := prefix_emitted src dst first count m hsep k (by omega)
        have hmono := emittedLength_mono m src (show i.val + 1 ≤ k by omega)
        rw [emittedLength] at hmono
        have ha : a < (afterRows k x).regs target := by
          rw [ht]
          dsimp only [a]
          omega
        exact (frame_step _ a (Or.inl ha)).trans (ih he (by omega))
      · rw [← he]
        exact native_row src dst first count m hsep i.val i.isLt j hj
  exact h count i.isLt le_rfl

/-- The emitted literal words of one padded row, omitting the inactive operand columns. -/
@[expose] def rowWords (m : ℕ → ℕ) (a v : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (wordCount (m a)) => recordWords m a v (Fin.castLE (wordCount_le _) i)

/-- Literal list model of a completed active-operand tape. -/
@[expose] def expandedWords (m : ℕ → ℕ) (src first : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    expandedWords m src first k ++ rowWords m (src + 3 * k) (3 * (first + k))

/-- The literal expanded sequence has exactly the emitted length. -/
theorem expandedWords_length (m : ℕ → ℕ) (src first k : ℕ) :
    (expandedWords m src first k).length = emittedLength m src k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [expandedWords, emittedLength, ih, rowWords]

private theorem expanded_index (m : ℕ → ℕ) (src first k p : ℕ)
    (hp : p < emittedLength m src k) :
    ∃ (i : Fin k) (j : Fin 4), j.val < wordCount (m (src + 3 * i.val)) ∧
      p = emittedLength m src i.val + j.val ∧
      (expandedWords m src first k)[p]? =
        some (recordWords m (src + 3 * i.val) (3 * (first + i.val)) j) := by
  induction k with
  | zero =>
    simp [emittedLength] at hp
  | succ k ih =>
    by_cases he : p < emittedLength m src k
    · obtain ⟨i, j, hj, hp, hm⟩ := ih he
      refine ⟨i.castSucc, j, hj, hp, ?_⟩
      rw [expandedWords, List.getElem?_append_left (by simpa only [expandedWords_length] using he)]
      exact hm
    · have hp' : p - emittedLength m src k < wordCount (m (src + 3 * k)) := by
        rw [emittedLength] at hp
        omega
      let j : Fin (wordCount (m (src + 3 * k))) := ⟨p - emittedLength m src k, hp'⟩
      refine ⟨Fin.last k, Fin.castLE (wordCount_le _) j, hp', by
        change p = emittedLength m src k + (p - emittedLength m src k)
        omega, ?_⟩
      rw [expandedWords, List.getElem?_append_right
          (by simpa only [expandedWords_length] using Nat.le_of_not_gt he),
        expandedWords_length, rowWords, List.getElem?_ofFn, dite_eq_left hp']
      rfl

/-- Every cell of the physically emitted consumer tape equals the literal expanded word. -/
theorem final_words (src dst first count : ℕ) (m : ℕ → ℕ)
    (hsep : src + 3 * count ≤ dst) (p : ℕ) (hp : p < emittedLength m src count) :
    (afterRows count (initial src dst first count m)).mem (dst + p) =
      (expandedWords m src first count)[p]?.getD 0 := by
  obtain ⟨i, j, hj, he, hv⟩ := expanded_index m src first count p hp
  rw [hv, he, ← Nat.add_assoc]
  exact final_word src dst first count m hsep i j hj

end Cslib.WordRAM.RegisterTrace.Compiler.ConsumerIngress
