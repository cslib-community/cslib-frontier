/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Fixed native installation of the public command slots

One exact-basis loop reads three command cells at the given row stride and writes the stream
writer's tag and payload in consecutive cells. With at least three cells per row and the
destination after the entire source span, the loop preserves the original event rows.

* `code_exec`: the native installation cost is at most 21 ticks per row and two to finish.
* `mem_pair`: when the destination follows the source span, each pair is decoded from the
  corresponding original event row.
* `mem_outside`: every word outside the pair tape is preserved.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer.SlotInstaller

namespace InstallReg

/-- Address of the first command bit in the current event row. -/
private abbrev source : Fin 12 := 0
/-- Address of the next command tag. -/
private abbrev target : Fin 12 := 1
/-- Number of event rows left to copy. -/
private abbrev remaining : Fin 12 := 2
/-- Word distance between the command bits of consecutive event rows. -/
private abbrev stride : Fin 12 := 3
/-- Literal zero for tests and payloads. -/
private abbrev zero : Fin 12 := 4
/-- Literal one for address arithmetic and the loop count. -/
private abbrev one : Fin 12 := 5
/-- Command bit of weight one. -/
private abbrev low : Fin 12 := 6
/-- Command bit of weight two. -/
private abbrev mid : Fin 12 := 7
/-- Command bit of weight four. -/
private abbrev high : Fin 12 := 8
/-- Scratch address for the second and third input words or the second output word. -/
private abbrev ptr : Fin 12 := 9
/-- Decoded writer tag. -/
private abbrev tag : Fin 12 := 10
/-- Decoded writer payload. -/
private abbrev payload : Fin 12 := 11

end InstallReg

open InstallReg

/-- Interpret the three physical command cells as the writer's tag and payload.
The decoder tests the cells for zero. When the high cell is zero and the middle cell is
nonzero, the payload is the low cell verbatim, including a nonbinary value. -/
def pair (lo mi hi : ℕ) : ℕ × ℕ :=
  if hi = 0 then
    if mi = 0 then
      if lo = 0 then (0, 0) else (1, 0)
    else (2, lo)
  else
    if mi = 0 then
      if lo = 0 then (3, 0) else (0, 0)
    else (0, 0)

private def readBits : Code .exact 12 :=
  .seq (.op (.load low source)) <|
    .seq (.op (.exactBin .add ptr source one)) <|
      .seq (.op (.load mid ptr)) <|
        .seq (.op (.exactBin .add ptr ptr one)) (.op (.load high ptr))

private def setPair (v : ℕ) (op : Op .exact 12) : Code .exact 12 :=
  .seq (.op (.const tag v)) (.op op)

private def decodeBits : Code .exact 12 :=
  let idle := setPair 0 (.const payload 0)
  let beginJob := setPair 1 (.const payload 0)
  let bit := setPair 2 (.copy payload low)
  let endJob := setPair 3 (.const payload 0)
  .branch (.eq high zero)
    (.branch (.eq mid zero) (.branch (.eq low zero) idle beginJob) bit)
    (.branch (.eq mid zero) (.branch (.eq low zero) endJob idle) idle)

private def storePair : Code .exact 12 :=
  .seq (.op (.store target tag)) <|
    .seq (.op (.exactBin .add ptr target one)) (.op (.store ptr payload))

private def advance : Code .exact 12 :=
  .seq (.op (.exactBin .add source source stride)) <|
    .seq (.op (.exactBin .add target ptr one))
      (.op (.exactBin .sub remaining remaining one))

private def body : Code .exact 12 := .seq readBits (.seq decodeBits (.seq storePair advance))

/-- Fixed native code that gathers the three command bits of each physical event row and
installs the decoded tag and payload into consecutive cells. -/
def code : Code .exact 12 := .loop (.lt zero remaining) body

/-- Initialize both base addresses, the source row stride and the count of event rows. -/
def initial (src dst count step : ℕ) (m : ℕ → ℕ) : Data 12 :=
  ⟨![src, dst, count, step, 0, 1, 0, 0, 0, 0, 0, 0], m⟩

private def readData (x : Data 12) : Data 12 :=
  let a := x.regs source
  ((((x.set low (x.mem a)).set ptr (a + 1)).set mid (x.mem (a + 1))).set
    ptr (a + 2)).set high (x.mem (a + 2))

private def decodeData (x : Data 12) : Data 12 :=
  let q := pair (x.regs low) (x.regs mid) (x.regs high)
  (x.set tag q.1).set payload q.2

private def storeData (x : Data 12) : Data 12 :=
  let a := x.regs target
  ((x.write a (x.regs tag)).set ptr (a + 1)).write (a + 1) (x.regs payload)

private def advanceData (x : Data 12) : Data 12 :=
  ((x.set source (x.regs source + x.regs stride)).set target
    (x.regs ptr + 1)).set remaining (x.regs remaining - 1)

private def stepData (x : Data 12) : Data 12 :=
  advanceData (storeData (decodeData (readData x)))

private theorem readBits_exec (w : ℕ) (x : Data 12) (ho : x.regs one = 1)
    (hf : Fits w (x.regs source + 2)) : Exec w readBits x (readData x) 5 := by
  have h₁ := hf.of_le (show x.regs source + 1 ≤ x.regs source + 2 by omega)
  have ha : x.regs source + 1 + 1 = x.regs source + 2 := by omega
  refine WP.Exact.exec ?_
  wram_exec [readBits, ho, hf, h₁, ha]
  rfl

private theorem decodeBits_exec (w : ℕ) (x : Data 12) (hz : x.regs zero = 0)
    (hf : Fits w 3) : ExecWithin w decodeBits x (decodeData x) 8 := by
  have h₀ := hf.of_le (show 0 ≤ 3 by decide)
  have h₁ := hf.of_le (show 1 ≤ 3 by decide)
  have h₂ := hf.of_le (show 2 ≤ 3 by decide)
  refine WP.execWithin ?_
  wram_exec [decodeBits, setPair, hz, h₀, h₁, h₂, hf]
  all_goals
    simp only [decodeData, pair]
    repeat' first
      | rw [ite_eq_left (by assumption : x.regs high = 0)]
      | rw [ite_eq_right (by assumption : x.regs high ≠ 0)]
      | rw [ite_eq_left (by assumption : x.regs mid = 0)]
      | rw [ite_eq_right (by assumption : x.regs mid ≠ 0)]
      | rw [ite_eq_left (by assumption : x.regs low = 0)]
      | rw [ite_eq_right (by assumption : x.regs low ≠ 0)]

private theorem storePair_exec (w : ℕ) (x : Data 12) (ho : x.regs one = 1)
    (hf : Fits w (x.regs target + 1)) : Exec w storePair x (storeData x) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [storePair, ho, hf]
  rfl

private theorem advance_exec (w : ℕ) (x : Data 12) (ho : x.regs one = 1)
    (hs : Fits w (x.regs source + x.regs stride)) (hd : Fits w (x.regs ptr + 1))
    (hn : 1 ≤ x.regs remaining) (hf : Fits w (x.regs remaining)) :
    Exec w advance x (advanceData x) 3 := by
  have hsub := hf.of_le (Nat.sub_le (x.regs remaining) 1)
  refine WP.Exact.exec ?_
  wram_exec [advance, ho, hs, hd, hn, hsub]
  rfl

private theorem step_fields (x : Data 12) :
    (stepData x).regs source = x.regs source + x.regs stride ∧
    (stepData x).regs target = x.regs target + 2 ∧
    (stepData x).regs remaining = x.regs remaining - 1 ∧
    (stepData x).regs stride = x.regs stride ∧
    (stepData x).regs zero = x.regs zero ∧
    (stepData x).regs one = x.regs one := by
  wram_simp [stepData, readData, decodeData, storeData, advanceData]

private theorem step_mem (x : Data 12) :
    let a := x.regs source
    let b := x.regs target
    let q := pair (x.mem a) (x.mem (a + 1)) (x.mem (a + 2))
    (stepData x).mem = Function.update (Function.update x.mem b q.1) (b + 1) q.2 := by
  wram_simp [stepData, readData, decodeData, storeData, advanceData]

private theorem body_exec (w : ℕ) (x : Data 12) (ho : x.regs one = 1)
    (hz : x.regs zero = 0) (hthree : Fits w 3) (hstride : 3 ≤ x.regs stride)
    (hs : Fits w (x.regs source + x.regs stride)) (hd : Fits w (x.regs target + 2))
    (hn : 1 ≤ x.regs remaining) (hf : Fits w (x.regs remaining)) :
    ExecWithin w body x (stepData x) 19 := by
  let y := readData x
  let z := decodeData y
  let u := storeData z
  have hy₀ : y.regs zero = 0 := by wram_simp [y, readData, hz]
  have hz₁ : z.regs one = 1 := by wram_simp [z, y, decodeData, readData, ho]
  have hu₁ : u.regs one = 1 := by wram_simp [u, z, y, storeData, decodeData, readData, ho]
  have hzs : z.regs target + 1 = x.regs target + 1 := by
    wram_simp [z, y, decodeData, readData]
  have hus : u.regs source + u.regs stride = x.regs source + x.regs stride := by
    wram_simp [u, z, y, storeData, decodeData, readData]
  have hud : u.regs ptr + 1 = x.regs target + 2 := by
    wram_simp [u, z, y, storeData, decodeData, readData]
  have hun : u.regs remaining = x.regs remaining := by
    wram_simp [u, z, y, storeData, decodeData, readData]
  exact (readBits_exec w x ho (hs.of_le (by omega))).within.seq <|
    (decodeBits_exec w y hy₀ hthree).seq <|
      (storePair_exec w z hz₁ (hzs ▸ hd.of_le (by omega))).within.seq <|
        (advance_exec w u hu₁ (hus ▸ hs) (hud ▸ hd) (hun ▸ hn) (hun ▸ hf)).within

/-- State after the specified number of installed event rows. -/
def afterSlots : ℕ → Data 12 → Data 12
  | 0, x => x
  | n + 1, x => afterSlots n (stepData x)

private theorem loop_exec (w n : ℕ) (x : Data 12) (ho : x.regs one = 1)
    (hz : x.regs zero = 0) (hr : x.regs remaining = n) (hthree : Fits w 3)
    (hstride : 3 ≤ x.regs stride) (hs : Fits w (x.regs source + n * x.regs stride))
    (hd : Fits w (x.regs target + 2 * n)) :
    ExecWithin w code x (afterSlots n x) (21 * n + 2) := by
  induction n generalizing x with
  | zero =>
    have hstop : ¬ (Cond.lt zero remaining).Holds x := by simp [Cond.Holds, hz, hr]
    exact .loop_exit hstop
  | succ n ih =>
    obtain ⟨ha, hb, hc, hs', hz', ho'⟩ := step_fields x
    have hcond : (Cond.lt zero remaining).Holds x := by simp [Cond.Holds, hz, hr]
    rw [Nat.succ_mul] at hs
    have hn := hd.of_le (show x.regs remaining ≤ x.regs target + 2 * (n + 1) by omega)
    have hbody := body_exec w x ho hz hthree hstride (hs.of_le (by omega))
      (hd.of_le (by omega)) (by omega) hn
    have hnext := ih (stepData x) (ho'.trans ho) (hz'.trans hz)
      (by rw [hc, hr, Nat.add_sub_cancel]) (hs' ▸ hstride)
      (by rw [ha, hs']; exact hs.of_le (by omega)) (by rw [hb]; exact hd.of_le (by omega))
    exact (hbody.loop_iter hcond hnext).mono (by omega)

/-- The installer takes at most 21 instructions per event row and two instructions to stop. -/
theorem code_exec (w src dst count step : ℕ) (m : ℕ → ℕ) (hthree : Fits w 3)
    (hstride : 3 ≤ step) (hs : Fits w (src + count * step))
    (hd : Fits w (dst + 2 * count)) :
    ExecWithin w code (initial src dst count step m)
      (afterSlots count (initial src dst count step m)) (21 * count + 2) :=
  loop_exec w count _ rfl rfl rfl hthree hstride hs hd

private theorem outside_mem (n a : ℕ) (x : Data 12)
    (h : a < x.regs target ∨ x.regs target + 2 * n ≤ a) :
    (afterSlots n x).mem a = x.mem a := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hb := (step_fields x).2.1
    have hrest : a < (stepData x).regs target ∨ (stepData x).regs target + 2 * n ≤ a := by
      rw [hb]
      omega
    change (afterSlots n (stepData x)).mem a = _
    rw [ih (stepData x) hrest, step_mem, Function.update_of_ne (by omega : a ≠ x.regs target + 1),
      Function.update_of_ne (by omega : a ≠ x.regs target)]

/-- Only cells inside the installed pair range are modified by the installer. -/
theorem mem_outside (src dst count step : ℕ) (m : ℕ → ℕ) (a : ℕ)
    (h : a < dst ∨ dst + 2 * count ≤ a) :
    (afterSlots count (initial src dst count step m)).mem a = m a :=
  outside_mem count a _ h

private theorem indexed_mem (n : ℕ) (x : Data 12) (hstride : 3 ≤ x.regs stride)
    (hsep : x.regs source + n * x.regs stride ≤ x.regs target) (i : ℕ) (hi : i < n) :
    let a := x.regs source + i * x.regs stride
    let b := x.regs target + 2 * i
    let q := pair (x.mem a) (x.mem (a + 1)) (x.mem (a + 2))
    (afterSlots n x).mem b = q.1 ∧ (afterSlots n x).mem (b + 1) = q.2 := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha, hb, _, hs, _, _⟩ := step_fields x
    rcases i with _ | i
    · dsimp only
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, afterSlots]
      rw [outside_mem n _ (stepData x) (Or.inl (by omega)),
        outside_mem n (_ + 1) (stepData x) (Or.inl (by omega)), step_mem,
        Function.update_self, Function.update_of_ne (by omega : x.regs target ≠ x.regs target + 1),
        Function.update_self]
      exact ⟨rfl, rfl⟩
    · have hnext : (stepData x).regs source + n * (stepData x).regs stride ≤
          (stepData x).regs target := by
        rw [ha, hs, hb, Nat.succ_mul] at *
        omega
      have h := ih (stepData x) (hs ▸ hstride) hnext i (by omega)
      have hsrc (j : ℕ) (hj : j ≤ 2) :
          (stepData x).mem (x.regs source + (i + 1) * x.regs stride + j) =
            x.mem (x.regs source + (i + 1) * x.regs stride + j) := by
        have hmul := Nat.mul_le_mul_right (x.regs stride) (show i + 2 ≤ n + 1 by omega)
        simp only [Nat.succ_mul] at hmul hsep
        rw [step_mem, Function.update_of_ne (by rw [Nat.succ_mul]; omega),
          Function.update_of_ne (by rw [Nat.succ_mul]; omega)]
      have hsa : (stepData x).regs source + i * (stepData x).regs stride =
          x.regs source + (i + 1) * x.regs stride := by rw [ha, hs, Nat.succ_mul]; omega
      have hda : (stepData x).regs target + 2 * i = x.regs target + 2 * (i + 1) := by omega
      dsimp only [afterSlots]
      dsimp only at h
      rw [hsa, hda, hsrc 1 (by decide), hsrc 2 (by decide),
        show x.regs source + (i + 1) * x.regs stride =
          x.regs source + (i + 1) * x.regs stride + 0 from rfl, hsrc 0 (by decide)] at h
      exact h

/-- The fixed installer stores the decoded tag and payload of each original event row. -/
theorem mem_pair (src dst count step : ℕ) (m : ℕ → ℕ) (hstride : 3 ≤ step)
    (hsep : src + count * step ≤ dst) (i : Fin count) :
    let a := src + i.val * step
    let b := dst + 2 * i.val
    let q := pair (m a) (m (a + 1)) (m (a + 2))
    let out := (afterSlots count (initial src dst count step m)).mem
    out b = q.1 ∧ out (b + 1) = q.2 :=
  indexed_mem count _ hstride hsep i.val i.isLt

end Cslib.WordRAM.RegisterTrace.Jobs.Writer.SlotInstaller
