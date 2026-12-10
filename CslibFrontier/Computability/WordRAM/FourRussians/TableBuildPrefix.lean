/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Compile
import CslibFrontier.Computability.WordRAM.BoundedAllocation
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Computability.WordRAM.FourRussians.Expand
import CslibFrontier.Computability.WordRAM.FourRussians.TableBuildReloc
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec.Bounded
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.UpdateSimp

/-!
# Single-Table Runtime Materialization (`buildPrefixTableCode`)

Constructs one Four-Russians `prefixIndex` lookup table at runtime on the standard Word RAM
within certified frontier-bounded instruction counts.

## Main definitions

* `Cslib.WordRAM.FourRussians.buildPrefixTableCode`: fills all `2 ^ (kMax + 1)` entries of one
  `prefixIndex` table at runtime using `relocateEvalCode` and clears evaluation scratch using
  `zeroFillSliceCode`.

## Main results

* `Cslib.WordRAM.FourRussians.buildPrefixTableCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.buildPrefixTableCode_execBounded`: width independence and
  frontier-bounded correctness of `buildPrefixTableCode` within
  `(6 * p.length + r_p + 59) * (2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1))) + 10` instructions.
-/

public section

namespace Cslib.WordRAM.FourRussians

/-! ## §5. Single-Table Construction (`buildPrefixTableCode`) -/

/-- Decode `idx ≥ 1` in `r_p + 9` into `(k, x)` in `(r_p + 10, r_p + 11)` with `2 ^ k + x = idx`
and `x < 2 ^ k`, overwriting `r_p + 12` and `r_p + 14` while preserving all registers below
`r_p + 10`, constants `r_p + 13`/`r_p + 15`, and memory. -/
private def decodeKXCode (r_p : ℕ) : Code .standard (r_p + 16) :=
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  let rIdxPlus : Fin (r_p + 16) := Fin.natAdd r_p 14
  let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
  .seq (.op (.const rK 0))
    (.seq (.op (.const rPow 1))
      (.seq (.op (.const rNext 2))
        (.seq (.op (.bin .add rIdxPlus rIdx rOne))
          (.seq (.loop (.lt rNext rIdxPlus)
              (.seq (.op (.bin .add rK rK rOne))
                (.seq (.op (.copy rPow rNext))
                  (.op (.bin .mul rNext rNext rTwo)))))
            (.op (.bin .sub rPow rIdx rPow))))))

/-- `decodeKXCode r_p` does not inspect the physical word width. -/
private theorem decodeKXCode_not_readsWidth (r_p : ℕ) : ¬(decodeKXCode r_p).ReadsWidth := by
  simp [decodeKXCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Loop body building one entry `rIdx` (`r_p + 9`) of a prefix table using evaluator `p`. -/
private def buildPrefixEntryBody {r_p : ℕ} (p : Program .standard r_p) :
    Code .standard (r_p + 16) :=
  let rOut : Fin (r_p + 16) := Fin.natAdd r_p 2
  let rScrBase : Fin (r_p + 16) := Fin.natAdd r_p 3
  let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
  let rTabBase : Fin (r_p + 16) := Fin.natAdd r_p 5
  let rScrLen : Fin (r_p + 16) := Fin.natAdd r_p 8
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
  .seq (.op (.const rNext 0))
    (.branch (.eq rIdx rNext)
      (.seq (writeAt rAddr rTabBase rIdx rNext)
        (.seq (.op (.const rAddr 0))
          (.op (.bin .add rIdx rIdx rOne))))
      (.seq (decodeKXCode r_p)
        (.seq (.op (.store rScrBase rTwo))
          (.seq (writeAt rAddr rScrBase rOne rK)
            (.seq (writeAt rAddr rAddr rOne rPow)
              (.seq (.op (.const rAddr 0))
                (.seq (clearRangeCode 0 (r_p + 3) (by omega))
                  (.seq ((relocateEvalCode p).rename (Fin.castAdd 11))
                    (.seq (writeAt rAddr rTabBase rIdx rOut)
                      (.seq (.op (.const rAddr 0))
                        (.seq (zeroFillSliceCode rScrBase rScrLen rPow rNext rOne)
                          (.op (.bin .add rIdx rIdx rOne)))))))))))))

/-- Construct one complete prefix table of size `2 ^ (kMax + 1)` at `rTabBase` (`r_p + 5`)
using `rKMax` (`r_p + 6`), `rScrBase` (`r_p + 3`), and zeroed `rAddr` (`r_p + 4`). -/
def buildPrefixTableCode {r_p : ℕ} (p : Program .standard r_p) (cMax : ℕ) :
    Code .standard (r_p + 16) :=
  let rKMax : Fin (r_p + 16) := Fin.natAdd r_p 6
  let rNum : Fin (r_p + 16) := Fin.natAdd r_p 7
  let rScrLen : Fin (r_p + 16) := Fin.natAdd r_p 8
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
  .seq (.op (.const rOne 1))
    (.seq (.op (.const rTwo 2))
      (.seq (.op (.bin .add rK rKMax rOne))
        (.seq (.op (.bin .shiftLeft rNum rOne rK))
          (.seq (.op (.const rPow cMax))
            (.seq (.op (.bin .mul rNext rPow rK))
              (.seq (.op (.bin .shiftLeft rScrLen rOne rNext))
                (.seq (.op (.const rIdx 0))
                  (.loop (.lt rIdx rNum) (buildPrefixEntryBody p)))))))))

/-- `buildPrefixTableCode p cMax` does not inspect the physical word width when `p` does not. -/
theorem buildPrefixTableCode_not_readsWidth {r_p : ℕ} {p : Program .standard r_p} (cMax : ℕ)
    (hp : ¬p.ReadsWidth) : ¬(buildPrefixTableCode p cMax).ReadsWidth := by
  have hrel : ¬((relocateEvalCode p).rename (Fin.castAdd 11)).ReadsWidth := by
    simpa [Code.readsWidth_rename] using relocateEvalCode_not_readsWidth hp
  have hb : ¬(buildPrefixEntryBody p).ReadsWidth := by
    simp only [buildPrefixEntryBody, writeAt, Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_or]
    simp [decodeKXCode_not_readsWidth, hrel, clearRangeCode_not_readsWidth,
      zeroFillSliceCode_not_readsWidth]
  simp only [buildPrefixTableCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_or]
  simp [hb]

private def decodeKXState {r_p : ℕ} (idx i : ℕ) (x : Data (r_p + 16)) : Data (r_p + 16) :=
  (((x.set (Fin.natAdd r_p 14) (idx + 1)).set (Fin.natAdd r_p 10) i).set
    (Fin.natAdd r_p 11) (2 ^ i)).set (Fin.natAdd r_p 12) (2 ^ (i + 1))

private theorem decodeKXState_regs {r_p idx i : ℕ} {x : Data (r_p + 16)} :
    (decodeKXState idx i x).regs (Fin.natAdd r_p 10) = i ∧
    (decodeKXState idx i x).regs (Fin.natAdd r_p 11) = 2 ^ i ∧
    (decodeKXState idx i x).regs (Fin.natAdd r_p 12) = 2 ^ (i + 1) ∧
    (decodeKXState idx i x).regs (Fin.natAdd r_p 14) = idx + 1 ∧
    (decodeKXState idx i x).regs (Fin.natAdd r_p 9) = x.regs (Fin.natAdd r_p 9) ∧
    (decodeKXState idx i x).regs (Fin.natAdd r_p 13) = x.regs (Fin.natAdd r_p 13) ∧
    (decodeKXState idx i x).regs (Fin.natAdd r_p 15) = x.regs (Fin.natAdd r_p 15) := by
  wram_simp [decodeKXState]

private theorem decodeKXLoop_step {r_p w L idx kMax i : ℕ}
    (hfit : Fits w (2 ^ (kMax + 1)))
    {x : Data (r_p + 16)} (hxOne : x.regs (Fin.natAdd r_p 13) = 1)
    (hxTwo : x.regs (Fin.natAdd r_p 15) = 2)
    (hi_lt : i < Nat.log 2 idx) (hlog_le : Nat.log 2 idx ≤ kMax) :
    let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
    let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
    let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
    let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
    let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
    ExecBounded w L
      (.seq (.op (.bin .add rK rK rOne))
        (.seq (.op (.copy rPow rNext)) (.op (.bin .mul rNext rNext rTwo))))
      (decodeKXState idx i x) (decodeKXState idx (i + 1) x) 3 := by
  have hpow2 : 2 ^ (i + 2) ≤ 2 ^ (kMax + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hfit_i1 : Fits w (i + 1) := (Nat.lt_two_pow_self : i + 1 < 2 ^ (i + 1)).trans_le
    ((Nat.pow_le_pow_right two_pos (by omega : i + 1 ≤ i + 2)).trans (hpow2.trans_lt hfit).le)
  have hfit_p2 : Fits w (2 ^ (i + 2)) := hpow2.trans_lt hfit
  have hstep : ∃ y, ExecWithin w
      (.seq (.op (.bin .add (Fin.natAdd r_p 10) (Fin.natAdd r_p 10) (Fin.natAdd r_p 13)))
        (.seq (.op (.copy (Fin.natAdd r_p 11) (Fin.natAdd r_p 12)))
          (.op (.bin .mul (Fin.natAdd r_p 12) (Fin.natAdd r_p 12) (Fin.natAdd r_p 15)))))
      (decodeKXState idx i x) y 3 ∧ y = decodeKXState idx (i + 1) x := by
    wram_exec [decodeKXState_regs, hxOne, hxTwo, pow_succ]
    refine Data.ext (funext fun reg => ?_) rfl
    simp only [Data.set, decodeKXState, Function.update_apply, Fin.ext_iff, Fin.val_natAdd]
    split_ifs <;> rfl
  obtain ⟨y, hy, rfl⟩ := hstep
  exact ExecBounded.of_execWithin_regOnly (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy

private theorem execBounded_seq_split {r w L T : ℕ} {a b : Code .standard r} {x y : Data r} :
    ExecBounded w L (.seq a b) x y T →
    ∃ m t₁ t₂, ExecBounded w L a x m t₁ ∧ ExecBounded w L b m y t₂ ∧ t₁ + t₂ ≤ T
  | ⟨_, hn, Cslib.Program.Exec.seq ha hb⟩ => ⟨_, _, _, ⟨_, le_rfl, ha⟩, ⟨_, le_rfl, hb⟩, hn⟩

private theorem execBounded_foldr_seq {r w L T₁ T₂ : ℕ} (ops : List (Op .standard r))
    {last rest : Code .standard r} {x y z : Data r}
    (h1 : ExecBounded w L (ops.foldr (fun o c => .seq (.op o) c) last) x y T₁)
    (h2 : ExecBounded w L rest y z T₂) :
    ExecBounded w L (ops.foldr (fun o c => .seq (.op o) c) (.seq last rest)) x z (T₁ + T₂) := by
  induction ops generalizing x T₁ with
  | nil => exact h1.seq h2
  | cons o os ih =>
    obtain ⟨_, _, _, ha, hb, hT⟩ := execBounded_seq_split h1
    exact (ha.seq (ih hb)).mono (by omega)

/-- `decodeKXCode r_p` decodes `idx ≥ 1` in `r_p + 9` into `(k, x)` in `(r_p + 10, r_p + 11)`
with `2 ^ k + x = idx` and `x < 2 ^ k` within `5 * (kMax + 1) + 7` instructions, preserving
all registers below `r_p + 10`, constants `r_p + 13`/`r_p + 15`, and memory. -/
private theorem decodeKXCode_execBounded {r_p w L idx kMax : ℕ}
    (hfit : Fits w (2 ^ (kMax + 1))) (hidx1 : 1 ≤ idx)
    (hidx_lt : idx < 2 ^ (kMax + 1)) {x : Data (r_p + 16)}
    (hxIdx : x.regs (Fin.natAdd r_p 9) = idx) (hxOne : x.regs (Fin.natAdd r_p 13) = 1)
    (hxTwo : x.regs (Fin.natAdd r_p 15) = 2) :
    let k := Nat.log 2 idx
    ∃ y, ExecBounded w L (decodeKXCode r_p) x y (5 * (kMax + 1) + 7) ∧
      k ≤ kMax ∧ idx - 2 ^ k < 2 ^ k ∧ 2 ^ k + (idx - 2 ^ k) = idx ∧
      y.regs (Fin.natAdd r_p 10) = k ∧ y.regs (Fin.natAdd r_p 11) = idx - 2 ^ k ∧
      y.mem = x.mem ∧
      ∀ reg : Fin (r_p + 16), reg.val < r_p + 10 ∨ reg.val = r_p + 13 ∨ reg.val = r_p + 15 →
        y.regs reg = x.regs reg := by
  let k := Nat.log 2 idx
  have h2k_le : 2 ^ k ≤ idx := Nat.pow_log_le_self 2 (by omega)
  have hlt_2k1 : idx < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) idx
  have hk_le : k ≤ kMax := Nat.lt_succ_iff.mp
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2k_le hidx_lt))
  have h2 : Fits w 2 := (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ kMax + 1)).trans_lt hfit
  have h1 : Fits w 1 := lt_trans (by decide : 1 < 2) h2
  have hidx1_fit : Fits w (idx + 1) := (Nat.succ_le_of_lt hidx_lt).trans_lt hfit
  have hpre : ∃ s0, ExecWithin w
      (.seq (.op (.const (Fin.natAdd r_p 10) 0))
        (.seq (.op (.const (Fin.natAdd r_p 11) 1))
          (.seq (.op (.const (Fin.natAdd r_p 12) 2))
            (.op (.bin .add (Fin.natAdd r_p 14) (Fin.natAdd r_p 9) (Fin.natAdd r_p 13))))))
      x s0 4 ∧ s0 = decodeKXState idx 0 x := by
    wram_exec [hxIdx, hxOne]
    refine Data.ext (funext fun reg => ?_) rfl
    simp only [Data.set, decodeKXState, Function.update_apply, Fin.ext_iff, Fin.val_natAdd]
    split_ifs <;> first | rfl | omega
  obtain ⟨s0, hs0, rfl⟩ := hpre
  have hloop := ExecBounded.loop (L := L) (xs := fun i => decodeKXState idx i x) (k := k) (T := 3)
    (cond := .lt (Fin.natAdd r_p 12) (Fin.natAdd r_p 14))
    (fun i hi => by
      simpa [Cond.Holds, decodeKXState_regs] using
        lt_of_le_of_lt ((Nat.pow_le_pow_right two_pos hi).trans h2k_le) (Nat.lt_succ_self idx))
    (by simpa [Cond.Holds, decodeKXState_regs] using show ¬2 ^ (k + 1) < idx + 1 by omega)
    (fun i hi => decodeKXLoop_step hfit hxOne hxTwo hi hk_le)
  have hs5 : ExecBounded w L
      (.op (.bin .sub (Fin.natAdd r_p 11) (Fin.natAdd r_p 9) (Fin.natAdd r_p 11)))
      (decodeKXState idx k x)
      ((decodeKXState idx k x).set (Fin.natAdd r_p 11) (idx - 2 ^ k)) 1 := by
    apply ExecBounded.of_execWithin_regOnly (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin])
    have : Fits w (idx - 2 ^ k) := (Nat.sub_le idx (2 ^ k)).trans_lt (hidx_lt.trans hfit)
    wram_exec [decodeKXState_regs, hxIdx]
  have h5k := Nat.mul_le_mul_left 5 hk_le
  have hseq : ExecBounded w L (decodeKXCode r_p) x
      ((decodeKXState idx k x).set (Fin.natAdd r_p 11) (idx - 2 ^ k)) (5 * (kMax + 1) + 7) :=
    (execBounded_foldr_seq [.const _ 0, .const _ 1, .const _ 2]
      (ExecBounded.of_execWithin_regOnly (L := L)
        (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hs0) (hloop.seq hs5)).mono (by omega)
  have hlt_2k1' : idx < 2 ^ k + 2 ^ k := two_mul (2 ^ k) ▸ pow_succ' 2 k ▸ hlt_2k1
  dsimp only [k] at h2k_le hlt_2k1'
  refine ⟨_, hseq, hk_le, by omega, by omega,
    by
      wram_simp [decodeKXState_regs]
      rfl,
    by
      wram_simp
      rfl,
    rfl, fun reg hreg => ?_⟩
  have hne : ∀ a : Fin 16, a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 14 → reg ≠ Fin.natAdd r_p a :=
    fun a ha h => by
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      omega
  wram_simp [decodeKXState, hne 10 (by decide), hne 11 (by decide), hne 12 (by decide),
    hne 14 (by decide)]

private structure PrefixEntryInv {r_p : ℕ} (tabBase scrBase kMax cMax : ℕ) (f : BitOp)
    (initMem : ℕ → ℕ) (idx : ℕ) (x : Data (r_p + 16)) : Prop where
  scrBaseEq : x.regs (Fin.natAdd r_p 3) = scrBase
  addrZero : x.regs (Fin.natAdd r_p 4) = 0
  tabBaseEq : x.regs (Fin.natAdd r_p 5) = tabBase
  kMaxEq : x.regs (Fin.natAdd r_p 6) = kMax
  numEq : x.regs (Fin.natAdd r_p 7) = 2 ^ (kMax + 1)
  scrLenEq : x.regs (Fin.natAdd r_p 8) = 2 ^ (cMax * (kMax + 1))
  idxEq : x.regs (Fin.natAdd r_p 9) = idx
  oneEq : x.regs (Fin.natAdd r_p 13) = 1
  twoEq : x.regs (Fin.natAdd r_p 15) = 2
  pref : ∀ k (x₀ : Fin (2 ^ k)), k ≤ kMax → prefixIndex k x₀.val < idx →
    x.mem (tabBase + prefixIndex k x₀.val) = f k x₀
  scrZero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → x.mem a = 0
  outsideMem : ∀ a, ¬(tabBase ≤ a ∧ a < tabBase + 2 ^ (kMax + 1)) →
    ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) → x.mem a = initMem a

private theorem writeAt_step {r w L : ℕ} {tmp ptr idx src : Fin r} {x : Data r}
    {base val : ℕ} (hs : src ≠ tmp) (hptr : x.regs ptr + x.regs idx = base)
    (hx_src : x.regs src = val) (hlt : base < L) (hfit : Fits w base) :
    ExecBounded w L (writeAt tmp ptr idx src) x ((x.set tmp base).write base val) 2 :=
  hptr ▸ hx_src ▸ writeAt_execBounded hs (hptr ▸ hlt) (hptr ▸ hfit)

private theorem writeAt_reset0 {r w L : ℕ} {tmp ptr idx src : Fin r} {x : Data r}
    {base val : ℕ} (hs : src ≠ tmp) (hptr : x.regs ptr + x.regs idx = base)
    (hx_tmp : x.regs tmp = 0) (hx_src : x.regs src = val)
    (hlt : base < L) (hfit : Fits w base) :
    ExecBounded w L (.seq (writeAt tmp ptr idx src) (.op (.const tmp 0)))
      x (x.write base val) 3 := by
  have hreg : (((x.set tmp base).write base val).set tmp 0).regs = x.regs := by
    change ((x.set tmp base).set tmp 0).regs = x.regs
    rw [Data.set_set, ← hx_tmp, Data.set_eq_self]
  exact (writeAt_step hs hptr hx_src hlt hfit).seq
    ((Data.ext hreg rfl : ((x.set tmp base).write base val).set tmp 0 = x.write base val) ▸
      (ExecBounded.const (fits_zero w) : ExecBounded (B := .standard) w L _ _ _ 1))

private theorem buildPrefixEntry_writeInit_execBounded {r_p w L scrBase cMax kMax k xVal : ℕ}
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L) (hc2 : 2 ≤ cMax)
    (hk_le : k ≤ kMax) {y₁ : Data (r_p + 16)} (hy3 : y₁.regs (Fin.natAdd r_p 3) = scrBase)
    (hy4 : y₁.regs (Fin.natAdd r_p 4) = 0)
    (hy10 : y₁.regs (Fin.natAdd r_p 10) = k) (hy11 : y₁.regs (Fin.natAdd r_p 11) = xVal)
    (hy13 : y₁.regs (Fin.natAdd r_p 13) = 1) (hy15 : y₁.regs (Fin.natAdd r_p 15) = 2)
    (hzero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → y₁.mem a = 0) :
    let rScrBase : Fin (r_p + 16) := Fin.natAdd r_p 3
    let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
    let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
    let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
    let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
    let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
    ∃ z, (∀ {rest : Code .standard (r_p + 16)} {z' : Data (r_p + 16)} {T : ℕ},
        ExecBounded w L rest z z' T →
        ExecBounded w L
          (.seq (.op (.store rScrBase rTwo))
            (.seq (writeAt rAddr rScrBase rOne rK)
              (.seq (writeAt rAddr rAddr rOne rPow)
                (.seq (.op (.const rAddr 0))
                  (.seq (clearRangeCode 0 (r_p + 3) (by omega)) rest)))))
          y₁ z' (r_p + 9 + T)) ∧
      (∀ a, a < 2 ^ (cMax * (k + 1)) →
        z.mem (scrBase + a) = (Data.init (r := r_p) [k, xVal]).mem a) ∧
      (∀ a, a < scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ a → z.mem a = y₁.mem a) ∧
      (∀ i : Fin (r_p + 3), z.regs (Fin.castAdd 13 i) = 0) ∧
      z.regs rScrBase = scrBase ∧ z.regs rAddr = 0 ∧
      ∀ j : Fin 11, z.regs (Fin.natAdd (r_p + 5) j) = y₁.regs (Fin.natAdd (r_p + 5) j) := by
  let rScrBase : Fin (r_p + 16) := Fin.natAdd r_p 3
  let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
  have hinj_add : Function.Injective (Fin.natAdd r_p : Fin 16 → Fin (r_p + 16)) :=
    Fin.natAdd_injective 16 r_p
  have h4_le : 4 ≤ 2 ^ (cMax * (kMax + 1)) :=
    (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right two_pos (by nlinarith)
  have hs0 : ExecBounded (B := .standard) w L (.op (.store rScrBase (Fin.natAdd r_p 15)))
      y₁ (y₁.write scrBase 2) 1 :=
    hy3 ▸ hy15 ▸ .store (by
      rw [hy3]
      omega)
  let s1 := y₁.write scrBase 2
  have hs12 : ExecBounded w L (writeAt rAddr rScrBase (Fin.natAdd r_p 13) (Fin.natAdd r_p 10)) s1
      ((s1.set rAddr (scrBase + 1)).write (scrBase + 1) k) 2 :=
    writeAt_step (hinj_add.ne (by decide)) (by wram_simp [s1, rScrBase, hy3, hy13])
      hy10 (by omega)
        ((by omega : scrBase + 1 < scrBase + 2 ^ (cMax * (kMax + 1))).trans_le htop_scr)
  let s2 := (s1.set rAddr (scrBase + 1)).write (scrBase + 1) k
  have hs34 : ExecBounded w L (writeAt rAddr rAddr (Fin.natAdd r_p 13) (Fin.natAdd r_p 11)) s2
      ((s2.set rAddr (scrBase + 2)).write (scrBase + 2) xVal) 2 :=
    writeAt_step (hinj_add.ne (by decide)) (by wram_simp [s2, s1, rAddr, hy13])
      (by wram_simp [s2, s1, rAddr, hy11]) (by omega)
        ((by omega : scrBase + 2 < scrBase + 2 ^ (cMax * (kMax + 1))).trans_le htop_scr)
  let s5 := ((s2.set rAddr (scrBase + 2)).write (scrBase + 2) xVal).set rAddr 0
  have hs5_regs : s5.regs = y₁.regs := by
    change (((y₁.set rAddr (scrBase + 1)).set rAddr (scrBase + 2)).set rAddr 0).regs = y₁.regs
    rw [Data.set_set, Data.set_set, ← hy4, Data.set_eq_self]
  obtain ⟨z, hz, hzm, hz_pres, hz_zero⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := L) 0 (r_p + 3) (by omega) s5
  have hmem5 : s5.mem = Function.update (Function.update (Function.update y₁.mem scrBase 2)
      (scrBase + 1) k) (scrBase + 2) xVal := rfl
  refine ⟨z, fun {rest z' T} hrest =>
      (hs0.seq (hs12.seq (hs34.seq ((ExecBounded.const (fits_zero w)).seq
        (hz.seq hrest))))).mono (by omega),
    fun a ha => ?_, fun a ha => ?_, fun i => ?_, ?_, ?_, fun j => ?_⟩
  · rw [hzm, hmem5]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | rfl | ha3
    · simp
    · simp
    · simp
    · update_simp
      have ha_lt : a < 2 ^ (cMax * (kMax + 1)) :=
        ha.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega)))
      rw [hzero (scrBase + a) (Nat.le_add_right _ _) (by omega)]
      rcases a with _ | _ | _ | a' <;> simp_all [Data.init]
  · have h3_le : 3 ≤ 2 ^ (cMax * (kMax + 1)) :=
      (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos (by nlinarith))
    update_simp [hzm, hmem5]
  · exact hz_zero (Fin.castAdd 13 i) (Nat.zero_le _) (by simp)
  · rw [hz_pres rScrBase (Or.inr (by simp [rScrBase])), hs5_regs, hy3]
  · rw [hz_pres rAddr (Or.inr (by simp [rAddr])), hs5_regs, hy4]
  · rw [hz_pres (Fin.natAdd (r_p + 5) j) (Or.inr (by
      simp only [Fin.val_natAdd]
      omega)), hs5_regs]

private theorem initPair_bounded {r cMax k xVal : ℕ} (hc2 : 2 ≤ cMax) (hx : xVal < 2 ^ k) :
    (Data.init (r := r) [k, xVal]).Bounded (cMax * (k + 1)) := by
  refine Data.Bounded.init ⟨?_, fun v hv => ?_⟩
  · calc 2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ (cMax * (k + 1)) := Nat.pow_le_pow_right two_pos (by nlinarith)
  · rcases List.mem_cons.mp hv with rfl | hv'
    · exact (Nat.lt_two_pow_self : _ < 2 ^ _).trans_le
        (Nat.pow_le_pow_right two_pos (by nlinarith))
    · rw [List.mem_singleton.mp hv']
      exact hx.trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))

private theorem buildPrefixEntry_eval_zIn {r_p scrBase k x : ℕ}
    {z : Data (r_p + 16)}
    (hz_low : ∀ i : Fin (r_p + 3), z.regs (Fin.castAdd 13 i) = 0)
    (hz_3 : z.regs (Fin.natAdd r_p 3) = scrBase)
    (hz_4 : z.regs (Fin.natAdd r_p 4) = 0) :
    z.regs ∘ Fin.castAdd 11 =
      { embedData ![scrBase, 0] (embedData ![0, 0, 0] (Data.init (r := r_p) [k, x]))
        with mem := z.mem }.regs := by
  ext ⟨j, hj⟩
  rcases (by omega : j < r_p + 3 ∨ j = r_p + 3 ∨ j = r_p + 4) with h | rfl | rfl
  · have hc : Fin.castAdd 11 ⟨j, hj⟩ = (Fin.castAdd 13 ⟨j, h⟩ : Fin (r_p + 16)) := Fin.ext rfl
    have hemb :
        (embedData ![scrBase, 0]
          (embedData ![0, 0, 0] (Data.init (r := r_p) [k, x]))).regs ⟨j, hj⟩ = 0 := by
      have hca : (⟨j, hj⟩ : Fin (r_p + 5)) = Fin.castAdd 2 ⟨j, h⟩ := Fin.ext rfl
      rw [hca, embedData_regs_castAdd]
      by_cases hjr : j < r_p
      · have hcb : (⟨j, h⟩ : Fin (r_p + 3)) = Fin.castAdd 3 ⟨j, hjr⟩ := Fin.ext rfl
        rw [hcb, embedData_regs_castAdd]
        rfl
      · have hcb : (⟨j, h⟩ : Fin (r_p + 3)) = Fin.natAdd r_p ⟨j - r_p, by omega⟩ :=
          Fin.ext (by
            simp
            omega)
        rw [hcb, embedData_regs_natAdd]
        rcases (by omega : j - r_p = 0 ∨ j - r_p = 1 ∨ j - r_p = 2) with hs | hs | hs <;> simp [hs]
    rw [Function.comp_apply, hc, hz_low ⟨j, h⟩, hemb]
  · have h1 : (Fin.castAdd 11 ⟨r_p + 3, hj⟩ : Fin (r_p + 16)) = Fin.natAdd r_p (3 : Fin 16) :=
      Fin.ext (by simp)
    have ha3 : (⟨r_p + 3, hj⟩ : Fin (r_p + 5)) = Fin.natAdd (r_p + 3) (0 : Fin 2) :=
      Fin.ext (by simp)
    rw [Function.comp_apply, h1, hz_3]
    dsimp only
    rw [ha3, embedData_regs_natAdd]
    rfl
  · have h1 : (Fin.castAdd 11 ⟨r_p + 4, hj⟩ : Fin (r_p + 16)) = Fin.natAdd r_p (4 : Fin 16) :=
      Fin.ext (by simp)
    have ha4 : (⟨r_p + 4, hj⟩ : Fin (r_p + 5)) = Fin.natAdd (r_p + 3) (1 : Fin 2) :=
      Fin.ext (by simp)
    rw [Function.comp_apply, h1, hz_4]
    dsimp only
    rw [ha4, embedData_regs_natAdd]
    rfl

private theorem buildPrefixEntry_eval {r_p w L scrBase cMax kMax idx : ℕ}
    {p : Program .standard r_p} {f : BitOp}
    (hp : ¬p.ReadsWidth) (hc2 : 2 ≤ cMax) (hw0_le : cMax * (kMax + 1) < w)
    (hlen : p.length ≤ 2 ^ w) (hfit_num : Fits w (2 ^ (kMax + 1)))
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (heval : ∀ k (x : Fin (2 ^ k)), k ≤ kMax →
      ∃ t ≤ 2 ^ (cMax * (k + 1)), Executes (cMax * (k + 1)) p (.init [k, x.val]) (f k x) t)
    (hidx1 : 1 ≤ idx) (hidx_lt : idx < 2 ^ (kMax + 1))
    {s1 : Data (r_p + 16)} (hs3 : s1.regs (Fin.natAdd r_p 3) = scrBase)
    (hs4 : s1.regs (Fin.natAdd r_p 4) = 0)
    (hs9 : s1.regs (Fin.natAdd r_p 9) = idx) (hs13 : s1.regs (Fin.natAdd r_p 13) = 1)
    (hs15 : s1.regs (Fin.natAdd r_p 15) = 2)
    (hzero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → s1.mem a = 0) :
    let k := Nat.log 2 idx
    let xFin : Fin (2 ^ k) := ⟨idx - 2 ^ k, Nat.sub_lt_left_of_lt_add
      (Nat.pow_log_le_self 2 (by omega))
      (by
        rw [← two_mul, ← pow_succ']
        exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) idx)⟩
    ∃ w1, (∀ {rest : Code .standard (r_p + 16)} {y' : Data (r_p + 16)} {T : ℕ},
        ExecBounded w L rest w1 y' T →
        ExecBounded w L
          (.seq (decodeKXCode r_p)
            (.seq (.op (.store (Fin.natAdd r_p 3) (Fin.natAdd r_p 15)))
              (.seq (writeAt (Fin.natAdd r_p 4) (Fin.natAdd r_p 3)
                  (Fin.natAdd r_p 13) (Fin.natAdd r_p 10))
                (.seq (writeAt (Fin.natAdd r_p 4) (Fin.natAdd r_p 4)
                    (Fin.natAdd r_p 13) (Fin.natAdd r_p 11))
                  (.seq (.op (.const (Fin.natAdd r_p 4) 0))
                    (.seq (clearRangeCode 0 (r_p + 3) (by omega))
                      (.seq ((relocateEvalCode p).rename (Fin.castAdd 11)) rest)))))))
          s1 y'
          (5 * (kMax + 1) + 7 + (r_p + 9) +
            3 * ((2 * p.length + 6) * 2 ^ (cMax * (kMax + 1))) + T)) ∧
      w1.regs (Fin.natAdd r_p 2) = f k xFin ∧
      w1.regs (Fin.natAdd r_p 3) = scrBase ∧ w1.regs (Fin.natAdd r_p 4) = 0 ∧
      (∀ a, a < scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ a → w1.mem a = s1.mem a) ∧
      (∀ j : Fin 11, j.val ≤ 4 ∨ j.val = 8 ∨ j.val = 10 →
        w1.regs (Fin.natAdd (r_p + 5) j) = s1.regs (Fin.natAdd (r_p + 5) j)) := by
  have hw1 : 1 ≤ w := by nlinarith
  obtain ⟨y1, hy1, hk_le, hx_lt, _, hy1_k, hy1_x, hy1_mem, hy1_pres⟩ :=
    decodeKXCode_execBounded (L := L) hfit_num hidx1 hidx_lt hs9 hs13 hs15
  let k := Nat.log 2 idx
  let xFin : Fin (2 ^ k) := ⟨idx - 2 ^ k, hx_lt⟩
  obtain ⟨z, hz_cont, hz_in, hz_out, hz_low, hz_3, hz_4, hz_high⟩ :=
    buildPrefixEntry_writeInit_execBounded htop_scr hle_scr hc2 hk_le
      ((hy1_pres _ (Or.inl (by simp))).trans hs3)
      ((hy1_pres _ (Or.inl (by simp))).trans hs4) hy1_k hy1_x
      ((hy1_pres _ (Or.inr (Or.inl (by simp)))).trans hs13)
      ((hy1_pres _ (Or.inr (Or.inr (by simp)))).trans hs15)
      (fun a ha1 ha2 => hy1_mem.symm ▸ hzero a ha1 ha2)
  obtain ⟨tEval, htEval, hexEval⟩ := heval k xFin hk_le
  have hscr_le : scrBase + 2 ^ (cMax * (k + 1)) ≤ scrBase + 2 ^ (cMax * (kMax + 1)) :=
    Nat.add_le_add_left (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left cMax (by omega))) _
  obtain ⟨uRel, huRel, hu_out, hu_val, hu_scr, hu_addr, _⟩ := relocateEvalCode_execBounded hp hw1
    hlen (hscr_le.trans hle_scr) (hscr_le.trans htop_scr) (initPair_bounded hc2 hx_lt) z.mem
    hz_in hexEval
  have hinj : Function.Injective (Fin.castAdd 11 : Fin (r_p + 5) → Fin (r_p + 16)) :=
    fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)
  have hcomap : z.comap (Fin.castAdd 11) =
      { embedData ![scrBase, 0] (embedData ![0, 0, 0] (Data.init (r := r_p) [k, xFin.val]))
        with mem := z.mem } :=
    Data.ext (buildPrefixEntry_eval_zIn hz_low hz_3 hz_4) rfl
  let w1 := uRel.extend (Fin.castAdd 11) z
  have hw1_ex : ExecBounded w L ((relocateEvalCode p).rename (Fin.castAdd 11)) z w1 _ :=
    (hcomap ▸ huRel).rename hinj
  have hw1_regs : w1.regs ∘ Fin.castAdd 11 = uRel.regs :=
    congrArg Data.regs (Data.comap_extend hinj uRel z)
  have hw1_mem : w1.mem = uRel.mem := Data.extend_mem (Fin.castAdd 11) uRel z
  have hw1_pres : ∀ j, (∀ i, Fin.castAdd 11 i ≠ j) → w1.regs j = z.regs j :=
    Data.extend_regs_of_forall_ne uRel z
  have hte : tEval ≤ 2 ^ (cMax * (kMax + 1)) :=
    htEval.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega)))
  have hpow : 2 ^ (cMax * (k + 1)) ≤ 2 ^ (cMax * (kMax + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))
  refine ⟨w1, fun hrest => (hy1.seq (hz_cont (hw1_ex.seq hrest))).mono (by nlinarith),
    (congrFun hw1_regs ⟨r_p + 2, by omega⟩).trans hu_val,
    (congrFun hw1_regs ⟨r_p + 3, by omega⟩).trans hu_scr,
    (congrFun hw1_regs ⟨r_p + 4, by omega⟩).trans hu_addr,
    fun a ha => by rw [hw1_mem, hu_out a (by omega), hz_out a ha, hy1_mem], fun j hj => ?_⟩
  refine (hw1_pres _ (fun i h => by
    have hv := congrArg Fin.val h
    simp at hv
    omega)).trans ((hz_high j).trans (hy1_pres _ ?_))
  rcases hj with h | h | h
  · exact Or.inl (by
      simp
      omega)
  · exact Or.inr (Or.inl (by
      simp
      omega))
  · exact Or.inr (Or.inr (by
      simp
      omega))

private theorem buildPrefixEntry_storeZeroInc {r_p w L tabBase scrBase kMax cMax idx val : ℕ}
    (hw1 : 1 ≤ w) (hw0_le : cMax * (kMax + 1) < w)
    (hfit_num : Fits w (2 ^ (kMax + 1))) (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w)
    (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (hidx_lt : idx < 2 ^ (kMax + 1)) {w1 : Data (r_p + 16)}
    (hw_out : w1.regs (Fin.natAdd r_p 2) = val)
    (hw_scr : w1.regs (Fin.natAdd r_p 3) = scrBase)
    (hw_addr : w1.regs (Fin.natAdd r_p 4) = 0)
    (hw_tab : w1.regs (Fin.natAdd r_p 5) = tabBase)
    (hw_scrLen : w1.regs (Fin.natAdd r_p 8) = 2 ^ (cMax * (kMax + 1)))
    (hw_idx : w1.regs (Fin.natAdd r_p 9) = idx)
    (hw_one : w1.regs (Fin.natAdd r_p 13) = 1) :
    let rOut : Fin (r_p + 16) := Fin.natAdd r_p 2
    let rScrBase : Fin (r_p + 16) := Fin.natAdd r_p 3
    let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
    let rTabBase : Fin (r_p + 16) := Fin.natAdd r_p 5
    let rScrLen : Fin (r_p + 16) := Fin.natAdd r_p 8
    let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
    let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
    let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
    let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
    ∃ y, ExecBounded w L
        (.seq (writeAt rAddr rTabBase rIdx rOut)
          (.seq (.op (.const rAddr 0))
            (.seq (zeroFillSliceCode rScrBase rScrLen rPow rNext rOne)
              (.op (.bin .add rIdx rIdx rOne)))))
        w1 y (6 * 2 ^ (cMax * (kMax + 1)) + 9) ∧
      y.mem (tabBase + idx) = val ∧
      (∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → y.mem a = 0) ∧
      (∀ a, a ≠ tabBase + idx → ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) →
        y.mem a = w1.mem a) ∧
      y.regs rScrBase = scrBase ∧ y.regs rAddr = 0 ∧ y.regs rIdx = idx + 1 ∧
      ∀ j : Fin 11, j.val ≤ 3 ∨ j.val = 8 ∨ j.val = 10 →
        y.regs (Fin.natAdd (r_p + 5) j) = w1.regs (Fin.natAdd (r_p + 5) j) := by
  let rScrBase : Fin (r_p + 16) := Fin.natAdd r_p 3
  let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
  let rScrLen : Fin (r_p + 16) := Fin.natAdd r_p 8
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  have hinj_add : Function.Injective (Fin.natAdd r_p : Fin 16 → Fin (r_p + 16)) :=
    Fin.natAdd_injective 16 r_p
  have hs3 : ExecBounded w L
      (.seq (writeAt rAddr (Fin.natAdd r_p 5) rIdx (Fin.natAdd r_p 2)) (.op (.const rAddr 0)))
      w1 (w1.write (tabBase + idx) val) 3 :=
    writeAt_reset0 (hinj_add.ne (by decide)) (by rw [hw_tab, hw_idx]) hw_addr hw_out
      (by omega) ((Nat.add_lt_add_left hidx_lt tabBase).trans_le htop_tab)
  let s3 := w1.write (tabBase + idx) val
  have hs3_scr : s3.regs rScrBase = scrBase := hw_scr
  have hs3_len : s3.regs rScrLen = 2 ^ (cMax * (kMax + 1)) := hw_scrLen
  have hdb : [rScrBase, Fin.natAdd r_p 11, Fin.natAdd r_p 12, rOne].Nodup :=
    (by decide : ([3, 11, 12, 13] : List (Fin 16)).Nodup).map hinj_add
  have hdl : [rScrLen, Fin.natAdd r_p 11, Fin.natAdd r_p 12, rOne].Nodup :=
    (by decide : ([8, 11, 12, 13] : List (Fin 16)).Nodup).map hinj_add
  obtain ⟨y0, hy0, hy0_out, hy0_zero, hy0_scr, hy0_len, hy0_one, hy0_pres⟩ :=
    zeroFillSliceCode_execBounded (L := L) rScrBase rScrLen (Fin.natAdd r_p 11) (Fin.natAdd r_p 12)
      rOne hw1 hdb hdl (x := s3) (hs3_len ▸ Nat.pow_lt_pow_right one_lt_two hw0_le)
      (hs3_scr ▸ hs3_len ▸ htop_scr) (hs3_scr ▸ hs3_len ▸ hle_scr)
  have hy0_keep : ∀ k : Fin 16, k ∉ ({3, 8, 11, 12, 13} : Finset (Fin 16)) →
      y0.regs (Fin.natAdd r_p k) = w1.regs (Fin.natAdd r_p k) := fun k hk => by
    have hk' : ∀ b ∈ ({3, 8, 11, 12, 13} : Finset (Fin 16)),
        Fin.natAdd r_p k ≠ Fin.natAdd r_p b := fun b hb => hinj_add.ne (fun h => hk (h ▸ hb))
    exact (hy0_pres _ (hk' 3 (by decide)) (hk' 8 (by decide)) (hk' 11 (by decide))
      (hk' 12 (by decide)) (hk' 13 (by decide))).trans (congrFun (Data.write_regs _ _ _) _)
  have hy0_idx : y0.regs rIdx = idx := (hy0_keep 9 (by decide)).trans hw_idx
  have hfit_idx1 : Fits w (idx + 1) := (Nat.succ_le_of_lt hidx_lt).trans_lt hfit_num
  have hs5 : ExecWithin w (.op (.bin .add rIdx rIdx rOne)) y0 (y0.set rIdx (idx + 1)) 1 := by
    dsimp only [rIdx, rOne] at hy0_idx hy0_one ⊢
    wram_exec [hy0_idx, hy0_one]
  refine ⟨y0.set rIdx (idx + 1), by
      obtain ⟨_, _, _, hw, hconst, _⟩ := execBounded_seq_split hs3
      exact (hw.seq (hconst.seq (hy0.seq (ExecBounded.of_execWithin_regOnly (L := L)
        (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hs5)))).mono (hs3_len ▸ by omega),
    (hy0_out _ (hs3_scr ▸ hs3_len ▸ by omega)).trans (by simp [s3]),
    fun a ha1 ha2 => hy0_zero a (hs3_scr ▸ ha1) (hs3_scr ▸ hs3_len ▸ ha2),
    fun a hne' _ => (hy0_out a (hs3_scr ▸ hs3_len ▸ by omega)).trans
      (Function.update_of_ne hne' _ _),
    by wram_simp [rScrBase, hy0_scr, hs3_scr],
    by wram_simp [rAddr, (hy0_keep 4 (by decide)).trans hw_addr],
    by wram_simp [rIdx], fun j hj => ?_⟩
  rw [Data.set_regs, Function.update_of_ne (fun h => by
    simp only [Fin.ext_iff, Fin.val_natAdd, rIdx] at h
    omega)]
  by_cases h3 : j.val = 3
  · rw [show Fin.natAdd (r_p + 5) j = rScrLen from
      Fin.ext (show r_p + 5 + j.val = r_p + 8 by omega), hy0_len, hs3_len, hw_scrLen]
  · by_cases h8 : j.val = 8
    · rw [show Fin.natAdd (r_p + 5) j = rOne from
        Fin.ext (show r_p + 5 + j.val = r_p + 13 by omega), hy0_one, hw_one]
    · rw [show Fin.natAdd (r_p + 5) j = Fin.natAdd r_p (⟨j.val + 5, by omega⟩ : Fin 16) from
        Fin.ext (show r_p + 5 + j.val = r_p + (j.val + 5) by omega)]
      exact hy0_keep ⟨j.val + 5, by omega⟩ (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega)

private theorem buildPrefixEntry_zero {r_p w L tabBase scrBase kMax cMax : ℕ}
    {p : Program .standard r_p} {f : BitOp} {initMem : ℕ → ℕ}
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    {x : Data (r_p + 16)} (hx : PrefixEntryInv tabBase scrBase kMax cMax f initMem 0 x) :
    ∃ y, ExecBounded w L (buildPrefixEntryBody p) x y 6 ∧
      PrefixEntryInv tabBase scrBase kMax cMax f initMem 1 y := by
  let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
  let rTabBase : Fin (r_p + 16) := Fin.natAdd r_p 5
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  have hinj_add : Function.Injective (Fin.natAdd r_p : Fin 16 → Fin (r_p + 16)) :=
    Fin.natAdd_injective 16 r_p
  have h2n : 2 ≤ 2 ^ (kMax + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_pos kMax)
  let s1 := x.set rNext 0
  have hs0 : ExecBounded (B := .standard) w L (.op (.const rNext 0)) x s1 1 := .const (fits_zero w)
  have hcond : (Cond.eq rIdx rNext).Holds s1 := by
    wram_simp [Cond.Holds, s1, rIdx, rNext, hx.idxEq]
  have hs24 : ExecBounded w L
      (.seq (writeAt rAddr (Fin.natAdd r_p 5) rIdx rNext) (.op (.const rAddr 0)))
      s1 (s1.write tabBase 0) 3 :=
    writeAt_reset0 (hinj_add.ne (by decide))
      (by wram_simp [s1, rIdx, rNext, hx.tabBaseEq, hx.idxEq])
      (by wram_simp [s1, rAddr, rNext, hx.addrZero]) (by wram_simp [s1, rNext])
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos (kMax + 1))) hle_tab)
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos (kMax + 1))) htop_tab)
  have hfit1 : Fits w 1 := fits_one fun hw0 =>
    absurd (h2n.trans (Nat.le_trans (Nat.le_add_left _ _) htop_tab)) (by simp [hw0])
  let s4 := s1.write tabBase 0
  have hs5 : ExecWithin w (.op (.bin .add rIdx rIdx (Fin.natAdd r_p 13))) s4 (s4.set rIdx 1) 1 := by
    dsimp only [rIdx]
    wram_exec [s4, s1, rNext, hx.idxEq, hx.oneEq]
  refine ⟨s4.set rIdx 1, by
      obtain ⟨_, _, _, hw, hc, hT⟩ := execBounded_seq_split hs24
      exact (hs0.seq (.branch_pos hcond (hw.seq (hc.seq
        (ExecBounded.of_execWithin_regOnly (L := L)
          (by simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hs5))))).mono (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun k₀ x₀ _ hlt => absurd hlt (by simp [prefixIndex]),
    fun a ha1 ha2 => by
      simp only [s4, s1, Data.set, Data.write, Function.update_of_ne (by omega : a ≠ tabBase)]
      exact hx.scrZero a ha1 ha2,
    fun a ha1 ha2 => by
      simp only [s4, s1, Data.set, Data.write,
        Function.update_of_ne (fun h => ha1 ⟨by omega, by omega⟩ : a ≠ tabBase)]
      exact hx.outsideMem a ha1 ha2⟩
  all_goals wram_simp [s4, s1, rIdx, rNext, hx.scrBaseEq, hx.addrZero, hx.tabBaseEq,
    hx.kMaxEq, hx.numEq, hx.scrLenEq, hx.oneEq, hx.twoEq]

private theorem log_prefixIndex {k x : ℕ} (hx : x < 2 ^ k) :
    Nat.log 2 (prefixIndex k x) = k := by
  have h2k : 2 ^ k ≤ prefixIndex k x := by
    rw [prefixIndex]
    exact Nat.le_add_right _ _
  have hlt : prefixIndex k x < 2 ^ (k + 1) := by
    rw [prefixIndex, pow_succ']
    omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt (Nat.pow_log_le_self 2 (by omega)) hlt)))
    (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (lt_of_le_of_lt h2k (Nat.lt_pow_succ_log_self (by decide) _))))

private theorem buildPrefixEntry_pos_pref {tabBase scrBase kMax cMax idx : ℕ}
    {f : BitOp} {initMem s1Mem w1Mem yMem : ℕ → ℕ}
    (hidx1 : 1 ≤ idx) (hidx_lt : idx < 2 ^ (kMax + 1))
    (hy_tab : yMem (tabBase + idx) = f (Nat.log 2 idx) ⟨idx - 2 ^ Nat.log 2 idx,
      Nat.sub_lt_left_of_lt_add (Nat.pow_log_le_self 2 (by omega))
        (by
          rw [← two_mul, ← pow_succ']
          exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) idx)⟩)
    (hy_mem : ∀ a, a ≠ tabBase + idx → ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) →
      yMem a = w1Mem a)
    (hw1_mem : ∀ a, a < scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ a → w1Mem a = s1Mem a)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (hpref : ∀ k (x₀ : Fin (2 ^ k)), k ≤ kMax → prefixIndex k x₀.val < idx →
      s1Mem (tabBase + prefixIndex k x₀.val) = f k x₀)
    (hmem : ∀ a, ¬(tabBase ≤ a ∧ a < tabBase + 2 ^ (kMax + 1)) →
      ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) → s1Mem a = initMem a) :
    (∀ k₀ (x₀ : Fin (2 ^ k₀)), k₀ ≤ kMax → prefixIndex k₀ x₀.val < idx + 1 →
      yMem (tabBase + prefixIndex k₀ x₀.val) = f k₀ x₀) ∧
    ∀ a, ¬(tabBase ≤ a ∧ a < tabBase + 2 ^ (kMax + 1)) →
      ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) → yMem a = initMem a := by
  refine ⟨fun k₀ x₀ hk₀ hlt => ?_, fun a ha1 ha2 => ?_⟩
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with h_eq | h_lt
    · have hlog : Nat.log 2 idx = k₀ := h_eq ▸ log_prefixIndex x₀.isLt
      have hx_sub : idx - 2 ^ k₀ = x₀.val := by
        rw [← h_eq, prefixIndex]
        omega
      rw [h_eq, hy_tab]
      exact (by
        rintro k₁ _ a b rfl h
        congr 1
        exact Fin.ext h : ∀ {k₁ k₂ : ℕ} {a : Fin (2 ^ k₁)} {b : Fin (2 ^ k₂)},
          k₁ = k₂ → a.val = b.val → f k₁ a = f k₂ b) hlog (hlog ▸ hx_sub)
    · have hlt_n := prefixIndex_lt hk₀ x₀.isLt
      rw [hy_mem _ (by omega) (by omega), hw1_mem _ (by omega)]
      exact hpref k₀ x₀ hk₀ h_lt
  · rw [hy_mem a (fun h => ha1 ⟨h ▸ Nat.le_add_right _ _, by omega⟩) ha2, hw1_mem a (by omega)]
    exact hmem a ha1 ha2

private theorem buildPrefixEntry_pos_hj {r_p : ℕ} (a : Fin 16) (b : Fin 11)
    (h : a.val = b.val + 5) :
    (Fin.natAdd r_p a : Fin (r_p + 16)) = Fin.natAdd (r_p + 5) b :=
  Fin.ext (by
    dsimp [Fin.natAdd]
    omega)

private theorem buildPrefixEntry_pos {r_p w L tabBase scrBase kMax cMax idx : ℕ}
    {p : Program .standard r_p} {f : BitOp} {initMem : ℕ → ℕ}
    (hp : ¬p.ReadsWidth) (hc2 : 2 ≤ cMax) (hw0_le : cMax * (kMax + 1) < w)
    (hlen : p.length ≤ 2 ^ w)
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (heval : ∀ k (x : Fin (2 ^ k)), k ≤ kMax →
      ∃ t ≤ 2 ^ (cMax * (k + 1)), Executes (cMax * (k + 1)) p (.init [k, x.val]) (f k x) t)
    (hidx1 : 1 ≤ idx) (hidx_lt : idx < 2 ^ (kMax + 1))
    {x : Data (r_p + 16)} (hx : PrefixEntryInv tabBase scrBase kMax cMax f initMem idx x) :
    ∃ y, ExecBounded w L (buildPrefixEntryBody p) x y
        ((6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1))) ∧
      PrefixEntryInv tabBase scrBase kMax cMax f initMem (idx + 1) y := by
  have hw1 : 1 ≤ w := by nlinarith
  have hfit_num : Fits w (2 ^ (kMax + 1)) :=
    Nat.pow_lt_pow_right one_lt_two (by nlinarith : kMax + 1 < w)
  let s1 := x.set (Fin.natAdd r_p 12) 0
  have hs0 : ExecBounded (B := .standard) w L (.op (.const (Fin.natAdd r_p 12) 0)) x s1 1 :=
    .const (fits_zero w)
  have hcond : ¬(Cond.eq (Fin.natAdd r_p 9) (Fin.natAdd r_p 12)).Holds s1 := by
    wram_simp [Cond.Holds, s1, hx.idxEq]
    omega
  have hs1_pres : ∀ j : Fin 11, j.val ≠ 7 →
      s1.regs (Fin.natAdd (r_p + 5) j) = x.regs (Fin.natAdd (r_p + 5) j) := fun j hj => by
    dsimp only [s1]
    rw [Data.set_regs, Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val h
      dsimp only [Fin.val_natAdd] at hv
      omega)]
  have hs1_r : ∀ (a : Fin 16) (b : Fin 11), a.val = b.val + 5 → b.val ≠ 7 →
      s1.regs (Fin.natAdd r_p a) = x.regs (Fin.natAdd r_p a) := fun a b hab hb => by
    rw [buildPrefixEntry_pos_hj a b hab, hs1_pres b hb, ← buildPrefixEntry_pos_hj a b hab]
  obtain ⟨w1, hw1_cont, hw1_out, hw1_scr, hw1_addr, hw1_mem, hw1_high⟩ :=
    buildPrefixEntry_eval (s1 := s1) hp hc2 hw0_le hlen hfit_num htop_scr hle_scr heval hidx1
      hidx_lt (by wram_simp [s1, hx.scrBaseEq]) (by wram_simp [s1, hx.addrZero])
      ((hs1_r 9 4 rfl (by decide)).trans hx.idxEq)
      ((hs1_r 13 8 rfl (by decide)).trans hx.oneEq)
      ((hs1_r 15 10 rfl (by decide)).trans hx.twoEq)
      hx.scrZero
  have hw1_r : ∀ (a : Fin 16) (b : Fin 11), a.val = b.val + 5 →
      b.val ≤ 4 ∨ b.val = 8 ∨ b.val = 10 →
      w1.regs (Fin.natAdd r_p a) = x.regs (Fin.natAdd r_p a) := fun a b hab hb => by
    rw [buildPrefixEntry_pos_hj a b hab, hw1_high b hb, hs1_pres b (by omega),
      ← buildPrefixEntry_pos_hj a b hab]
  obtain ⟨y, hy, hy_tab, hy_zero, hy_mem, hy_scr, hy_addr, hy_idx, hy_high⟩ :=
    buildPrefixEntry_storeZeroInc hw1 hw0_le hfit_num htop_tab hle_tab htop_scr hle_scr hdis hidx_lt
      hw1_out hw1_scr hw1_addr
      ((hw1_r 5 0 rfl (by decide)).trans hx.tabBaseEq)
      ((hw1_r 8 3 rfl (by decide)).trans hx.scrLenEq)
      ((hw1_r 9 4 rfl (by decide)).trans hx.idxEq)
      ((hw1_r 13 8 rfl (by decide)).trans hx.oneEq)
  have hkeep : ∀ (a : Fin 16) (b : Fin 11), a.val = b.val + 5 →
      b.val ≤ 3 ∨ b.val = 8 ∨ b.val = 10 →
      y.regs (Fin.natAdd r_p a) = x.regs (Fin.natAdd r_p a) := fun a b hab hbd => by
    rw [buildPrefixEntry_pos_hj a b hab, hy_high b hbd, ← buildPrefixEntry_pos_hj a b hab]
    exact hw1_r a b hab (by omega)
  have h1k : kMax + 1 ≤ 2 ^ (cMax * (kMax + 1)) :=
    (Nat.lt_two_pow_self : _ < 2 ^ _).le.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have h1s : 1 ≤ 2 ^ (cMax * (kMax + 1)) := Nat.one_le_two_pow
  obtain ⟨hpref', hmem'⟩ :=
    buildPrefixEntry_pos_pref hidx1 hidx_lt hy_tab hy_mem hw1_mem hdis hx.pref hx.outsideMem
  refine ⟨y, (hs0.seq (.branch_neg hcond (hw1_cont hy))).mono (by nlinarith),
    hy_scr, hy_addr,
    (hkeep 5 0 rfl (by decide)).trans hx.tabBaseEq,
    (hkeep 6 1 rfl (by decide)).trans hx.kMaxEq,
    (hkeep 7 2 rfl (by decide)).trans hx.numEq,
    (hkeep 8 3 rfl (by decide)).trans hx.scrLenEq, hy_idx,
    (hkeep 13 8 rfl (by decide)).trans hx.oneEq,
    (hkeep 15 10 rfl (by decide)).trans hx.twoEq,
    hpref', hy_zero, hmem'⟩

private theorem buildPrefixTable_setup {r_p w L tabBase scrBase kMax cMax : ℕ}
    {f : BitOp} (hc2 : 2 ≤ cMax) (hw0_le : cMax * (kMax + 1) < w)
    {x : Data (r_p + 16)} (hx3 : x.regs (Fin.natAdd r_p 3) = scrBase)
    (hx4 : x.regs (Fin.natAdd r_p 4) = 0) (hx5 : x.regs (Fin.natAdd r_p 5) = tabBase)
    (hx6 : x.regs (Fin.natAdd r_p 6) = kMax)
    (hzero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → x.mem a = 0) :
    ∃ y, (∀ {rest : Code .standard (r_p + 16)} {z : Data (r_p + 16)} {T : ℕ},
        ExecBounded w L rest y z T →
        ExecBounded w L
          (.seq (.op (.const (Fin.natAdd r_p 13) 1))
            (.seq (.op (.const (Fin.natAdd r_p 15) 2))
              (.seq (.op (.bin .add (Fin.natAdd r_p 10) (Fin.natAdd r_p 6) (Fin.natAdd r_p 13)))
                (.seq (.op (.bin .shiftLeft (Fin.natAdd r_p 7)
                    (Fin.natAdd r_p 13) (Fin.natAdd r_p 10)))
                  (.seq (.op (.const (Fin.natAdd r_p 11) cMax))
                    (.seq (.op (.bin .mul (Fin.natAdd r_p 12)
                        (Fin.natAdd r_p 11) (Fin.natAdd r_p 10)))
                      (.seq (.op (.bin .shiftLeft (Fin.natAdd r_p 8) (Fin.natAdd r_p 13)
                          (Fin.natAdd r_p 12)))
                        (.seq (.op (.const (Fin.natAdd r_p 9) 0)) rest))))))))
          x z (8 + T)) ∧
      PrefixEntryInv (r_p := r_p) tabBase scrBase kMax cMax f x.mem 0 y := by
  have hw3 : 3 ≤ w := by
    have := Nat.mul_pos (by omega : 0 < cMax) (by omega : 0 < kMax + 1)
    nlinarith
  have hf1 : Fits w (1 : ℕ) := fits_one (by omega)
  have hf2 : Fits w (2 : ℕ) :=
    (by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos hw3)
  have hfk1 : Fits w (kMax + 1) :=
    (Nat.lt_two_pow_self : _ < 2 ^ _).trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))
  have hfnum : Fits w (2 ^ (kMax + 1)) :=
    Nat.pow_lt_pow_right one_lt_two (by nlinarith : kMax + 1 < w)
  have hfc : Fits w cMax :=
    (Nat.lt_two_pow_self : _ < 2 ^ _).trans_le (Nat.pow_le_pow_right two_pos (by nlinarith))
  have hfw0 : Fits w (cMax * (kMax + 1)) := hw0_le.trans (Nat.lt_two_pow_self : _ < 2 ^ _)
  have hfscr : Fits w (2 ^ (cMax * (kMax + 1))) := Nat.pow_lt_pow_right one_lt_two hw0_le
  have hinj_add : Function.Injective (Fin.natAdd r_p : Fin 16 → Fin (r_p + 16)) :=
    Fin.natAdd_injective 16 r_p
  let ops : List (Op .standard (r_p + 16)) :=
    [.const (Fin.natAdd r_p 13) 1,
     .const (Fin.natAdd r_p 15) 2,
     .bin .add (Fin.natAdd r_p 10) (Fin.natAdd r_p 6) (Fin.natAdd r_p 13),
     .bin .shiftLeft (Fin.natAdd r_p 7) (Fin.natAdd r_p 13) (Fin.natAdd r_p 10),
     .const (Fin.natAdd r_p 11) cMax,
     .bin .mul (Fin.natAdd r_p 12) (Fin.natAdd r_p 11) (Fin.natAdd r_p 10),
     .bin .shiftLeft (Fin.natAdd r_p 8) (Fin.natAdd r_p 13) (Fin.natAdd r_p 12)]
  have hpre : ∃ y, ExecWithin w (ops.foldr (fun o c => .seq (.op o) c)
      (.op (.const (Fin.natAdd r_p 9) 0))) x y 8 ∧
      y.regs (Fin.natAdd r_p 3) = scrBase ∧ y.regs (Fin.natAdd r_p 4) = 0 ∧
      y.regs (Fin.natAdd r_p 5) = tabBase ∧ y.regs (Fin.natAdd r_p 6) = kMax ∧
      y.regs (Fin.natAdd r_p 7) = 2 ^ (kMax + 1) ∧
      y.regs (Fin.natAdd r_p 8) = 2 ^ (cMax * (kMax + 1)) ∧
      y.regs (Fin.natAdd r_p 9) = 0 ∧ y.regs (Fin.natAdd r_p 13) = 1 ∧
      y.regs (Fin.natAdd r_p 15) = 2 ∧ y.mem = x.mem := by
    dsimp only [ops, List.foldr]
    wram_exec [Nat.shiftLeft_eq, one_mul]
    wram_simp [hx3, hx4, hx5, hx6]
  obtain ⟨y, hy, h3, h4, h5, h6, h7, h8, h9, h13, h15, hm⟩ := hpre
  exact ⟨y, fun {rest z T} hrest =>
      execBounded_foldr_seq ops
        (ExecBounded.of_execWithin_regOnly (L := L) (by
          dsimp only [ops, List.foldr]
          simp [IsRegOnlyCode, IsRegOnlyOp, Op.bin]) hy)
        hrest,
    ⟨h3, h4, h5, h6, h7, h8, h9, h13, h15,
      fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _),
      fun a ha1 ha2 => by simpa [hm] using hzero a ha1 ha2,
      fun a _ _ => by simp [hm]⟩⟩

/-- Build one complete prefix table at `tabBase` with evaluation scratch `[scrBase, scrBase +
2 ^ (cMax * (kMax + 1)))`, preserving outside memory and re-zeroing scratch. -/
private theorem buildPrefixTable_loop_execBounded {r_p w L tabBase scrBase kMax cMax : ℕ}
    {p : Program .standard r_p} {f : BitOp} {initMem : ℕ → ℕ}
    (hp : ¬p.ReadsWidth) (hc2 : 2 ≤ cMax) (hw0_le : cMax * (kMax + 1) < w)
    (hlen : p.length ≤ 2 ^ w)
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (heval : ∀ k (x : Fin (2 ^ k)), k ≤ kMax →
      ∃ t ≤ 2 ^ (cMax * (k + 1)), Executes (cMax * (k + 1)) p (.init [k, x.val]) (f k x) t) :
    let n := 2 ^ (kMax + 1)
    ∀ m, m ≤ n → ∀ {s},
      PrefixEntryInv (r_p := r_p) tabBase scrBase kMax cMax f initMem (n - m) s →
      ∃ y, ExecBounded w L
        (.loop (.lt (Fin.natAdd r_p 9) (Fin.natAdd r_p 7)) (buildPrefixEntryBody p)) s y
        (m * ((6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1)) + 2) + 2) ∧
        PrefixEntryInv (r_p := r_p) tabBase scrBase kMax cMax f initMem n y := by
  intro n m
  induction m with
  | zero =>
    intro _ s hs
    rw [Nat.sub_zero] at hs
    have hnot : ¬(Cond.lt (Fin.natAdd r_p 9) (Fin.natAdd r_p 7)).Holds s := by
      simp only [Cond.holds_lt, hs.idxEq, hs.numEq, not_lt]
      exact le_rfl
    exact ⟨s, (ExecBounded.loop_exit hnot).mono (by omega), hs⟩
  | succ m ih =>
    intro hm s hs
    have hidx_lt : n - (m + 1) < n := by omega
    have hcond : (Cond.lt (Fin.natAdd r_p 9) (Fin.natAdd r_p 7)).Holds s := by
      have hlt_n : n - (m + 1) < 2 ^ (kMax + 1) := hidx_lt
      simp [Cond.Holds, hs.idxEq, hs.numEq, hlt_n]
    have hstep : ∃ s', ExecBounded w L (buildPrefixEntryBody p) s s'
        ((6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1))) ∧
        PrefixEntryInv tabBase scrBase kMax cMax f initMem (n - m) s' := by
      by_cases hz : n - (m + 1) = 0
      · rw [hz] at hs
        obtain ⟨s', hs', hI'⟩ := buildPrefixEntry_zero (p := p) htop_tab hle_tab hdis hs
        have hle_b : 6 ≤ (6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1)) := by
          have : 1 ≤ 2 ^ (cMax * (kMax + 1)) := Nat.one_le_two_pow
          nlinarith
        exact ⟨s', hs'.mono hle_b, by rwa [show n - m = 1 by omega]⟩
      · obtain ⟨s', hs', hI'⟩ := buildPrefixEntry_pos hp hc2 hw0_le hlen htop_tab hle_tab
          htop_scr hle_scr hdis heval (by omega) hidx_lt hs
        exact ⟨s', hs', by rwa [show n - m = n - (m + 1) + 1 by omega]⟩
    obtain ⟨s', hs', hI'⟩ := hstep
    obtain ⟨y, hy, hIy⟩ := ih (by omega) hI'
    refine ⟨y, (ExecBounded.loop_iter hcond hs' hy).mono (by nlinarith), hIy⟩

/-- `buildPrefixTableCode p cMax` fills `[tabBase, tabBase + 2 ^ (kMax + 1))` with
`f k x = Eval(p, [k, x])` at offsets `prefixIndex k x ≥ 1` (writing `0` at unused offset `0`)
within `(6 * p.length + r_p + 59) * (2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1))) + 10`
instructions using scratch `[scrBase, scrBase + 2 ^ (cMax * (kMax + 1)))` and preserving
disjoint memory and base registers. Admits `p.length ≤ 2 ^ w` and regions reaching `2 ^ w`. -/
theorem buildPrefixTableCode_execBounded {r_p w L tabBase scrBase kMax cMax : ℕ}
    {p : Program .standard r_p} {f : BitOp}
    (hp : ¬p.ReadsWidth) (hc2 : 2 ≤ cMax) (hw0_le : cMax * (kMax + 1) < w)
    (hlen : p.length ≤ 2 ^ w)
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    (heval : ∀ k (x : Fin (2 ^ k)), k ≤ kMax →
      ∃ t ≤ 2 ^ (cMax * (k + 1)), Executes (cMax * (k + 1)) p (.init [k, x.val]) (f k x) t)
    {x : Data (r_p + 16)} (hx3 : x.regs (Fin.natAdd r_p 3) = scrBase)
    (hx4 : x.regs (Fin.natAdd r_p 4) = 0) (hx5 : x.regs (Fin.natAdd r_p 5) = tabBase)
    (hx6 : x.regs (Fin.natAdd r_p 6) = kMax)
    (hzero : ∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → x.mem a = 0) :
    ∃ y, ExecBounded w L (buildPrefixTableCode p cMax) x y
        ((6 * p.length + r_p + 59) * (2 ^ (kMax + 1) * 2 ^ (cMax * (kMax + 1))) + 10) ∧
      (∀ k (x₀ : Fin (2 ^ k)), k ≤ kMax → y.mem (tabBase + prefixIndex k x₀.val) = f k x₀) ∧
      (∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → y.mem a = 0) ∧
      (∀ a, ¬(tabBase ≤ a ∧ a < tabBase + 2 ^ (kMax + 1)) →
        ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) → y.mem a = x.mem a) ∧
      y.regs (Fin.natAdd r_p 3) = scrBase ∧ y.regs (Fin.natAdd r_p 4) = 0 ∧
      y.regs (Fin.natAdd r_p 5) = tabBase ∧ y.regs (Fin.natAdd r_p 6) = kMax := by
  obtain ⟨s0, hs0_cont, hI0⟩ := buildPrefixTable_setup (L := L) (f := f) hc2 hw0_le
    hx3 hx4 hx5 hx6 hzero
  let n := 2 ^ (kMax + 1)
  obtain ⟨y, hy, hIy⟩ := buildPrefixTable_loop_execBounded hp hc2 hw0_le hlen htop_tab hle_tab
    htop_scr hle_scr hdis heval n le_rfl (by simpa [n, Nat.sub_self] using hI0)
  have h1 : 1 ≤ 2 ^ (cMax * (kMax + 1)) := Nat.one_le_two_pow
  have htime : 8 + (n * ((6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1)) + 2) + 2) ≤
      (6 * p.length + r_p + 59) * (n * 2 ^ (cMax * (kMax + 1))) + 10 := by
    have : n * 2 ≤ 2 * (n * 2 ^ (cMax * (kMax + 1))) := by nlinarith
    nlinarith
  exact ⟨y, (hs0_cont hy).mono htime, fun k x₀ hk => hIy.pref k x₀ hk (prefixIndex_lt hk x₀.isLt),
    hIy.scrZero, hIy.outsideMem, hIy.scrBaseEq, hIy.addrZero, hIy.tabBaseEq, hIy.kMaxEq⟩

end Cslib.WordRAM.FourRussians
