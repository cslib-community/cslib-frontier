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
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.UpdateSimp

/-!
# Single-Table Runtime Materialization (`buildPrefixTableCode`)

Constructs one Four-Russians `prefixIndex` lookup table at runtime on the standard Word RAM
within certified frontier-bounded instruction counts.

## Main definitions

* `Cslib.WordRAM.FourRussians.decodeKXCode`: decodes `idx ≥ 1` into `(k, x)` with
  `2 ^ k + x = idx` and `x < 2 ^ k`.
* `Cslib.WordRAM.FourRussians.liftCode`: lifts a standard `Code` along a register embedding
  `Fin r₁ → Fin r₂` via `Cslib.WordRAM.Code.rename`.
* `Cslib.WordRAM.FourRussians.buildPrefixTableCode`: fills all `2 ^ (kMax + 1)` entries of one
  `prefixIndex` table at runtime using `relocateEvalCode` and clears evaluation scratch using
  `zeroFillSliceCode`.

## Main results

* `Cslib.WordRAM.FourRussians.decodeKXCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.decodeKXCode_execBounded`: width independence and frontier-bounded
  correctness of `decodeKXCode` within `5 * (kMax + 1) + 7` instructions.
* `Cslib.WordRAM.FourRussians.liftCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.liftCode_execBounded`: width independence and frontier-bounded
  lifting along injective register embeddings.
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
def decodeKXCode (r_p : ℕ) : Code .standard (r_p + 16) :=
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
theorem decodeKXCode_not_readsWidth (r_p : ℕ) : ¬(decodeKXCode r_p).ReadsWidth := by
  simp [decodeKXCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

/-- Lift `c : Code .standard r₁` along an arbitrary register embedding `emb : Fin r₁ → Fin r₂`. -/
def liftCode {r₁ r₂ : ℕ} (emb : Fin r₁ → Fin r₂) (c : Code .standard r₁) :
    Code .standard r₂ :=
  c.rename emb

/-- Lifting along a register embedding introduces no reads of the physical word width. -/
theorem liftCode_not_readsWidth {r₁ r₂ : ℕ} (emb : Fin r₁ → Fin r₂) {c : Code .standard r₁}
    (hc : ¬c.ReadsWidth) : ¬(liftCode emb c).ReadsWidth := by
  simpa [liftCode, Code.readsWidth_rename] using hc

/-- Lift `ExecBounded` along an injective register embedding `emb`. -/
theorem liftCode_execBounded {r₁ r₂ w L T : ℕ} (emb : Fin r₁ → Fin r₂)
    (hinj : Function.Injective emb) {c : Code .standard r₁} {x₁ y₁ : Data r₁} {x₂ : Data r₂}
    (hregs : x₂.regs ∘ emb = x₁.regs) (hmem : x₂.mem = x₁.mem) (hx : ExecBounded w L c x₁ y₁ T) :
    ∃ y₂, ExecBounded w L (liftCode emb c) x₂ y₂ T ∧
      y₂.regs ∘ emb = y₁.regs ∧ y₂.mem = y₁.mem ∧
      ∀ j, (∀ i, emb i ≠ j) → y₂.regs j = x₂.regs j := by
  have hcomap : x₂.comap emb = x₁ := Data.ext hregs hmem
  exact ⟨y₁.extend emb x₂, (hcomap ▸ hx).rename hinj,
    congrArg Data.regs (Data.comap_extend hinj y₁ x₂),
    Data.extend_mem emb y₁ x₂, Data.extend_regs_of_forall_ne y₁ x₂⟩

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
                  (.seq (liftCode (Fin.castAdd 11) (relocateEvalCode p))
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
  have hrel : ¬(liftCode (Fin.castAdd 11) (relocateEvalCode p)).ReadsWidth :=
    liftCode_not_readsWidth _ (relocateEvalCode_not_readsWidth hp)
  have hb : ¬(buildPrefixEntryBody p).ReadsWidth := by
    simp only [buildPrefixEntryBody, writeAt, Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_or]
    simp [decodeKXCode_not_readsWidth, hrel, clearRangeCode_not_readsWidth,
      zeroFillSliceCode_not_readsWidth]
  simp only [buildPrefixTableCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_or]
  simp [hb]

private theorem bin_eq {r w L : ℕ} {op : BinOp} {dst a b : Fin r} {s : Data r} {v : ℕ}
    (hev : op.eval (s.regs a) (s.regs b) = v) (hf : Fits w v) :
    ExecBounded w L (.op (.bin op dst a b)) s (s.set dst v) 1 :=
  hev ▸ ExecBounded.bin (w := w) (L := L) (hev ▸ hf)

private def decodeKXState {r_p : ℕ} (idx i : ℕ) (x : Data (r_p + 16)) : Data (r_p + 16) where
  regs := Function.update
    (Function.update
      (Function.update
        (Function.update x.regs (Fin.natAdd r_p 14) (idx + 1))
        (Fin.natAdd r_p 10) i)
      (Fin.natAdd r_p 11) (2 ^ i))
    (Fin.natAdd r_p 12) (2 ^ (i + 1))
  mem := x.mem

private theorem decodeKXState_regs {r_p idx i : ℕ} {x : Data (r_p + 16)} :
    let s := decodeKXState idx i x
    s.regs (Fin.natAdd r_p 10) = i ∧ s.regs (Fin.natAdd r_p 11) = 2 ^ i ∧
    s.regs (Fin.natAdd r_p 12) = 2 ^ (i + 1) ∧ s.regs (Fin.natAdd r_p 14) = idx + 1 ∧
    s.regs (Fin.natAdd r_p 9) = x.regs (Fin.natAdd r_p 9) ∧
    s.regs (Fin.natAdd r_p 13) = x.regs (Fin.natAdd r_p 13) ∧
    s.regs (Fin.natAdd r_p 15) = x.regs (Fin.natAdd r_p 15) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [decodeKXState, Fin.ext_iff]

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
  let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
  have hk_le : i + 2 ≤ kMax + 1 := by omega
  have hpow2 : 2 ^ (i + 2) ≤ 2 ^ (kMax + 1) := Nat.pow_le_pow_right two_pos hk_le
  have hfit_i1 : Fits w (i + 1) := (Nat.lt_two_pow_self : i + 1 < 2 ^ (i + 1)).trans_le
    ((Nat.pow_le_pow_right two_pos (by omega : i + 1 ≤ i + 2)).trans (hpow2.trans_lt hfit).le)
  have hfit_p2 : Fits w (2 ^ (i + 2)) := hpow2.trans_lt hfit
  have h1 : ExecBounded (B := .standard) w L (.op (.bin .add rK rK rOne))
      (decodeKXState idx i x) ((decodeKXState idx i x).set rK (i + 1)) 1 := by
    have hev : BinOp.eval .add ((decodeKXState idx i x).regs rK)
        ((decodeKXState idx i x).regs rOne) = i + 1 := by
      simp [BinOp.eval, rK, rOne, decodeKXState_regs, hxOne]
    exact bin_eq hev hfit_i1
  let s1 := (decodeKXState idx i x).set rK (i + 1)
  have h2 : ExecBounded (B := .standard) w L (.op (.copy rPow rNext))
      s1 (s1.set rPow (2 ^ (i + 1))) 1 := by
    have hs1 : s1.regs rNext = 2 ^ (i + 1) := by
      simp [s1, Data.set, rNext, rK, Fin.ext_iff, decodeKXState_regs]
    exact hs1 ▸ ExecBounded.copy
  let s2 := s1.set rPow (2 ^ (i + 1))
  have h3 : ExecBounded (B := .standard) w L (.op (.bin .mul rNext rNext rTwo))
      s2 (decodeKXState idx (i + 1) x) 1 := by
    have hs2_n : s2.regs rNext = 2 ^ (i + 1) := by
      simp [s2, s1, Data.set, rNext, rPow, rK, Fin.ext_iff, decodeKXState_regs]
    have hs2_t : s2.regs rTwo = 2 := by
      simp [s2, s1, Data.set, rTwo, rPow, rK, Fin.ext_iff, decodeKXState_regs, hxTwo]
    have hev : BinOp.eval .mul (s2.regs rNext) (s2.regs rTwo) = 2 ^ (i + 2) := by
      simp [BinOp.eval, hs2_n, hs2_t, pow_succ]
    have heq : s2.set rNext (2 ^ (i + 2)) = decodeKXState idx (i + 1) x := by
      refine Data.ext (funext fun reg => ?_) rfl
      simp only [s2, s1, Data.set, decodeKXState, Function.update_apply, rNext, rPow, rK,
        Fin.ext_iff, Fin.val_natAdd]
      split_ifs <;> rfl
    rw [← heq]
    exact bin_eq hev hfit_p2
  exact h1.seq (h2.seq h3)

private theorem decodeKX_setup {r_p w L idx kMax T : ℕ}
    (hfit : Fits w (2 ^ (kMax + 1))) (hidx_lt : idx < 2 ^ (kMax + 1))
    {x z : Data (r_p + 16)} {rest : Code .standard (r_p + 16)}
    (hxIdx : x.regs (Fin.natAdd r_p 9) = idx) (hxOne : x.regs (Fin.natAdd r_p 13) = 1)
    (hrest : ExecBounded w L rest (decodeKXState idx 0 x) z T) :
    let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
    let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
    let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
    let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
    let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
    let rIdxPlus : Fin (r_p + 16) := Fin.natAdd r_p 14
    ExecBounded w L
      (.seq (.op (.const rK 0))
        (.seq (.op (.const rPow 1))
          (.seq (.op (.const rNext 2)) (.seq (.op (.bin .add rIdxPlus rIdx rOne)) rest))))
      x z (4 + T) := by
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  let rIdxPlus : Fin (r_p + 16) := Fin.natAdd r_p 14
  have h2 : Fits w (2 : ℕ) :=
    (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ kMax + 1)).trans_lt hfit
  have h1 : Fits w (1 : ℕ) := lt_trans (by decide : 1 < 2) h2
  have hs1 : ExecBounded (B := .standard) w L (.op (.const rK 0)) x (x.set rK 0) 1 :=
    .const (fits_zero w)
  have hs2 : ExecBounded (B := .standard) w L (.op (.const rPow 1))
      (x.set rK 0) ((x.set rK 0).set rPow 1) 1 := .const h1
  have hs3 : ExecBounded (B := .standard) w L (.op (.const rNext 2))
      ((x.set rK 0).set rPow 1) (((x.set rK 0).set rPow 1).set rNext 2) 1 := .const h2
  have hs4 : ExecBounded (B := .standard) w L (.op (.bin .add rIdxPlus rIdx rOne))
      (((x.set rK 0).set rPow 1).set rNext 2) (decodeKXState idx 0 x) 1 := by
    have hev : BinOp.eval .add ((((x.set rK 0).set rPow 1).set rNext 2).regs rIdx)
        ((((x.set rK 0).set rPow 1).set rNext 2).regs rOne) = idx + 1 := by
      simp [BinOp.eval, rIdx, rOne, rK, rPow, rNext, Data.set, Fin.ext_iff, hxIdx, hxOne]
    have heq : ((((x.set rK 0).set rPow 1).set rNext 2).set rIdxPlus (idx + 1)) =
        decodeKXState idx 0 x := by
      refine Data.ext (funext fun reg => ?_) rfl
      simp only [Data.set, decodeKXState, Function.update_apply, rIdxPlus, rNext, rPow, rK,
        Fin.ext_iff, Fin.val_natAdd]
      split_ifs <;> first | rfl | omega
    rw [← heq]
    exact bin_eq hev ((Nat.succ_le_of_lt hidx_lt).trans_lt hfit)
  exact (hs1.seq (hs2.seq (hs3.seq (hs4.seq hrest)))).mono (by omega)

/-- `decodeKXCode r_p` decodes `idx ≥ 1` in `r_p + 9` into `(k, x)` in `(r_p + 10, r_p + 11)`
with `2 ^ k + x = idx` and `x < 2 ^ k` within `5 * (kMax + 1) + 7` instructions, preserving
all registers below `r_p + 10`, constants `r_p + 13`/`r_p + 15`, and memory. -/
theorem decodeKXCode_execBounded {r_p w L idx kMax : ℕ}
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
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rIdxPlus : Fin (r_p + 16) := Fin.natAdd r_p 14
  let k := Nat.log 2 idx
  have h2k_le : 2 ^ k ≤ idx := Nat.pow_log_le_self 2 (by omega)
  have hlt_2k1 : idx < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) idx
  have hk_le : k ≤ kMax := Nat.lt_succ_iff.mp
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h2k_le hidx_lt))
  have hloop := ExecBounded.loop (L := L) (xs := fun i => decodeKXState idx i x) (k := k) (T := 3)
    (cond := .lt rNext rIdxPlus)
    (fun i hi => by
      have hp : 2 ^ (i + 1) ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hi
      simpa [Cond.Holds, rNext, rIdxPlus, decodeKXState_regs] using
        lt_of_le_of_lt (hp.trans h2k_le) (Nat.lt_succ_self idx))
    (by simpa [Cond.Holds, rNext, rIdxPlus, decodeKXState_regs] using
      (by omega : ¬2 ^ (k + 1) < idx + 1))
    (fun i hi => decodeKXLoop_step hfit hxOne hxTwo hi hk_le)
  have hs5 : ExecBounded (B := .standard) w L (.op (.bin .sub rPow rIdx rPow))
      (decodeKXState idx k x) ((decodeKXState idx k x).set rPow (idx - 2 ^ k)) 1 := by
    have hev : BinOp.eval .sub ((decodeKXState idx k x).regs rIdx)
        ((decodeKXState idx k x).regs rPow) = idx - 2 ^ k := by
      simp [BinOp.eval, rIdx, rPow, decodeKXState_regs, hxIdx]
    exact bin_eq hev ((Nat.sub_le idx (2 ^ k)).trans_lt (hidx_lt.trans hfit))
  have hseq := decodeKX_setup (L := L) hfit hidx_lt hxIdx hxOne (hloop.seq hs5)
  have hlt_2k1' : idx < 2 ^ k + 2 ^ k := by
    rw [← two_mul, ← pow_succ']
    exact hlt_2k1
  have hsub_lt : idx - 2 ^ k < 2 ^ k := by
    dsimp only [k] at h2k_le hlt_2k1' ⊢
    omega
  have hadd_eq : 2 ^ k + (idx - 2 ^ k) = idx := by
    dsimp only [k] at h2k_le ⊢
    omega
  refine ⟨_, ExecBounded.mono hseq (by nlinarith), hk_le, hsub_lt, hadd_eq,
    by
      dsimp only [k]
      simp [Data.set, rPow, Fin.ext_iff, decodeKXState_regs],
    by
      dsimp only [rPow, k]
      simp [Data.set], rfl, fun reg hreg => ?_⟩
  have hne (k : Fin 16) (hk : k.val = 10 ∨ k.val = 11 ∨ k.val = 12 ∨ k.val = 14) :
      reg ≠ Fin.natAdd r_p k := fun h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hv
    omega
  have h10 : reg ≠ Fin.natAdd r_p 10 := hne 10 (by decide)
  have h11 : reg ≠ Fin.natAdd r_p 11 := hne 11 (by decide)
  have h12 : reg ≠ Fin.natAdd r_p 12 := hne 12 (by decide)
  have h14 : reg ≠ Fin.natAdd r_p 14 := hne 14 (by decide)
  dsimp only [Data.set, decodeKXState, rPow]
  update_simp

private def prefixEntryInvariant {r_p : ℕ} (tabBase scrBase kMax cMax : ℕ) (f : BitOp)
    (initMem : ℕ → ℕ) (idx : ℕ) (x : Data (r_p + 16)) : Prop :=
  x.regs (Fin.natAdd r_p 3) = scrBase ∧ x.regs (Fin.natAdd r_p 4) = 0 ∧
  x.regs (Fin.natAdd r_p 5) = tabBase ∧ x.regs (Fin.natAdd r_p 6) = kMax ∧
  x.regs (Fin.natAdd r_p 7) = 2 ^ (kMax + 1) ∧
  x.regs (Fin.natAdd r_p 8) = 2 ^ (cMax * (kMax + 1)) ∧
  x.regs (Fin.natAdd r_p 9) = idx ∧ x.regs (Fin.natAdd r_p 13) = 1 ∧
  x.regs (Fin.natAdd r_p 15) = 2 ∧
  (∀ k (x₀ : Fin (2 ^ k)), k ≤ kMax → prefixIndex k x₀.val < idx →
    x.mem (tabBase + prefixIndex k x₀.val) = f k x₀) ∧
  (∀ a, scrBase ≤ a → a < scrBase + 2 ^ (cMax * (kMax + 1)) → x.mem a = 0) ∧
  (∀ a, ¬(tabBase ≤ a ∧ a < tabBase + 2 ^ (kMax + 1)) →
    ¬(scrBase ≤ a ∧ a < scrBase + 2 ^ (cMax * (kMax + 1))) → x.mem a = initMem a)

private theorem writeScrInit3_execBounded {r_p w L scrBase cMax kMax k xVal : ℕ}
    (htop_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ 2 ^ w)
    (hle_scr : scrBase + 2 ^ (cMax * (kMax + 1)) ≤ L) (hc2 : 2 ≤ cMax)
    {y₁ : Data (r_p + 16)} (hy3 : y₁.regs (Fin.natAdd r_p 3) = scrBase)
    (hy4 : y₁.regs (Fin.natAdd r_p 4) = 0)
    (hy10 : y₁.regs (Fin.natAdd r_p 10) = k) (hy11 : y₁.regs (Fin.natAdd r_p 11) = xVal)
    (hy13 : y₁.regs (Fin.natAdd r_p 13) = 1) (hy15 : y₁.regs (Fin.natAdd r_p 15) = 2) :
    let rScrBase : Fin (r_p + 16) := Fin.natAdd r_p 3
    let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
    let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
    let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
    let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
    let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
    ∃ s5, (∀ {rest : Code .standard (r_p + 16)} {z : Data (r_p + 16)} {T : ℕ},
        ExecBounded w L rest s5 z T →
        ExecBounded w L
          (.seq (.op (.store rScrBase rTwo))
            (.seq (writeAt rAddr rScrBase rOne rK)
              (.seq (writeAt rAddr rAddr rOne rPow) (.seq (.op (.const rAddr 0)) rest))))
          y₁ z (6 + T)) ∧
      (s5.mem = Function.update (Function.update (Function.update y₁.mem scrBase 2)
        (scrBase + 1) k) (scrBase + 2) xVal) ∧
      s5.regs = y₁.regs := by
  let rScrBase : Fin (r_p + 16) := Fin.natAdd r_p 3
  let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
  let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
  have h4_le : 4 ≤ 2 ^ (cMax * (kMax + 1)) :=
    (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right two_pos (by nlinarith)
  have hs0 : ExecBounded (B := .standard) w L (.op (.store rScrBase rTwo))
      y₁ (y₁.write scrBase 2) 1 := by
    rw [← hy3, ← hy15]
    exact .store (by
      rw [hy3]
      omega)
  let s1 := y₁.write scrBase 2
  have hsum1 : s1.regs rScrBase + s1.regs rOne = scrBase + 1 := by
    dsimp only [s1]
    rw [Data.write_regs, hy3, hy13]
  have hs12 : ExecBounded w L (writeAt rAddr rScrBase rOne rK) s1
      ((s1.set rAddr (scrBase + 1)).write (scrBase + 1) k) 2 :=
    hsum1 ▸ (show s1.regs rK = k from hy10) ▸
      writeAt_execBounded ((Fin.natAdd_injective _ _).ne (by decide)) (hsum1 ▸ by omega)
        (hsum1 ▸ (by omega : scrBase + 1 < 2 ^ w))
  let s2 := (s1.set rAddr (scrBase + 1)).write (scrBase + 1) k
  have hsum2 : s2.regs rAddr + s2.regs rOne = scrBase + 2 := by
    simp [s2, s1, Data.write, Data.set, rOne, rAddr, Fin.ext_iff, hy13]
  have hs2p : s2.regs rPow = xVal := by
    simp [s2, s1, Data.write, Data.set, rPow, rAddr, Fin.ext_iff, hy11]
  have hs34 : ExecBounded w L (writeAt rAddr rAddr rOne rPow) s2
      ((s2.set rAddr (scrBase + 2)).write (scrBase + 2) xVal) 2 :=
    hsum2 ▸ hs2p ▸ writeAt_execBounded ((Fin.natAdd_injective _ _).ne (by decide))
      (hsum2 ▸ by omega) (hsum2 ▸ (by omega : scrBase + 2 < 2 ^ w))
  let s5 := ((s2.set rAddr (scrBase + 2)).write (scrBase + 2) xVal).set rAddr 0
  have hs5 : ExecBounded (B := .standard) w L (.op (.const rAddr 0))
      ((s2.set rAddr (scrBase + 2)).write (scrBase + 2) xVal) s5 1 := .const (fits_zero w)
  have hs5_regs : s5.regs = y₁.regs := by
    change (((y₁.set rAddr (scrBase + 1)).set rAddr (scrBase + 2)).set rAddr 0).regs = y₁.regs
    rw [Data.set_set, Data.set_set, ← hy4, Data.set_eq_self]
  exact ⟨s5, fun hrest => (hs0.seq (hs12.seq (hs34.seq (hs5.seq hrest)))).mono (by omega), rfl,
    hs5_regs⟩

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
  obtain ⟨s5, hs5_cont, hmem5, hs5_regs⟩ :=
    writeScrInit3_execBounded htop_scr hle_scr hc2 hy3 hy4 hy10 hy11 hy13 hy15
  obtain ⟨z, hz, hzm, hz_pres, hz_zero⟩ :=
    clearRangeCode_execBounded (B := .standard) (w := w) (L := L) 0 (r_p + 3) (by omega) s5
  refine ⟨z, fun hrest => (hs5_cont (hz.seq hrest)).mono (by omega), fun a ha => ?_, fun a ha => ?_,
    fun i => ?_, ?_, ?_, fun j => ?_⟩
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
      simp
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
                      (.seq (liftCode (Fin.castAdd 11) (relocateEvalCode p)) rest)))))))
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
  obtain ⟨w1, hw1_ex, hw1_regs, hw1_mem, hw1_pres⟩ := liftCode_execBounded (Fin.castAdd 11)
    (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (buildPrefixEntry_eval_zIn hz_low hz_3 hz_4) rfl huRel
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

private theorem storeTableEntry_execBounded {r_p w L tabBase kMax idx val : ℕ}
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (hidx_lt : idx < 2 ^ (kMax + 1)) {w1 : Data (r_p + 16)}
    (hw_out : w1.regs (Fin.natAdd r_p 2) = val)
    (hw_addr : w1.regs (Fin.natAdd r_p 4) = 0)
    (hw_tab : w1.regs (Fin.natAdd r_p 5) = tabBase)
    (hw_idx : w1.regs (Fin.natAdd r_p 9) = idx) :
    let rOut : Fin (r_p + 16) := Fin.natAdd r_p 2
    let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
    let rTabBase : Fin (r_p + 16) := Fin.natAdd r_p 5
    let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
    ∃ s3, (∀ {rest : Code .standard (r_p + 16)} {y' : Data (r_p + 16)} {T : ℕ},
        ExecBounded w L rest s3 y' T →
        ExecBounded w L
          (.seq (writeAt rAddr rTabBase rIdx rOut) (.seq (.op (.const rAddr 0)) rest))
          w1 y' (3 + T)) ∧
      s3 = w1.write (tabBase + idx) val := by
  let rOut : Fin (r_p + 16) := Fin.natAdd r_p 2
  let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
  let rTabBase : Fin (r_p + 16) := Fin.natAdd r_p 5
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  have hsum : w1.regs rTabBase + w1.regs rIdx = tabBase + idx := by rw [hw_tab, hw_idx]
  have hs12 : ExecBounded w L (writeAt rAddr rTabBase rIdx rOut) w1
      ((w1.set rAddr (tabBase + idx)).write (tabBase + idx) val) 2 :=
    hsum ▸ hw_out ▸ writeAt_execBounded ((Fin.natAdd_injective _ _).ne (by decide))
      (hsum ▸ by omega) (hsum ▸ (Nat.add_lt_add_left hidx_lt tabBase).trans_le htop_tab)
  let s3 := ((w1.set rAddr (tabBase + idx)).write (tabBase + idx) val).set rAddr 0
  have hs3 : ExecBounded (B := .standard) w L (.op (.const rAddr 0))
      ((w1.set rAddr (tabBase + idx)).write (tabBase + idx) val) s3 1 := .const (fits_zero w)
  have hs3_eq : s3 = w1.write (tabBase + idx) val := by
    refine Data.ext ?_ rfl
    change ((w1.set rAddr (tabBase + idx)).set rAddr 0).regs = w1.regs
    rw [Data.set_set, ← hw_addr, Data.set_eq_self]
  exact ⟨s3, fun hrest => (hs12.seq (hs3.seq hrest)).mono (by omega), hs3_eq⟩

private theorem storeZeroInc_pres_high {r_p : ℕ} {w1 y0 : Data (r_p + 16)} {idx : ℕ}
    (hy0_pres : ∀ reg : Fin (r_p + 16), reg ≠ Fin.natAdd r_p 3 → reg ≠ Fin.natAdd r_p 8 →
      reg ≠ Fin.natAdd r_p 11 → reg ≠ Fin.natAdd r_p 12 → reg ≠ Fin.natAdd r_p 13 →
      y0.regs reg = w1.regs reg)
    (hy0_len : y0.regs (Fin.natAdd r_p 8) = w1.regs (Fin.natAdd r_p 8))
    (hy0_one : y0.regs (Fin.natAdd r_p 13) = 1) (hw_one : w1.regs (Fin.natAdd r_p 13) = 1) :
    (∀ reg : Fin (r_p + 16), reg = Fin.natAdd r_p 9 ∨ reg = Fin.natAdd r_p 4 ∨
      (∃ j : Fin 11, (j.val ≤ 2 ∨ j.val = 10) ∧ reg = Fin.natAdd (r_p + 5) j) →
      y0.regs reg = w1.regs reg) ∧
    ∀ j : Fin 11, j.val ≤ 3 ∨ j.val = 8 ∨ j.val = 10 →
      (y0.set (Fin.natAdd r_p 9) (idx + 1)).regs (Fin.natAdd (r_p + 5) j) =
        w1.regs (Fin.natAdd (r_p + 5) j) := by
  have hy0_p : ∀ reg : Fin (r_p + 16), reg = Fin.natAdd r_p 9 ∨ reg = Fin.natAdd r_p 4 ∨
      (∃ j : Fin 11, (j.val ≤ 2 ∨ j.val = 10) ∧ reg = Fin.natAdd (r_p + 5) j) →
      y0.regs reg = w1.regs reg := fun reg hreg => by
    refine hy0_pres reg ?_ ?_ ?_ ?_ ?_ <;> intro h <;> have hv := congrArg Fin.val h <;>
      rcases hreg with rfl | rfl | ⟨j, hj, rfl⟩ <;> simp at hv <;> omega
  refine ⟨hy0_p, fun j hj => ?_⟩
  rw [Data.set_regs, Function.update_of_ne (fun h => by
    have hv := congrArg Fin.val h
    simp at hv
    omega)]
  rcases hj with hj3 | hj8 | hj10
  · by_cases h3 : j.val = 3
    · have heq : Fin.natAdd (r_p + 5) j = Fin.natAdd r_p (8 : Fin 16) :=
        Fin.ext (by
          dsimp [Fin.natAdd]
          omega)
      rw [heq, hy0_len]
    · exact hy0_p _ (Or.inr (Or.inr ⟨j, Or.inl (by omega), rfl⟩))
  · have heq : Fin.natAdd (r_p + 5) j = Fin.natAdd r_p (13 : Fin 16) :=
      Fin.ext (by
        dsimp [Fin.natAdd]
        omega)
    rw [heq, hy0_one, hw_one]
  · exact hy0_p _ (Or.inr (Or.inr ⟨j, Or.inr hj10, rfl⟩))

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
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  obtain ⟨s3, hs3_cont, hs3_eq⟩ :=
    storeTableEntry_execBounded htop_tab hle_tab hidx_lt hw_out hw_addr hw_tab hw_idx
  have hdb : [rScrBase, rPow, rNext, rOne].Nodup :=
    (by decide : ([3, 11, 12, 13] : List (Fin 16)).Nodup).map (Fin.natAdd_injective _ _)
  have hdl : [rScrLen, rPow, rNext, rOne].Nodup :=
    (by decide : ([8, 11, 12, 13] : List (Fin 16)).Nodup).map (Fin.natAdd_injective _ _)
  have hs3_scr : s3.regs rScrBase = scrBase := by rw [hs3_eq, Data.write_regs, hw_scr]
  have hs3_len : s3.regs rScrLen = 2 ^ (cMax * (kMax + 1)) := by
    rw [hs3_eq, Data.write_regs, hw_scrLen]
  have hfit_len : Fits w (s3.regs rScrLen) := by
    rw [hs3_len]
    exact Nat.pow_lt_pow_right one_lt_two hw0_le
  obtain ⟨y0, hy0, hy0_out, hy0_zero, hy0_scr, hy0_len, hy0_one, hy0_pres⟩ :=
    zeroFillSliceCode_execBounded rScrBase rScrLen rPow rNext rOne hw1 hdb hdl (x := s3) hfit_len
      (by simpa [hs3_scr, hs3_len] using htop_scr) (by simpa [hs3_scr, hs3_len] using hle_scr)
  have hy0_pres_w : ∀ reg : Fin (r_p + 16), reg ≠ Fin.natAdd r_p 3 → reg ≠ Fin.natAdd r_p 8 →
      reg ≠ Fin.natAdd r_p 11 → reg ≠ Fin.natAdd r_p 12 → reg ≠ Fin.natAdd r_p 13 →
      y0.regs reg = w1.regs reg := fun reg h1 h2 h3 h4 h5 => by
    simpa [hs3_eq] using hy0_pres reg h1 h2 h3 h4 h5
  obtain ⟨hy0_pres', hhigh⟩ := storeZeroInc_pres_high hy0_pres_w
    (by simpa [hs3_eq] using hy0_len) hy0_one hw_one
  have hs5 : ExecBounded (B := .standard) w L (.op (.bin .add rIdx rIdx rOne))
      y0 (y0.set rIdx (idx + 1)) 1 := by
    have hy0_idx : y0.regs rIdx = idx := (hy0_pres' rIdx (Or.inl rfl)).trans hw_idx
    have hev : BinOp.eval .add (y0.regs rIdx) (y0.regs rOne) = idx + 1 := by
      simp [BinOp.eval, hy0_idx, hy0_one]
    exact bin_eq hev ((Nat.succ_le_of_lt hidx_lt).trans_lt hfit_num)
  refine ⟨y0.set rIdx (idx + 1), (hs3_cont (hy0.seq hs5)).mono (by
      rw [hs3_len]
      omega),
    by
      dsimp only [Data.set]
      rw [hy0_out _ (by
        rw [hs3_scr, hs3_len]
        omega), hs3_eq, Data.write_mem, Function.update_self],
    fun a ha1 ha2 => hy0_zero a (hs3_scr ▸ ha1) (by
      rw [hs3_scr, hs3_len]
      exact ha2),
    fun a hne _ => by
      dsimp only [Data.set]
      rw [hy0_out a (by
        rw [hs3_scr, hs3_len]
        omega), hs3_eq, Data.write_mem, Function.update_of_ne hne],
    by rw [Data.set_regs, Function.update_of_ne ((Fin.natAdd_injective _ _).ne (by decide)),
      hy0_scr, hs3_scr],
    by rw [Data.set_regs, Function.update_of_ne ((Fin.natAdd_injective _ _).ne (by decide)),
      hy0_pres' rAddr (Or.inr (Or.inl rfl)), hw_addr],
    by simp [Data.set, rIdx], hhigh⟩

private theorem buildPrefixEntry_zero {r_p w L tabBase scrBase kMax cMax : ℕ}
    {p : Program .standard r_p} {f : BitOp} {initMem : ℕ → ℕ}
    (htop_tab : tabBase + 2 ^ (kMax + 1) ≤ 2 ^ w) (hle_tab : tabBase + 2 ^ (kMax + 1) ≤ L)
    (hdis : tabBase + 2 ^ (kMax + 1) ≤ scrBase ∨ scrBase + 2 ^ (cMax * (kMax + 1)) ≤ tabBase)
    {x : Data (r_p + 16)} (hx : prefixEntryInvariant tabBase scrBase kMax cMax f initMem 0 x) :
    ∃ y, ExecBounded w L (buildPrefixEntryBody p) x y 6 ∧
      prefixEntryInvariant tabBase scrBase kMax cMax f initMem 1 y := by
  rcases hx with ⟨h3, h4, h5, h6, h7, h8, h9, h13, h15, _, hzero, hmem⟩
  let rAddr : Fin (r_p + 16) := Fin.natAdd r_p 4
  let rTabBase : Fin (r_p + 16) := Fin.natAdd r_p 5
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  let s1 := x.set rNext 0
  have hs0 : ExecBounded (B := .standard) w L (.op (.const rNext 0)) x s1 1 := .const (fits_zero w)
  have hcond : (Cond.eq rIdx rNext).Holds s1 := by
    simp [Cond.Holds, s1, Data.set, rIdx, rNext, Fin.ext_iff, h9]
  have h2n : 2 ≤ 2 ^ (kMax + 1) := Nat.pow_le_pow_right two_pos (Nat.succ_pos kMax)
  have hsum : s1.regs rTabBase + s1.regs rIdx = tabBase := by
    simp [s1, Data.set, rTabBase, rIdx, rNext, Fin.ext_iff, h5, h9]
  have hs1n : s1.regs rNext = 0 := by simp [s1, Data.set]
  have hs23 : ExecBounded w L (writeAt rAddr rTabBase rIdx rNext) s1
      ((s1.set rAddr tabBase).write tabBase 0) 2 :=
    hsum ▸ hs1n ▸ writeAt_execBounded ((Fin.natAdd_injective _ _).ne (by decide))
      (hsum ▸ lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos (kMax + 1))) hle_tab)
      (hsum ▸ lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos (kMax + 1))) htop_tab)
  let s4 := ((s1.set rAddr tabBase).write tabBase 0).set rAddr 0
  have hs4 : ExecBounded (B := .standard) w L (.op (.const rAddr 0))
      ((s1.set rAddr tabBase).write tabBase 0) s4 1 := .const (fits_zero w)
  have hs4_regs : s4.regs = s1.regs := by
    have hs1a : s1.regs rAddr = 0 := by
      simpa [s1, Data.set, rAddr, rNext, Fin.ext_iff] using h4
    change ((s1.set rAddr tabBase).set rAddr 0).regs = s1.regs
    rw [Data.set_set, ← hs1a, Data.set_eq_self]
  let s5 := s4.set rIdx 1
  have hs5 : ExecBounded (B := .standard) w L (.op (.bin .add rIdx rIdx rOne)) s4 s5 1 := by
    have hev : BinOp.eval .add (s4.regs rIdx) (s4.regs rOne) = 1 := by
      simp [BinOp.eval, hs4_regs, s1, Data.set, rIdx, rOne, rNext, Fin.ext_iff, h9, h13]
    exact bin_eq hev (fits_one fun hw0 => absurd (h2n.trans (Nat.le_trans
      (Nat.le_add_left _ _) htop_tab)) (by simp [hw0]))
  have hkeep : ∀ k ∈ ({3, 4, 5, 6, 7, 8, 13, 15} : Finset (Fin 16)),
      s5.regs (Fin.natAdd r_p k) = x.regs (Fin.natAdd r_p k) := fun k hk => by
    have hkr : Fin.natAdd r_p k ≠ rIdx ∧ Fin.natAdd r_p k ≠ rNext := by
      have hinj := Fin.natAdd_injective 16 r_p
      fin_cases hk <;> exact ⟨hinj.ne (by decide), hinj.ne (by decide)⟩
    dsimp only [s5]
    rw [Data.set_regs, Function.update_of_ne hkr.1, hs4_regs]
    simp [s1, Data.set, hkr.2]
  refine ⟨s5, (hs0.seq (.branch_pos hcond (hs23.seq (hs4.seq hs5)))).mono (by omega),
    (hkeep 3 (by decide)).trans h3, (hkeep 4 (by decide)).trans h4,
    (hkeep 5 (by decide)).trans h5, (hkeep 6 (by decide)).trans h6,
    (hkeep 7 (by decide)).trans h7, (hkeep 8 (by decide)).trans h8,
    by simp [s5, Data.set, rIdx], (hkeep 13 (by decide)).trans h13,
    (hkeep 15 (by decide)).trans h15,
    fun k₀ x₀ _ hlt => by
      have h2k : 1 ≤ 2 ^ k₀ := Nat.one_le_two_pow
      simp only [prefixIndex] at hlt
      omega,
    fun a ha1 ha2 => by
      simp only [s5, s4, s1, Data.set, Data.write]
      rw [Function.update_of_ne (by omega)]
      exact hzero a ha1 ha2,
    fun a ha1 ha2 => by
      simp only [s5, s4, s1, Data.set, Data.write]
      rw [Function.update_of_ne (fun h => ha1 ⟨by omega, by omega⟩)]
      exact hmem a ha1 ha2⟩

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

private theorem buildPrefixEntry_pos_s1_pres {r_p : ℕ} (x : Data (r_p + 16)) (j : Fin 11) :
    (x.set (Fin.natAdd r_p 12) 0).regs (Fin.natAdd (r_p + 5) j) =
      if j.val = 7 then 0 else x.regs (Fin.natAdd (r_p + 5) j) := by
  split_ifs with hj
  · rw [show Fin.natAdd (r_p + 5) j = Fin.natAdd r_p (12 : Fin 16) from Fin.ext (by
      dsimp [Fin.natAdd]
      omega), Data.set_regs, Function.update_self]
  · rw [Data.set_regs, Function.update_of_ne (fun h => by
      have hv := congrArg Fin.val h
      dsimp [Fin.natAdd] at hv
      omega)]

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
    {x : Data (r_p + 16)} (hx : prefixEntryInvariant tabBase scrBase kMax cMax f initMem idx x) :
    ∃ y, ExecBounded w L (buildPrefixEntryBody p) x y
        ((6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1))) ∧
      prefixEntryInvariant tabBase scrBase kMax cMax f initMem (idx + 1) y := by
  have hw1 : 1 ≤ w := by nlinarith
  have hfit_num : Fits w (2 ^ (kMax + 1)) :=
    Nat.pow_lt_pow_right one_lt_two (by nlinarith : kMax + 1 < w)
  rcases hx with ⟨h3, h4, h5, h6, h7, h8, h9, h13, h15, hpref, hzero, hmem⟩
  let s1 := x.set (Fin.natAdd r_p 12) 0
  have hs0 : ExecBounded (B := .standard) w L (.op (.const (Fin.natAdd r_p 12) 0)) x s1 1 :=
    .const (fits_zero w)
  have hcond : ¬(Cond.eq (Fin.natAdd r_p 9) (Fin.natAdd r_p 12)).Holds s1 := by
    simp [Cond.Holds, s1, Data.set, Fin.ext_iff, h9]
    omega
  have hs1_pres : ∀ j : Fin 11, j.val ≠ 7 → s1.regs (Fin.natAdd (r_p + 5) j) =
      x.regs (Fin.natAdd (r_p + 5) j) := fun j hj => by
    simpa [s1, hj] using buildPrefixEntry_pos_s1_pres x j
  obtain ⟨w1, hw1_cont, hw1_out, hw1_scr, hw1_addr, hw1_mem, hw1_high⟩ :=
    buildPrefixEntry_eval (s1 := s1) hp hc2 hw0_le hlen hfit_num htop_scr hle_scr heval hidx1
      hidx_lt (by simp [s1, Data.set, Fin.ext_iff, h3]) (by simp [s1, Data.set, Fin.ext_iff, h4])
      (by rw [buildPrefixEntry_pos_hj 9 4 (by decide), hs1_pres 4 (by decide),
        ← buildPrefixEntry_pos_hj 9 4 (by decide), h9])
      (by rw [buildPrefixEntry_pos_hj 13 8 (by decide), hs1_pres 8 (by decide),
        ← buildPrefixEntry_pos_hj 13 8 (by decide), h13])
      (by rw [buildPrefixEntry_pos_hj 15 10 (by decide), hs1_pres 10 (by decide),
        ← buildPrefixEntry_pos_hj 15 10 (by decide), h15])
      hzero
  obtain ⟨y, hy, hy_tab, hy_zero, hy_mem, hy_scr, hy_addr, hy_idx, hy_high⟩ :=
    buildPrefixEntry_storeZeroInc hw1 hw0_le hfit_num htop_tab hle_tab htop_scr hle_scr hdis hidx_lt
      hw1_out hw1_scr hw1_addr
      (by rw [buildPrefixEntry_pos_hj 5 0 (by decide), hw1_high 0 (by decide),
        hs1_pres 0 (by decide), ← buildPrefixEntry_pos_hj 5 0 (by decide), h5])
      (by rw [buildPrefixEntry_pos_hj 8 3 (by decide), hw1_high 3 (by decide),
        hs1_pres 3 (by decide), ← buildPrefixEntry_pos_hj 8 3 (by decide), h8])
      (by rw [buildPrefixEntry_pos_hj 9 4 (by decide), hw1_high 4 (by decide),
        hs1_pres 4 (by decide), ← buildPrefixEntry_pos_hj 9 4 (by decide), h9])
      (by rw [buildPrefixEntry_pos_hj 13 8 (by decide), hw1_high 8 (by decide),
        hs1_pres 8 (by decide), ← buildPrefixEntry_pos_hj 13 8 (by decide), h13])
  have hkeep : ∀ (a b : ℕ) (ha : a < 16) (hb : b < 11), a = b + 5 → b ≤ 3 ∨ b = 8 ∨ b = 10 →
      y.regs (Fin.natAdd r_p ⟨a, ha⟩) = x.regs (Fin.natAdd r_p ⟨a, ha⟩) := by
    intro a b ha hb hab hbd
    have hbv : (⟨b, hb⟩ : Fin 11).val = b := rfl
    rw [buildPrefixEntry_pos_hj ⟨a, ha⟩ ⟨b, hb⟩ hab]
    exact (hy_high ⟨b, hb⟩ hbd).trans
      ((hw1_high ⟨b, hb⟩ (by omega)).trans (hs1_pres ⟨b, hb⟩ (by omega)))
  have hbound : 1 + (5 * (kMax + 1) + 7 + (r_p + 9) +
      3 * ((2 * p.length + 6) * 2 ^ (cMax * (kMax + 1))) +
      (6 * 2 ^ (cMax * (kMax + 1)) + 9)) + 2 ≤
      (6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1)) := by
    have h1s : 1 ≤ 2 ^ (cMax * (kMax + 1)) := Nat.one_le_two_pow
    have : kMax + 1 ≤ 2 ^ (cMax * (kMax + 1)) :=
      (Nat.lt_two_pow_self : _ < 2 ^ _).le.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
    nlinarith
  obtain ⟨hpref', hmem'⟩ :=
    buildPrefixEntry_pos_pref hidx1 hidx_lt hy_tab hy_mem hw1_mem hdis hpref hmem
  refine ⟨y, (hs0.seq (.branch_neg hcond (hw1_cont hy))).mono hbound,
    hy_scr, hy_addr,
    (hkeep 5 0 (by omega) (by omega) rfl (Or.inl (by omega))).trans h5,
    (hkeep 6 1 (by omega) (by omega) rfl (Or.inl (by omega))).trans h6,
    (hkeep 7 2 (by omega) (by omega) rfl (Or.inl (by omega))).trans h7,
    (hkeep 8 3 (by omega) (by omega) rfl (Or.inl (by omega))).trans h8, hy_idx,
    (hkeep 13 8 (by omega) (by omega) rfl (Or.inr (Or.inl rfl))).trans h13,
    (hkeep 15 10 (by omega) (by omega) rfl (Or.inr (Or.inr rfl))).trans h15,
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
      prefixEntryInvariant (r_p := r_p) tabBase scrBase kMax cMax f x.mem 0 y := by
  let rKMax : Fin (r_p + 16) := Fin.natAdd r_p 6
  let rNum : Fin (r_p + 16) := Fin.natAdd r_p 7
  let rScrLen : Fin (r_p + 16) := Fin.natAdd r_p 8
  let rIdx : Fin (r_p + 16) := Fin.natAdd r_p 9
  let rK : Fin (r_p + 16) := Fin.natAdd r_p 10
  let rPow : Fin (r_p + 16) := Fin.natAdd r_p 11
  let rNext : Fin (r_p + 16) := Fin.natAdd r_p 12
  let rOne : Fin (r_p + 16) := Fin.natAdd r_p 13
  let rTwo : Fin (r_p + 16) := Fin.natAdd r_p 15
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
  let s1 := x.set rOne 1
  have h1 : ExecBounded (B := .standard) w L (.op (.const rOne 1)) x s1 1 := .const hf1
  let s2 := s1.set rTwo 2
  have h2 : ExecBounded (B := .standard) w L (.op (.const rTwo 2)) s1 s2 1 := .const hf2
  let s3 := s2.set rK (kMax + 1)
  have h3 : ExecBounded (B := .standard) w L (.op (.bin .add rK rKMax rOne)) s2 s3 1 := by
    have hev : BinOp.eval .add (s2.regs rKMax) (s2.regs rOne) = kMax + 1 := by
      simp [s2, s1, Data.set, BinOp.eval, rKMax, rOne, rTwo, Fin.ext_iff, hx6]
    exact bin_eq hev hfk1
  let s4 := s3.set rNum (2 ^ (kMax + 1))
  have h4 : ExecBounded (B := .standard) w L (.op (.bin .shiftLeft rNum rOne rK)) s3 s4 1 := by
    have hev : BinOp.eval .shiftLeft (s3.regs rOne) (s3.regs rK) = 2 ^ (kMax + 1) := by
      simp [s3, s2, s1, Data.set, BinOp.eval, rOne, rK, rTwo, Fin.ext_iff, Nat.shiftLeft_eq]
    exact bin_eq hev hfnum
  let s5 := s4.set rPow cMax
  have h5 : ExecBounded (B := .standard) w L (.op (.const rPow cMax)) s4 s5 1 := .const hfc
  let s6 := s5.set rNext (cMax * (kMax + 1))
  have h6 : ExecBounded (B := .standard) w L (.op (.bin .mul rNext rPow rK)) s5 s6 1 := by
    have hev : BinOp.eval .mul (s5.regs rPow) (s5.regs rK) = cMax * (kMax + 1) := by
      simp [s5, s4, s3, s2, s1, Data.set, BinOp.eval, rPow, rK, rNum, rTwo, rOne, Fin.ext_iff]
    exact bin_eq hev hfw0
  let s7 := s6.set rScrLen (2 ^ (cMax * (kMax + 1)))
  have h7 : ExecBounded (B := .standard) w L (.op (.bin .shiftLeft rScrLen rOne rNext))
      s6 s7 1 := by
    have hev : BinOp.eval .shiftLeft (s6.regs rOne) (s6.regs rNext) = 2 ^ (cMax * (kMax + 1)) := by
      simp [s6, s5, s4, s3, s2, s1, Data.set, BinOp.eval, rOne, rNext, rPow, rK, rNum, rTwo,
        Fin.ext_iff, Nat.shiftLeft_eq]
    exact bin_eq hev hfscr
  let s8 := s7.set rIdx 0
  have h8 : ExecBounded (B := .standard) w L (.op (.const rIdx 0)) s7 s8 1 := .const (fits_zero w)
  refine ⟨s8, fun hrest => (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq
      (h8.seq hrest)))))))).mono (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k₀ x₀ _ hlt => absurd hlt (Nat.not_lt_zero _),
    hzero, fun _ _ _ => rfl⟩
  all_goals simp [s8, s7, s6, s5, s4, s3, s2, s1, Data.set, Fin.ext_iff, hx3, hx4, hx5, hx6,
    rNum, rScrLen, rIdx, rK, rPow, rNext, rOne, rTwo]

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
      prefixEntryInvariant (r_p := r_p) tabBase scrBase kMax cMax f initMem (n - m) s →
      ∃ y, ExecBounded w L
        (.loop (.lt (Fin.natAdd r_p 9) (Fin.natAdd r_p 7)) (buildPrefixEntryBody p)) s y
        (m * ((6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1)) + 2) + 2) ∧
        prefixEntryInvariant (r_p := r_p) tabBase scrBase kMax cMax f initMem n y := by
  intro n m
  induction m with
  | zero =>
    intro _ s hs
    rw [Nat.sub_zero] at hs
    have hnot : ¬(Cond.lt (Fin.natAdd r_p 9) (Fin.natAdd r_p 7)).Holds s := by
      have h9 : s.regs (Fin.natAdd r_p 9) = 2 ^ (kMax + 1) := hs.2.2.2.2.2.2.1
      simp [Cond.Holds, h9, hs.2.2.2.2.1]
    exact ⟨s, (ExecBounded.loop_exit hnot).mono (by omega), hs⟩
  | succ m ih =>
    intro hm s hs
    have hidx_lt : n - (m + 1) < n := by omega
    have hcond : (Cond.lt (Fin.natAdd r_p 9) (Fin.natAdd r_p 7)).Holds s := by
      have hlt_n : n - (m + 1) < 2 ^ (kMax + 1) := hidx_lt
      simp [Cond.Holds, hs.2.2.2.2.2.2.1, hs.2.2.2.2.1, hlt_n]
    have hstep : ∃ s', ExecBounded w L (buildPrefixEntryBody p) s s'
        ((6 * p.length + r_p + 57) * 2 ^ (cMax * (kMax + 1))) ∧
        prefixEntryInvariant tabBase scrBase kMax cMax f initMem (n - m) s' := by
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
`f k x = Eval(p, [k, x])` within `(6 * p.length + r_p + 59) * (2 ^ (kMax + 1) *
2 ^ (cMax * (kMax + 1))) + 10` instructions using scratch `[scrBase, scrBase + 2 ^ (cMax *
(kMax + 1)))` and preserving disjoint memory and base registers. Admits `p.length ≤ 2 ^ w` and
regions reaching `2 ^ w`. -/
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
  rcases hIy with ⟨h3, h4, h5, h6, _, _, _, _, _, hpref, hzero', hmem⟩
  exact ⟨y, (hs0_cont hy).mono htime, fun k x₀ hk => hpref k x₀ hk (prefixIndex_lt hk x₀.isLt),
    hzero', hmem, h3, h4, h5, h6⟩

end Cslib.WordRAM.FourRussians
