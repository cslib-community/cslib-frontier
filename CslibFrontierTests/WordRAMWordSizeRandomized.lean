/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.WordSize.Compile
import CslibFrontier.Computability.WordRAM.WordSize.Oversample
import CslibFrontier.Computability.WordRAM.WordSize.Randomized
import CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable
import CslibFrontier.Computability.WordRAM.WordSize.Standalone

/-!
# Plain-import regression witnesses for randomized Word-RAM word-size lifting

Exercises the public surface of `CslibFrontier.Computability.WordRAM.WordSize.Oversample`,
`CslibFrontier.Computability.WordRAM.WordSize.Randomized`, and
`CslibFrontier.Computability.WordRAM.WordSize.RandomizedResizable` without `import all`: rejection
bounds, full oversampling specifications (including `w₂ = 2`, `d = 0`, `b = 0`, and `a = 0`),
`multiRandCode` (including the `x.frontier = 2 ^ w₂` boundary), growing (`w₁ = 2 → w₂ = 4`),
equal-width (`w₁ = w₂ = 3`), and non-integer shrinking (`w₁ = 5 → w₂ = 3`, `C = 2`) bidirectional
compilation over both `Basis.standard` (`isExact = false`) and `Basis.exact` (`isExact = true`),
dyadic (`b = 3`) and non-dyadic (`b = 2`) sampling bounds (including non-dyadic growing worst-case
1-for-1 query bounds), positive and negative `IsLoopUntilFree` witnesses, `Code.loopUntil` programs
on full-`Code` lifts, non-constant decoded halting-fiber equality on `compileCodeRand_program`,
`a = 2` first-try probability bounds with `M = 8`, resizable `grow` + `rand` + `shrink` programs
tracking exact peak frontier `base + packedWords S_peak w₁ w₂`, and transparent `abbrev` front
doors (`compileCodeRandExpected`, `compileRCodeRandExpected`, `compileCodeRandPow2`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMWordSizeRandomized

open Cslib
open Cslib.WordRAM
open Cslib.WordRAM.Multiword
open Cslib.WordRAM.Resizable
open Cslib.WordRAM.WordSize
open scoped ENNReal

private def zeroData (r : ℕ) : Data r := ⟨fun _ => 0, fun _ => 0⟩

private def initMulti (r d base w₁ : ℕ) : Data (multiRegs r d) :=
  ((zeroData (multiRegs r d)).set (multiBaseReg r d) base).set (multiWidthReg r d) w₁

private def initBidir (r C a base w₁ : ℕ) : Data (randBidirRegs r C a) :=
  ((zeroData (randBidirRegs r C a)).set
    (Fin.castAdd r (multiBaseReg r (3 * oversampleCap C a))) base).set
    (Fin.castAdd r (multiWidthReg r (3 * oversampleCap C a))) w₁

private def initRBidir (r C a base w₁ : ℕ) : RData (rRandBidirRegs r C a) :=
  let d := initBidir r C a base w₁
  ⟨fun i => if h : i.val < bidirRegs r (oversampleCap C a) then d.regs ⟨i.val, h⟩ else 0,
    fun _ => 0, base⟩

private def initOversample1 (a b : ℕ) : Data (oversampleRegs 1 a) :=
  (zeroData (oversampleRegs 1 a)).set ((oversampleIn 1 a)[0]'(by simp [oversampleIn])) b

private theorem initOversample1_bounded {a b w₂ : ℕ} (hb : b < 2 ^ w₂) :
    (initOversample1 a b).Bounded w₂ := by
  refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
  dsimp only [initOversample1, zeroData, Data.set_regs, Function.update]
  split_ifs <;> simp_all [Fits]

private theorem initOversample1_in {a b w₂ : ℕ} (hb : b < radix w₂) :
    Bounded (radix w₂) (initOversample1 a b) (oversampleIn 1 a) ∧
      value (radix w₂) (initOversample1 a b) (oversampleIn 1 a) = b := by
  have h0 : (oversampleIn 1 a) = [(oversampleIn 1 a)[0]'(by simp [oversampleIn])] := by
    simp [oversampleIn]
  refine ⟨fun reg hreg => ?_, ?_⟩
  · rw [h0, List.mem_singleton] at hreg
    subst hreg
    simpa [initOversample1] using hb
  · rw [h0]
    simp [value, initOversample1]

private theorem initMulti_limb_eq_zero {r d base w₁ : ℕ} (i : Fin r) {a : Fin (multiRegs r d)}
    (ha : a ∈ multiLimbList r d i) : (initMulti r d base w₁).regs a = 0 := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
  have hlt : i.val * d + k.val < r * d := by
    have := Nat.mul_le_mul_right d i.isLt
    rw [Nat.add_one_mul] at this
    omega
  have h1 : multiLimb r d i k ≠ multiWidthReg r d := fun h => by
    have : i.val * d + k.val = r * d + 1 := congrArg Fin.val h
    omega
  have h2 : multiLimb r d i k ≠ multiBaseReg r d := fun h => by
    have : i.val * d + k.val = r * d := congrArg Fin.val h
    omega
  simp [initMulti, zeroData, h1, h2]

private theorem zero_multiRel {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) :
    MultiRel r d base S w₁ w₂ (zeroData r) (initMulti r d base w₁) where
  tgt_bounded := by
    refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [initMulti, zeroData, Data.set_regs, Function.update]
    split_ifs <;> simp_all [Fits]
  src_regs_lt _ := Nat.two_pow_pos _
  base_eq := by
    have hne : multiBaseReg r d ≠ multiWidthReg r d := fun h => by
      have : r * d = r * d + 1 := congrArg Fin.val h
      omega
    simp [initMulti, hne]
  width_eq := by simp [initMulti]
  limbs_bounded i _ ha := by
    rw [initMulti_limb_eq_zero i ha]
    exact Nat.two_pow_pos _
  reg_eq i := value_eq_zero_of_forall fun _ ha => initMulti_limb_eq_zero i ha
  packed := packedMem_zero hw₂ fun _ _ _ => rfl

private theorem zero_bidirBounded {r C a base w₁ w₂ : ℕ} (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) :
    (initBidir r C a base w₁).Bounded w₂ := by
  refine ⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩
  dsimp only [initBidir, zeroData, Data.set_regs, Function.update]
  split_ifs <;> simp_all [Fits]

private theorem zero_bidirRel {r C a base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) :
    MultiRel r (3 * oversampleCap C a) base S w₁ w₂ (zeroData r)
      ((initBidir r C a base w₁).comap (Fin.castAdd r)) := by
  have hcm : (initBidir r C a base w₁).comap (Fin.castAdd r) =
      initMulti r (3 * oversampleCap C a) base w₁ := by
    apply Data.ext
    · funext k
      simp [initBidir, initMulti, Data.comap_regs, Data.set_regs, Function.update, zeroData,
        Fin.ext_iff, multiWidthReg, multiBaseReg]
    · rfl
  rw [hcm]
  exact zero_multiRel hw₂ hb hw

private theorem zero_rBidir {r C a base w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hb : base < 2 ^ w₂)
    (hw : w₁ < 2 ^ w₂) :
    let src0 : RData r := ⟨fun _ => 0, fun _ => 0, 0⟩
    let tgt0 := initRBidir r C a base w₁
    tgt0.Bounded w₂ ∧
      RMultiRel r (3 * oversampleCap C a) base w₁ w₂ src0
        (tgt0.comap (rBidirMultiMap r (oversampleCap C a))) := by
  have htb : (initRBidir r C a base w₁).Bounded w₂ := by
    refine ⟨⟨fun i => ?_, fun _ => Nat.two_pow_pos _⟩, hb, fun _ _ => rfl⟩
    change Fits w₂ (if h : i.val < bidirRegs r (oversampleCap C a) then
      (initBidir r C a base w₁).regs ⟨i.val, h⟩ else 0)
    split_ifs with h
    · exact (zero_bidirBounded hb hw).1 ⟨i.val, h⟩
    · exact Nat.two_pow_pos _
  have hcm : ((initRBidir r C a base w₁).comap (rBidirMultiMap r (oversampleCap C a))).toData.comap
      (Fin.castAdd 1) = (initBidir r C a base w₁).comap (Fin.castAdd r) := by
    apply Data.ext
    · funext k
      have hk1 : k.val < multiRegs r (3 * oversampleCap C a) := k.isLt
      have hk2 : k.val < bidirRegs r (oversampleCap C a) :=
        lt_of_lt_of_le hk1 (Nat.le_add_right _ _)
      change (if h : _ < bidirRegs r (oversampleCap C a) then _ else _) = _
      simp only [rBidirMultiMap, hk1, hk2, ↓reduceDIte, Data.comap_regs, Fin.val_castAdd]
      rfl
    · rfl
  refine ⟨htb, ⟨⟨⟨fun _ => Nat.two_pow_pos _, fun _ => Nat.two_pow_pos _⟩, Nat.two_pow_pos _,
    fun _ _ => rfl⟩, htb.comap _, hcm ▸ zero_bidirRel hw₂ hb hw,
    by simp [initRBidir, packedWords, Nat.div_eq_of_lt (show w₂ - 1 < w₂ by omega)],
    by
      change (if h : _ < bidirRegs r (oversampleCap C a) then _ else _) = 0
      simp [rBidirMultiMap, rMultiSizeReg, rMultiRegs]⟩⟩

private theorem multiRel_const1 {C a base S w₁ w₂ b : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (hb : base < 2 ^ w₂) (hw : w₁ < 2 ^ w₂)
    (hbf : b < 2 ^ w₁) :
    ∃ x : Data (multiRegs 1 (3 * oversampleCap C a)),
      MultiRel 1 (3 * oversampleCap C a) base S w₁ w₂ ((zeroData 1).set 0 b) x := by
  have hcap : w₁ ≤ oversampleCap C a * w₂ :=
    hC.trans (Nat.mul_le_mul_right w₂ (by dsimp [oversampleCap]; omega))
  have hev : Op.eval w₁ (Op.const 0 b : Op (wordBasis true) 1) (zeroData 1) =
      some ((zeroData 1).set 0 b) := by
    simp [Op.eval, Data.put, Fits, hbf]
  obtain ⟨x, -, hrx, -⟩ := compileOpMulti_execBounded (isExact := true) (S := S) hw₂ hcap hfit
    le_rfl (zero_multiRel (by omega) hb hw) (by trivial : Op.BoundedAccess S _ (zeroData 1)) hev
  exact ⟨x, hrx⟩

private def constRandCode (isExact : Bool) (b : ℕ) : Code (wordBasis isExact) 2 :=
  .seq (.op (.const 0 b)) (.rand 0 0)

private def constLoopUntilRandCode (isExact : Bool) (b : ℕ) : Code (wordBasis isExact) 2 :=
  .seq (.op (.const 0 b)) (.loopUntil (.eq 0 1) (.seq (.rand 0 0) (.op (.const 0 0))))

private theorem exec_constRand (isExact : Bool) {w₁ S b : ℕ} (hbf : b < 2 ^ w₁) :
    let x₁ := (zeroData 2).set 0 b
    let m : ProbComp (Data 2 × ℕ) :=
      ProbComp.unifFin b >>= fun k => pure (x₁.set 0 k.val, 2)
    ExecRandBounded w₁ S (constRandCode isExact b) (zeroData 2) m ∧
      (∀ z ∈ m.support, z.2 ≤ 2) ∧ m.IsQueryBounded 1 := by
  intro x₁ m
  have hop : ExecRandBounded w₁ S (Code.op (.const 0 b) : Code (wordBasis isExact) 2)
      (zeroData 2) (pure (x₁, 1)) :=
    .op (by trivial) (by simp [Op.eval, Data.put, Fits, hbf, x₁])
  have hseq := ExecRandBounded.seq
    (m₂ := fun _ => ProbComp.unifFin b >>= fun k => pure (x₁.set 0 k.val, 1)) hop fun z hz => by
      have : z = (x₁, 1) := by simpa using hz
      subst this
      exact ExecRandBounded.rand (dst := 0) (src := 0) (by simp [x₁, Fits, hbf])
  have hm : (do
      let z₁ ← pure (x₁, 1)
      let z₂ ← (ProbComp.unifFin b >>= fun k => pure (x₁.set 0 k.val, 1))
      pure (z₂.1, z₁.2 + z₂.2)) = m := by
    simp [m]
  rw [hm] at hseq
  refine ⟨hseq, fun z hz => ?_, ?_⟩
  · obtain ⟨k, -, rfl⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    exact le_rfl
  · exact ((ProbComp.isQueryBounded_unifFin b).bind fun _ => OracleComp.IsCostBounded.pure _ 0)

private theorem exec_constLoopUntilRand (isExact : Bool) {w₁ S b : ℕ} (hbpos : 0 < b)
    (hbf : b < 2 ^ w₁) :
    let m : ProbComp (Data 2 × ℕ) :=
      ProbComp.unifFin b >>= fun _ => pure (zeroData 2, 6)
    ExecRandBounded w₁ S (constLoopUntilRandCode isExact b) (zeroData 2) m ∧
      (∀ z ∈ m.support, z.2 ≤ 6) ∧ m.IsQueryBounded 1 := by
  intro m
  let x₁ := (zeroData 2).set 0 b
  have hop : ExecRandBounded w₁ S (Code.op (.const 0 b) : Code (wordBasis isExact) 2)
      (zeroData 2) (pure (x₁, 1)) :=
    .op trivial (by simp [Op.eval, Data.put, Fits, hbf, x₁])
  have hbody : ExecRandBounded w₁ S
      (Code.seq (.rand 0 0) (.op (.const 0 0)) : Code (wordBasis isExact) 2) x₁
      (ProbComp.unifFin b >>= fun _ => pure (zeroData 2, 2)) := by
    have hr : ExecRandBounded w₁ S (Code.rand 0 0 : Code (wordBasis isExact) 2) x₁
        (ProbComp.unifFin b >>= fun k => pure (x₁.set 0 k.val, 1)) :=
      ExecRandBounded.rand (dst := 0) (src := 0) (by simp [x₁, Fits, hbf])
    have hs := ExecRandBounded.seq (m₂ := fun _ => pure (zeroData 2, 1)) hr fun z hz => by
      have : z.1.set 0 0 = zeroData 2 := by
        obtain ⟨k, -, rfl⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
        ext i
        · fin_cases i <;> simp [x₁, zeroData]
        · rfl
      exact ExecRandBounded.op (B := wordBasis isExact) (w := w₁) (L := S) (o := .const 0 0)
        (x := z.1) (y := zeroData 2) trivial (by rw [← this]; simp [Op.eval, Data.put, Fits])
    simpa [bind_assoc] using hs
  have hloop : ExecRandBounded w₁ S
      (.loopUntil (.eq 0 1) (.seq (.rand 0 0) (.op (.const 0 0))) : Code (wordBasis isExact) 2) x₁
      (ProbComp.unifFin b >>= fun _ => pure (zeroData 2, 5)) := by
    have hne : ¬Cond.Holds (.eq 0 1) x₁ := by simp [Cond.Holds, x₁, zeroData]; omega
    have hl := hbody.loopUntil_iter hne (m₂ := fun _ => pure (zeroData 2, 1)) fun z hz => by
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
      exact ExecRandBounded.loopUntil_exit (by simp [Cond.Holds, zeroData])
    simpa [bind_assoc] using hl
  have hseq : ExecRandBounded w₁ S (constLoopUntilRandCode isExact b) (zeroData 2) m := by
    have hs := ExecRandBounded.seq (m₂ := fun _ => ProbComp.unifFin b >>= fun _ =>
      pure (zeroData 2, 5)) hop fun z hz => by
      have : z = (x₁, 1) := by simpa using hz
      subst this
      exact hloop
    simpa [m, bind_assoc, constLoopUntilRandCode] using hs
  refine ⟨hseq, fun z hz => ?_, ?_⟩
  · obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_bind_iff.mp hz
    exact le_rfl
  · exact ((ProbComp.isQueryBounded_unifFin b).bind fun _ => OracleComp.IsCostBounded.pure _ 0)

/-! ## `Oversample.lean` public interface witnesses -/

example : oversampleRejectProb (radix 3) (oversampleDigits 2 2) (2 + 1) <
    1 / ((2 ^ (2 * 3) : ℕ) : ℝ≥0∞) :=
  oversampleRejectProb_lt_two_pow (by omega) (by decide)

example : oversampleRejectProb (radix 3) (oversampleDigits 2 2) (2 + 1) <
    1 / (8 : ℝ≥0∞) ^ 2 :=
  oversampleRejectProb_lt_pow_inv (M := 8) (by omega) (by omega) (by decide) (by decide)

example :
    ∑ i : Fin 2, oversampleRejectProb (radix 3) (oversampleDigits 2 2)
      ((![2, 3] i) + 1) < (2 : ℝ≥0∞) / (8 : ℝ≥0∞) ^ 2 :=
  sum_oversampleRejectProb_lt (M := 8) (by omega) (by omega) (by omega) (by decide) fun i => by
    fin_cases i <;> decide

example :
    let x := zeroData (oversampleRegs 0 0)
    ∃ μ, ExecCodeDist 2 (oversampleCode 0 0) x μ (oversampleExpectedSteps 0 0) ∧
      μ.map (oversampleOutFin 0 0 2 0) = (ProbComp.unifFin 0).eval := by
  have hxb : (zeroData (oversampleRegs 0 0)).Bounded 2 :=
    ⟨fun _ => Nat.two_pow_pos _, fun _ => Nat.two_pow_pos _⟩
  have hin : Bounded (radix 2) (zeroData (oversampleRegs 0 0)) (oversampleIn 0 0) := by
    simp [Bounded, oversampleIn]
  have hval : value (radix 2) (zeroData (oversampleRegs 0 0)) (oversampleIn 0 0) = 0 := by
    simp [value, oversampleIn]
  obtain ⟨μ, hμ, -, hlaw⟩ := oversampleCode_execCodeDist (by omega) hxb hin
  exact ⟨μ, hμ, by rwa [hval] at hlaw⟩

example (out : Fin (oversampleRegs 1 0)) :
    let x := initOversample1 0 0
    let p := (oversampleCode 1 0).program out
    (∃ μ, ExecCodeDist 2 (oversampleCode 1 0) x μ (oversampleExpectedSteps 1 0) ∧
        μ.map (oversampleOutFin 1 0 2 0) = (ProbComp.unifFin 0).eval) ∧
      expectedRandCalls 2 p ⟨0, x⟩ ≤ (oversampleDigits 1 0 : ℝ≥0∞) * 2 := by
  have ⟨hin, hval⟩ := initOversample1_in (a := 0) (b := 0) (w₂ := 2) (by decide)
  have hxb := initOversample1_bounded (a := 0) (b := 0) (w₂ := 2) (by decide)
  obtain ⟨μ, hμ, -, hlaw⟩ := oversampleCode_execCodeDist (by omega) hxb hin
  exact ⟨⟨μ, hμ, by rwa [hval] at hlaw⟩,
    oversampleCode_expectedRandCalls_le (by omega) hxb hin out⟩

example :
    let x := initOversample1 0 3
    ∃ m, ExecRandBounded 4 0 (oversampleCode 1 0) x m ∧
      m.IsQueryBounded (oversampleDigits 1 0) ∧
      (Prod.fst <$> m).eval.map (oversampleOutFin 1 0 4 3) = (ProbComp.unifFin 3).eval := by
  have ⟨hin, hval⟩ := initOversample1_in (a := 0) (b := 3) (w₂ := 4) (by decide)
  obtain ⟨m, hm, hq, -, hlaw⟩ := oversampleCode_execRandBounded_two_pow (t := 2) (L := 0)
    (by omega) (initOversample1_bounded (by decide)) hin (by rw [hval]; decide)
  exact ⟨m, hm, hq, hval ▸ hlaw⟩

example :
    let x := initOversample1 0 2
    ∃ μ, ExecCodeDist 4 (oversampleCode 1 0) x μ (oversampleExpectedSteps 1 0) ∧
      μ.map (oversampleOutFin 1 0 4 2) = (ProbComp.unifFin 2).eval := by
  have ⟨hin, hval⟩ := initOversample1_in (a := 0) (b := 2) (w₂ := 4) (by decide)
  obtain ⟨μ, hμ, -, hlaw⟩ := oversampleCode_execCodeDist (by omega)
    (initOversample1_bounded (by decide)) hin
  exact ⟨μ, hμ, hval ▸ hlaw⟩

example :
    let x0 := initOversample1 1 2
    let x : RData (oversampleRegs 1 1) := ⟨x0.regs, x0.mem, 0⟩
    ∃ μ, ExecRCodeDist 4 (RCode.ofCode (oversampleCode 1 1)) x μ (oversampleExpectedSteps 1 1) 0 ∧
      μ.map (fun y => oversampleOutFin 1 1 4 2 y.toData) = (ProbComp.unifFin 2).eval := by
  have ⟨hin, hval⟩ := initOversample1_in (a := 1) (b := 2) (w₂ := 4) (by decide)
  have hxb0 := initOversample1_bounded (a := 1) (b := 2) (w₂ := 4) (by decide)
  obtain ⟨μ, hμ, -, hlaw⟩ := oversampleCode_execRCodeDist (L_peak := 0) (by omega)
    (x := ⟨_, _, 0⟩) ⟨hxb0, Nat.two_pow_pos _, fun _ _ => rfl⟩ le_rfl hin
  exact ⟨μ, hμ, hval ▸ hlaw⟩

example (out : Fin (oversampleRegs 1 1)) :
    let x := initOversample1 1 2
    let p := (oversampleCode 1 1).program out
    expectedRandCalls 4 p ⟨0, x⟩ ≤ expectedTime 4 p ⟨0, x⟩ ∧
      expectedRandCalls 4 p ⟨0, x⟩ ≤ (oversampleDigits 1 1 : ℝ≥0∞) * 2 ∧
      (∑' r : Fin 3, (ProbComp.unifFin 2).eval r *
        ⨅ (y : Data (oversampleRegs 1 1))
          (_ : OversamplePost 1 1 4 x y ∧ value (radix 4) y (oversampleOut 1 1) = r.val),
          (evalRand 4 p 1 ⟨(oversampleCode 1 1).size, y⟩).toOuterMeasure
            (RandCfg.haltedSet _)) ≤
        (evalRand 4 p (oversampleFirstTrySteps 1 1 + 1) ⟨0, x⟩).toOuterMeasure
          (RandCfg.haltedSet _) + oversampleRejectProb (radix 4) (oversampleDigits 1 1) 3 := by
  have ⟨hin, hval⟩ := initOversample1_in (a := 1) (b := 2) (w₂ := 4) (by decide)
  have hxb := initOversample1_bounded (a := 1) (b := 2) (w₂ := 4) (by decide)
  refine ⟨expectedRandCalls_le_expectedTime ..,
    oversampleCode_expectedRandCalls_le (by omega) hxb hin out, ?_⟩
  have hft := oversampleCode_firstTry_halted_le (pc := 0) (t_rem := 1) (by omega)
    (Program.Contains.self ((oversampleCode 1 1).program out)).append_left hxb hin subset_rfl
  dsimp only at hft
  rw [hval, Nat.zero_add] at hft
  exact hft

/-! ## `multiRandCode` witnesses (`w₁ = 5, w₂ = 3, C = 2, base = 1, S = 2`) -/

example :
    ∃ x : Data (multiRegs 1 (3 * oversampleCap 2 0)),
      ∃ m, ExecRandBounded 3 5 (multiRandCode 2 0 0 0) x m ∧
        m.IsQueryBounded (oversampleDigits 6 0) ∧
        (Prod.fst <$> m).eval.map (decodeMultiData 1 (3 * oversampleCap 2 0) 1 2 5 3 (fun _ => 0)) =
          (ProbComp.unifFin 3).eval.map fun k => ((zeroData 1).set 0 3).set 0 k.val := by
  obtain ⟨x, hrel⟩ := multiRel_const1 (C := 2) (a := 0) (base := 1) (S := 2) (w₁ := 5) (w₂ := 3)
    (b := 3) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨m, hm, hq, -, hlaw⟩ := multiRandCode_execRandBounded_two_pow (t := 2) (L := 5)
    (by omega) (by omega) 0 0 hrel rfl
  exact ⟨x, m, hm, hq, hlaw⟩

example :
    ∃ x : Data (multiRegs 1 (3 * oversampleCap 2 1)),
      ∃ μ, ExecCodeDist 3 (multiRandCode 2 1 0 0) x μ (multiRandExpectedSteps 2 1) ∧
        μ.map (decodeMultiData 1 (3 * oversampleCap 2 1) 1 2 5 3 (fun _ => 0)) =
          (ProbComp.unifFin 2).eval.map fun k => ((zeroData 1).set 0 2).set 0 k.val := by
  obtain ⟨x, hrel⟩ := multiRel_const1 (C := 2) (a := 1) (base := 1) (S := 2) (w₁ := 5) (w₂ := 3)
    (b := 2) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨μ, hμ, -, hlaw⟩ := multiRandCode_execCodeDist (by omega) (by omega) 0 0 hrel
  exact ⟨x, μ, hμ, hlaw⟩

example :
    ∃ x : RData (multiRegs 1 (3 * oversampleCap 2 1)),
      x.frontier = 2 ^ 3 ∧
      ∃ μ, ExecRCodeDist 3 (RCode.ofCode (multiRandCode 2 1 0 0)) x μ
          (multiRandExpectedSteps 2 1) (2 ^ 3) ∧
        μ.map (fun z => decodeMultiData 1 (3 * oversampleCap 2 1) 1 2 5 3 (fun _ => 0) z.toData) =
          (ProbComp.unifFin 2).eval.map fun k => ((zeroData 1).set 0 2).set 0 k.val := by
  obtain ⟨x, hrel⟩ := multiRel_const1 (C := 2) (a := 1) (base := 1) (S := 2) (w₁ := 5) (w₂ := 3)
    (b := 2) (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨μ, hμ, -, hlaw⟩ := multiRandCode_execRCodeDist (x := ⟨x.regs, x.mem, 8⟩) (L_peak := 8)
    (by omega) (by omega) 0 0 le_rfl hrel
  exact ⟨⟨x.regs, x.mem, 8⟩, rfl, μ, hμ, hlaw⟩

/-! ## Dyadic worst-case bidirectional lifting (shrinking and growing) -/

private theorem queriesSatisfy_unif3 {α : Type} (f : Fin 4 → α) :
    OracleComp.QueriesSatisfy (fun b => ∃ t, b + 1 = 2 ^ t)
      (ProbComp.unifFin 3 >>= fun k => pure (f k)) := by
  classical
  simp only [ProbComp.unifFin, OracleComp.QueriesSatisfy]
  have hq := OracleComp.IsCostBounded.query (spec := fun n : ℕ => Fin (n + 1))
    (cost := fun q : ℕ => if ∃ t, q + 1 = 2 ^ t then 0 else 1) 3
  have hq0 : (if ∃ t, (3 : ℕ) + 1 = 2 ^ t then 0 else 1) = 0 := by
    simp [show ∃ t, (3 : ℕ) + 1 = 2 ^ t from ⟨2, rfl⟩]
  rw [hq0] at hq
  exact hq.bind fun _ => OracleComp.IsCostBounded.pure _ 0

example :
    let c := constLoopUntilRandCode false 3
    let tgt := initBidir 2 2 1 1 5
    ∃ m', ExecRandBounded 3 (1 + packedWords 2 5 3) (compileCodeRand false 2 1 c) tgt m' ∧
      m'.IsQueryBounded (oversampleDigits 6 1) := by
  obtain ⟨h, hT, hR⟩ := exec_constLoopUntilRand false (w₁ := 5) (S := 2) (b := 3)
    (by omega) (by decide)
  have hpow := queriesSatisfy_unif3 fun _ => (zeroData 2, 6)
  obtain ⟨m', hm', hq, -⟩ := compileCodeRand_execRandBounded_two_pow (C := 2) (a := 1) (base := 1)
    (S := 2) (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by decide)
    (zero_bidirBounded (by decide) (by decide)) (zero_bidirRel (by omega) (by decide) (by decide))
    h (fun _ => hpow) hT hR
  exact ⟨m', hm', by simpa using hq⟩

example :
    let c := constRandCode true 3
    let tgt := initBidir 2 2 0 1 5
    ∃ m', ExecRandBounded 3 (1 + packedWords 2 5 3) (compileCodeRandPow2 true 2 c) tgt m' ∧
      m'.IsQueryBounded 6 := by
  obtain ⟨h, hT, hR⟩ := exec_constRand true (w₁ := 5) (S := 2) (b := 3) (by decide)
  have hpow := queriesSatisfy_unif3 fun k => (((zeroData 2).set 0 3).set 0 k.val, 2)
  obtain ⟨m', hm', hq, -⟩ := compileCodeRand_execRandBounded_two_pow (C := 2) (a := 0) (base := 1)
    (S := 2) (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by decide)
    (zero_bidirBounded (by decide) (by decide)) (zero_bidirRel (by omega) (by decide) (by decide))
    h (fun _ => hpow) hT hR
  exact ⟨m', hm', by simpa using hq⟩

example :
    let c := constRandCode true 2
    let tgt := initBidir 2 1 0 1 2
    ∃ m', ExecRandBounded 4 (1 + packedWords 2 2 4) (compileCodeRandPow2 true 1 c) tgt m' ∧
      m'.IsQueryBounded 1 ∧
      ∀ z ∈ m'.support, z.2 ≤ singleStepFactor * 2 + randBidirOverhead 2 1 0 := by
  obtain ⟨h, hT, hR⟩ := exec_constRand true (w₁ := 2) (S := 2) (b := 2) (by decide)
  obtain ⟨m', hm', hq, hsup, -⟩ := compileCodeRand_execRandBounded_two_pow (C := 1) (a := 0)
    (base := 1) (S := 2) (w₁ := 2) (w₂ := 4) (by omega) (by omega) (by decide)
    (zero_bidirBounded (by decide) (by decide)) (zero_bidirRel (by omega) (by decide) (by decide))
    h (fun hlt => absurd hlt (by omega)) hT hR
  exact ⟨m', hm', by simpa using hq, fun z hz => by simpa using (hsup z hz).1⟩

example :
    let c := constRandCode false 2
    let tgt := initBidir 2 1 0 1 3
    ∃ m', ExecRandBounded 3 (1 + packedWords 2 3 3) (compileCodeRand false 1 0 c) tgt m' ∧
      m'.IsQueryBounded 1 := by
  obtain ⟨h, hT, hR⟩ := exec_constRand false (w₁ := 3) (S := 2) (b := 2) (by decide)
  obtain ⟨m', hm', hq, -⟩ := compileCodeRand_execRandBounded_two_pow (C := 1) (a := 0) (base := 1)
    (S := 2) (w₁ := 3) (w₂ := 3) (by omega) (by omega) (by decide)
    (zero_bidirBounded (by decide) (by decide)) (zero_bidirRel (by omega) (by decide) (by decide))
    h (fun hlt => absurd hlt (by omega)) hT hR
  exact ⟨m', hm', by simpa using hq⟩

/-! ## Fixed-memory expected-time, `ExecCodeDist`, and front-door witnesses -/

example : ¬IsLoopUntilFree (constLoopUntilRandCode false 2) := fun h => h.2

example (out : Fin (randBidirRegs 2 2 1)) :
    let c := constLoopUntilRandCode false 2
    let tgt := initBidir 2 2 1 1 5
    (∃ μ T, ExecRCodeDist 3 (RCode.ofCode (compileCodeRand false 2 1 c))
        ⟨tgt.regs, tgt.mem, 5⟩ μ T 5) ∧
      AlmostSurelyHalts 3 ((compileCodeRand false 2 1 c).program out) ⟨0, tgt⟩ ∧
      PeakFrontierLe 3 5 ((RCode.ofCode (compileCodeRand false 2 1 c)).program out)
        ⟨0, ⟨tgt.regs, tgt.mem, 5⟩⟩ := by
  obtain ⟨h, -, -⟩ := exec_constLoopUntilRand false (w₁ := 5) (S := 2) (b := 2)
    (by omega) (by decide)
  have htb := zero_bidirBounded (r := 2) (C := 2) (a := 1) (base := 1) (w₁ := 5) (w₂ := 3)
    (by decide) (by decide)
  have hrel := zero_bidirRel (r := 2) (C := 2) (a := 1) (base := 1) (S := 2) (w₁ := 5) (w₂ := 3)
    (by omega) (by decide) (by decide)
  obtain ⟨μ, hμ, -⟩ := compileCodeRand_execRCodeDist (by omega) (by omega)
    (by decide) htb hrel h
  have hprog := compileCodeRand_program (by omega) (by omega) (by decide) out htb hrel h
  exact ⟨⟨μ, _, hμ⟩, hprog.2.1, hprog.2.2.2.1⟩

example (out : Fin (randBidirRegs 2 2 0)) (y : Data 2) :
    let c := constRandCode false 2
    let tgt := initBidir 2 2 0 1 5
    let x₁ := (zeroData 2).set 0 2
    let m : ProbComp (Data 2 × ℕ) := ProbComp.unifFin 2 >>= fun k => pure (x₁.set 0 k.val, 2)
    (⨆ t : ℕ, (evalRand 3 ((compileCodeRand false 2 0 c).program out) t ⟨0, tgt⟩).toOuterMeasure
      (bidirHaltedFiber 2 2 0 1 2 5 3 (fun _ => 0) (fun _ => 0) y)) =
      (Prod.fst <$> m).eval y := by
  obtain ⟨h, -, -⟩ := exec_constRand false (w₁ := 5) (S := 2) (b := 2) (by decide)
  have htb := zero_bidirBounded (r := 2) (C := 2) (a := 0) (base := 1) (w₁ := 5) (w₂ := 3)
    (by decide) (by decide)
  have hrel := zero_bidirRel (r := 2) (C := 2) (a := 0) (base := 1) (S := 2) (w₁ := 5) (w₂ := 3)
    (by omega) (by decide) (by decide)
  exact (compileCodeRand_program (by omega) (by omega) (by decide) out htb hrel h).2.2.2.2.2.2 y

example :
    let c := constRandCode true 2
    let tgt := initBidir 2 2 1 1 5
    ∃ μ T, ExecCodeDist 3 (compileCodeRand true 2 1 c) tgt μ T := by
  obtain ⟨h, -, -⟩ := exec_constRand true (w₁ := 5) (S := 2) (b := 2) (by decide)
  obtain ⟨μ, hμ, -⟩ := compileCodeRand_execCodeDist (C := 2) (a := 1) (base := 1) (S := 2)
    (w₁ := 5) (w₂ := 3) (by omega) (by omega) (by decide) (by trivial)
    (zero_bidirBounded (by decide) (by decide)) (zero_bidirRel (by omega) (by decide) (by decide)) h
  exact ⟨μ, _, hμ⟩

example :
    let c := constRandCode true 2
    let tgt := initBidir 2 1 0 1 2
    ∃ μ T, ExecCodeDist 4 (compileCodeRand true 1 0 c) tgt μ T := by
  obtain ⟨h, -, -⟩ := exec_constRand true (w₁ := 2) (S := 2) (b := 2) (by decide)
  obtain ⟨μ, hμ, -⟩ := compileCodeRand_execCodeDist (C := 1) (a := 0) (base := 1) (S := 2)
    (w₁ := 2) (w₂ := 4) (by omega) (by omega) (by decide) (by trivial)
    (zero_bidirBounded (by decide) (by decide)) (zero_bidirRel (by omega) (by decide) (by decide)) h
  exact ⟨μ, _, hμ⟩

example (out : Fin (randBidirRegs 2 1 1)) :
    let c := constRandCode false 2
    let tgt := initBidir 2 1 1 1 2
    (∃ μ T, ExecRCodeDist 4 (RCode.ofCode (compileCodeRandExpected false 1 c))
        ⟨tgt.regs, tgt.mem, 2⟩ μ T 2) ∧
      RandFaultFree 4 ((compileCodeRandExpected false 1 c).program out) ⟨0, tgt⟩ := by
  obtain ⟨h, -, -⟩ := exec_constRand false (w₁ := 2) (S := 2) (b := 2) (by decide)
  have htb := zero_bidirBounded (r := 2) (C := 1) (a := 1) (base := 1) (w₁ := 2) (w₂ := 4)
    (by decide) (by decide)
  have hrel := zero_bidirRel (r := 2) (C := 1) (a := 1) (base := 1) (S := 2) (w₁ := 2) (w₂ := 4)
    (by omega) (by decide) (by decide)
  obtain ⟨μ, hμ, -⟩ := compileCodeRand_execRCodeDist (by omega) (by omega)
    (by decide) htb hrel h
  exact ⟨⟨μ, _, hμ⟩, (compileCodeRand_program (by omega) (by omega)
    (by decide) out htb hrel h).1⟩

/-! ## High-probability first-try bounds (`a = 2, M = 8` shrinking, exact `0` deficit growing) -/

example (out : Fin (randBidirRegs 2 1 2)) (E : Set (Data 2)) :
    let c := constRandCode true 2
    let tgt := initBidir 2 1 2 1 2
    let x₁ := (zeroData 2).set 0 2
    let m : ProbComp (Data 2 × ℕ) := ProbComp.unifFin 2 >>= fun k => pure (x₁.set 0 k.val, 2)
    (Prod.fst <$> m).eval.toOuterMeasure E ≤
      (evalRand 4 ((compileCodeRand true 1 2 c).program out)
        (singleStepFactor * 2 + randBidirOverhead 2 1 2 + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber 2 1 2 1 2 2 4 (fun _ => 0) (fun _ => 0) y} := by
  obtain ⟨h, hT, hR⟩ := exec_constRand true (w₁ := 2) (S := 2) (b := 2) (by decide)
  simpa [zeroData, initBidir] using compileCodeRand_firstTry_halted_le (C := 1) (a := 2)
    (base := 1) (S := 2) (w₁ := 2)
    (w₂ := 4) (by omega) (by omega) (by decide) out
    (zero_bidirBounded (by decide) (by decide)) (zero_bidirRel (by omega) (by decide) (by decide))
    h hT hR E

example (out : Fin (randBidirRegs 2 2 2)) (E : Set (Data 2)) :
    let c := constLoopUntilRandCode false 2
    let tgt := initBidir 2 2 2 1 5
    let m : ProbComp (Data 2 × ℕ) := ProbComp.unifFin 2 >>= fun _ => pure (zeroData 2, 6)
    (Prod.fst <$> m).eval.toOuterMeasure E <
      (evalRand 3 ((compileCodeRand false 2 2 c).program out)
        (randMultiFirstTryFactor 2 2 (maxConstBits c) * 6 + 2 + 1) ⟨0, tgt⟩).toOuterMeasure
        {cfg | ∃ y ∈ E, cfg ∈ bidirHaltedFiber 2 2 2 1 2 5 3 (fun _ => 0) (fun _ => 0) y} +
      (1 : ℝ≥0∞) / (8 : ℝ≥0∞) ^ 2 := by
  obtain ⟨h, hT, hR⟩ := exec_constLoopUntilRand false (w₁ := 5) (S := 2) (b := 2)
    (by omega) (by decide)
  simpa [zeroData, initBidir] using compileCodeRand_firstTry_halted_lt (C := 2) (a := 2)
    (base := 1) (S := 2) (w₁ := 5) (w₂ := 3) (M := 8) (by omega) (by omega) (by omega) le_rfl
    (by omega) (by decide) (by decide) out (zero_bidirBounded (by decide) (by decide))
    (zero_bidirRel (by omega) (by decide) (by decide)) h hT hR E

/-! ## Resizable `grow` + `rand` + `shrink` peak-frontier witnesses -/

private def growRandShrinkCode (isExact : Bool) : RCode (wordBasis isExact) 1 :=
  .seq (.seq (.grow 0) (.op (.store 0 0))) (.seq (.op (.const 0 2)) (.seq (.rand 0 0) (.shrink)))

private theorem exec_growRandShrink (isExact : Bool) {w₁ : ℕ} (hw : 3 ≤ w₁) :
    let src0 : RData 1 := ⟨fun _ => 0, fun _ => 0, 0⟩
    let μ : PMF (RData 1) :=
      (ProbComp.unifFin 2).eval.map fun k => ⟨fun _ => k.val, fun _ => 0, 0⟩
    ExecRCodeDist w₁ (growRandShrinkCode isExact) src0 μ 5 1 := by
  intro src0 μ
  have h2 : (2 : ℕ) < 2 ^ w₁ := by
    calc 2 < 2 ^ 3 := by decide
      _ ≤ 2 ^ w₁ := Nat.pow_le_pow_right (by omega) hw
  let s1 : RData 1 := ⟨fun _ => 0, fun _ => 0, 1⟩
  let s2 : RData 1 := ⟨fun _ => 2, fun _ => 0, 1⟩
  have hgrow : ExecRCodeDist w₁
      (RCode.seq (.grow 0) (.op (.store 0 0)) : RCode (wordBasis isExact) 1) src0
      (PMF.pure s1) 2 1 :=
    .of_demonicExec ((RDemonicExec.grow (B := wordBasis isExact) (w := w₁) (L_peak := 1) (dst := 0)
      (x := src0) (P := fun y => y.frontier = 1 ∧ y.regs 0 = 0 ∧ ∀ i ≠ 0, y.mem i = 0) le_rfl
      (by change 0 + 1 < 2 ^ w₁; omega) fun mem' hmem' =>
        ⟨rfl, by simp [src0], fun i hi => hmem'.2.2 i (by change 0 + 1 ≤ i; omega)⟩).seq
      fun y ⟨hf, hr0, hm0⟩ => RDemonicExec.op (B := wordBasis isExact) (L_peak := 1)
        (o := .store 0 0) (y := s1) (P := fun x => x = s1) (by omega)
        (by
          simp only [evalResizable, hf, hr0, Nat.zero_lt_one, ↓reduceIte, Option.some.injEq]
          ext i
          · fin_cases i; exact hr0
          · by_cases hi : i = 0
            · subst hi; simp [s1]
            · simp [s1, hi, hm0 i hi]
          · exact hf) rfl)
  have hconst : ExecRCodeDist w₁ (RCode.op (.const 0 2) : RCode (wordBasis isExact) 1) s1
      (PMF.pure s2) ((1 : ℕ) : ℝ≥0∞) 1 :=
    .of_demonicExec (RDemonicExec.op (B := wordBasis isExact) (w := w₁) (L_peak := 1)
      (o := .const 0 2) (x := s1) (y := s2) (P := fun x => x = s2) le_rfl (by
        simp only [evalResizable, RData.put, Fits, h2, ↓reduceIte, Option.some.injEq]
        ext i
        · fin_cases i; rfl
        · rfl
        · rfl) rfl)
  have hrand : ExecRCodeDist w₁ (RCode.rand 0 0 : RCode (wordBasis isExact) 1) s2
      ((ProbComp.unifFin 2).eval.map fun k => s2.set 0 k.val) 1 1 :=
    .rand le_rfl (by simp [s2, Fits, h2])
  have hshrink (y : RData 1)
      (hy : y ∈ ((ProbComp.unifFin 2).eval.map fun k => s2.set 0 k.val).support) :
      ExecRCodeDist w₁ (RCode.shrink : RCode (wordBasis isExact) 1) y
        (PMF.pure ⟨y.regs, fun _ => 0, 0⟩) ((1 : ℕ) : ℝ≥0∞) 1 := by
    rw [PMF.support_map] at hy
    obtain ⟨k, -, rfl⟩ := hy
    exact .of_demonicExec (RDemonicExec.shrink (w := w₁) (L_peak := 1)
      (P := fun z => z = ⟨(s2.set 0 k.val).regs, fun _ => 0, 0⟩) le_rfl le_rfl
      (by ext <;> simp [s2, clear]))
  have hrs := hrand.seq hshrink
  have hμ : ((ProbComp.unifFin 2).eval.map fun k => s2.set 0 k.val).bind
      (fun y => PMF.pure ⟨y.regs, fun _ => 0, 0⟩) = μ := by
    rw [PMF.bind_map]
    refine congrArg _ (funext fun k => congrArg PMF.pure ?_)
    ext i
    · fin_cases i; rfl
    · rfl
    · rfl
  have ht : (1 : ℝ≥0∞) + ∑' y, ((ProbComp.unifFin 2).eval.map fun k => s2.set 0 k.val) y *
      ((1 : ℕ) : ℝ≥0∞) = 2 := by
    rw [Nat.cast_one, ENNReal.tsum_mul_right, PMF.tsum_coe]
    norm_num
  rw [hμ, ht] at hrs
  have h1 := hgrow.seq (μ₂ := fun _ => μ) (T₂ := fun _ => 3) fun _ hy => by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    simpa [PMF.pure_bind, one_add_one_eq_two, add_assoc] using
      (hconst.seq (μ₂ := fun _ => μ) (T₂ := fun _ => 2) fun _ hy' => by
        rw [PMF.support_pure, Set.mem_singleton_iff] at hy'
        subst hy'
        exact hrs).mono (by simp; norm_num)
  simpa [growRandShrinkCode, PMF.pure_bind] using h1.mono (by simp; norm_num)

example (out : Fin (rRandBidirRegs 1 2 2)) :
    let tgt := initRBidir 1 2 2 1 5
    let p := (compileRCodeRand false 2 2 (growRandShrinkCode false)).program out
    let μ : PMF (RData 1) :=
      (ProbComp.unifFin 2).eval.map fun k => ⟨fun _ => k.val, fun _ => 0, 0⟩
    RDemonicFaultFree 3 p ⟨0, tgt⟩ ∧
      PeakFrontierLe 3 (1 + packedWords 1 5 3) p ⟨0, tgt⟩ ∧
      AlmostSurelyHaltsDemonic 3 p ⟨0, tgt⟩ ∧
      ∀ adv y, (⨆ t, (evalRandDemonic 3 adv p t ⟨0, tgt⟩).toOuterMeasure
        (rBidirHaltedFiber 1 2 2 1 5 3 (fun _ => 0) y)) = μ y := by
  obtain ⟨htb, hrel⟩ := zero_rBidir (r := 1) (C := 2) (a := 2) (base := 1) (w₁ := 5) (w₂ := 3)
    (by omega) (by decide) (by decide)
  have h := compileRCodeRand_program (hw₂ := by omega) (hC := by omega)
    (hfitEnd := by decide) out htb hrel (exec_growRandShrink false (by omega))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

example (out : Fin (rRandBidirRegs 1 1 1)) :
    let tgt := initRBidir 1 1 1 1 3
    let p := (compileRCodeRandExpected true 1 (growRandShrinkCode true)).program out
    RDemonicFaultFree 4 p ⟨0, tgt⟩ ∧
      PeakFrontierLe 4 (1 + packedWords 1 3 4) p ⟨0, tgt⟩ ∧
      AlmostSurelyHaltsDemonic 4 p ⟨0, tgt⟩ := by
  obtain ⟨htb, hrel⟩ := zero_rBidir (r := 1) (C := 1) (a := 1) (base := 1) (w₁ := 3) (w₂ := 4)
    (by omega) (by decide) (by decide)
  have h := compileRCodeRand_program (hw₂ := by omega) (hC := by omega)
    (hfitEnd := by decide) out htb hrel (exec_growRandShrink true le_rfl)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end CslibFrontierTests.WordRAMWordSizeRandomized
