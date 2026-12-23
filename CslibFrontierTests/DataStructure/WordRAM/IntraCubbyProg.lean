/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.IntraCubbyProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Closed Non-Vacuity Witness Tests for `IntraCubbyProg`

Instantiates `IntraCubbyEnv`, `IntraCubbyPre`, `FRTablesRep`, `LevelTabsRep`, `VarBitArrayRep`,
and the three read-only `Memory.FramedTriple` specifications (`cubbyFindKickGenProg`,
`cubbyBinSatGenProg`, and `cubbyGreedyDepthGenProg`) over an initialized empty kick tree at
`ell = 65`, `b = 2 ^ 59`, `w = 2 ^ 66`, `nodeChunks = 64`, `numCubbies = 1`, abstracting `ell`
and tower-of-2 quantities (`b`, `w`, `powB`, `powBH`, `regW`) to avoid kernel exponentiation.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.IntraCubbyProg

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice
open Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree
open Cslib.DataStructure.Dictionary.WordRAM.KickTree

/-- Concrete `FRTablesParams` layout at `ell = 65` parameterized by opaque tower-of-2 sizes. -/
@[expose] def witnessFrp (b w powB powBH regW : ℕ) : FRTablesParams :=
  let offPop := 64 + regW
  let offSel := offPop + 17 * regW
  ⟨0, offPop, offSel, offSel + packedWords (powB * b) b w, b, powB, powBH, w⟩

/-- Concrete `IntraCubbyCtx` at `numCubbies = 1`, `nodeChunks = 64`, `maxPages = 1`. -/
@[expose] def witnessCtx (ell b w powB powBH regW : ℕ) : IntraCubbyCtx :=
  ⟨witnessFrp b w powB powBH regW, regW, 64, ell, cubbyCoDepthG ell, 64, 1, 2 ^ (5 * ell) - 1, 1⟩

private theorem packedWords_le_pow2 {N k w a c m : ℕ} (hw : 2 ≤ w) (hN : N ≤ 2 ^ a)
    (hk : k ≤ 2 ^ c) (hac : 1 ≤ a + c) (hle : a + c + 1 ≤ m) :
    packedWords N k w ≤ 2 ^ m := by
  have hpw : packedWords N k w ≤ N * k + 2 := by
    unfold packedWords
    by_cases h0 : N * k = 0
    · rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega : w - 1 < w)]
    · have h2 : w - 1 ≤ N * k * (w - 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
      rw [Nat.mul_sub, Nat.mul_one] at h2
      have hkw : 0 < N * k * w := Nat.mul_pos (Nat.pos_of_ne_zero h0) (by omega)
      exact Nat.add_le_add_right
        (Nat.div_le_of_le_mul (Nat.mul_comm w (N * k) ▸ (by omega : N * k + w - 1 ≤ N * k * w))) 2
  exact hpw.trans ((Nat.add_le_add_right ((Nat.mul_le_mul hN hk).trans_eq
    (Nat.pow_add 2 a c).symm) 2).trans (((Nat.add_le_add_left ((by decide : 2 ≤ 2 ^ 1).trans
    (Nat.pow_le_pow_right Nat.two_pos hac)) _).trans_eq
    ((Nat.mul_two _).symm.trans (Nat.pow_succ 2 (a + c)).symm)).trans
    (Nat.pow_le_pow_right Nat.two_pos hle)))

private theorem bw_bounds {b w : ℕ} (hb : b = 2 ^ 59) (hw : w = 2 ^ 66) :
    2 ≤ w ∧ b ≤ 2 ^ 60 ∧ 4 ≤ b ∧ 4 * b < w ∧ 401 ≤ b + 100 ∧ b + 182 < w ∧
      64 * b = 2 ^ 65 ∧ 64 * 65 < b ∧ 391 < w ∧ 200 < w := by
  have hb13 : 2 ^ 13 < b := hb ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 13 < 59)
  have h64b : 64 * b = 2 ^ 65 := (by decide : 64 = 2 ^ 6) ▸ hb ▸ (Nat.pow_add 2 6 59).symm
  have hw9 : 2 ^ 9 < w := hw ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 9 < 66)
  have h65 : b + 182 < 2 ^ 65 + 2 ^ 65 := Nat.add_lt_add
    (hb ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 59 < 65))
    ((by decide : 182 < 2 ^ 8).trans_le (Nat.pow_le_pow_right Nat.two_pos (by decide : 8 ≤ 65)))
  rw [← Nat.mul_two, ← Nat.pow_succ, ← hw] at h65
  exact ⟨by omega, hb ▸ Nat.pow_le_pow_right Nat.two_pos (by decide : 59 ≤ 60), by omega,
    (Nat.mul_lt_mul_of_pos_left (hb ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by decide : 59 < 64))
      (by decide : 0 < 4)).trans_eq (((by decide : 4 = 2 ^ 2) ▸
        (Nat.pow_add 2 2 64).symm).trans hw.symm),
    by omega, h65, h64b, by omega, by omega, by omega⟩

private theorem witness_tree_eq (ell : ℕ) :
    (2 ^ (5 * ell) - 1 + 1) * (1 <<< ell) = 2 ^ (6 * ell) ∧
      1 * (1 <<< ell) ^ 6 = 2 ^ (6 * ell) :=
  ⟨(congrArg (· * (1 <<< ell)) (Nat.sub_add_cancel Nat.one_le_two_pow)).trans
      ((congrArg (2 ^ (5 * ell) * ·) (Nat.one_shiftLeft ell)).trans
        ((Nat.pow_add 2 (5 * ell) ell).symm.trans (congrArg (2 ^ ·) (by omega)))),
   (Nat.one_mul _).trans ((congrArg (· ^ 6) (Nat.one_shiftLeft ell)).trans
      ((Nat.pow_mul 2 ell 6).symm.trans (congrArg (2 ^ ·) (by omega))))⟩

private theorem not_mem_witnessFrp {b w powB powBH regW a : ℕ}
    (hp1_lt : packedWords powB b w < regW)
    (ha : a < 64 + regW ∨ (64 + 2 * regW ≤ a ∧ a < 64 + 18 * regW)) :
    a ∉ (witnessFrp b w powB powBH regW).allRegion := by
  simp only [witnessFrp, FRTablesParams.allRegion, FRTablesParams.popRegion,
    FRTablesParams.selRegion, FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico]
  rcases ha with h | h <;> omega

/-- Validity and table-size bounds for `witnessFrp` at `b = 2 ^ 59`, `w = 2 ^ 66`. -/
theorem witness_frp_valid {b w powB powBH regW : ℕ}
    (hb : b = 2 ^ 59) (hw : w = 2 ^ 66) (hpowB : powB = 2 ^ b)
    (hpowBH : powBH = 2 ^ (b / 2)) (hreg : regW = 2 ^ (b + 100)) :
    let frp := witnessFrp b w powB powBH regW
    let fr := frp.offKick + packedWords (powBH * b * b) b w
    frp.Valid fr ∧ fr < 2 ^ w ∧ packedWords powB b w < regW ∧ 64 + 18 * regW < 2 ^ w := by
  obtain ⟨hw2, hb60, hb4, h4b_w, h401_e, h182_e, -, -, -, -⟩ := bw_bounds hb hw
  have hreg4 : 64 ≤ regW := hreg.symm ▸
    ((by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right Nat.two_pos (by omega : 6 ≤ b + 100)))
  have hp1 : packedWords powB b w < regW := hpowB.symm ▸ hreg.symm ▸
    (packedWords_le_pow2 (a := b) (c := 60) (m := b + 99) hw2 le_rfl hb60
      (by omega) (by omega)).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hp2 : packedWords (powB * b) b w ≤ 2 ^ (b + 180) := hpowB.symm ▸
    packedWords_le_pow2 (a := b + 60) (c := 60) (m := b + 180) hw2
      ((Nat.mul_le_mul_left _ hb60).trans_eq (Nat.pow_add 2 b 60).symm) hb60 (by omega) (by omega)
  have hp3 : packedWords (powBH * b * b) b w ≤ 2 ^ (b + 180) := hpowBH.symm ▸
    packedWords_le_pow2 (a := b / 2 + 120) (c := 60) (m := b + 180) hw2
      ((Nat.mul_le_mul ((Nat.mul_le_mul_left _ hb60).trans_eq (Nat.pow_add 2 _ _).symm)
        hb60).trans_eq ((Nat.pow_add 2 _ _).symm.trans (by rw [Nat.add_assoc]))) hb60 (by omega)
      (by omega)
  have h18_pow : 19 * regW < 2 ^ (b + 180) := hreg.symm ▸
    ((Nat.mul_le_mul_right _ (by decide : 19 ≤ 2 ^ 5)).trans_eq
      ((Nat.mul_comm _ _).trans (Nat.pow_add 2 _ 5).symm)).trans_lt
      (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h182 := ((by omega : 3 * 2 ^ (b + 180) < 2 ^ 2 * 2 ^ (b + 180)).trans_eq
    ((Nat.pow_add 2 2 (b + 180)).symm.trans (by rw [Nat.add_comm 2]))).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two h182_e)
  refine ⟨⟨?_, h4b_w, hpowB, hpowBH, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩,
    ?_, hp1, ?_⟩
  all_goals clear hb hw hreg hpowB hpowBH hb60 h401_e h182_e
  all_goals try dsimp only [witnessFrp]
  all_goals omega

/-- Co-depth `VBAEnv` satisfaction for `witnessCtx`. -/
theorem witness_coVBA_env {ell b w powB powBH regW : ℕ} (hell : ell = 65)
    (hb : b = 2 ^ 59) (hw : w = 2 ^ 66) (hreg : regW = 2 ^ (b + 100))
    (h18_lt : 64 + 18 * regW < 2 ^ w) :
    VBAEnv w (witnessCtx ell b w powB powBH regW).coVBA := by
  obtain ⟨hw2, -, -, -, h401_e, -, h64b, h64_65, h391_w, h200_w⟩ := bw_bounds hb hw
  have hsc : vbaNumSc (witnessCtx ell b w powB powBH regW).coVBA ≤ 2 ^ (6 * ell) := by
    dsimp only [witnessCtx, IntraCubbyCtx.coVBA, vbaNumSc, vbaScPerCubby]
    rw [Nat.one_mul]
    exact Nat.div_le_self _ _
  have hp_dir := hreg.symm ▸ packedWords_le_pow2 (a := 6 * ell) (c := 10) (m := b + 100) hw2 hsc
    (by omega : 8 * ell ≤ 2 ^ 10) (by omega) (by omega)
  have haux_n : 1 * (2 * vbaPLocal ell) ≤ 2 ^ (4 * ell + 1) :=
    (Nat.one_mul _).le.trans_eq (by rw [vbaPLocal, ← Nat.pow_succ'])
  have hp_aux1 := hreg.symm ▸ packedWords_le_pow2 (a := 4 * ell + 1) (c := 10) (m := b + 100) hw2
    haux_n (by omega : 10 * ell ≤ 2 ^ 10) (by omega) (by omega)
  have hp_pgoff : packedWords (1 * vbaPLocal ell)
      (vbaPtrBits (witnessCtx ell b w powB powBH regW).coVBA) w ≤ regW := by
    dsimp only [witnessCtx, witnessFrp, IntraCubbyCtx.coVBA, vbaPLocal, vbaPtrBits]
    exact hreg.symm ▸ packedWords_le_pow2 (a := 4 * ell) (c := 66) (m := b + 100) hw2
      (Nat.one_mul _).le (h64b ▸ Nat.pow_le_pow_right Nat.two_pos (by decide : 65 ≤ 66))
      (by omega) (by omega)
  have hpg : (((0 + 1) * 1) * vbaPageBits ell) / w + 2 ≤ 2 ^ 196 :=
    hell.symm ▸ (Nat.add_le_add_right (Nat.div_le_self _ _) 2).trans (by decide)
  have hmeta : 0 + 64 + (((0 + 1) * 1) * vbaPageBits ell) / w + 2 < 2 ^ w :=
    (Nat.lt_of_le_of_lt (by omega : _ ≤ 64 + 2 ^ 196) (by decide : 64 + 2 ^ 196 < 2 ^ 200)).trans
      (Nat.pow_lt_pow_right Nat.one_lt_two h200_w)
  have hcub : (1 + 1) * 2 ^ (6 * ell) < 2 ^ w := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, ← Nat.pow_succ']
    exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  refine ⟨rfl, show 65 ≤ ell by omega, show 64 * ell < b by omega,
    h64b.symm ▸ hw.symm ▸ (by decide : 2 ^ 65 < 2 ^ 66),
    (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
      (Nat.mul_comm b 64 ▸ (hell.symm ▸ h64b.le : 64 * b ≤ 2 ^ ell)),
    two_le_cubbyCoDepthG (show 0 < ell by omega),
    (cubbyCoDepthG_le (show 0 < ell by omega)).trans
      (hell.symm ▸ hb.symm ▸ (by decide : 46656 * 65 ^ 6 ≤ 2 ^ 59 / 2)),
    cubbyCoDepthG_dvd (show 6 ≤ ell by omega), (by decide : 0 < 3),
    (by decide : 1 + 1 < 2 ^ 2).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega : 2 < 64 * b)),
    hcub, hp_dir, hp_aux1, hp_pgoff, ?_, hmeta⟩
  clear hell hb hw hreg hsc hp_dir haux_n hp_aux1 hp_pgoff hpg hmeta hcub h64b h64_65
  dsimp only [witnessCtx, witnessFrp, IntraCubbyCtx.coVBA, Fits]
  omega

/-- `IntraCubbyEnv` and `LevelTabs` disjointness for `witnessCtx`. -/
theorem witness_env_valid {ell b w powB powBH regW : ℕ} (hell : ell = 65)
    (hb : b = 2 ^ 59) (hw : w = 2 ^ 66) (hreg : regW = 2 ^ (b + 100))
    (hp1_lt : packedWords powB b w < regW) (h18_lt : 64 + 18 * regW < 2 ^ w) :
    let icx := witnessCtx ell b w powB powBH regW
    IntraCubbyEnv w icx ∧ Disjoint icx.ltp.region icx.frp.allRegion ∧
      packedWords (ell + 2) ell w ≤ regW := by
  obtain ⟨-, -, -, h4b_w, h401_e, -, h64b, h64_65, h391_w, -⟩ := bw_bounds hb hw
  have h8e : 8 * ell < b := by omega
  have hpL : packedWords (ell + 2) ell w ≤ 2 ^ 13 := by
    rw [hell, hw]
    decide
  have h8192 : 2 ^ 13 ≤ regW :=
    hreg.symm ▸ Nat.pow_le_pow_right Nat.two_pos (by omega : 13 ≤ b + 100)
  have hrg : ((2 ^ (5 * ell) - 1 + 1) * (1 <<< ell)) / w + 2 ≤ regW :=
    (witness_tree_eq ell).1.symm ▸ (Nat.add_le_add_right (Nat.div_le_self _ _) 2).trans
      (((Nat.add_le_add_left ((by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos
        (by omega : 1 ≤ 6 * ell))) _).trans_eq ((Nat.mul_two _).symm.trans
          (Nat.pow_succ 2 (6 * ell)).symm)).trans
        (hreg.symm ▸ Nat.pow_le_pow_right Nat.two_pos (by omega : 6 * ell + 1 ≤ b + 100)))
  have hmn : (2 ^ (5 * ell) - 1 + 1) * (1 <<< ell) < 2 ^ w :=
    (witness_tree_eq ell).1.symm ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega : 6 * ell < w)
  have hfitL : Fits w ((witnessCtx ell b w powB powBH regW).ltp.frp.base +
      (witnessCtx ell b w powB powBH regW).ltp.offLvl + packedWords (ell + 2) ell w) := by
    refine (?_ : _ ≤ 64 + 18 * regW).trans_lt h18_lt
    clear hell hb hw hreg hrg hmn h64b h64_65
    dsimp only [witnessCtx, witnessFrp, IntraCubbyCtx.ltp]
    omega
  refine ⟨⟨⟨rfl, show 65 ≤ ell by omega, h8e, h4b_w, hfitL⟩,
    witness_coVBA_env hell hb hw hreg h18_lt, rfl,
    hell.symm ▸ (by decide : 65536 * 65 ^ 7 ≤ 2 ^ 59).trans_eq hb.symm,
    (Nat.one_shiftLeft ell).trans_le (hell.symm ▸ h64b.symm.le),
    h64b ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega : 65 < w), hrg,
    ((witness_tree_eq ell).2.trans (witness_tree_eq ell).1.symm).le, hmn, ?_⟩, ?_, hpL.trans h8192⟩
  · clear hell hb hw hreg hrg hmn h64b h64_65
    refine Set.disjoint_left.mpr fun _ ha => not_mem_witnessFrp hp1_lt (Or.inr ⟨?_, ?_⟩) <;>
      simp only [witnessCtx, witnessFrp, FreeTreeParams.treeRegion, Set.mem_Ico] at ha <;> omega
  · clear hell hb hw hreg hrg hmn h64b h64_65
    refine Set.disjoint_left.mpr fun _ ha => not_mem_witnessFrp hp1_lt (Or.inr ⟨?_, ?_⟩) <;>
      simp only [witnessCtx, witnessFrp, LevelTabsParams.region, Set.mem_Ico] at ha <;> omega

/-- Initialized empty kick-tree state satisfying `IntraCubbyPre` and all representation invariants
for `witnessCtx`. -/
theorem witness_empty_state {ell b w powB powBH regW : ℕ} (hell : ell = 65)
    (hb : b = 2 ^ 59) (hw : w = 2 ^ 66) (hpowB : powB = 2 ^ b)
    (hpowBH : powBH = 2 ^ (b / 2)) (hreg : regW = 2 ^ (b + 100)) :
    let icx := witnessCtx ell b w powB powBH regW
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth 2)
    let st := BallsToSlots.KickTree.State.empty P Unit
    ∃ t : Memory.State,
      IntraCubbyPre w icx t ∧ FRTablesRep icx.frp t.mem ∧ LevelTabsRep icx.ltp 2 t.mem ∧
      VarBitArrayRep icx.coVBA (fun _ => MiniArray.init 0) t.mem ∧
      (extractFreeTree icx.ftp t.mem 0).Valid ∧
      (∀ r : Fin P.slotCount,
        (extractFreeTree icx.ftp t.mem 0).isFree r.val = (st.assignment.occupant r).isNone) := by
  let icx := witnessCtx ell b w powB powBH regW
  obtain ⟨-, -, -, -, h401_e, -, -, -, -, -⟩ := bw_bounds hb hw
  obtain ⟨hv, hfr_lt, hp1_lt, h18_lt⟩ := witness_frp_valid hb hw hpowB hpowBH hreg
  obtain ⟨henv, hdisj_ltp, hpL⟩ :=
    witness_env_valid (powBH := powBH) hell hb hw hreg hp1_lt h18_lt
  have hpg : 1 * vbaPageBits ell / w + 2 ≤ regW :=
    (hell.symm ▸ (Nat.add_le_add_right (Nat.div_le_self _ _) 2).trans
      (by decide : 1 * vbaPageBits 65 + 2 ≤ 2 ^ 196)).trans
      (hreg.symm ▸ Nat.pow_le_pow_right Nat.two_pos (by omega : 196 ≤ b + 100))
  clear hell hb hw hpowB hpowBH hreg h401_e
  let fr := icx.frp.offKick + packedWords (powBH * b * b) b w
  obtain ⟨_, t₁, _, _, _, hmod₁, hfr₁, hwf₁, hrep₁⟩ := (framedTriple_initFRTablesGen icx.frp
    ⟨fun _ => 0, fr⟩ ⟨hfr_lt, fun _ => Nat.two_pow_pos _⟩ hv).exists_eq
  have hpre₁ : IntraCubbyPre w icx t₁ := by
    refine ⟨henv, hfr₁ ▸ hv, ?_, ?_⟩ <;>
      dsimp only [icx, witnessCtx, witnessFrp, IntraCubbyCtx.coVBA, fr] at hfr₁ ⊢ <;> omega
  obtain ⟨_, t₂, _, _, _, hmod₂, hlvl₂, hfr₂, _, hrep₂⟩ := (framedTriple_initLevelTabsGen (k := 2)
    ⟨henv.ltpEnv, hfr₁ ▸ hv, hpre₁.haL⟩ hrep₁ hwf₁ hdisj_ltp).exists_eq
  have hz : ∀ {a}, a < 64 + regW ∨ (64 + 3 * regW ≤ a ∧ a < 64 + 18 * regW) → t₂.mem a = 0 := by
    intro a ha
    have ha_ltp : a ∉ icx.ltp.region := by
      simp only [icx, witnessCtx, witnessFrp, LevelTabsParams.region, Set.mem_Ico]
      rcases ha with h | h <;> omega
    have ha_fr := not_mem_witnessFrp (powBH := powBH) hp1_lt (ha.imp id fun h => ⟨by omega, h.2⟩)
    have hlt : a < t₁.frontier := by
      rw [hfr₁]
      dsimp only [icx, witnessCtx, witnessFrp, fr]
      rcases ha with h | h <;> omega
    exact (hmod₂.mem_eq_of_not_mem hlt ha_ltp).trans
      (hmod₁.mem_eq_of_not_mem (hfr₁ ▸ hlt) ha_fr)
  have hpre₂ : IntraCubbyPre w icx t₂ := hpre₁.of_frontier_le hfr₂.ge
  have hco_vba : VarBitArrayRep icx.coVBA (fun _ => MiniArray.init 0) t₂.mem := by
    refine vbaRep_of_zero henv.coEnv ⟨hz (Or.inl ?_), hz (Or.inl ?_)⟩ fun a ha => hz (Or.inr ?_)
    · exact show 0 + 16 + 2 * 0 < 64 + regW by omega
    · exact show 0 + 16 + 2 * 0 + 1 < 64 + regW by omega
    · dsimp only [icx, witnessCtx, witnessFrp, IntraCubbyCtx.coVBA] at ha
      omega
  have htree0 : (0 + 1) * (1 <<< ell) ^ 6 ≤ (2 ^ (5 * ell) - 1 + 1) * (1 <<< ell) :=
    ((witness_tree_eq ell).2.trans (witness_tree_eq ell).1.symm).le
  refine ⟨t₂, hpre₂, hrep₂, hlvl₂, hco_vba,
    (valid_extractFreeTree_of_zero hpre₂.ftp_valid (fun a ha => by
      simp only [icx, witnessCtx, witnessFrp, FreeTreeParams.treeRegion, Set.mem_Ico] at ha
      exact hz (Or.inr ⟨by omega, by omega⟩)) htree0).1, fun r => ?_⟩
  have hrf : r.val < icx.ftp.B ^ 6 :=
    r.isLt.trans_eq ((Nat.one_mul _).symm.trans (witness_tree_eq ell).2).symm
  have hdiv_lt : r.val / w + 2 ≤ regW :=
    (Nat.add_le_add_right (Nat.div_le_div_right (c := w)
      (hrf.le.trans ((Nat.one_mul _).symm.le.trans htree0))) 2).trans hpre₂.ftp_valid.regWords_ge
  have hmem0 : t₂.mem (icx.ftp.frp.base + icx.ftp.offTree + r.val / icx.ftp.frp.w) = 0 := by
    refine hz (Or.inr ?_)
    clear htree0 hrf
    dsimp only [icx, witnessCtx, witnessFrp, IntraCubbyCtx.ftp]
    exact ⟨Nat.le_trans (by omega) (Nat.le_add_right _ _), by omega⟩
  rw [isFree_extractFreeTree hpre₂.ftp_valid.B_pos, decide_eq_true hrf, Bool.true_and, memBit,
    Nat.zero_mul, Nat.zero_add, hmem0, Nat.zero_testBit]
  rfl

/-- Closed non-vacuity check instantiating `IntraCubbyPre`, `cubbyFindKickGenProg`,
`cubbyBinSatGenProg`, and `cubbyGreedyDepthGenProg` over an empty kick tree. -/
theorem intraCubby_empty_witness :
    ∃ (icx : IntraCubbyCtx) (t : Memory.State),
      let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth 2)
      let st := BallsToSlots.KickTree.State.empty P Unit
      IntraCubbyPre icx.frp.w icx t ∧ FRTablesRep icx.frp t.mem ∧
      LevelTabsRep icx.ltp 2 t.mem ∧
      VarBitArrayRep icx.coVBA (fun _ => MiniArray.init 0) t.mem ∧
      Memory.FramedTriple icx.frp.w t
        (cubbyFindKickGenProg ⟨⟨icx, 0, (P.preferredSlot 0).val⟩, 0⟩)
        (42 * icx.nodeChunks + 16) ∅ (fun res s' =>
          s' = t ∧ res = (P.findKick st 0 0).map Fin.val) ∧
      Memory.FramedTriple icx.frp.w t
        (cubbyBinSatGenProg ⟨⟨icx, 0, (P.preferredSlot 0).val⟩, 0⟩)
        (42 * icx.nodeChunks + 16) ∅ (fun res s' =>
          s' = t ∧ res = if P.binSaturated st 0 0 then 1 else 0) ∧
      Memory.FramedTriple icx.frp.w t
        (cubbyGreedyDepthGenProg ⟨icx, 0, (P.preferredSlot 0).val⟩)
        ((42 * icx.nodeChunks + 17) * P.depth + 2) ∅ (fun res s' =>
          s' = t ∧ res = (P.greedyUnsatDepth st 0).val) := by
  let ell := 65
  let b := 2 ^ 59
  let w := 2 ^ 66
  let icx := witnessCtx ell b w (2 ^ b) (2 ^ (b / 2)) (2 ^ (b + 100))
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth 2)
  obtain ⟨t, hpre, hrep, hlvl, hvba, htv, hocc⟩ :=
    witness_empty_state (ell := ell) (b := b) (w := w) (powB := 2 ^ b) (powBH := 2 ^ (b / 2))
      (regW := 2 ^ (b + 100)) rfl rfl rfl rfl rfl rfl
  exact ⟨icx, t, hpre, hrep, hlvl, hvba,
    framedTriple_cubbyFindKickGen hpre hrep hvba hlvl Nat.zero_lt_one
      (FreeDepthZero.empty P Unit) htv hocc (fun _ => rfl) 0 0,
    framedTriple_cubbyBinSatGen hpre hrep hvba hlvl Nat.zero_lt_one
      (FreeDepthZero.empty P Unit) htv hocc (fun _ => rfl) 0 0,
    framedTriple_cubbyGreedyDepthGen hpre hrep hvba hlvl Nat.zero_lt_one
      (FreeDepthZero.empty P Unit) htv hocc (fun _ => rfl) 0⟩

end CslibFrontierTests.DataStructure.WordRAM.IntraCubbyProg

end
