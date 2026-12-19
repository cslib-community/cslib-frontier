/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.DAP.Games
import CslibFrontier.Crypto.Protocols.DAP.Security
import CslibFrontier.Crypto.Protocols.DAP.Spec
import CslibFrontier.Crypto.Protocols.DAP.VIDPF
import CslibFrontier.Crypto.Protocols.DAP.VIDPFPrivacy
import CslibFrontier.Crypto.Protocols.DAP.VIDPFSecurity
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Kernel-Checked Vectors, Defensive Counterexamples, and Non-Vacuity Tests for DAP & Mastic VIDPF

Concrete kernel-checked (`decide`/`rfl`) test suite for
`CslibFrontier.Crypto.Protocols.DAP.{Spec,VIDPF,Games,VIDPFSecurity,VIDPFPrivacy,Security}`:

1. **L1 DAP report framing, HPKE share encryption, and anti-replay vectors:**
   role octets, `"dap-15 input share"` info separation, `ReportExtension`/`ReportMetadata`/
   `InputShareAad` framing and tamper rejection, concrete `ZMod 7` RFC 9180 Base-mode `uploadReport`
   / `openLeaderShare` / `openHelperShare` roundtrip, `BatchSelector`, `acceptReport` replay
   rejection, and `acceptBatch` / `BatchCollectionValid` state transitions.
2. **L1 Mastic VIDPF depth-3 vectors and `Mastic` VDAF correctness/robustness:**
   exact incremental point-function evaluation across all 8 queries and all 3 levels over `ZMod 7`,
   `vidpfVerify` acceptance on honest keys and rejection on tampered CWs, and concrete `ZMod 17`
   `masticVDAF` correctness & `< 1` soundness error (`2 / 16 < 1`).
3. **L2 Defensive counterexamples (all 4 concrete instantiations):**
   batch-overlap recovery & advantage `1`, Sybil replay recovery & advantage `1`, missing-AAD
   splicing attack advantage `1`, and unchecked-VIDPF off-path corruption attack.
4. **L3 Non-vacuity and PPT certificate witnesses:**
   jointly satisfiable concrete instances for `vidpf_treeConsistency_succProbability_le` (including
   a satisfiable inconsistency witness on a colliding hash), `vidpf_word_advantage_eq` (with a
   certified uniformity-preserving `xorNodeHash` and `< 1` regime check), `dap_reportConf_adv_le`
   (with all 6 PPT certificates and `2 * q₁ * γ < 1`), and `dap_prio3_endToEnd_privacy_le` on a
   2-batch disjoint collection with `minBatchSize = 2` over `ZMod 17`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.DAPMastic

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.DAP Cslib.Crypto.Protocols.HPKE Cslib.Crypto.Protocols.VDAF
open Cslib.Crypto.Protocols.MPC Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. L1 DAP Report Framing, HPKE Upload/Open, and Anti-Replay Vectors -/

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def toyKDF : HPKEKDF where
  nH := 2
  extract salt ikm :=
    let acc := (salt ++ ikm).foldl (fun a b => a ^^^ b) (0x5A : Byte)
    [acc, acc + 1]
  expand prk info L :=
    let acc := (prk ++ info).foldl (fun a b => a ^^^ b) (0xA5 : Byte)
    (List.range L).map fun i => acc ^^^ Fin.ofNat (2 ^ 8) i
  extract_length _ _ := rfl
  expand_length _ _ _ := by simp

private def toyTagByte (key aad nonce pt : List Byte) : Byte :=
  (key ++ aad ++ nonce ++ pt).foldl (fun a b => a ^^^ b) (0x3C : Byte)

private def toyByteAEAD :
    NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  encrypt key pt aad nonce :=
    let mask := (List.range pt.length).map fun i =>
      (key.getD (i % key.length) 0) ^^^ (nonce.getD (i % nonce.length) 0)
    let body := List.zipWith (· ^^^ ·) pt mask
    toyTagByte key aad nonce pt :: body
  decrypt key ct aad nonce :=
    match ct with
    | [] => none
    | tag :: body =>
      let mask := (List.range body.length).map fun i =>
        (key.getD (i % key.length) 0) ^^^ (nonce.getD (i % nonce.length) 0)
      let pt := List.zipWith (· ^^^ ·) body mask
      if tag == toyTagByte key aad nonce pt then some pt else none

private def toyDHKEM7 : DHKEMParams 7 (ZMod 7) where
  kemId := 0x0020
  kemId_lt := by decide
  nSecret := 2
  nSecret_lt := by decide
  kdf := toyKDF
  g := 1
  encode x := [⟨x.val, lt_trans x.val_lt (by decide)⟩]
  decode
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  decode_encode x := by
    simp [x.val_lt]
  encodeShared x := [⟨x.val, lt_trans x.val_lt (by decide)⟩]

private def toyHPKESuite : HPKESuiteParams where
  kemId := 0x0020
  kemId_lt := by decide
  kdfId := 0x0001
  kdfId_lt := by decide
  aeadId := 0x0001
  aeadId_lt := by decide
  kdf := toyKDF
  nH_lt := by decide
  nK := 2
  nK_lt := by decide
  nN := 2
  nN_lt := by decide
  aead := toyByteAEAD

private def skL7 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
private def skH7 : (ZMod 7)ˣ := ⟨5, 3, by decide, by decide⟩
private def skEL7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
private def skEH7 : (ZMod 7)ˣ := ⟨6, 6, by decide, by decide⟩

private def sampleMeta1 : ReportMetadata :=
  { reportId := [0x11, 0x22]
    time := 42
    extensions := [⟨0x0001, [0xAA]⟩] }

private def sampleMeta2 : ReportMetadata :=
  { reportId := [0x55, 0x66]
    time := 142
    extensions := [] }

private def sampleTaskId : List Byte := [0xDE, 0xAD]
private def samplePubShare : List Byte := [0x01, 0x02]
private def sampleLeaderPt : List Byte := [0x42, 0x43]
private def sampleHelperPt : List Byte := [0x77, 0x78]

private theorem toyByteAEAD_correct : toyByteAEAD.Correct := by
  intro k m d n
  simp only [toyByteAEAD]
  have hlen : (List.zipWith (· ^^^ ·) m ((List.range m.length).map fun i =>
      k.getD (i % k.length) 0 ^^^ n.getD (i % n.length) 0)).length = m.length := by simp
  have hcancel : List.zipWith (· ^^^ ·)
      (List.zipWith (· ^^^ ·) m ((List.range m.length).map fun i =>
        k.getD (i % k.length) 0 ^^^ n.getD (i % n.length) 0))
      ((List.range m.length).map fun i =>
        k.getD (i % k.length) 0 ^^^ n.getD (i % n.length) 0) = m := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    exact Fin.ext (by simp [Nat.xor_assoc, Nat.xor_self])
  rw [hlen, hcancel]
  simp

private def sampleAad1Bytes : List Byte :=
  [0xDE, 0xAD, 0x11, 0x22, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x2A,
   0x00, 0x01, 0x00, 0x01, 0x00, 0x01, 0xAA, 0x00, 0x00, 0x00, 0x02, 0x01, 0x02]

/-- Kernel-checked DAP role octets, `"dap-15 input share"` HPKE `info` separation, and exact
`ReportExtension` / `ReportMetadata` / `InputShareAad` wire-framing vectors. -/
example :
    Role.collector.toByte = 0x00 ∧
    Role.client.toByte = 0x01 ∧
    Role.leader.toByte = 0x02 ∧
    Role.helper.toByte = 0x03 ∧
    dapInputShareInfo (dapInputShareLabel "dap-15") .client .leader ≠
      dapInputShareInfo (dapInputShareLabel "dap-15") .client .helper ∧
    (InputShareAad.mk sampleTaskId sampleMeta1 samplePubShare).encode ≠
      (InputShareAad.mk sampleTaskId sampleMeta2 samplePubShare).encode ∧
    (InputShareAad.mk sampleTaskId sampleMeta1 samplePubShare).encode = some sampleAad1Bytes := by
  decide

/-- Concrete `ZMod 7` RFC 9180 Base-mode `uploadReport` / `openLeaderShare` / `openHelperShare`
roundtrip witness via `dap_open_upload_correct`. -/
example :
    ∃ report : DAPReport,
      uploadReport toyDHKEM7 toyHPKESuite (dapInputShareLabel "dap-15") sampleTaskId
          0x01 0x02 (toyDHKEM7.pkOfSk skL7) (toyDHKEM7.pkOfSk skH7)
          sampleMeta1 samplePubShare sampleLeaderPt sampleHelperPt skEL7 skEH7 = some report ∧
        openLeaderShare toyDHKEM7 toyHPKESuite (dapInputShareLabel "dap-15") sampleTaskId skL7
          report = some sampleLeaderPt ∧
        openHelperShare toyDHKEM7 toyHPKESuite (dapInputShareLabel "dap-15") sampleTaskId skH7
          report = some sampleHelperPt :=
  dap_open_upload_correct toyDHKEM7 toyHPKESuite (by decide) toyByteAEAD_correct (by decide)
    (dapInputShareLabel "dap-15") sampleTaskId 0x01 0x02 skL7 skH7 skEL7 skEH7
    sampleMeta1 samplePubShare sampleLeaderPt sampleHelperPt (aadBytes := sampleAad1Bytes)
    (by decide)

/-- Kernel-checked `BatchSelector`, anti-replay `acceptReport`, and disjoint `acceptBatch`
transitions under `BatchPolicy.strict 2`. -/
example :
    (BatchSelector.timeInterval 40 50).matches sampleMeta1 = true ∧
    (BatchSelector.timeInterval 40 50).matches sampleMeta2 = false ∧
    (BatchSelector.selected [sampleMeta1.reportId]).matches sampleMeta1 = true ∧
    (BatchSelector.selected [sampleMeta1.reportId]).matches sampleMeta2 = false ∧
    (match AggregatorState.empty.acceptReport (BatchPolicy.strict 2) sampleMeta1.reportId with
      | none => false
      | some st1 =>
        (st1.acceptReport (BatchPolicy.strict 2) sampleMeta1.reportId == none) &&
        (st1.acceptReport (BatchPolicy.strict 2) sampleMeta2.reportId).isSome) = true ∧
    (let b1 : List (List Byte) := [[0x01], [0x02]]
     let b2 : List (List Byte) := [[0x03], [0x04]]
     let bOverlap : List (List Byte) := [[0x02], [0x05]]
     let bDup : List (List Byte) := [[0x06], [0x06]]
     let bSmall : List (List Byte) := [[0x07]]
     match AggregatorState.empty.acceptBatch (BatchPolicy.strict 2) b1 with
     | none => false
     | some st1 =>
       (st1.acceptBatch (BatchPolicy.strict 2) b2).isSome &&
       (st1.acceptBatch (BatchPolicy.strict 2) bOverlap == none) &&
       (st1.acceptBatch (BatchPolicy.strict 2) bDup == none) &&
       (st1.acceptBatch (BatchPolicy.strict 2) bSmall == none)) = true := by
  decide

/-! ### 2. L1 Mastic VIDPF Depth-3 Binary-Tree Vectors and `Mastic` VDAF -/

private def toyVIDPFPRG4 : VIDPFPRG 4 where
  tree :=
    { toFun := fun s =>
        ((![xor (s 0) (s 1), !(s 2), s 3, xor (s 0) true], xor (s 0) (s 3)),
         (![s 2, xor (s 1) (s 3), !(s 0), s 1], xor (s 1) (s 2))) }
  outPad s := ![s 3, !(s 0), xor (s 1) (s 2), s 1]
  proofPad s := ![!(s 1), s 0, s 3, xor (s 2) (s 3)]

private def convZMod7 (s : BitString 4) : ZMod 7 := ((equivFin 4 s).val : ZMod 7)

private def toyNodeHash4 : VIDPFNodeHash 4 4 :=
  fun pref o p =>
    let b := pref.foldl xor false
    fun i => xor (xor (o i) (p i)) (if i.val = 0 then b else false)

private def toyProofHash4 (xs : List (BitString 4)) : BitString 4 :=
  xs.foldl (· + ·) 0

private def vidpfSeed0 : BitString 4 := ![true, false, true, false]
private def vidpfSeed1 : BitString 4 := ![false, true, true, true]
private def vidpfAlpha3 : Fin 3 → Bool := ![true, false, true]
private def vidpfBeta3 : Fin 3 → ZMod 7 := ![2, 4, 6]

private def vidpfKeys3 :
    VIDPFKey 4 3 (ZMod 7) 4 × VIDPFKey 4 3 (ZMod 7) 4 :=
  vidpfGenOfSeeds toyVIDPFPRG4 convZMod7 toyNodeHash4 vidpfSeed0 vidpfSeed1 vidpfAlpha3 vidpfBeta3

private def vidpfQueries3 : List (VIDPFQuery 3) :=
  [⟨0, ![true, false, true]⟩, ⟨1, ![true, false, true]⟩, ⟨2, ![true, false, true]⟩,
   ⟨0, ![false, false, false]⟩, ⟨1, ![true, true, false]⟩, ⟨2, ![true, false, false]⟩]

private def tamperLevel0SeedCW (δ : BitString 4)
    (k : VIDPFKey 4 3 (ZMod 7) 4) : VIDPFKey 4 3 (ZMod 7) 4 :=
  { k with
    pub :=
      ⟨fun i =>
        if i = 0 then
          { k.pub.levels 0 with
            dpfCW := { (k.pub.levels 0).dpfCW with
              seedCW := (k.pub.levels 0).dpfCW.seedCW + δ } }
        else k.pub.levels i⟩ }

/-- Kernel-checked depth-3 Mastic VIDPF vector: exact incremental point-function evaluation over
all `8 × 3 = 24` `(x, level)` pairs, `H_proof` acceptance on honest keys, and rejection on a
tampered `seedCW`. -/
example :
    (∀ (x : Fin 3 → Bool) (k : Fin 3),
      vidpfEvalLevel toyVIDPFPRG4 convZMod7 false vidpfKeys3.1 x k +
      vidpfEvalLevel toyVIDPFPRG4 convZMod7 true vidpfKeys3.2 x k =
        if vidpfPrefixBits x k = vidpfPrefixBits vidpfAlpha3 k then vidpfBeta3 k else 0) ∧
    vidpfVerify toyVIDPFPRG4 toyNodeHash4 toyProofHash4 vidpfKeys3.1 vidpfKeys3.2 vidpfQueries3 =
      true ∧
    vidpfVerify toyVIDPFPRG4 toyNodeHash4 toyProofHash4 vidpfKeys3.1
      (tamperLevel0SeedCW ![true, false, false, false] vidpfKeys3.2) vidpfQueries3 = false := by
  decide

private def countPts17 : Fin 2 → ZMod 17 := Fin.cases 0 (fun _ => 1)

private def countFLP17 : FLP (ZMod 17) 1 1 where
  circuit := prio3CountCircuit (ZMod 17)
  pts := countPts17
  pts_injective := by decide

private def convVec17 (s : BitString 4) : Fin 1 → ZMod 17 :=
  fun _ => ((equivFin 4 s).val : ZMod 17)

/-- Concrete `ZMod 17` `Mastic` (`VIDPF + FLP`) VDAF witness: valid/invalid inputs both exist,
`flp.soundnessError = 2 / 16 < 1`, and both `mastic_correct` and `mastic_robustness_le` hold. -/
example :
    let v := masticVDAF (n := 3) toyVIDPFPRG4 convVec17 toyNodeHash4 toyProofHash4 countFLP17
    countFLP17.circuit.Valid (fun _ => (1 : ZMod 17)) ∧
    ¬ countFLP17.circuit.Valid (fun _ => (2 : ZMod 17)) ∧
    (countFLP17.soundnessError : ℝ) < 1 ∧
    v.IsCorrect (fun _ m => countFLP17.circuit.Valid m.weight) masticAggFn ∧
    v.IsRobust (masticValidReport countFLP17) countFLP17.soundnessError := by
  have hV : countFLP17.circuit.Valid (fun _ => (1 : ZMod 17)) :=
    (prio3CountCircuit_valid_iff _).mpr (Or.inr rfl)
  have hI : ¬ countFLP17.circuit.Valid (fun _ => (2 : ZMod 17)) := by
    dsimp only [countFLP17]; rw [prio3CountCircuit_valid_iff]; decide
  have hlt : (countFLP17.soundnessError : ℝ) < 1 := by
    rw [FLP.coe_soundnessError, ZMod.card 17]; norm_num
  exact ⟨hV, hI, hlt,
    mastic_correct toyVIDPFPRG4 convVec17 toyNodeHash4 toyProofHash4 countFLP17,
    mastic_robustness_le toyVIDPFPRG4 convVec17 toyNodeHash4 toyProofHash4 countFLP17⟩

/-! ### 3. L2 Concrete Instantiations of All 4 Defensive Counterexamples -/

private def bgBatch3 : List (DAPClientInput (ZMod 7)) :=
  [⟨⟨[0x01], 10, []⟩, 1⟩, ⟨⟨[0x02], 11, []⟩, 3⟩, ⟨⟨[0x03], 12, []⟩, 4⟩]

private def targetMeta0 : ReportMetadata := ⟨[0x99], 13, []⟩

/-- Concrete instantiation of the batch-overlap and Sybil-replay counterexamples over `ZMod 7` with
`minBatchSize = 3`, showing exact secret-input recovery and distinguishing advantage `1`. -/
example :
    dapIdealBatchAgg (⟨targetMeta0, (5 : ZMod 7)⟩ :: bgBatch3) - dapIdealBatchAgg bgBatch3 = 5 ∧
    (let b₁Ids := bgBatch3.map (fun r => r.metadata.reportId)
     let b₂Ids := targetMeta0.reportId :: b₁Ids
     3 ≤ b₁Ids.length ∧ b₁Ids.Nodup ∧ 3 ≤ b₂Ids.length ∧ b₂Ids.Nodup ∧
     ∃ D : ZMod 7 × ZMod 7 → ProbComp Bool,
       Game.advantage
         (ProbComp.eval (uncheckedBatchOverlapView targetMeta0 (2 : ZMod 7) bgBatch3 >>= D))
         (ProbComp.eval (uncheckedBatchOverlapView targetMeta0 (5 : ZMod 7) bgBatch3 >>= D)) = 1) ∧
    dapIdealBatchAgg (List.replicate 3 (⟨targetMeta0, (5 : ZMod 7)⟩ : DAPClientInput (ZMod 7))) =
      3 • (5 : ZMod 7) ∧
    ∃ D : ZMod 7 → ProbComp Bool,
      Game.advantage
        (ProbComp.eval (uncheckedSybilReplayView 3 targetMeta0 (2 : ZMod 7) >>= D))
        (ProbComp.eval (uncheckedSybilReplayView 3 targetMeta0 (5 : ZMod 7) >>= D)) = 1 := by
  refine ⟨uncheckedDAP_batchOverlap_recovers_secret_input ⟨targetMeta0, 5⟩ bgBatch3,
    uncheckedDAP_batchOverlap_advantage_one 3 bgBatch3 targetMeta0 (by decide) (by decide)
      (by decide) (by decide),
    uncheckedDAP_sybilReplay_recovers_secret_input 3 ⟨targetMeta0, 5⟩,
    (uncheckedDAP_sybilReplay_advantage_one 3 targetMeta0 (m₀ := (2 : ZMod 7))
      (m₁ := (5 : ZMod 7)) (by decide)).2⟩

/-- Concrete instantiation of the unchecked-VIDPF off-path corruption counterexample: modifying
Server 1's level-0 `seedCW` by `δ = ![true, false, false, false]` causes an off-path query
`x = ![false, false, false]` (`x 0 ≠ α 0`) to evaluate to a nonzero additive sum. -/
example :
    let δ : BitString 4 := ![true, false, false, false]
    let xOff : Fin 3 → Bool := ![false, false, false]
    let k₁Bad := tamperLevel0SeedCW δ vidpfKeys3.2
    vidpfEvalLevel toyVIDPFPRG4 convZMod7 false vidpfKeys3.1 xOff 0 +
      vidpfEvalLevel toyVIDPFPRG4 convZMod7 true k₁Bad xOff 0 ≠ 0 :=
  uncheckedVIDPF_offPath_corruption_attack toyVIDPFPRG4 convZMod7 toyNodeHash4
    vidpfSeed0 vidpfSeed1 vidpfAlpha3 ![false, false, false] vidpfBeta3 (by decide)
    ![true, false, false, false] (by decide)

/-! ### 4. L3 Non-Vacuity Witnesses (VIDPF Consistency, VIDPF Privacy, DAP HPKE + Prio3) -/

private def constWordGen (w : List Bool) : List Bool :=
  List.replicate (4 * w.length + 2) false

private theorem constWordGen_len (w : List Bool) :
    (constWordGen w).length = 4 * w.length + 2 := by
  simp [constWordGen]

private theorem constWordGen_polyTime :
    ComputableInPolyTime constWordGen encBits encBits := by
  unfold constWordGen
  polytime

private def xorNodeHash (_pref o p : List Bool) : List Bool :=
  List.zipWith xor o p

private theorem xorNodeHash_len (κ : ℕ) (pref o p : List Bool)
    (ho : o.length = κ) (hp : p.length = κ) : (xorNodeHash pref o p).length = κ := by
  simp [xorNodeHash, ho, hp]

private theorem xorNodeHash_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      xorNodeHash p.1 p.2.1 p.2.2) (encProd encBits (encProd encBits encBits)) encBits := by
  unfold xorNodeHash
  polytime

private theorem xorNodeHash_unif (κ : ℕ) (pref : List Bool) (o : BitString κ) :
    (PMF.uniformOfFintype (BitString κ)).map (wordVIDPFNodeHash xorNodeHash κ pref o) =
      PMF.uniformOfFintype (BitString κ) := by
  have hfun : wordVIDPFNodeHash xorNodeHash κ pref o = fun p : BitString κ => o + p := by
    funext p i
    simp only [wordVIDPFNodeHash, xorNodeHash, BitString.ofList]
    have hi : i.val < (List.zipWith xor (List.ofFn o) (List.ofFn p)).length := by
      simp [i.isLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.getElem_zipWith]
    simp only [List.getElem_ofFn]
    rfl
  rw [hfun]
  ext y
  rw [PMF.map_apply]
  rw [tsum_eq_single (o + y)]
  · have hcancel : o + (o + y) = y := by rw [← add_assoc, BitString.add_self, zero_add]
    simp [hcancel]
  · intro p hp
    have hne : y ≠ o + p := by
      intro h
      apply hp
      calc p = o + (o + p) := by rw [← add_assoc, BitString.add_self, zero_add]
        _ = o + y := by rw [← h]
    simp [hne]

private def headWordGen (w : List Bool) : List Bool :=
  List.replicate (4 * w.length + 2) (w.headD false)

private theorem headWordGen_polyTime :
    ComputableInPolyTime headWordGen encBits encBits := by
  unfold headWordGen
  polytime

/-- Concrete colliding hash pair witnessing that `vidpfWordTreeInconsistent` is satisfiable
(non-vacuity of the tree-consistency game predicate) alongside certified PPT collision reductions
for `vidpf_treeConsistency_succProbability_le`. -/
example :
    let hConst : List Bool → List Bool → List Bool := fun _ _ => [false]
    let sub : VIDPFWordSubmission :=
      { seed₀ := [false]
        seed₁ := [true]
        levels := [⟨[false], true, false, [false], [false]⟩]
        queries := [⟨1, [false]⟩] }
    vidpfWordTreeInconsistent headWordGen hConst hConst 1 [false] [false] 1 sub = true ∧
    (let A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission :=
       fun n kP kN => pure
         { seed₀ := List.replicate n (kP.headD false)
           seed₁ := List.replicate n (kN.headD true)
           levels := []
           queries := [] }
     IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
       (fun p => vidpfProofHashCollisionRed headWordGen hConst id A p.1 p.2) ∧
     IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
       (fun p => vidpfNodeHashCollisionRed headWordGen id A p.1 p.2) ∧
     ∀ n,
       Game.succProbability (vidpfTreeConsistencyGame headWordGen hConst hConst id (fun _ => 1)
           A n) ≤
         Game.succProbability (ProbComp.eval (collisionGame hConst (fun _ _ => true)
           (vidpfProofHashCollisionRed headWordGen hConst id A) n)) +
         Game.succProbability (ProbComp.eval (collisionGame hConst (fun _ _ => true)
           (vidpfNodeHashCollisionRed headWordGen id A) n))) := by
  let hConst : List Bool → List Bool → List Bool := fun _ _ => [false]
  let A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission :=
    fun n kP kN => pure
      { seed₀ := List.replicate n (kP.headD false)
        seed₁ := List.replicate n (kN.headD true)
        levels := []
        queries := [] }
  have hH : ComputableInPolyTime (fun p : List Bool × List Bool => hConst p.1 p.2)
      (encProd encBits encBits) encBits := by
    dsimp only [hConst]; polytime
  have hA : IsPPTOn (encProd encUnary (encProd encBits encBits)) encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2) := by
    dsimp only [A]; realize_ppt
  refine ⟨by decide,
    isPPT_vidpfProofHashCollisionRed headWordGen_polyTime hH ComputableInPolyTime.id' hA,
    isPPT_vidpfNodeHashCollisionRed headWordGen_polyTime ComputableInPolyTime.id' hA,
    fun n => vidpf_treeConsistency_succProbability_le headWordGen hConst hConst id (fun _ => 1)
      A n (fun _ _ => rfl)⟩

/-- Non-vacuity witness for `vidpf_word_advantage_eq`, `isPPT_vidpfWordPRGReduction`, and the
`< 1` hybrid-loss regime (`dyadicSize (depth 4 + 1) * (1 / 64) < 1`), using an input-reading
PPT distinguisher `D` and the uniformity-preserving `xorNodeHash`. -/
example :
    let depth : ℕ → ℕ := fun _ => 3
    let α : ℕ → List Bool := fun _ => [true, false, true]
    let βFlat : ℕ → List Bool := fun κ => List.replicate (3 * κ) true
    let D : Distinguisher := fun _ w => pure (w.headD false)
    (dyadicSize (depth 4 + 1) : ℝ≥0) * (1 / 64) < 1 ∧
    IsPPT encBool (vidpfWordPRGReduction constWordGen xorNodeHash false depth α βFlat D) ∧
    Game.advantage
        (distinguishingGame (ProbComp.eval (vidpfKeyWord constWordGen xorNodeHash false α βFlat 4))
          (D 4))
        (distinguishingGame (BitString.uniformList (4 + depth 4 * (3 * 4 + 2))) (D 4)) =
      dyadicSize (depth 4 + 1) *
        Game.advantage
          (distinguishingGame (generatorEnsemble constWordGen 4)
            (vidpfWordPRGReduction constWordGen xorNodeHash false depth α βFlat D 4))
          (distinguishingGame (BitString.uniformList (4 * 4 + 2))
            (vidpfWordPRGReduction constWordGen xorNodeHash false depth α βFlat D 4)) := by
  let depth : ℕ → ℕ := fun _ => 3
  let α : ℕ → List Bool := fun _ => [true, false, true]
  let βFlat : ℕ → List Bool := fun κ => List.replicate (3 * κ) true
  let D : Distinguisher := fun _ w => pure (w.headD false)
  have hdy : dyadicSize 4 = 8 := by decide
  have hlt : (dyadicSize (depth 4 + 1) : ℝ≥0) * (1 / 64) < 1 := by
    dsimp only [depth]; rw [hdy]; norm_num
  have hD : IsPPT encBool D := by dsimp only [D]; realize_ppt
  have hdepth : ComputableInPolyTime depth encUnary encUnary := by dsimp only [depth]; polytime
  have hα : ComputableInPolyTime α encUnary encBits := by dsimp only [α]; polytime
  have hβ : ComputableInPolyTime βFlat encUnary encBits := by dsimp only [βFlat]; polytime
  exact ⟨hlt,
    isPPT_vidpfWordPRGReduction false constWordGen_polyTime xorNodeHash_polyTime
      hdepth hα hβ hD,
    vidpf_word_advantage_eq constWordGen constWordGen_len xorNodeHash xorNodeHash_len
      xorNodeHash_unif false depth α βFlat D 4 rfl (by simp [βFlat, depth])⟩

/-! ### 5. Non-Vacuity for DAP Report Confidentiality, Missing-AAD Splicing, and End-to-End -/

private noncomputable def toyWordKEM : KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := do
    let k ← BitString.sampleList 4
    pure (k, k)
  encaps _ := do
    let c ← BitString.sampleList 4
    pure (c, c)
  decaps _ c := some (c.take 4)

private theorem toyWordKEM_correct : toyWordKEM.Correct := by
  intro keys _ encOut henc
  simp only [toyWordKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff, BitString.eval_sampleList, BitString.uniformList,
    PMF.mem_support_map_iff] at henc
  rcases henc with ⟨c, ⟨v, _, rfl⟩, rfl⟩
  simp [toyWordKEM]

private def toyWordKs (ss info : List Bool) : List Bool × List Bool :=
  (ss.take 4, info.take 4)

private def toyWordAEAD :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k pt _aad _n := List.zipWith xor pt (List.replicate pt.length (k.headD false))
  decrypt k ct _aad _n := some (List.zipWith xor ct (List.replicate ct.length (k.headD false)))

private theorem toyWordAEAD_correct : toyWordAEAD.Correct := by
  intro k m aad n
  simp only [toyWordAEAD, Option.some.injEq]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_zipWith, List.getElem_replicate]
  cases m[i] <;> cases k.headD false <;> rfl

private theorem toyWordKEM_encGuess :
    ∀ keys ∈ (ProbComp.eval toyWordKEM.keyGen).support, ∀ c,
      Pr[(fun p => decide (p.1 = c)) <$> toyWordKEM.encaps keys.1] ≤ ((1 / 16 : ℝ≥0) : ℝ) := by
  intro keys _ c
  have heval' : ProbComp.eval ((fun p => decide (p.1 = c)) <$> toyWordKEM.encaps keys.1) =
      (BitString.uniformList 4).map (fun x => decide (x = c)) := by
    simp [toyWordKEM, pmf_norm, BitString.eval_sampleList]
  have hunif : BitString.uniformList 4 c ≤ (16 : ENNReal)⁻¹ := by
    rw [BitString.uniformList, PMF.map_apply]
    by_cases hc : c.length = 4
    · rw [tsum_eq_single (BitString.ofList 4 c)]
      · have hof : List.ofFn (BitString.ofList 4 c) = c := BitString.ofFn_ofList hc
        simp only [hof, ↓reduceIte, PMF.uniformOfFintype_apply]
        have hcard : (Fintype.card (BitString 4) : ENNReal) = 16 := by
          simp [BitString, Fintype.card_pi]
        rw [hcard]
      · intro x hx
        have hne : c ≠ List.ofFn x := by
          intro h; apply hx; subst h; exact (BitString.ofList_ofFn x).symm
        simp only [hne, ↓reduceIte]
    · rw [tsum_congr (g := fun _ => (0 : ENNReal)) fun x => by
          have hne : c ≠ List.ofFn x := fun h => hc (by rw [h, List.length_ofFn])
          simp only [hne, ↓reduceIte],
        tsum_zero]
      exact bot_le
  have hle : ((BitString.uniformList 4).map fun x => decide (x = c)) true ≤ (16 : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single c]
    · simpa using hunif
    · intro x hx
      rw [decide_eq_false hx]
      simp only [Bool.true_eq_false, ↓reduceIte]
  have htop : ((16 : ENNReal)⁻¹) ≠ ⊤ := by simp
  change ((ProbComp.eval ((fun p => decide (p.1 = c)) <$>
      toyWordKEM.encaps keys.1)) true).toReal ≤ _
  rw [heval']
  calc (((BitString.uniformList 4).map fun x => decide (x = c)) true).toReal
      ≤ ((16 : ENNReal)⁻¹).toReal := ENNReal.toReal_mono htop hle
    _ = ((1 / 16 : ℝ≥0) : ℝ) := by norm_num

private noncomputable def toySampleSS : ProbComp (List Bool) :=
  BitString.sampleList 4

private noncomputable def toySampleKN : ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList 4
  let n ← BitString.sampleList 4
  pure (k, n)

private def toyValid (a b : List Bool) : Bool :=
  decide (a.length = b.length)

private def toy1QueryDAPAdv : DAPReportConfAdv where
  choose pk := do
    let _ ← List.take 8 <$>
      ProbOracleComp.query ((), encDAPReportQuery ⟨pk, [], [false], [], [true]⟩)
    pure ⟨[false], [true], [], [false], [], pk⟩
  guess _ _ ctStar := pure (ctStar.headD false)

private theorem toy1QueryDAPAdv_q1 : ∀ pk, (toy1QueryDAPAdv.choose pk).IsQueryBounded 1 := by
  intro pk
  simpa only [toy1QueryDAPAdv, map_eq_bind_pure_comp, Function.comp_def, Nat.add_zero] using
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).bind fun _ => .pure _ 0

private theorem toyWordKEM_keyGen_ppt :
    IsPPTOn encUnit (encProd encBits encBits) (fun _ => toyWordKEM.keyGen) := by
  dsimp only [toyWordKEM]; realize_ppt

private theorem toyWordKEM_encaps_ppt :
    IsPPTOn encBits (encProd encBits encBits) toyWordKEM.encaps := by
  dsimp only [toyWordKEM]; realize_ppt

private theorem toyWordKEM_decaps_pt :
    ComputableInPolyTime (fun p : List Bool × List Bool => toyWordKEM.decaps p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits) := by
  dsimp only [toyWordKEM]; polytime

private theorem toyWordKs_pt :
    ComputableInPolyTime (fun p : List Bool × List Bool => toyWordKs p.1 p.2)
      (encProd encBits encBits) (encProd encBits encBits) := by
  dsimp only [toyWordKs]; polytime

private theorem toyWordAEAD_enc_pt :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        toyWordAEAD.encrypt p.1.1.1 p.1.1.2 p.1.2 p.2) encAEADInputBits encBits := by
  dsimp only [toyWordAEAD]; polytime

private theorem toyWordAEAD_dec_pt :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        toyWordAEAD.decrypt p.1.1.1 p.1.1.2 p.1.2 p.2)
      encAEADInputBits (encSilentOption encBits) := by
  dsimp only [toyWordAEAD]; polytime

private theorem toyValid_pt :
    ComputableInPolyTime (fun p : List Bool × List Bool => toyValid p.1 p.2)
      (encProd encBits encBits) encBool := by
  dsimp only [toyValid]; polytime

private theorem toySampleKN_ppt :
    IsPPTOn encUnit (encProd encBits encBits) (fun _ => toySampleKN) := by
  dsimp only [toySampleKN]; realize_ppt

private theorem toy1QueryDAPAdv_choose_ppt :
    IsOraclePPTOn encBits encDAPReportChoice toy1QueryDAPAdv.choose := by
  dsimp only [toy1QueryDAPAdv]; realize_ppt

private theorem toy1QueryDAPAdv_guess_ppt :
    IsOraclePPTOn encTripleBits encBool (fun p => toy1QueryDAPAdv.guess p.1 p.2.1 p.2.2) := by
  dsimp only [toy1QueryDAPAdv]; realize_ppt

private theorem toyWord_bounds :
    (∀ sk c ss, toyWordKEM.decaps sk c = some ss → ss.length ≤ 4) ∧
    (∀ ss info, (encProd encBits encBits (toyWordKs ss info)).length ≤ 16) ∧
    (∀ kn ∈ (ProbComp.eval toySampleKN).support, (encProd encBits encBits kn).length ≤ 16) ∧
    (∀ k ct aad n m, toyWordAEAD.decrypt k ct aad n = some m → m.length ≤ ct.length + 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ c ss h; simp only [toyWordKEM, Option.some.injEq] at h; subst h; simp
  · intro ss info
    have h1 : (ss.take 4).length ≤ 4 := by simp
    have h2 : (info.take 4).length ≤ 4 := by simp
    simp only [toyWordKs, encProd_apply, encBits_apply, List.length_append,
      Cslib.Encoding.length_delimit]
    omega
  · intro kn hkn
    simp only [toySampleKN, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff, BitString.eval_sampleList, BitString.uniformList,
      PMF.mem_support_map_iff] at hkn
    rcases hkn with ⟨k, ⟨vk, _, rfl⟩, n, ⟨vn, _, rfl⟩, rfl⟩
    simp only [encProd_apply, encBits_apply, List.length_append, Cslib.Encoding.length_delimit,
      List.length_ofFn]
    omega
  · intro k ct aad n m h; simp only [toyWordAEAD, Option.some.injEq] at h; subst h; simp

/-- Non-vacuity witness for the missing-AAD splicing counterexample
(`uncheckedDAP_missingAAD_splicing_attack`) and ALL 6 report-confidentiality PPT certificates
(`dapToHpkeBaseAdv`, `dapKemRed`, `dapKdfRed`, `dapAeadRed`). -/
example :
    (2 * (1 : ℝ≥0) * (1 / 16) < 1) ∧
    (∃ A : DAPReportConfAdv,
      Experiment.advantage
        (uncheckedNoAadReportConfExperiment toyWordKEM toyWordKs toyWordAEAD [] .helper toyValid A
          false)
        (uncheckedNoAadReportConfExperiment toyWordKEM toyWordKs toyWordAEAD [] .helper toyValid A
          true) = 1) ∧
    IsOraclePPTOn encKEMChallengeBits encBool
      (dapKemRed toyWordKs toyWordAEAD [] .helper toyValid 4 0 toy1QueryDAPAdv) ∧
    IsOraclePPTOn encUnit encBool
      (fun _ =>
        dapKdfRed toyWordKEM toyWordKs toyWordAEAD [] .helper toyValid 16 0 toy1QueryDAPAdv) ∧
    IsPPTOn encUnit encAEADChoice
      (fun _ => (dapAeadRed toyWordKEM toyWordKs toySampleKN toyWordAEAD [] .helper 0
        toy1QueryDAPAdv).choose) ∧
    IsOraclePPTOn (encProd encBits encBits) encBool
      (fun p => (dapAeadRed toyWordKEM toyWordKs toySampleKN toyWordAEAD [] .helper 0
        toy1QueryDAPAdv).guess p.1 p.2) :=
  ⟨by norm_num,
    uncheckedDAP_missingAAD_splicing_attack toyWordKEM toyWordKEM_correct toyWordKs toyWordAEAD
      toyWordAEAD_correct [] .helper toyValid (s₀ := [false]) (s₁ := [true]) rfl (by decide),
    isOraclePPTOn_dapKemRed toyWordKs toyWordAEAD [] .helper toyValid 4 0 toy1QueryDAPAdv
      toyWordKs_pt toyWordAEAD_enc_pt toyWordAEAD_dec_pt toyValid_pt
      toy1QueryDAPAdv_choose_ppt toy1QueryDAPAdv_guess_ppt,
    isOraclePPTOn_dapKdfRed toyWordKEM toyWordKs toyWordAEAD [] .helper toyValid 16 0
      toy1QueryDAPAdv toyWordKEM_keyGen_ppt toyWordKEM_encaps_ppt toyWordKEM_decaps_pt
      toyWordKs_pt toyWordAEAD_enc_pt toyWordAEAD_dec_pt toyValid_pt
      toy1QueryDAPAdv_choose_ppt toy1QueryDAPAdv_guess_ppt,
    isPPTOn_dapAeadRed_choose toyWordKEM toyWordKs toySampleKN toyWordAEAD [] .helper 0
      toy1QueryDAPAdv toyWordKEM_keyGen_ppt toyWordKEM_encaps_ppt toyWordKEM_decaps_pt
      toyWordKs_pt toyWordAEAD_dec_pt toy1QueryDAPAdv_choose_ppt,
    isOraclePPTOn_dapAeadRed_guess toyWordKEM toyWordKs toySampleKN toyWordAEAD [] .helper
      (knCap := 16) 0 toy1QueryDAPAdv toyWordKEM_decaps_pt toyWordKs_pt toySampleKN_ppt
      toyWord_bounds.2.2.1 toyWordAEAD_dec_pt toy1QueryDAPAdv_guess_ppt⟩

/-- Non-vacuity witness for concrete DAP report confidentiality (`dap_reportConf_adv_le`) with
concrete non-trivial `q₁ = 1`, `γ = 1 / 16` (`2 * q₁ * γ < 1`). -/
example :
    Experiment.advantage
        (dapReportConfExperiment toyWordKEM toyWordKs toyWordAEAD [] .helper toyValid
          toy1QueryDAPAdv false)
        (dapReportConfExperiment toyWordKEM toyWordKs toyWordAEAD [] .helper toyValid
          toy1QueryDAPAdv true) ≤
      2 * Experiment.advantage
          (kemIndCcaExperiment toyWordKEM toySampleSS
            (dapKemRed toyWordKs toyWordAEAD [] .helper toyValid 4 0 toy1QueryDAPAdv) false)
          (kemIndCcaExperiment toyWordKEM toySampleSS
            (dapKemRed toyWordKs toyWordAEAD [] .helper toyValid 4 0 toy1QueryDAPAdv) true) +
        2 * ((1 : ℕ) : ℝ≥0) * (1 / 16) +
        2 * Experiment.advantage
          (kdfPrfExperiment toyWordKs toySampleSS toySampleKN
            (dapKdfRed toyWordKEM toyWordKs toyWordAEAD [] .helper toyValid 16 0 toy1QueryDAPAdv)
            false)
          (kdfPrfExperiment toyWordKs toySampleSS toySampleKN
            (dapKdfRed toyWordKEM toyWordKs toyWordAEAD [] .helper toyValid 16 0 toy1QueryDAPAdv)
            true) +
        Experiment.advantage
          (aeadIndCcaExperiment toyWordAEAD toySampleKN toyValid
            (dapAeadRed toyWordKEM toyWordKs toySampleKN toyWordAEAD [] .helper 0 toy1QueryDAPAdv)
            false)
          (aeadIndCcaExperiment toyWordAEAD toySampleKN toyValid
            (dapAeadRed toyWordKEM toyWordKs toySampleKN toyWordAEAD [] .helper 0 toy1QueryDAPAdv)
            true) :=
  dap_reportConf_adv_le toyWordKEM toyWordKEM_correct toySampleSS toySampleKN toyWordKs
    toyWordAEAD [] .helper toyValid toy1QueryDAPAdv (q₁ := 1) (ssLen := 4) (knCap := 16)
    (pad := 0) (γ := 1 / 16) toy1QueryDAPAdv_q1 toyWordKEM_encGuess
    toyWord_bounds.1 toyWord_bounds.2.1 toyWord_bounds.2.2.1 toyWord_bounds.2.2.2

private def evalZero17 : (Fin 1 → ZMod 17) →+ ZMod 17 where
  toFun x := x 0
  map_zero' := rfl
  map_add' _ _ := rfl

private def sampleDisjointBatchPlan :
    List (Unit × List (DAPBatchReport (Fin 1 → ZMod 17) Unit)) :=
  [((), [⟨[0x01], 100, [false], fun _ => 1, ()⟩, ⟨[0x02], 101, [true], fun _ => 0, ()⟩]),
   ((), [⟨[0x03], 200, [false, false], fun _ => 1, ()⟩,
         ⟨[0x04], 201, [true, true], fun _ => 1, ()⟩])]

private def toyEncodeShare (sh : Prio3InputShare (ZMod 17) 1 1) : List Bool :=
  [(sh.measurementShare 0 == 0)]

private def toyMultiReportD :
    (List Bool × List Bool × List (List Bool × List Bool)) → ProbComp Bool :=
  fun v => pure (v.1.headD false)

private def toySampleTr : ProbComp (List Bool × List DAPEncryptedPayload) :=
  pure ([true], [⟨[false], [true], [], [false]⟩])

/-- End-to-end non-vacuity witness for `dap_prio3_endToEnd_privacy_le`,
`dap_batchCollectionValid_no_cross_batch_overlap`, and the 0-query PPT certificates
`isOraclePPTOn_dapMultiReportHpkeRed_{choose,guess}` on a valid disjoint 2-batch `Prio3` collection
with `minBatchSize = 2` over `ZMod 17`, corrupt Leader `I = {0}`, and honest Helper `j₀ = 1`. -/
example :
    IsOraclePPTOn encBits encDAPReportChoice
      (dapMultiReportHpkeRed toyWordKEM toyWordKs toyWordAEAD [] .helper [false] toySampleTr 0
        toyMultiReportD).choose ∧
    IsOraclePPTOn encTripleBits encBool
      (fun p => (dapMultiReportHpkeRed toyWordKEM toyWordKs toyWordAEAD [] .helper [false]
        toySampleTr 0 toyMultiReportD).guess p.1 p.2.1 p.2.2) ∧
    ((∀ bp ∈ sampleDisjointBatchPlan,
        2 ≤ bp.2.length ∧ (bp.2.map DAPBatchReport.reportId).Nodup) ∧
      (∀ (i j : ℕ) (hi : i < sampleDisjointBatchPlan.length)
        (hj : j < sampleDisjointBatchPlan.length), i ≠ j →
        ∀ r₁ ∈ sampleDisjointBatchPlan[i].2, ∀ r₂ ∈ sampleDisjointBatchPlan[j].2,
          r₁.reportId ≠ r₂.reportId)) ∧
    ∃ sim : Unit → List Unit → ZMod 17 →
        ProbComp (VDAF.BatchCoalitionView countFLP17.Challenge Unit
          (Prio3InputShare (ZMod 17) 1 1) (FLPVerifierMsg (ZMod 17)) (FLPVerifierMsg (ZMod 17))
          (ZMod 17) 2 ({0} : Finset (Fin 2))),
      let realTr := dapRealMultiBatchTranscript (prio3VDAF countFLP17 evalZero17 2)
        ({0} : Finset (Fin 2)) (1 : Fin 2) [false] (fun _ => []) toyEncodeShare (fun _ => [])
        sampleDisjointBatchPlan
      let idealTr := dapIdealMultiBatchTranscript ({0} : Finset (Fin 2))
        (fun _ ms => (ms.map evalZero17).sum) sim [false] (fun _ => []) [false] (fun _ => [])
        sampleDisjointBatchPlan
      Game.advantage
          (ProbComp.eval (dapMultiReportView toyWordKEM toyWordKs toyWordAEAD []
            (Role.ofAggIndex (1 : Fin 2)) realTr >>= toyMultiReportD))
          (ProbComp.eval (dapMultiReportDummyView toyWordKEM toyWordKs toyWordAEAD []
            (Role.ofAggIndex (1 : Fin 2)) [false] idealTr >>= toyMultiReportD)) ≤
        ∑ idx : Fin (sampleDisjointBatchPlan.map fun bp => bp.2.length).sum,
          let A := dapMultiReportHpkeRed toyWordKEM toyWordKs toyWordAEAD []
            (Role.ofAggIndex (1 : Fin 2)) [false] realTr idx.val toyMultiReportD
          (2 * Experiment.advantage
              (kemIndCcaExperiment toyWordKEM toySampleSS
                (dapKemRed toyWordKs toyWordAEAD [] (Role.ofAggIndex (1 : Fin 2)) toyValid 4 0 A)
                false)
              (kemIndCcaExperiment toyWordKEM toySampleSS
                (dapKemRed toyWordKs toyWordAEAD [] (Role.ofAggIndex (1 : Fin 2)) toyValid 4 0 A)
                true) +
            2 * Experiment.advantage
              (kdfPrfExperiment toyWordKs toySampleSS toySampleKN
                (dapKdfRed toyWordKEM toyWordKs toyWordAEAD [] (Role.ofAggIndex (1 : Fin 2))
                  toyValid 16 0 A) false)
              (kdfPrfExperiment toyWordKs toySampleSS toySampleKN
                (dapKdfRed toyWordKEM toyWordKs toyWordAEAD [] (Role.ofAggIndex (1 : Fin 2))
                  toyValid 16 0 A) true) +
            Experiment.advantage
              (aeadIndCcaExperiment toyWordAEAD toySampleKN toyValid
                (dapAeadRed toyWordKEM toyWordKs toySampleKN toyWordAEAD []
                  (Role.ofAggIndex (1 : Fin 2)) 0 A) false)
              (aeadIndCcaExperiment toyWordAEAD toySampleKN toyValid
                (dapAeadRed toyWordKEM toyWordKs toySampleKN toyWordAEAD []
                  (Role.ofAggIndex (1 : Fin 2)) 0 A) true)) := by
  have hSample : IsPPTOn encUnit (encProd encBits (encList encDAPEncryptedPayload))
      (fun _ => toySampleTr) := by
    dsimp only [toySampleTr]; realize_ppt
  have hD : IsPPTOn encDAPMultiReportView encBool toyMultiReportD := by
    unfold toyMultiReportD; realize_ppt
  have hDisjoint : BatchCollectionValid 2
      ((sampleDisjointBatchPlan.map Prod.snd).map (List.map DAPBatchReport.reportId)) := by
    refine ⟨?_, ?_⟩
    · intro b hb
      simp only [sampleDisjointBatchPlan, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> decide
    · simp only [sampleDisjointBatchPlan, List.map_cons, List.map_nil, List.pairwise_cons,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true,
        List.Disjoint]
      refine ⟨?_, fun _ h => h.elim⟩
      intro a ha hb
      rcases ha with rfl | rfl <;> rcases hb with h | h <;> exact absurd h (by decide)
  have hValidMeas : ∀ bp ∈ sampleDisjointBatchPlan, ∀ r ∈ bp.2,
      countFLP17.circuit.Valid r.measurement := by
    intro bp hbp r hr
    simp only [sampleDisjointBatchPlan, List.mem_cons, List.not_mem_nil, or_false] at hbp
    rcases hbp with rfl | rfl <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
      · dsimp only [countFLP17]; rw [prio3CountCircuit_valid_iff]; decide
  have hE2E := dap_prio3_endToEnd_privacy_le countFLP17 evalZero17 toyWordKEM toyWordKEM_correct
    toySampleSS toySampleKN toyWordKs toyWordAEAD [] [false] toyValid
    toyWord_bounds.1 toyWord_bounds.2.1 toyWord_bounds.2.2.1 toyWord_bounds.2.2.2
    ({0} : Finset (Fin 2)) (1 : Fin 2) (by decide) [false]
    toyEncodeShare (fun _ => rfl) (fun _ => []) 2 sampleDisjointBatchPlan hDisjoint hValidMeas
    toyMultiReportD
  exact ⟨isOraclePPTOn_dapMultiReportHpkeRed_choose toyWordKEM toyWordKs toyWordAEAD [] .helper
      [false] toySampleTr 0 toyMultiReportD toyWordKEM_encaps_ppt toyWordKs_pt toyWordAEAD_enc_pt
      hSample,
    isOraclePPTOn_dapMultiReportHpkeRed_guess toyWordKEM toyWordKs toyWordAEAD [] .helper
      [false] toySampleTr 0 toyMultiReportD hD,
    hE2E.1, hE2E.2⟩

end CslibFrontierTests.Crypto.DAPMastic
