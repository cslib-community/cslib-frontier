/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.DCF.Concrete
import CslibFrontier.Crypto.Protocols.MPC.DPF
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Distributed Point Functions (DPF), Distributed Comparison Functions (DCF), and DIF

Concrete evaluations and negative boundary witnesses for:
1. Full-domain `tableDPF` 2-server PIR and depth-3 BGI `treeDPF` over `ZMod 7` and `ZMod 2`.
2. Negative DPF witness: flipping a single CW control bit breaks off-path cancellation
   (`¬ brokenTreeDPF.Correct`).
3. DCF (`<` and `≤`) and DIF over `ZMod 7` and `ZMod 8` (top endpoint `b = 111`, empty `a > b`,
   singleton `a = b`, depth `d = 0`, and exact wire lengths `35` / `70`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCDPF

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.DCF Probability

/-! ### 1. `tableDPF` 2-server PIR, depth-3 `treeDPF`, and broken-CW negative witness -/

private def toyPRG :
    PRG.Generator (BitString 4) ((BitString 4 × Bool) × (BitString 4 × Bool)) where
  toFun s :=
    ((![xor (s 0) (s 1), !(s 2), s 3, xor (s 0) true], xor (s 0) (s 3)),
     (![s 2, xor (s 1) (s 3), !(s 0), s 1], xor (s 1) (s 2)))

private def convZMod7 (s : BitString 4) : ZMod 7 := ((equivFin 4 s).val : ZMod 7)
private def convZMod2 (s : BitString 4) : ZMod 2 := if s 0 then 1 else 0
private def seed0 : BitString 4 := ![true, false, true, false]
private def seed1 : BitString 4 := ![false, true, true, true]
private def targetAlpha : Fin 3 → Bool := ![true, false, true]

private def keysZMod7 : DPFTreeKey 4 3 (ZMod 7) × DPFTreeKey 4 3 (ZMod 7) :=
  treeDPFGenOfSeeds toyPRG convZMod7 seed0 seed1 targetAlpha 5

private def keysZMod2 : DPFTreeKey 4 3 (ZMod 2) × DPFTreeKey 4 3 (ZMod 2) :=
  treeDPFGenOfSeeds toyPRG convZMod2 seed0 seed1 targetAlpha 1

example :
    (let P := (tableDPF (Fin 4) (ZMod 7)).toPIRScheme (M := ZMod 7)
     let db4 : Fin 4 → ZMod 7 := ![3, 6, 1, 5]
     let k0 : Fin 4 → ZMod 7 := ![2, 5, 4, 1]
     P.reconstruct 2 () (fun b => P.answer b db4 (if b then fun x => pointFn 2 1 x - k0 x else k0))
       = db4 2) ∧
    (∀ x : Fin 3 → Bool,
      dpfLeafShare convZMod7 false
        (dpfEvalState toyPRG ⟨keysZMod7.1.initSeed, false⟩ keysZMod7.1.cws x) keysZMod7.1.cwOut +
      dpfLeafShare convZMod7 true
        (dpfEvalState toyPRG ⟨keysZMod7.2.initSeed, true⟩ keysZMod7.2.cws x) keysZMod7.2.cwOut =
        pointFn targetAlpha (5 : ZMod 7) x) ∧
    (∀ x : Fin 3 → Bool,
      dpfLeafShare convZMod2 false
        (dpfEvalState toyPRG ⟨keysZMod2.1.initSeed, false⟩ keysZMod2.1.cws x) keysZMod2.1.cwOut +
      dpfLeafShare convZMod2 true
        (dpfEvalState toyPRG ⟨keysZMod2.2.initSeed, true⟩ keysZMod2.2.cws x) keysZMod2.2.cwOut =
        pointFn targetAlpha (1 : ZMod 2) x) := by decide

private def flipLevel0CtrlL (k : DPFTreeKey 4 3 (ZMod 2)) : DPFTreeKey 4 3 (ZMod 2) :=
  { k with cws := fun i => if i = 0 then { k.cws 0 with ctrlL := !(k.cws 0).ctrlL } else k.cws i }

private noncomputable def brokenTreeDPF :
    TwoPartyDPF (Fin 3 → Bool) (ZMod 2) (DPFTreeKey 4 3 (ZMod 2)) where
  gen α β := do
    let s₀ ← ProbComp.uniform (BitString 4)
    let s₁ ← ProbComp.uniform (BitString 4)
    let (k₀, k₁) := treeDPFGenOfSeeds toyPRG convZMod2 s₀ s₁ α β
    pure (flipLevel0CtrlL k₀, flipLevel0CtrlL k₁)
  eval b k x := dpfLeafShare convZMod2 b (dpfEvalState toyPRG ⟨k.initSeed, b⟩ k.cws x) k.cwOut

example : ¬ brokenTreeDPF.Correct := by
  intro hcorr
  have hbad : ∃ xOff : Fin 3 → Bool,
      let k₀' := flipLevel0CtrlL keysZMod2.fst
      let k₁' := flipLevel0CtrlL keysZMod2.snd
      xOff ≠ targetAlpha ∧
        dpfLeafShare convZMod2 false
          (dpfEvalState toyPRG ⟨k₀'.initSeed, false⟩ k₀'.cws xOff) k₀'.cwOut +
        dpfLeafShare convZMod2 true
          (dpfEvalState toyPRG ⟨k₁'.initSeed, true⟩ k₁'.cws xOff) k₁'.cwOut ≠ 0 := by decide
  obtain ⟨xOff, hxne, hnonzero⟩ := hbad
  have hk : (flipLevel0CtrlL keysZMod2.fst, flipLevel0CtrlL keysZMod2.snd) ∈
      (ProbComp.eval (brokenTreeDPF.gen targetAlpha 1)).support := by
    simp only [brokenTreeDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨seed0, PMF.mem_support_uniformOfFintype _,
      seed1, PMF.mem_support_uniformOfFintype _, rfl⟩
  have heval := hcorr targetAlpha 1 xOff _ _ hk
  rw [pointFn_of_ne 1 hxne] at heval
  exact hnonzero heval

/-! ### 2. DCF and DIF over `ZMod 7` and `ZMod 8` (wire lengths, top/empty/depth-0 boundaries) -/

private def toyDCFExp (m : ℕ) (s : List Bool) : List Bool :=
  let pref := (List.range m).map fun i => s.getD i false
  s ++ pref ++ [false] ++ s ++ pref ++ [false]

example :
    let α : BitString 3 := ![true, false, false]
    let xLt : BitString 3 := ![false, true, true]
    let xGt : BitString 3 := ![true, false, true]
    let conv : BitString 3 → ZMod 7 := fun s => ((equivFin 3 s).val : ZMod 7)
    let leaf : BitString 4 → ZMod 7 := fun s => ((equivFin 4 s).val : ZMod 7)
    (∃ k : DCFKey 4 3 (ZMod 7) × DCFKey 4 3 (ZMod 7),
      k ∈ (ProbComp.eval (dcfGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 xLt + dcfEval (toyDCFExp 3) conv leaf k.2 xLt = 2 ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 α + dcfEval (toyDCFExp 3) conv leaf k.2 α = 0 ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 xGt + dcfEval (toyDCFExp 3) conv leaf k.2 xGt = 0) ∧
    (∃ k : DCFKey 4 3 (ZMod 7) × DCFKey 4 3 (ZMod 7),
      k ∈ (ProbComp.eval (dcfLeGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 α + dcfEval (toyDCFExp 3) conv leaf k.2 α = 2) ∧
    (∃ k : DCFKey 4 0 (ZMod 7) × DCFKey 4 0 (ZMod 7),
      k ∈ (ProbComp.eval (dcfGenAux (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 Fin.elim0 +
        dcfEval (toyDCFExp 3) conv leaf k.2 Fin.elim0 = 4) := by
  intro α xLt xGt conv leaf
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support_nonempty
    have hc := dcfEval_add_eq_compFn (toyDCFExp 3) 4 3 3 conv leaf α 2 hk
    exact ⟨k, hk, by rw [hc]; decide, by rw [hc]; decide, by rw [hc]; decide⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfLeGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support_nonempty
    have hc := dcfEval_add_eq_compLeFn (toyDCFExp 3) 4 3 3 conv leaf α 2 hk
    exact ⟨k, hk, by rw [hc]; decide⟩
  · obtain ⟨k, hk⟩ :=
      (ProbComp.eval (dcfGenAux (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4)).support_nonempty
    have hc := dcfEval_add_eq_genCompFn (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4 hk Fin.elim0
    exact ⟨k, hk, by simpa [genCompFn] using hc⟩

example :
    let a : BitString 3 := ![true, true, false]
    let bTop : BitString 3 := fun _ => true
    let bLow : BitString 3 := ![false, true, true]
    let conv : BitString 3 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    let leaf : BitString 4 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    (∃ k : DCFKey 4 3 (ZMod (2 ^ 3)) × DCFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 a 3)).support ∧
      (encDCFKey 4 3 3 k.1).length = 35 ∧ decodeDCFKey 4 3 3 (encodeDCFKey 3 k.1) = k.1) ∧
    (∃ k : DIFKey 4 3 (ZMod (2 ^ 3)) × DIFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support ∧
      (encDIFKey 4 3 3 k.1).length = 70 ∧
      difEval (toyDCFExp 3) conv leaf k.1 a + difEval (toyDCFExp 3) conv leaf k.2 a = 5 ∧
      difEval (toyDCFExp 3) conv leaf k.1 bTop + difEval (toyDCFExp 3) conv leaf k.2 bTop = 5 ∧
      difEval (toyDCFExp 3) conv leaf k.1 bLow + difEval (toyDCFExp 3) conv leaf k.2 bLow = 0) ∧
    (∃ k : DIFKey 4 3 (ZMod (2 ^ 3)) × DIFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support ∧
      ∀ x, difEval (toyDCFExp 3) conv leaf k.1 x + difEval (toyDCFExp 3) conv leaf k.2 x = 0) := by
  intro a bTop bLow conv leaf
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 a 3)).support_nonempty
    exact ⟨k, hk, by simp [encDCFKey], decodeDCFKey_encodeDCFKey k.1⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) 4 3 3 conv leaf a bTop 5
      (by rwa [← difGenZMod_eq])
    exact ⟨k, hk, by rw [encDIFKey_apply]; simp, by rw [hi]; decide, by rw [hi]; decide,
      by rw [hi]; decide⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) 4 3 3 conv leaf a bLow 5
      (by rwa [← difGenZMod_eq])
    exact ⟨k, hk, fun x => by rw [hi, intervalFn_of_gt (by decide)]⟩

section DCFConcreteSecurity

open Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

-- Positive concrete finite-control bounds, asymptotic recovery, and hop lifts (`d = 2, m = 1`).
example {G : List Bool → List Bool} (hG : ComputableInPolyTime G encBits encBits)
    (b : Bool) (α₀ α₁ a₀ b₀ a₁ b₁ : BitString 2) (β₀ β₁ : ZMod (2 ^ 1))
    {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * 1 + 2) A n))
      WithinDistinguisherControl εPRG)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εPRG n B) :
    (∃ k s c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      ∀ j < 2, ∀ lam B D, WithinDistinguisherControl lam B D →
        WithinDistinguisherControl lam (samplePrepareControlProfile k s c p B)
          fun m' w => dcfHopReduction G 1 β₀ 0 2 α₀ b j m' w >>= D m') ∧
    (∃ k s c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      ∀ j < 2, ∀ lam B D, WithinDistinguisherControl lam B D →
        let β' : ZMod (2 ^ 1) :=
          if binaryValue (List.ofFn a₀) ≤ binaryValue (List.ofFn b₀) then β₀ else 0
        WithinDistinguisherControl lam (samplePrepareControlProfile k s c p B)
            (fun m' w => dcfHopReduction G 1 β' β' 2 b₀ b j m' w >>=
              fun wHi => difRealPost G 1 2 a₀ β' b m' wHi >>= D m') ∧
        WithinDistinguisherControl lam (samplePrepareControlProfile k s c p B)
            (fun m' w => dcfHopReduction G 1 β' 0 2 a₀ b j m' w >>=
              fun wLo => difIdealPost 2 1 b m' wLo >>= D m')) ∧
    (∃ k s c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (dcfSingleKeyRealGame G 1 2 b α₀ β₀ 0)
        (dcfSingleKeyIdealGame 1 2 b)
        WithinDistinguisherControl
        (fun lam B => (2 : ℝ≥0) * εPRG lam (samplePrepareControlProfile k s c p B) +
          if 2 = 0 ∧ lam < 1 then 1 else 0)) ∧
    (∃ k s c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (fun D lam => distinguishingGame
          ((ProbComp.eval (dcfGenZMod G lam 1 2 α₀ β₀)).map
            fun key => encDCFKey lam 2 1 (if b then key.2 else key.1)) (D lam))
        (fun D lam => distinguishingGame
          ((ProbComp.eval (dcfGenZMod G lam 1 2 α₁ β₁)).map
            fun key => encDCFKey lam 2 1 (if b then key.2 else key.1)) (D lam))
        WithinDistinguisherControl
        (fun lam B => (2 * 2 : ℝ≥0) * εPRG lam (samplePrepareControlProfile k s c p B) +
          if 2 = 0 ∧ lam < 1 then 1 else 0)) ∧
    (∃ k s c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (difSingleKeyRealGame G 1 2 b a₀ b₀ β₀)
        (difSingleKeyIdealGame 1 2 b)
        WithinDistinguisherControl
        (fun lam B => (2 * 2 : ℝ≥0) * εPRG lam (samplePrepareControlProfile k s c p B) +
          if 2 = 0 ∧ lam < 1 then 1 else 0)) ∧
    (∃ k s c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (difSingleKeyRealGame G 1 2 b a₀ b₀ β₀)
        (difSingleKeyRealGame G 1 2 b a₁ b₁ β₁)
        WithinDistinguisherControl
        (fun lam B => (4 * 2 : ℝ≥0) * εPRG lam (samplePrepareControlProfile k s c p B) +
          if 2 = 0 ∧ lam < 1 then 1 else 0)) ∧
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenAuxZMod G lam 1 2 α₀ β₀ 0)).map
        fun key => encDCFKey lam 2 1 (if b then key.2 else key.1))
      (fun lam => ProbComp.eval (uniformDCFKeyWord 2 1 lam b)) ∧
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (dcfGenZMod G lam 1 2 α₀ β₀)).map
        fun key => encDCFKey lam 2 1 (if b then key.2 else key.1))
      (fun lam => (ProbComp.eval (dcfGenZMod G lam 1 2 α₁ β₁)).map
        fun key => encDCFKey lam 2 1 (if b then key.2 else key.1)) ∧
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (difGenZMod G lam 1 2 a₀ b₀ β₀)).map
        fun key => encDIFKey lam 2 1 (if b then key.2 else key.1))
      (fun lam => ProbComp.eval (uniformDIFKeyWord 2 1 lam b)) ∧
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (difGenZMod G lam 1 2 a₀ b₀ β₀)).map
        fun key => encDIFKey lam 2 1 (if b then key.2 else key.1))
      (fun lam => (ProbComp.eval (difGenZMod G lam 1 2 a₁ b₁ β₁)).map
        fun key => encDIFKey lam 2 1 (if b then key.2 else key.1)) := by
  refine ⟨exists_withinDistinguisherControl_dcfHop hG 1 2 b α₀ β₀ 0,
    exists_withinDistinguisherControl_difHops hG 1 2 b a₀ b₀ β₀,
    ?_, ?_, ?_, ?_,
    dcf_singleKey_indistinguishable_of_controlWithin hG b α₀ β₀ 0 hPRG hneg,
    dcf_keys_indistinguishable_of_controlWithin hG b α₀ α₁ β₀ β₁ hPRG hneg,
    dif_singleKey_indistinguishable_of_controlWithin hG b a₀ b₀ β₀ hPRG hneg,
    dif_keys_indistinguishable_of_controlWithin hG b a₀ b₀ a₁ b₁ β₀ β₁ hPRG hneg⟩
  · simpa only [Nat.cast_ofNat] using dcf_singleKey_indistinguishableWithin hG b α₀ β₀ 0 hPRG
  · simpa only [Nat.cast_ofNat] using dcf_keys_indistinguishableWithin hG b α₀ α₁ β₀ β₁ hPRG
  · simpa only [Nat.cast_ofNat] using dif_singleKey_indistinguishableWithin hG b a₀ b₀ β₀ hPRG
  · simpa only [Nat.cast_ofNat] using
      dif_keys_indistinguishableWithin hG b a₀ b₀ a₁ b₁ β₀ β₁ hPRG

-- Sharp `d = 0, lam = 0, m = 2` boundary (`advantage = 3 / 4`, refuting `0` under finite control).
example (G : List Bool → List Bool) :
    Game.advantage
      (dcfSingleKeyRealGame G 2 0 false Fin.elim0 0 1 (dcfDepthZeroDistinguisher 2 false 1) 0)
      (dcfSingleKeyIdealGame 2 0 false (dcfDepthZeroDistinguisher 2 false 1) 0) = 3 / 4 ∧
    (∃ B : ControlProfile, WithinDistinguisherControl 0 B (dcfDepthZeroDistinguisher 2 false 1) ∧
      ¬ Game.IndistinguishableWithin (dcfSingleKeyRealGame G 2 0 false Fin.elim0 0 1)
          (dcfSingleKeyIdealGame 2 0 false) WithinDistinguisherControl (fun _ _ => 0)) := by
  obtain ⟨B, _, hB⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_dcfDepthZeroDistinguisher 2 false 1)
  refine ⟨by rw [dcf_singleKey_depthZero_advantage_eq, ← NNReal.coe_inj,
    NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]; norm_num, B, hB 0, ?_⟩
  exact not_dcf_singleKey_indistinguishableWithin_depthZero G 2 false Fin.elim0 0 1 B (hB 0)
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
        norm_num)

-- Weak all-zero PRG `dcfZeroGen` at `d = 1, m = 2, lam = 3` (`advantage = 7 / 8`) and non-CI.
example :
    ComputableInPolyTime (dcfZeroGen 2) encBits encBits ∧
    Game.advantage
      (dcfSingleKeyRealGame (dcfZeroGen 2) 2 1 false ![true] 1 0 dcfZeroGenDistinguisher 3)
      (dcfSingleKeyIdealGame 2 1 false dcfZeroGenDistinguisher 3) = 7 / 8 ∧
    (∃ B : ControlProfile, WithinDistinguisherControl 3 B dcfZeroGenDistinguisher ∧
      ¬ Game.IndistinguishableWithin
          (dcfSingleKeyRealGame (dcfZeroGen 2) 2 1 false ![true] 1 0)
          (dcfSingleKeyIdealGame 2 1 false) WithinDistinguisherControl (fun _ _ => 1 / 2)) ∧
    ¬ ComputationallyIndistinguishable
        (fun lam => (ProbComp.eval (dcfGenAuxZMod (dcfZeroGen 2) lam 2 1 ![true] 1 0)).map
          fun p => encDCFKey lam 1 2 (if false then p.2 else p.1))
        (fun lam => ProbComp.eval (uniformDCFKeyWord 1 2 lam false)) := by
  obtain ⟨B, _, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_dcfZeroGenDistinguisher
  refine ⟨computableInPolyTime_dcfZeroGen 2,
    by rw [dcf_singleKey_zeroGen_advantage_eq, ← NNReal.coe_inj,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]; norm_num, ⟨B, hB 3, ?_⟩,
    not_dcf_singleKey_computationallyIndistinguishable_zeroGen 2 0 false ![true] 1 0⟩
  exact not_dcf_singleKey_indistinguishableWithin_zeroGen 2 0 false ![true] 1 0 3 B (hB 3)
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
        norm_num)

-- Unconditional statistical impossibility for every `G` at `d = 1, m = 1, lam = 0` (`≥ 15 / 16`).
example (G : List Bool → List Bool) :
    (15 / 16 : ℝ≥0) ≤ Game.advantage
      (dcfSingleKeyRealGame G 1 1 true ![false] 1 0
        (dcfSupportDistinguisher G 1 0 true ![false] 1 0) 0)
      (dcfSingleKeyIdealGame 1 1 true
        (dcfSupportDistinguisher G 1 0 true ![false] 1 0) 0) ∧
    ¬ Game.IndistinguishableWithin (dcfSingleKeyRealGame G 1 1 true ![false] 1 0)
        (dcfSingleKeyIdealGame 1 1 true) (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (dcf_singleKey_statistical_advantage_ge G 1 0 true ![false] 1 0 0)
    rw [← NNReal.coe_le_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  · exact not_dcf_singleKey_statisticallyIndistinguishableWithin G 1 0 true ![false] 1 0 0 ()
      trivial (by
        rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
        norm_num)

-- Explicit non-trivial `< 1` regime check (`d = 2, m = 1, lam = 5`, bound `4 * 2 * εPRG < 1`).
example {G : List Bool → List Bool} (hG : ComputableInPolyTime G encBits encBits)
    (b : Bool) (a₀ b₀ a₁ b₁ : BitString 2) (β₀ β₁ : ZMod (2 ^ 1))
    {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * 1 + 2) A n))
      WithinDistinguisherControl εPRG)
    (B : ControlProfile) (hreg : ∀ k s c p : ℕ,
      εPRG 5 (samplePrepareControlProfile k s c p B) ≤ 1 / 16) :
    ∃ k s c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (difSingleKeyRealGame G 1 2 b a₀ b₀ β₀)
        (difSingleKeyRealGame G 1 2 b a₁ b₁ β₁)
        WithinDistinguisherControl
        (fun lam B' => (4 * 2 : ℝ≥0) * εPRG lam (samplePrepareControlProfile k s c p B') +
          if 2 = 0 ∧ lam < 1 then 1 else 0) ∧
      (4 * 2 : ℝ≥0) * εPRG 5 (samplePrepareControlProfile k s c p B) +
        (if 2 = 0 ∧ 5 < 1 then 1 else 0) < 1 := by
  obtain ⟨k, s, c, p, hc, hp, hconc⟩ :=
    dif_keys_indistinguishableWithin hG b a₀ b₀ a₁ b₁ β₀ β₁ hPRG
  refine ⟨k, s, c, p, hc, hp, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hconc
  · have h0 : (if (2 : ℕ) = 0 ∧ (5 : ℕ) < 1 then (1 : ℝ≥0) else 0) = 0 :=
      ite_eq_right (by omega)
    rw [h0, add_zero]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hreg k s c p) (by positivity)) (by norm_num)

end DCFConcreteSecurity

end CslibFrontierTests.Crypto.MPCDPF
