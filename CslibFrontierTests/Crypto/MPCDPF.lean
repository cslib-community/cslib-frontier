/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.DPF
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for distributed point functions and 2-server PIR

Concrete checks for `CslibFrontier.Crypto.Protocols.MPC.DPF`:
1. Information-theoretic `tableDPF.toPIRScheme` 2-server PIR reconstruction over `ZMod 7` (`Fin 4`).
2. Depth-3 BGI GGM-tree `treeDPF` over `ZMod 7` and `ZMod 2`, evaluating all 8 leaves (on-path
   `x = α` and all 7 off-path `x ≠ α`).
3. Negative boundary witness: flipping a single correction-word control bit (`ctrlL`) breaks
   off-path cancellation (`¬ brokenTreeDPF.Correct`).
4. `treeDPF_word_indistinguishable_of_sampler` instantiated at a uniform depth-`κ` point that is
   appended in the clear after the key, so its side conditions are satisfiable.
-/

public section

namespace CslibFrontierTests.Crypto.MPCDPF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Probability

/-! ### 1. Full-domain `tableDPF` 2-server PIR over `ZMod 7` (`Fin 4`) -/

def db4 : Fin 4 → ZMod 7 := ![3, 6, 1, 5]

def sampleTableK0 : Fin 4 → ZMod 7 := ![2, 5, 4, 1]

def sampleTableK1 (α : Fin 4) (β : ZMod 7) : Fin 4 → ZMod 7 :=
  fun x => pointFn α β x - sampleTableK0 x

theorem tableDPF_pir_concrete_zmod7 :
    let P := (tableDPF (Fin 4) (ZMod 7)).toPIRScheme (M := ZMod 7)
    P.reconstruct 2 () (fun b => P.answer b db4 (if b then sampleTableK1 2 1 else sampleTableK0)) =
      db4 2 := by
  decide

/-! ### 2. Depth-3 BGI GGM-tree `treeDPF` over `ZMod 7` and `ZMod 2` -/

def toyPRG :
    PRG.Generator (BitString 4) ((BitString 4 × Bool) × (BitString 4 × Bool)) where
  toFun s :=
    let sL : BitString 4 := ![xor (s 0) (s 1), !(s 2), s 3, xor (s 0) true]
    let tL : Bool := xor (s 0) (s 3)
    let sR : BitString 4 := ![s 2, xor (s 1) (s 3), !(s 0), s 1]
    let tR : Bool := xor (s 1) (s 2)
    ((sL, tL), (sR, tR))

def convZMod7 (s : BitString 4) : ZMod 7 :=
  ((BitString.equivFin 4 s).val : ZMod 7)

def convZMod2 (s : BitString 4) : ZMod 2 :=
  if s 0 then 1 else 0

def seed0 : BitString 4 := ![true, false, true, false]
def seed1 : BitString 4 := ![false, true, true, true]
def targetAlpha : Fin 3 → Bool := ![true, false, true]

def keysZMod7 : DPFTreeKey 4 3 (ZMod 7) × DPFTreeKey 4 3 (ZMod 7) :=
  treeDPFGenOfSeeds toyPRG convZMod7 seed0 seed1 targetAlpha 5

def keysZMod2 : DPFTreeKey 4 3 (ZMod 2) × DPFTreeKey 4 3 (ZMod 2) :=
  treeDPFGenOfSeeds toyPRG convZMod2 seed0 seed1 targetAlpha 1

theorem treeDPF_zmod7_all_8_leaves :
    ∀ x : Fin 3 → Bool,
      let lf₀ := dpfEvalState toyPRG ⟨keysZMod7.fst.initSeed, false⟩ keysZMod7.fst.cws x
      let lf₁ := dpfEvalState toyPRG ⟨keysZMod7.snd.initSeed, true⟩ keysZMod7.snd.cws x
      dpfLeafShare convZMod7 false lf₀ keysZMod7.fst.cwOut +
        dpfLeafShare convZMod7 true lf₁ keysZMod7.snd.cwOut =
          pointFn targetAlpha (5 : ZMod 7) x := by
  decide

theorem treeDPF_zmod2_all_8_leaves :
    ∀ x : Fin 3 → Bool,
      let lf₀ := dpfEvalState toyPRG ⟨keysZMod2.fst.initSeed, false⟩ keysZMod2.fst.cws x
      let lf₁ := dpfEvalState toyPRG ⟨keysZMod2.snd.initSeed, true⟩ keysZMod2.snd.cws x
      dpfLeafShare convZMod2 false lf₀ keysZMod2.fst.cwOut +
        dpfLeafShare convZMod2 true lf₁ keysZMod2.snd.cwOut =
          pointFn targetAlpha (1 : ZMod 2) x := by
  decide

/-! ### 3. Negative boundary witness: flipping a single CW control bit breaks cancellation -/

def flipLevel0CtrlL (k : DPFTreeKey 4 3 (ZMod 2)) : DPFTreeKey 4 3 (ZMod 2) :=
  { k with
    cws := fun i =>
      if i = 0 then { k.cws 0 with ctrlL := !(k.cws 0).ctrlL } else k.cws i }

noncomputable def brokenTreeDPF :
    TwoPartyDPF (Fin 3 → Bool) (ZMod 2) (DPFTreeKey 4 3 (ZMod 2)) where
  gen α β := do
    let s₀ ← ProbComp.uniform (BitString 4)
    let s₁ ← ProbComp.uniform (BitString 4)
    let (k₀, k₁) := treeDPFGenOfSeeds toyPRG convZMod2 s₀ s₁ α β
    pure (flipLevel0CtrlL k₀, flipLevel0CtrlL k₁)
  eval b k x :=
    let st := dpfEvalState toyPRG ⟨k.initSeed, b⟩ k.cws x
    dpfLeafShare convZMod2 b st k.cwOut

theorem broken_cw_nonzero_offPath :
    ∃ xOff : Fin 3 → Bool,
      let k₀' := flipLevel0CtrlL keysZMod2.fst
      let k₁' := flipLevel0CtrlL keysZMod2.snd
      let lf₀ := dpfEvalState toyPRG ⟨k₀'.initSeed, false⟩ k₀'.cws xOff
      let lf₁ := dpfEvalState toyPRG ⟨k₁'.initSeed, true⟩ k₁'.cws xOff
      xOff ≠ targetAlpha ∧
        dpfLeafShare convZMod2 false lf₀ k₀'.cwOut +
          dpfLeafShare convZMod2 true lf₁ k₁'.cwOut ≠ 0 := by
  decide

theorem not_brokenTreeDPF_correct : ¬ brokenTreeDPF.Correct := by
  intro hcorr
  obtain ⟨xOff, hxne, hnonzero⟩ := broken_cw_nonzero_offPath
  let k₀' := flipLevel0CtrlL keysZMod2.fst
  let k₁' := flipLevel0CtrlL keysZMod2.snd
  have hk : (k₀', k₁') ∈ (ProbComp.eval (brokenTreeDPF.gen targetAlpha 1)).support := by
    simp only [brokenTreeDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨seed0, PMF.mem_support_uniformOfFintype _,
      seed1, PMF.mem_support_uniformOfFintype _, ?_⟩
    rfl
  have heval := hcorr targetAlpha 1 xOff k₀' k₁' hk
  have hpoint : pointFn targetAlpha (1 : ZMod 2) xOff = 0 := pointFn_of_ne 1 hxne
  rw [hpoint] at heval
  exact hnonzero heval

/-! ### 4. Sampled targets: a uniform point revealed to the distinguisher -/

/-- A uniform depth-`κ` point with the all-zero payload, appended in the clear after party `b`'s
key, is hidden by the key: the key word is indistinguishable from uniform even given the point. -/
example {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 2 * κ + 2)) (b : Bool) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (treeDPFSampledKeyWord generator b BitString.sampleList
        (fun _ r => r) (fun κ _ => List.replicate κ false) (fun _ r => r) κ))
      (fun κ => ProbComp.eval (do
        let r ← BitString.sampleList κ
        let key ← BitString.sampleList (κ + κ * (κ + 2) + κ)
        return key ++ r)) :=
  treeDPF_word_indistinguishable_of_sampler hprg b (depth := fun κ => κ)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ _ hr => BitString.length_of_mem_support_uniformList
      (by simpa only [BitString.eval_sampleList] using hr))
    (fun _ _ _ => List.length_replicate)

end CslibFrontierTests.Crypto.MPCDPF
