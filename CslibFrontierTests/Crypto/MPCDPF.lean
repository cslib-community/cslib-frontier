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

/-!
# Tests for distributed point functions and 2-server PIR

Concrete checks for `CslibFrontier.Crypto.Protocols.MPC.DPF`:
1. Information-theoretic `tableDPF` and 2-server PIR over `ZMod 7` on domain `Fin 4`, including
   multi-key linear queries and exact single-server privacy.
2. Boyle–Gilboa–Ishai GGM-tree `treeDPF` at depth `n = 3` (`Fin 3 → Bool`) over both `ZMod 7` and
   `ZMod 2`, evaluating **all 8 leaves** (on-path `x = α` and all 7 off-path `x ≠ α`), plus the
   per-level tree invariant and concrete `3`-hop PRG privacy bound over `ZMod 2` and `BitString 4`.
3. Negative boundary witness: flipping a single correction-word control bit (`ctrlL`) breaks
   off-path cancellation (`¬ brokenTreeDPF.Correct`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.MPCDPF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Probability

/-! ### 1. Full-domain `tableDPF` and 2-server PIR over `ZMod 7` (`Fin 4`) -/

def db4 : Fin 4 → ZMod 7 := ![3, 6, 1, 5]

def sampleTableK0 : Fin 4 → ZMod 7 := ![2, 5, 4, 1]

def sampleTableK1 (α : Fin 4) (β : ZMod 7) : Fin 4 → ZMod 7 :=
  fun x => pointFn α β x - sampleTableK0 x

theorem tableDPF_concrete_evalAll :
    ∀ x : Fin 4, sampleTableK0 x + sampleTableK1 2 1 x = pointFn (2 : Fin 4) (1 : ZMod 7) x := by
  decide

theorem tableDPF_pir_concrete_zmod7 :
    TwoPartyDPF.pirReconstruct
      ((tableDPF (Fin 4) (ZMod 7)).pirAnswer db4 false sampleTableK0)
      ((tableDPF (Fin 4) (ZMod 7)).pirAnswer db4 true (sampleTableK1 2 1)) = db4 2 := by
  decide

theorem tableDPF_pir_linear_concrete_zmod7 :
    TwoPartyDPF.pirReconstruct
      ((tableDPF (Fin 4) (ZMod 7)).pirLinearAnswer db4 false
        (fun _ => sampleTableK0) ![2, 3])
      ((tableDPF (Fin 4) (ZMod 7)).pirLinearAnswer db4 true
        (![sampleTableK1 1 1, sampleTableK1 3 1]) ![2, 3]) =
      2 * db4 1 + 3 * db4 3 := by
  decide

theorem tableDPF_zmod7_correct : (tableDPF (Fin 4) (ZMod 7)).Correct :=
  tableDPF_correct

theorem tableDPF_zmod7_pir_correct {α : Fin 4} {k₀ k₁ : Fin 4 → ZMod 7}
    (hk : (k₀, k₁) ∈ (ProbComp.eval ((tableDPF (Fin 4) (ZMod 7)).pirQuery α)).support) :
    TwoPartyDPF.pirReconstruct
      ((tableDPF (Fin 4) (ZMod 7)).pirAnswer db4 false k₀)
      ((tableDPF (Fin 4) (ZMod 7)).pirAnswer db4 true k₁) = db4 α :=
  TwoPartyDPF.pirReconstruct_pirAnswer_eq tableDPF_correct db4 hk

theorem tableDPF_zmod7_pir_private (b : Bool) (α : Fin 4)
    (D : (Fin 4 → ZMod 7) → Experiment) :
    distAdvantage
      ((tableDPF (Fin 4) (ZMod 7)).pirQuery α >>= fun p => pure (if b then p.snd else p.fst))
      (ProbComp.uniform (Fin 4 → ZMod 7)) D = 0 :=
  tableDPF_pir_private b α D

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

private def bitHeadEquiv : BitString 4 ≃ Bool × BitString 3 where
  toFun s := (s 0, Fin.tail s)
  invFun | (hd, tl) => Fin.cons hd tl
  left_inv s := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl
  right_inv p := by
    rcases p with ⟨hd, tl⟩
    refine Prod.ext rfl ?_
    ext i
    rfl

private def boolZMod2Equiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl

theorem convZMod2_uniform :
    (PMF.uniformOfFintype (BitString 4)).map convZMod2 = PMF.uniformOfFintype (ZMod 2) := by
  have heq : convZMod2 = boolZMod2Equiv ∘ Prod.fst ∘ bitHeadEquiv := rfl
  rw [heq, ← PMF.map_comp, ← PMF.map_comp]
  rw [PMF.uniformOfFintype_map_equiv bitHeadEquiv]
  rw [PMF.uniformOfFintype_prod_map_fst]
  exact PMF.uniformOfFintype_map_equiv boolZMod2Equiv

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

theorem treeDPF_zmod7_onPath_and_offPath :
    (let lf₀ := dpfEvalState toyPRG ⟨keysZMod7.fst.initSeed, false⟩ keysZMod7.fst.cws targetAlpha
     let lf₁ := dpfEvalState toyPRG ⟨keysZMod7.snd.initSeed, true⟩ keysZMod7.snd.cws targetAlpha
     dpfLeafShare convZMod7 false lf₀ keysZMod7.fst.cwOut +
       dpfLeafShare convZMod7 true lf₁ keysZMod7.snd.cwOut = (5 : ZMod 7)) ∧
    (∀ x : Fin 3 → Bool, x ≠ targetAlpha →
      let lf₀ := dpfEvalState toyPRG ⟨keysZMod7.fst.initSeed, false⟩ keysZMod7.fst.cws x
      let lf₁ := dpfEvalState toyPRG ⟨keysZMod7.snd.initSeed, true⟩ keysZMod7.snd.cws x
      dpfLeafShare convZMod7 false lf₀ keysZMod7.fst.cwOut +
        dpfLeafShare convZMod7 true lf₁ keysZMod7.snd.cwOut = 0) := by
  decide

theorem treeDPF_zmod2_all_8_leaves :
    ∀ x : Fin 3 → Bool,
      let lf₀ := dpfEvalState toyPRG ⟨keysZMod2.fst.initSeed, false⟩ keysZMod2.fst.cws x
      let lf₁ := dpfEvalState toyPRG ⟨keysZMod2.snd.initSeed, true⟩ keysZMod2.snd.cws x
      dpfLeafShare convZMod2 false lf₀ keysZMod2.fst.cwOut +
        dpfLeafShare convZMod2 true lf₁ keysZMod2.snd.cwOut =
          pointFn targetAlpha (1 : ZMod 2) x := by
  decide

theorem treeDPF_invariant_check (k : ℕ) (x : Fin 3 → Bool) :
    let (k₀, k₁) := treeDPFGenOfSeeds toyPRG convZMod7 seed0 seed1 targetAlpha 5
    let lf₀ := dpfEvalPrefix toyPRG ⟨k₀.initSeed, false⟩ k₀.cws x k
    let lf₁ := dpfEvalPrefix toyPRG ⟨k₁.initSeed, true⟩ k₁.cws x k
    ((∀ i : Fin 3, i.val < k → x i = targetAlpha i) → xor lf₀.ctrl lf₁.ctrl = true) ∧
      ((∃ i : Fin 3, i.val < k ∧ x i ≠ targetAlpha i) → lf₀ = lf₁) :=
  treeDPF_invariant toyPRG convZMod7 seed0 seed1 targetAlpha x 5 k

theorem treeDPF_zmod2_privacy (b : Bool) (α : Fin 3 → Bool) (β : ZMod 2)
    (D : DPFTreeKey 4 3 (ZMod 2) → PMF Bool) :
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg toyPRG convZMod2 b α β)).bind D)
      ((ProbComp.eval (treeDPFSimKey 4 3 (ZMod 2))).bind D) : ℝ) ≤
      3 * toyPRG.advantage (treeDPFReduction b toyPRG convZMod2 α β D) := by
  simpa using treeDPF_privacy_le toyPRG convZMod2 convZMod2_uniform b α β D

theorem treeDPF_bitstring_privacy (b : Bool) (α : Fin 3 → Bool) (β : BitString 4)
    (D : DPFTreeKey 4 3 (BitString 4) → PMF Bool) :
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg toyPRG id b α β)).bind D)
      ((ProbComp.eval (treeDPFSimKey 4 3 (BitString 4))).bind D) : ℝ) ≤
      3 * toyPRG.advantage (treeDPFReduction b toyPRG id α β D) := by
  simpa using treeDPF_privacy_le toyPRG id (PMF.map_id _) b α β D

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

end CslibFrontierTests.Crypto.MPCDPF
