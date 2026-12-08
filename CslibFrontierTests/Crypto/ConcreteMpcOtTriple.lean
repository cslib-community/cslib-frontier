/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Init
import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.ProductRelation.Concrete
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checked concrete security tests for `BatchOT`, `MaskedOT`, and `ProductRelation`

Exercises every positive bound, receiver pad-test transfer, and non-vacuity refutation across
concrete `Bool`, `Fin (n + 1) → Bool`, `ZMod 5`, `ZMod 17`, and `ZMod 23` instances with all
security, cheating-dealer, and validity hypotheses discharged:

1. `Cslib.Crypto.Protocols.MPC` (`BatchOT/Concrete.lean`):
   - `3`-round `seqBatchOT` `0`-error privacy (`k = 3`, `M = Bool`),
   - parameter-dependent `M n := Fin (n + 1) → Bool` `seqBatchOT` `0`-error privacy,
   - concrete `(3 * 0 = 0)` sequential composition over `maskedOT` against corrupted sender `{0}`.
2. `Cslib.Crypto.Protocols.MPC` (`MaskedOT/Concrete.lean`):
   - XOR `Bool` `maskedOT` `0`-error corrupted-sender privacy,
   - uniform independent XOR-pad `maskedOT` `0`-error corrupted-receiver privacy discharging `hPad`
     for `maskedOT_receiver_indistinguishableWithin_of_padTest_le`,
   - constant-pad receiver attack achieving advantage `1 > 1 / 2` (`maskedOT_constPad_refutation`).
3. `Cslib.Crypto.Protocols.MPC.ProductRelation` (`ProductRelation/Concrete.lean`):
   - concrete `ZMod 17` (`m = 2`) corrupt-dealer soundness (`4 / 14 < 1`),
   - `ZMod 5` (`m = 1`) honest-triple completeness refutation (`1 > 2 / 3`),
   - concrete `ZMod 17` MAC opening soundness (`1 / 17 < 1`) against tampered `(4, 5) ≠ (3, 5)`,
   - concrete `ZMod 23` authenticated-triple soundness (`14 / 15 < 1`),
   - concrete `ZMod 17` `0`-error `P₁`/`P₂` simulation privacy with discharged `ProductRelations` /
     `AuthTripleInstance.Valid` inputs.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMpcOtTriple

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.Protocols.MPC.ProductRelation
  Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### 1. Batched OT concrete bounds -/

private def bool3OTInput : (i : Fin 2) → (batchOTSpec 3 Bool).Query () i
  | 0 => fun _ b => b
  | 1 => fun _ => true

private def depOTInput (n : ℕ) :
    (i : Fin 2) → (batchOTSpec (n + 1) (Fin (n + 1) → Bool)).Query () i
  | 0 => fun _ b _ => b
  | 1 => fun _ => false

private def xorMaskedOTInput : (i : Fin 2) → OTIn Bool i
  | 0 => (false, true)
  | 1 => true

private def xorOTDefaultView {J : Finset (Fin 2)} (xJ : (i : J) → OTIn Bool i) :
    ∀ (i : Fin 2), i ∈ J →
      PartyView (OTIn Bool) (MaskedOTCoins Bool) (maskedOTSchedule Bool Bool) i
  | 0, hi => maskedOTSenderView (xJ ⟨0, hi⟩) (false, false)
  | 1, hi => maskedOTReceiverView (xJ ⟨1, hi⟩) false (false, false)

private def xorOTSim (J : Finset (Fin 2)) :
    CoalitionSimulator (maskedOTSchedule Bool Bool) (OTIn Bool) (MaskedOTCoins Bool)
      (OTOut Bool) J :=
  if h : J = {0} then h ▸ maskedOTSenderSim (M := Bool) (pure (false, false))
  else fun xJ _ => pure fun i => xorOTDefaultView xJ i.val i.property

/-- Unconditional `3`-round `seqBatchOT` privacy on `Bool` for concrete inputs against `{1}`. -/
private theorem seqBatchOT_bool3_concrete_privacy :
    Game.IndistinguishableWithin
      (seqBatchOTIdealGame (fun _ => 3) (fun _ => Bool) {1} (fun _ => bool3OTInput))
      (seqBatchOTRealGame (fun _ => 3) (fun _ => Bool) {1} (fun _ => bool3OTInput))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  seqBatchOT_indistinguishableWithin (fun _ => 3) (fun _ => Bool) {1} (fun _ => bool3OTInput)
    (fun (_ : ℕ) (_ : Unit) _ => True)

/-- Unconditional `seqBatchOT` privacy for parameter-dependent messages `Fin (n + 1) → Bool`. -/
private theorem seqBatchOT_depType_concrete_privacy :
    Game.IndistinguishableWithin
      (seqBatchOTIdealGame (fun n => n + 1) (fun n => Fin (n + 1) → Bool) {0} depOTInput)
      (seqBatchOTRealGame (fun n => n + 1) (fun n => Fin (n + 1) → Bool) {0} depOTInput)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  seqBatchOT_indistinguishableWithin (fun n => n + 1) (fun n => Fin (n + 1) → Bool) {0}
    depOTInput (fun (_ : ℕ) (_ : Unit) _ => True)

/-- Discharged `3 * 0 = 0` sequential composition check for `seqBatchOT` over `maskedOT` against
corrupted sender `{0}`. -/
private theorem seqBatchOT_compose_xor_sender_concrete_privacy :
    Game.IndistinguishableWithin
      (seqBatchOTComposeIdealGame (fun _ => 3) (fun _ => Bool) (fun _ => xorOTSim) {0}
        (fun _ => bool3OTInput))
      (seqBatchOTComposeRealGame (fun _ => 3) (fun _ => Bool) (fun _ => otWorld Bool)
        (fun _ => maskedOT (G := Bool) (M := Bool) Bool.xor Bool.xor (pure (false, false))) {0}
        (fun _ => bool3OTInput))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (3 : ℝ≥0) * 0) :=
  seqBatchOTCompose_indistinguishableWithin_of_statistical (fun _ => 3) (fun _ => Bool)
    (fun _ => otWorld Bool)
    (fun _ => maskedOT (G := Bool) (M := Bool) Bool.xor Bool.xor (pure (false, false)))
    (fun _ => xorOTSim) {0} (fun _ => bool3OTInput) (fun _ => 0)
    (fun _ q d => by
      simpa [xorOTSim] using
        (semiHonestAdvantage_maskedOT_sender Bool.xor Bool.xor (pure (false, false)) q
          (fun r => by cases r <;> cases otOutputs q 1 <;> rfl) d).le)
    (fun (_ : ℕ) (_ : Unit) _ => True)

/-! ### 2. Masked OT concrete bounds and constant-pad refutation -/

/-- Unconditional XOR-masked `Bool` OT corrupted-sender privacy (`0` error) on concrete inputs. -/
private theorem maskedOT_xor_sender_concrete_privacy :
    Game.IndistinguishableWithin
      (maskedOTSenderIdealGame (fun _ => Bool) (fun _ => Bool)
        (fun _ => ProbComp.uniform (Bool × Bool)) (fun _ => xorMaskedOTInput))
      (maskedOTSenderRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => Bool.xor) (fun _ => ProbComp.uniform (Bool × Bool))
        (fun _ => xorMaskedOTInput))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  @maskedOT_sender_indistinguishableWithin Unit (fun _ => Bool) (fun _ => Bool)
    (fun _ => Bool.xor) (fun _ => Bool.xor) (fun _ => ProbComp.uniform (Bool × Bool))
    (fun _ => xorMaskedOTInput) (fun _ r => by cases r <;> rfl)
    (fun (_ : ℕ) (_ : Unit) _ => True)

/-- Positive end-to-end XOR-masked `Bool` OT corrupted-receiver privacy over uniform independent
coin pads, discharging `hPad` for `maskedOT_receiver_indistinguishableWithin_of_padTest_le`. -/
private theorem maskedOT_xor_uniform_receiver_concrete_privacy
    (x : (n : ℕ) → (i : Fin 2) → OTIn Bool i) :
    Game.IndistinguishableWithin
      (maskedOTReceiverIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => ProbComp.uniform (Bool × Bool)) (fun _ => ProbComp.uniform Bool) x)
      (maskedOTReceiverRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => Bool.xor) (fun _ => ProbComp.uniform (Bool × Bool)) x)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  refine maskedOT_receiver_indistinguishableWithin_of_padTest_le (fun _ => Bool) (fun _ => Bool)
    (fun _ => Bool.xor) (fun _ => Bool.xor) (fun _ => ProbComp.uniform (Bool × Bool))
    (fun _ => ProbComp.uniform Bool) x (fun n r => by cases r <;> cases otOutputs (x n) 1 <;> rfl)
    (fun (_ : ℕ) (_ : Unit) _ => True) (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0)
    ?_ (fun _ u => u) (fun _ _ _ _ => trivial)
  intro n _ test _
  have heq :
      maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool)
        (fun _ => ProbComp.uniform (Bool × Bool)) (fun _ => ProbComp.uniform Bool) x test n =
      maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => ProbComp.uniform (Bool × Bool)) x test n := by
    simp only [maskedOTPadTestIdealGame, maskedOTPadTestRealGame, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    cases hσ : (x n 1 : Bool)
    · have hid1 :
          ((Probability.PMF.uniformOfFintype (Bool × Bool)).bind fun r =>
            (Probability.PMF.uniformOfFintype Bool).bind fun u =>
              ProbComp.eval (test n r.1 u)) =
          (Probability.PMF.uniformOfFintype Bool).bind fun a =>
            (Probability.PMF.uniformOfFintype Bool).bind fun b =>
              ProbComp.eval (test n a b) := by
        rw [← congrArg (fun p => p.bind fun a =>
            (Probability.PMF.uniformOfFintype Bool).bind fun b => ProbComp.eval (test n a b))
          (Probability.PMF.uniformOfFintype_prod_map_fst (α := Bool) (β := Bool)), PMF.bind_map]
        rfl
      have hid2 :
          ((Probability.PMF.uniformOfFintype Bool).bind fun a =>
            (Probability.PMF.uniformOfFintype Bool).bind fun b =>
              ProbComp.eval (test n a b)) =
          (Probability.PMF.uniformOfFintype (Bool × Bool)).bind fun gm =>
            ProbComp.eval (test n gm.1 gm.2) := by
        symm
        rw [← Probability.PMF.uniformOfFintype_prod (α := Bool) (β := Bool), PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def]
      let e : Bool × Bool ≃ Bool × Bool :=
        { toFun := fun r => (r.1, Bool.xor r.2 (x n 0).2)
          invFun := fun r => (r.1, Bool.xor r.2 (x n 0).2)
          left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> cases (x n 0).2 <;> rfl
          right_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> cases (x n 0).2 <;> rfl }
      have hreal :
          ((Probability.PMF.uniformOfFintype (Bool × Bool)).bind fun r =>
            ProbComp.eval (test n r.1 (Bool.xor r.2 (x n 0).2))) =
          (Probability.PMF.uniformOfFintype (Bool × Bool)).bind fun gm =>
            ProbComp.eval (test n gm.1 gm.2) :=
        Probability.PMF.uniformOfFintype_bind_equiv e fun gm => ProbComp.eval (test n gm.1 gm.2)
      exact (hid1.trans hid2).trans hreal.symm
    · have hid1 :
          ((Probability.PMF.uniformOfFintype (Bool × Bool)).bind fun r =>
            (Probability.PMF.uniformOfFintype Bool).bind fun u =>
              ProbComp.eval (test n r.2 u)) =
          (Probability.PMF.uniformOfFintype Bool).bind fun a =>
            (Probability.PMF.uniformOfFintype Bool).bind fun b =>
              ProbComp.eval (test n a b) := by
        rw [← congrArg (fun p => p.bind fun a =>
            (Probability.PMF.uniformOfFintype Bool).bind fun b => ProbComp.eval (test n a b))
          (Probability.PMF.uniformOfFintype_prod_map_snd (α := Bool) (β := Bool)), PMF.bind_map]
        rfl
      have hid2 :
          ((Probability.PMF.uniformOfFintype Bool).bind fun a =>
            (Probability.PMF.uniformOfFintype Bool).bind fun b =>
              ProbComp.eval (test n a b)) =
          (Probability.PMF.uniformOfFintype (Bool × Bool)).bind fun gm =>
            ProbComp.eval (test n gm.1 gm.2) := by
        symm
        rw [← Probability.PMF.uniformOfFintype_prod (α := Bool) (β := Bool), PMF.bind_bind]
        simp only [PMF.bind_map, Function.comp_def]
      let e : Bool × Bool ≃ Bool × Bool :=
        { toFun := fun r => (r.2, Bool.xor r.1 (x n 0).1)
          invFun := fun r => (Bool.xor r.2 (x n 0).1, r.1)
          left_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> cases (x n 0).1 <;> rfl
          right_inv := fun ⟨a, b⟩ => by cases a <;> cases b <;> cases (x n 0).1 <;> rfl }
      have hreal :
          ((Probability.PMF.uniformOfFintype (Bool × Bool)).bind fun r =>
            ProbComp.eval (test n r.2 (Bool.xor r.1 (x n 0).1))) =
          (Probability.PMF.uniformOfFintype (Bool × Bool)).bind fun gm =>
            ProbComp.eval (test n gm.1 gm.2) :=
        Probability.PMF.uniformOfFintype_bind_equiv e fun gm => ProbComp.eval (test n gm.1 gm.2)
      exact (hid1.trans hid2).trans hreal.symm
  rw [heq, Game.advantage_self]

/-- Non-vacuity refutation for `maskedOTPadTest` with deterministic constant pads `(false, false)`:
a distinguisher inspecting the masked unchosen message distinguishes `real` from `pad = pure true`
with advantage `1`, refuting `ε = 1 / 2`. -/
private theorem maskedOT_constPad_refutation :
    ¬ Game.IndistinguishableWithin
      (maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => pure (false, false))
        (fun _ => pure true) (fun _ => Fin.cases (false, false) (fun _ => false)))
      (maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => pure (false, false)) (fun _ => Fin.cases (false, false) (fun _ => false)))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 1 / 2) := by
  intro hsec
  let test : (n : ℕ) → Bool → Bool → ProbComp Bool := fun _ _ u => pure (!u)
  have hle := hsec 0 0 test trivial
  have hideal :
      maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => pure (false, false))
        (fun _ => pure true) (fun _ => Fin.cases (false, false) (fun _ => false)) test 0 =
      PMF.pure false := by
    simp [maskedOTPadTestIdealGame, test]
  have hreal :
      maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => pure (false, false)) (fun _ => Fin.cases (false, false) (fun _ => false))
        test 0 =
      PMF.pure true := by
    have hbit :
        (Fin.cases (motive := OTIn Bool) (false, false) (fun _ => false) 1 : Bool) = false :=
      rfl
    have hpair :
        (Fin.cases (motive := OTIn Bool) (false, false) (fun _ => false) 0 : Bool × Bool) =
          (false, false) :=
      rfl
    simp [maskedOTPadTestRealGame, test, hbit, hpair]
  rw [hideal, hreal, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte] at hle
  have hleR : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast hle
  norm_num at hleR

/-! ### 3. `ProductRelation` & `AuthenticatedTriple` concrete soundness, privacy, and refutation -/

/-- Witness for `∀ n, Fact (Nat.Prime 17)` in `ZMod 17` test targets. -/
private theorem instPrime17 : ∀ _ : ℕ, Fact (Nat.Prime 17) := fun _ => ⟨by decide⟩

/-- Witness for `∀ n, Fact (Nat.Prime 5)` in `ZMod 5` test targets. -/
private theorem instPrime5 : ∀ _ : ℕ, Fact (Nat.Prime 5) := fun _ => ⟨by decide⟩

/-- Witness for `∀ n, Fact (Nat.Prime 23)` in `ZMod 23` test targets. -/
private theorem instPrime23 : ∀ _ : ℕ, Fact (Nat.Prime 23) := fun _ => ⟨by decide⟩

/-- Concrete invalid corrupt-dealer pair over `ZMod 17` (`m = 2`): `(0 + 0) * (0 + 0) ≠ 1 + 0`. -/
private def badDeal17 : PartyDeal 17 2 × PartyDeal 17 2 :=
  (⟨0, 0, fun _ => 1⟩, ⟨0, 0, fun _ => 0⟩)

/-- Concrete invalid corrupt-dealer pair over `ZMod 23` (`m = 7`): `(0 + 0) * (0 + 0) ≠ 1 + 0`. -/
private def badAuthDeal23 : PartyDeal 23 7 × PartyDeal 23 7 :=
  (⟨0, 0, fun _ => 1⟩, ⟨0, 0, fun _ => 0⟩)

/-- Concrete valid `ProductRelations` left share vector over `ZMod 17` (`m = 2`). -/
private def validT1_17 : Fin 2 → Beaver.TripleShare (ZMod 17) := fun _ => ⟨1, 1, 1⟩

/-- Concrete valid `ProductRelations` right share vector over `ZMod 17` (`m = 2`). -/
private def validT2_17 : Fin 2 → Beaver.TripleShare (ZMod 17) := fun _ => ⟨0, 0, 0⟩

/-- Concrete valid authenticated triple instance over `ZMod 17`. -/
private def validAuthInst17 : AuthTripleInstance (ZMod 17) where
  k1₁ := 0
  k2₁ := 0
  k1₂ := 0
  k2₂ := 0
  triple1 := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  triple2 := ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩

/-- Concrete `ZMod 17` (`m = 2`) corrupt-dealer soundness check (`4 / 14 < 1`) on `badDeal17`. -/
private theorem zmod17_productRelation_concrete_soundness :
    Game.SuccWithin (@productRelationSoundnessGame (fun _ => 17) (fun _ => 2) instPrime17
        (fun _ => by decide))
      (fun (_ : ℕ) (_ : Unit) d => d = fun _ => badDeal17) (fun _ _ => (4 : ℝ≥0) / 14) := by
  have hnotBad : ¬ ProductRelations badDeal17.1.triples badDeal17.2.triples := by decide
  have h := @productRelation_succWithin Unit (fun _ => 17) (fun _ => 2) instPrime17
    (fun _ => by decide) (fun _ _ d => d = fun _ => badDeal17) (fun n _ d hd => by
      subst hd
      exact hnotBad)
  simpa [show (2 : ℝ≥0) * 2 = 4 from by norm_num] using h

/-- Non-vacuity refutation of `¬ ProductRelations`: on valid triple shares `((1,1,1), (0,0,0))` over
`ZMod 5` (`m = 1`), any honest-dealer output in `deal` support makes `honestPartiesRun` accept with
probability `1`, refuting `ε = 2 / 3 < 1`. -/
private theorem zmod5_productRelation_honest_not_sound :
    ¬ Game.SuccWithin
      (@productRelationSoundnessGame (fun _ => 5) (fun _ => 1) instPrime5 (fun _ => by decide))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 2 / 3) := by
  let t₁ : Fin 1 → Beaver.TripleShare (ZMod 5) := fun _ => ⟨1, 1, 1⟩
  let t₂ : Fin 1 → Beaver.TripleShare (ZMod 5) := fun _ => ⟨0, 0, 0⟩
  have hrel : ProductRelations t₁ t₂ := by
    intro k
    change ((1 : ZMod 5) + 0) * ((1 : ZMod 5) + 0) = 1 + 0
    decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨dd₀, hdd₀⟩ := (ProbComp.eval (ProductRelation.deal t₁ t₂)).support_nonempty
  exact @not_productRelation_succWithin_of_relations ℕ (fun _ => 5) (fun _ => 1) instPrime5
    (fun _ => by decide) 0 t₁ t₂ (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 2 / 3)
    0 hrel (fun _ => dd₀) hdd₀ trivial (by norm_num)

/-- Concrete `ZMod 17` single-element MAC opening soundness check (`1 / 17 < 1`) against tampered
opening `(4, 5) ≠ (3, 5)`. -/
private theorem zmod17_macVerifyOpening_concrete_soundness :
    Game.SuccWithin
      (macVerifyOpeningGame (fun _ => 17) (fun _ => (3 : ZMod 17)) (fun _ => (5 : ZMod 17))
        (fun _ => (2 : ZMod 17)))
      (fun (_ : ℕ) (_ : Unit) c => c = fun _ => (4, 5)) (fun _ _ => (17 : ℝ≥0)⁻¹) :=
  @macVerifyOpening_succWithin Unit (fun _ => 17) instPrime17 (fun _ => 3) (fun _ => 5)
    (fun _ => 2) (fun _ _ c => c = fun _ => (4, 5)) (fun n _ c hc => by
      subst hc
      dsimp only
      decide)

/-- Concrete `ZMod 23` authenticated-triple corrupt-dealer soundness check (`14 / 15 < 1`) on
`badAuthDeal23`. -/
private theorem zmod23_authTriple_concrete_soundness :
    Game.SuccWithin
      (@authTripleSoundnessGame (fun _ => 23) instPrime23 (fun _ => by decide)
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))
      (fun (_ : ℕ) (_ : Unit) d => d = fun _ => badAuthDeal23) (fun _ _ => (14 : ℝ≥0) / 15) := by
  have hnotBad : ¬ PartyAuthTriple.Valid ((0 : ZMod 23) + 0) (0 + 0)
      (extractTriple badAuthDeal23.1.triples) (extractTriple badAuthDeal23.2.triples) := by
    decide
  have h := @authTriple_succWithin Unit (fun _ => 23) instPrime23 (fun _ => by decide)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ d => d = fun _ => badAuthDeal23) (fun n _ d hd => by
      subst hd
      exact hnotBad)
  simpa [show ((23 - 8 : ℕ) : ℝ≥0) = 15 from by norm_num] using h

/-- Concrete `ZMod 17` (`m = 2`) `0`-error corrupt-`P₁` simulation privacy with valid `chooseInputs`
`(validT1_17, validT2_17)`. -/
private theorem zmod17_productRelationP1_concrete_privacy (σ : ℕ → Type) :
    Game.IndistinguishableWithin (@productRelationP1RealGame (fun _ => 17) (fun _ => 2)
        instPrime17 σ)
      (@productRelationP1IdealGame (fun _ => 17) (fun _ => 2) instPrime17 σ)
      (fun n (_ : Unit) A => ∃ st₀ : σ n, (A n).chooseInputs = pure (validT1_17, validT2_17, st₀))
      (fun _ _ => 0) := by
  have hrelValid : ProductRelations validT1_17 validT2_17 := by decide
  exact @productRelationP1_indistinguishableWithin Unit (fun _ => 17) (fun _ => 2) instPrime17
    (fun _ => by decide) σ
    (fun n _ A => ∃ st₀ : σ n, (A n).chooseInputs = pure (validT1_17, validT2_17, st₀))
    (fun n _ A ⟨st₀, hA⟩ t₁ t₂ st ht => by
      rw [hA, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl, _⟩
      exact hrelValid)

/-- Concrete `ZMod 17` (`m = 2`) `0`-error corrupt-`P₂` simulation privacy with valid `chooseInputs`
`(validT1_17, validT2_17)`. -/
private theorem zmod17_productRelationP2_concrete_privacy (σ : ℕ → Type) :
    Game.IndistinguishableWithin
      (@productRelationP2RealGame (fun _ => 17) (fun _ => 2) instPrime17 (fun _ => by decide) σ)
      (@productRelationP2IdealGame (fun _ => 17) (fun _ => 2) instPrime17 (fun _ => by decide) σ)
      (fun n (_ : Unit) A => ∃ st₀ : σ n, (A n).chooseInputs = pure (validT1_17, validT2_17, st₀))
      (fun _ _ => 0) := by
  have hrelValid : ProductRelations validT1_17 validT2_17 := by decide
  exact @productRelationP2_indistinguishableWithin Unit (fun _ => 17) (fun _ => 2) instPrime17
    (fun _ => by decide) σ
    (fun n _ A => ∃ st₀ : σ n, (A n).chooseInputs = pure (validT1_17, validT2_17, st₀))
    (fun n _ A ⟨st₀, hA⟩ t₁ t₂ st ht => by
      rw [hA, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq, Prod.mk.injEq] at ht
      rcases ht with ⟨rfl, rfl, _⟩
      exact hrelValid)

/-- Concrete `ZMod 17` `0`-error corrupt-`P₁` authenticated-triple privacy with valid `chooseInputs`
`validAuthInst17`. -/
private theorem zmod17_authTripleP1_concrete_privacy (σ : ℕ → Type) :
    Game.IndistinguishableWithin (@authTripleP1RealGame (fun _ => 17) instPrime17 σ)
      (@authTripleP1IdealGame (fun _ => 17) instPrime17 σ)
      (fun n (_ : Unit) A => ∃ st₀ : σ n, (A n).chooseInputs = pure (validAuthInst17, st₀))
      (fun _ _ => 0) := by
  have hval : validAuthInst17.Valid := by decide
  exact @authTripleP1_indistinguishableWithin Unit (fun _ => 17) instPrime17
    (fun _ => by decide) σ
    (fun n _ A => ∃ st₀ : σ n, (A n).chooseInputs = pure (validAuthInst17, st₀))
    (fun n _ A ⟨st₀, hA⟩ inst st hinst => by
      rw [hA, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hinst
      rcases hinst with ⟨rfl, _⟩
      exact hval)

/-- Concrete `ZMod 17` `0`-error corrupt-`P₂` authenticated-triple privacy with valid `chooseInputs`
`validAuthInst17`. -/
private theorem zmod17_authTripleP2_concrete_privacy (σ : ℕ → Type) :
    Game.IndistinguishableWithin
      (@authTripleP2RealGame (fun _ => 17) instPrime17 (fun _ => by decide) σ)
      (@authTripleP2IdealGame (fun _ => 17) instPrime17 (fun _ => by decide) σ)
      (fun n (_ : Unit) A => ∃ st₀ : σ n, (A n).chooseInputs = pure (validAuthInst17, st₀))
      (fun _ _ => 0) := by
  have hval : validAuthInst17.Valid := by decide
  exact @authTripleP2_indistinguishableWithin Unit (fun _ => 17) instPrime17
    (fun _ => by decide) σ
    (fun n _ A => ∃ st₀ : σ n, (A n).chooseInputs = pure (validAuthInst17, st₀))
    (fun n _ A ⟨st₀, hA⟩ inst st hinst => by
      rw [hA, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hinst
      rcases hinst with ⟨rfl, _⟩
      exact hval)

end CslibFrontierTests.Crypto.ConcreteMpcOtTriple
