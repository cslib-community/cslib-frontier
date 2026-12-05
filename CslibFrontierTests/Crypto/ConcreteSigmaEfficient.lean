/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Concrete
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for efficient Sigma-protocol concrete security

Finite parity-preimage Sigma-protocol instantiations (`Bool × Bool` witnesses with `xor` relation)
verifying concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds, asymptotic
`ComputationalSpecialHVZK` recovery, exact `(Fintype.card Bool)⁻¹ = 1 / 2` guessing sharpness,
and certified PPT broken-simulator and witness-leakage separations with zero `False` premises.
-/

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability Cslib.Encoding Turing.MultiTapeTM
open scoped NNReal

namespace CslibFrontierTests.Crypto.ConcreteSigmaEfficient

public section

/-- Parity preimage relation `xor x.1 x.2 = y` over `Unit`. -/
def parityRel (_ : Unit) (x : Bool × Bool) (y : Bool) : Prop :=
  xor x.1 x.2 = y

/-- Standard bit-list encoding for the parity Sigma protocol. -/
def parityEnc :
    Encoding Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) where
  index := encUnit
  statement := fun _ => encBool
  commitment := fun _ => encBool
  challenge := fun _ => encBool
  response := fun _ => encProd encBool encBool

private def parityEncW : ∀ _ : Unit, (Bool × Bool) ↪ List Bool :=
  fun _ => encProd encBool encBool

/-- Honest randomized Sigma protocol for `parityRel`. -/
noncomputable def paritySigma :
    ∀ _ : Unit, SigmaProtocol (Bool × Bool) Bool Bool Bool (Bool × Bool)
  | () =>
      { State := Bool × Bool
        commit := fun _ _ =>
          ProbComp.eval do
            let r₁ ← ProbComp.uniform Bool
            let r₂ ← ProbComp.uniform Bool
            pure (xor r₁ r₂, (r₁, r₂))
        respond := fun x _ s c => if c then (xor x.1 s.1, xor x.2 s.2) else s
        verify := fun y t c z => if c then xor z.1 z.2 == xor t y else xor z.1 z.2 == t }

/-- First valid parity witness `(true, false)` for statement `true`. -/
def x₀ : ∀ _ : Unit, Bool × Bool := fun _ => (true, false)
private def x₁ : ∀ _ : Unit, Bool × Bool := fun _ => (false, true)
/-- Target statement `true`. -/
def y₀ : ∀ _ : Unit, Bool := fun _ => true

private theorem rel_x₀ : parityRel () (x₀ ()) (y₀ ()) := rfl
private theorem rel_x₁ : parityRel () (x₁ ()) (y₀ ()) := rfl

private def parityVerWord (p : Unit × List Bool × List Bool × List Bool × List Bool) : Bool :=
  let y := p.2.1 == encBool true
  let t := p.2.2.1 == encBool true
  let c := p.2.2.2.1 == encBool true
  let zx := (p.2.2.2.2 == encProd encBool encBool (false, true)) ||
    (p.2.2.2.2 == encProd encBool encBool (true, false))
  if c then zx == xor t y else zx == t

private theorem computable_parityVerWord :
    ComputableInPolyTime parityVerWord
      (encProd parityEnc.index
        (encProd Turing.MultiTapeTM.encBits (encProd Turing.MultiTapeTM.encBits
          (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))))
      encBool := by
  let encIn := encProd parityEnc.index
    (encProd Turing.MultiTapeTM.encBits (encProd Turing.MultiTapeTM.encBits
      (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)))
  let encTail1 := encProd Turing.MultiTapeTM.encBits (encProd Turing.MultiTapeTM.encBits
    (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
  let encTail2 := encProd Turing.MultiTapeTM.encBits
    (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  let encTail3 := encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
  have h1 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool × List Bool × List Bool => p.2)
        encIn encTail1 :=
    ComputableInPolyTime.snd parityEnc.index encTail1
  have hy : ComputableInPolyTime (fun p => p.2.1 == encBool true) encIn encBool :=
    ComputableInPolyTime.beq ((ComputableInPolyTime.fst _ _).comp h1) (ComputableInPolyTime.const _)
  have h2 : ComputableInPolyTime (fun p => p.2.2) encIn encTail2 :=
    (ComputableInPolyTime.snd Turing.MultiTapeTM.encBits encTail2).comp h1
  have ht : ComputableInPolyTime (fun p => p.2.2.1 == encBool true) encIn encBool :=
    ComputableInPolyTime.beq ((ComputableInPolyTime.fst _ _).comp h2) (ComputableInPolyTime.const _)
  have h3 : ComputableInPolyTime (fun p => p.2.2.2) encIn encTail3 :=
    (ComputableInPolyTime.snd Turing.MultiTapeTM.encBits encTail3).comp h2
  have hc : ComputableInPolyTime (fun p => p.2.2.2.1 == encBool true) encIn encBool :=
    ComputableInPolyTime.beq ((ComputableInPolyTime.fst _ _).comp h3) (ComputableInPolyTime.const _)
  have hz : ComputableInPolyTime (fun p =>
      (p.2.2.2.2 == encProd encBool encBool (false, true),
       p.2.2.2.2 == encProd encBool encBool (true, false)))
      encIn (encProd encBool encBool) :=
    (ComputableInPolyTime.beq ((ComputableInPolyTime.snd _ _).comp h3)
      (ComputableInPolyTime.const _)).prod
      (ComputableInPolyTime.beq ((ComputableInPolyTime.snd _ _).comp h3)
        (ComputableInPolyTime.const _))
  have hout : ComputableInPolyTime
      (fun q : ((Bool × Bool) × Bool) × (Bool × Bool) =>
        let zx := q.2.1 || q.2.2
        if q.1.2 then zx == xor q.1.1.2 q.1.1.1 else zx == q.1.1.2)
      (encProd (encProd (encProd encBool encBool) encBool) (encProd encBool encBool)) encBool :=
    ComputableInPolyTime.of_finite _
  exact hout.comp (((hy.prod ht).prod hc).prod hz)

private theorem verifierRealizedBy_parityVerWord :
    VerifierRealizedBy paritySigma parityEnc parityVerWord := by
  intro i y t c z
  rcases i with ⟨⟩
  rcases z with ⟨z1, z2⟩
  cases y <;> cases t <;> cases c <;> cases z1 <;> cases z2 <;>
    simp [parityVerWord, parityEnc, paritySigma]

private theorem efficientVerifier_paritySigma : EfficientVerifier paritySigma parityEnc :=
  ⟨parityVerWord, computable_parityVerWord, verifierRealizedBy_parityVerWord⟩

/-- Word-level special-HVZK simulator for `paritySigma`. -/
noncomputable def parityWordSim :
    Unit × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun input => do
    let z₁ ← ProbComp.uniform Bool
    let z₂ ← ProbComp.uniform Bool
    let y := input.2.1 == encBool true
    let c := input.2.2 == encBool true
    pure (encBool (if c then xor (xor z₁ z₂) y else xor z₁ z₂), encProd encBool encBool (z₁, z₂))

private noncomputable def paritySim :
    Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) :=
  fun _ y c => do
    let z₁ ← ProbComp.uniform Bool
    let z₂ ← ProbComp.uniform Bool
    pure (if c then xor (xor z₁ z₂) y else xor z₁ z₂, (z₁, z₂))

private theorem isPPTOn_parityWordSim :
    IsPPTOn (encSimulatorWordInput parityEnc.index)
      (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) parityWordSim := by
  have h2 : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2)
      (encSimulatorWordInput parityEnc.index)
      (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    (ComputableInPolyTime.snd _ _).comp ComputableInPolyTime.id'
  have hyc : ComputableInPolyTime
      (fun input : Unit × List Bool × List Bool =>
        (input.2.1 == encBool true, input.2.2 == encBool true))
      (encSimulatorWordInput parityEnc.index) (encProd encBool encBool) :=
    (ComputableInPolyTime.beq ((ComputableInPolyTime.fst _ _).comp h2)
      (ComputableInPolyTime.const _)).prod
      (ComputableInPolyTime.beq ((ComputableInPolyTime.snd _ _).comp h2)
        (ComputableInPolyTime.const _))
  have hbits : IsPPTOn (encSimulatorWordInput parityEnc.index) (encProd encBool encBool)
      (fun _ => do
        let z₁ ← ProbComp.uniform Bool
        let z₂ ← ProbComp.uniform Bool
        pure (z₁, z₂)) := by
    refine IsPPTOn.bind_with (isPPTOn_uniform_bool _) ?_
    refine IsPPTOn.bind_with (isPPTOn_uniform_bool _) ?_
    exact (ComputableInPolyTime.prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)).isPPTOn
  have hout : ComputableInPolyTime
      (fun q : (Bool × Bool) × (Bool × Bool) =>
        (encBool (if q.1.2 then xor (xor q.2.1 q.2.2) q.1.1 else xor q.2.1 q.2.2),
         encProd encBool encBool (q.2.1, q.2.2)))
      (encProd (encProd encBool encBool) (encProd encBool encBool))
      (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    ComputableInPolyTime.of_finite _
  have hmap := IsPPTOn.map_with
    (f := fun (input : Unit × List Bool × List Bool) (z : Bool × Bool) =>
      let y := input.2.1 == encBool true
      let c := input.2.2 == encBool true
      (encBool (if c then xor (xor z.1 z.2) y else xor z.1 z.2), encProd encBool encBool z))
    hbits
    (by simpa only [Function.comp_def] using
      hout.comp ((hyc.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  refine hmap.congr fun input => ?_
  simp only [parityWordSim, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem wordSim_eval_eq :
    ∀ i y c,
      PMF.map (Prod.map (parityEnc.commitment i) (parityEnc.response i))
          (ProbComp.eval (paritySim i y c)) =
        ProbComp.eval (parityWordSim (i, parityEnc.statement i y, parityEnc.challenge i c)) := by
  intro i y c
  rcases i with ⟨⟩
  have hb : ∀ b : Bool, (encBool b == encBool true) = b := by decide
  simp only [paritySim, parityWordSim, parityEnc, hb, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map]

private theorem isPPT_paritySim : Simulator.IsPPT parityEnc paritySim :=
  Simulator.IsPPT.of_word isPPTOn_parityWordSim wordSim_eval_eq

private noncomputable def paritySimulate : ∀ _ : Unit, Bool → Bool → PMF (Bool × (Bool × Bool)) :=
  fun i y c => ProbComp.eval (paritySim i y c)

private theorem specialHVZK_paritySigma :
    ∀ i, (paritySigma i).SpecialHVZK (parityRel i) (paritySimulate i) := by
  intro i
  rcases i with ⟨⟩
  refine ⟨?_, ?_⟩
  · intro y c tz htz
    simp only [paritySimulate, paritySim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at htz
    rcases htz with ⟨z₁, -, z₂, -, rfl⟩
    cases y <;> cases c <;> cases z₁ <;> cases z₂ <;> simp [paritySigma, Accepts]
  · intro x y hxy c
    ext ⟨t, z⟩
    rcases x with ⟨x1, x2⟩
    rcases z with ⟨z1, z2⟩
    have hxy' : xor x1 x2 = y := hxy
    subst hxy'
    simp only [paritySimulate, paritySim, paritySigma, SigmaProtocol.transcript,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply, Function.comp_def,
      tsum_fintype, Fintype.sum_bool]
    cases c <;> cases t <;> cases x1 <;> cases x2 <;> cases z1 <;> cases z2 <;> norm_num

private theorem complete_paritySigma : ∀ i, (paritySigma i).Complete (parityRel i) :=
  fun i x y hxy c tz htz =>
    (specialHVZK_paritySigma i).accepts y c tz
      ((specialHVZK_paritySigma i).transcript_eq x y hxy c ▸ htz)

private theorem simulatorRealizedBy_paritySim :
    SimulatorRealizedBy paritySimulate paritySim (fun _ => 0) :=
  fun _ _ _ S => by simp [paritySimulate]

private theorem wordSimulatorRealizedBy_parityWordSim :
    WordSimulatorRealizedBy parityEnc paritySimulate parityWordSim (fun _ => 0) :=
  fun i y c S => by simp [← wordSim_eval_eq i y c, paritySimulate]

private theorem negligible_zero : Negligible (fun _ => 0) := fun d => by simp

/-- Concrete word-level transcript indistinguishability for `paritySigma`. -/
theorem wordTranscript_indistinguishableWithin_parity :
    Game.IndistinguishableWithin
      (wordTranscriptRealGame paritySigma parityEnc () (x₀ ()) (y₀ ()) false)
      (wordTranscriptSimGame parityWordSim parityEnc () (y₀ ()) false)
      (Game.WithinTime encBool) (fun _ _ => 0) :=
  wordTranscript_indistinguishableWithin specialHVZK_paritySigma
    wordSimulatorRealizedBy_parityWordSim rel_x₀ false (Game.WithinTime encBool) (fun _ _ => 0)
    (fun _ _ => le_rfl)

example :
    Game.Indistinguishable (wordTranscriptRealGame paritySigma parityEnc () (x₀ ()) (y₀ ()) false)
      (wordTranscriptSimGame parityWordSim parityEnc () (y₀ ()) false) (IsPPT encBool) :=
  wordTranscript_indistinguishable_isPPT_of_withinTime (fun _ _ => 0)
    wordTranscript_indistinguishableWithin_parity (fun _ _ => negligible_zero)

example :
    Game.SuccWithin (simRejectErrorGame paritySigma paritySim () (y₀ ()) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  simRejectError_succWithin specialHVZK_paritySigma simulatorRealizedBy_paritySim () (y₀ ()) true
    (fun _ _ _ => True) (fun _ _ => 0) (fun _ _ => le_rfl)

example :
    Game.IndistinguishableWithin
      (chvzkRealGame paritySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
      (chvzkSimGame parityRel (fun _ => PMF.pure ()) paritySim (σ := Unit))
      (WithinCHVZKPoly parityEnc parityEncW encUnit) (fun _ _ => 0) :=
  chvzk_indistinguishableWithin specialHVZK_paritySigma simulatorRealizedBy_paritySim
    (WithinCHVZKPoly parityEnc parityEncW encUnit) (fun _ _ => 0) (fun _ _ _ _ => le_rfl)

example :
    ComputationalSpecialHVZK paritySigma parityRel parityEnc parityEncW (fun _ => PMF.pure ())
      paritySim (fun _ => 0) :=
  chvzk_computationalSpecialHVZK_of_withinCHVZKPoly isPPT_paritySim
    (simulatorRealizedBy_paritySim.one_sub_le_accepts specialHVZK_paritySigma)
    (fun _ _ => 0)
    (fun encτ => chvzk_indistinguishableWithin specialHVZK_paritySigma simulatorRealizedBy_paritySim
      (WithinCHVZKPoly parityEnc parityEncW encτ) (fun _ _ => 0) (fun _ _ _ _ => le_rfl))
    (fun _ => negligible_zero)

example :
    ∃ verWord,
      ComputableInPolyTime verWord
        (encProd parityEnc.index (encProd Turing.MultiTapeTM.encBits
          (encProd Turing.MultiTapeTM.encBits
            (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))))
        encBool ∧
      Game.SuccWithin
        (wordVerifyErrorGame paritySigma parityEnc verWord () (y₀ ()) true false (x₀ ()))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  efficientVerifier_paritySigma.exists_wordVerifyError_succWithin () (y₀ ()) true false (x₀ ())
    (fun _ _ _ => True)

private noncomputable def paritySampleChallenge : Unit → ProbComp Bool :=
  fun _ => ProbComp.uniform Bool

private theorem isPPT_parityGuessingProver :
    MaliciousProver.IsPPT parityEnc.index
      (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) := by
  refine isPPT_wordGuessingProver ?_ isPPTOn_parityWordSim
  exact IsPPTOn.map (isPPTOn_uniform_bool _) (ComputableInPolyTime.of_finite _)

private theorem paritySimulate_accepts_unique :
    ∀ c₀ : Bool, ∀ tz ∈ (paritySimulate () (y₀ ()) c₀).support,
      ∀ c : Bool, (paritySigma ()).Accepts (y₀ ()) tz.1 c tz.2 ↔ c = c₀ := by
  intro c₀ ⟨t, z⟩ htz c
  simp only [paritySimulate, paritySim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
    PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at htz
  rcases htz with ⟨z₁, -, z₂, -, htz⟩
  cases htz
  cases c₀ <;> cases c <;> cases z₁ <;> cases z₂ <;> simp [paritySigma, Accepts, y₀]

example (n : ℕ) :
    Game.succProbability
      (wordAcceptanceGame paritySigma parityEnc () (y₀ ())
        (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) n) = 1 / 2 := by
  have h := wordAcceptanceGame_wordGuessingProver_eq_inv_card
    (P := paritySigma) (enc := parityEnc) (simulate := paritySimulate)
    (sampleChallenge := paritySampleChallenge) (wordSim := parityWordSim)
    (i := ()) (y := y₀ ())
    (by simp [paritySampleChallenge])
    (fun c₀ => (wordSim_eval_eq () (y₀ ()) c₀).symm)
    paritySimulate_accepts_unique n
  simpa [Fintype.card_bool] using h

example :
    ¬ Game.SuccWithin (wordAcceptanceGame paritySigma parityEnc () (y₀ ()))
        (fun _ (_ : Unit) A => MaliciousProver.IsPPT parityEnc.index A)
        (fun _ _ => (1 / 4 : ℝ≥0)) :=
  not_wordAcceptanceGame_succWithin_lt_inv_card_sub
    (fun i y c tz htz => (specialHVZK_paritySigma i).accepts y c tz htz)
    wordSimulatorRealizedBy_parityWordSim
    (by simp [paritySampleChallenge])
    (y₀ ()) (errBound := 0) le_rfl
    (κ := 0) (r := ()) isPPT_parityGuessingProver
    (by norm_num [Fintype.card_bool])

example :
    ¬ Game.SuccWithin
        (impersonationDirectGame paritySigma (fun _ => PMF.pure (x₀ (), y₀ ()))
          (fun _ => PMF.pure ()))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0)) :=
  not_impersonationDirectGame_succWithin_lt_inv_card
    (fun _ => PMF.pure (x₀ (), y₀ ())) (fun _ => PMF.pure ())
    (fun i y c tz htz => (specialHVZK_paritySigma i).accepts y c tz htz)
    (M := 2) (κ := 0) (r := ())
    (fun _ _ => by simp) trivial (by norm_num)

private noncomputable def leakParitySigma :
    ∀ _ : Unit, SigmaProtocol (Bool × Bool) Bool Bool Bool (Bool × Bool)
  | () =>
      { State := Unit
        commit := fun x _ => PMF.pure (x.1, ())
        respond := fun x _ _ _ => x
        verify := fun y t _ z => (t == z.1) && (xor z.1 z.2 == y) }

private def leakPredWord : Unit × List Bool × List Bool → Bool
  | (_, tW, _) => tW == encBool true

private theorem computable_leakPredWord :
    ComputableInPolyTime leakPredWord
      (encProd parityEnc.index (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits))
      encBool := by
  let encIn := encProd parityEnc.index
    (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
  have h2 : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2) encIn
      (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.id' (encIn := encIn))
  exact ComputableInPolyTime.beq ((ComputableInPolyTime.fst _ _).comp h2)
    (ComputableInPolyTime.const _)

private theorem computable_x₀_word :
    ComputableInPolyTime (fun p : ℕ × Unit => parityEncW p.2 (x₀ p.2))
      (encProd encUnary parityEnc.index) Turing.MultiTapeTM.encBits :=
  ComputableInPolyTime.const (encProd encBool encBool (true, false))

private theorem computable_x₁_word :
    ComputableInPolyTime (fun p : ℕ × Unit => parityEncW p.2 (x₁ p.2))
      (encProd encUnary parityEnc.index) Turing.MultiTapeTM.encBits :=
  ComputableInPolyTime.const (encProd encBool encBool (false, true))

private theorem computable_y₀_word :
    ComputableInPolyTime (fun p : ℕ × Unit => parityEnc.statement p.2 (y₀ p.2))
      (encProd encUnary parityEnc.index) Turing.MultiTapeTM.encBits :=
  ComputableInPolyTime.const (encBool true)

private theorem computable_y₀_idx :
    ComputableInPolyTime (fun i : Unit => parityEnc.statement i (y₀ i))
      parityEnc.index Turing.MultiTapeTM.encBits :=
  ComputableInPolyTime.const (encBool true)

private noncomputable def falseSimWord :
    Unit × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun _ => pure (encBool false, encProd encBool encBool (false, true))

example :
    ¬ Game.IndistinguishableWithin
        (wordTranscriptRealGame leakParitySigma parityEnc () (x₀ ()) (y₀ ()) false)
        (wordTranscriptSimGame falseSimWord parityEnc () (y₀ ()) false)
        (fun _ (_ : Unit) D => IsPPT encBool D)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hreal :
      (leakParitySigma ()).transcript (x₀ ()) (y₀ ()) false = PMF.pure (true, (true, false)) := by
    simp [leakParitySigma, SigmaProtocol.transcript, x₀]
  have hsim : (parityEnc.commitment () true, parityEnc.response () (true, false)) ∉
      (ProbComp.eval (falseSimWord ((), parityEnc.statement () (y₀ ()),
        parityEnc.challenge () false))).support := by
    intro hmem
    simp [falseSimWord, parityEnc] at hmem
  exact not_wordTranscript_indistinguishableWithin_of_eq hreal hsim
    (κ := 0) (r := ())
    (isPPT_wordTargetDistinguisher
      (encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
        (encBool true, encProd encBool encBool (true, false))))
    (by norm_num)

private noncomputable def badRejectSim :
    Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) :=
  fun _ y c => pure (!(if c then y else false), (false, false))

example :
    ¬ Game.IndistinguishableWithin
        (chvzkRealGame paritySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
        (chvzkSimGame parityRel (fun _ => PMF.pure ()) badRejectSim (σ := Unit))
        (fun _ (_ : Unit) A => CHVZKAdversary.IsPPT parityEnc parityEncW encUnit A)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_chvzk_indistinguishableWithin_of_rejecting_sim verifierRealizedBy_parityVerWord
    (complete_paritySigma ()) rel_x₀ ?_ (κ := 0) (r := ())
    (isPPT_verifierCheckAdversary computable_x₀_word computable_y₀_word computable_y₀_idx
      computable_parityVerWord)
    (by norm_num)
  intro c tz htz
  simp only [badRejectSim, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at htz
  cases htz
  cases c <;> simp [paritySigma, Accepts, y₀]

private theorem leakParity_conv_mem {x : Bool × Bool} {y : Bool}
    {conv : Bool × Bool × (Bool × Bool)}
    (hconv : conv ∈ ((leakParitySigma ()).conversation x y).support) :
    conv.1 = x.1 ∧ conv.2.2 = x := by
  rw [SigmaProtocol.conversation] at hconv
  obtain ⟨ts, hts, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hconv
  obtain ⟨c, -, hpure⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrest
  simp only [pure, PMF.mem_support_pure_iff] at hpure
  subst hpure
  simp only [leakParitySigma, PMF.support_pure] at hts
  cases hts
  exact ⟨rfl, rfl⟩

example
    (sim : Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool)) :
    ¬ Game.IndistinguishableWithin
        (chvzkRealGame leakParitySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
        (chvzkSimGame parityRel (fun _ => PMF.pure ()) sim (σ := Unit))
        (fun _ (_ : Unit) A => CHVZKAdversary.IsPPT parityEnc parityEncW encUnit A)
        (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine not_chvzk_indistinguishableWithin_of_witnessLeak rel_x₀ rel_x₁ ?_ ?_ sim
    (κ := 0) (r := ())
    (isPPT_witnessPredAdversary computable_x₀_word computable_y₀_word computable_leakPredWord)
    (isPPT_witnessPredAdversary computable_x₁_word computable_y₀_word computable_leakPredWord)
    (by norm_num)
  · intro t c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₀] using h1
  · intro t c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₁] using h1

private noncomputable def falseWitnessSim :
    Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) :=
  fun _ _ _ => pure (false, (false, true))

example :
    ¬ Game.IndistinguishableWithin
        (chvzkRealGame leakParitySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
        (chvzkSimGame parityRel (fun _ => PMF.pure ()) falseWitnessSim (σ := Unit))
        (fun _ (_ : Unit) A => CHVZKAdversary.IsPPT parityEnc parityEncW encUnit A)
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine not_chvzk_indistinguishableWithin_of_witnessLeak_one rel_x₀ ?_ (sim := falseWitnessSim)
    ?_ (κ := 0) (r := ())
    (isPPT_witnessPredAdversary computable_x₀_word computable_y₀_word computable_leakPredWord)
    (by norm_num)
  · intro t c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₀] using h1
  · intro c tz htz
    simp only [falseWitnessSim, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at htz
    cases htz
    decide

end

end CslibFrontierTests.Crypto.ConcreteSigmaEfficient
