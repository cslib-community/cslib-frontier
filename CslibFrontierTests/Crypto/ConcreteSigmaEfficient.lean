/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Concrete
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.NormNum

/-!
# Concrete tests for efficient Sigma-protocol concrete security

Finite parity-preimage Sigma-protocol instantiations (`Bool × Bool` witnesses with `xor` relation)
verifying concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds, asymptotic
`ComputationalSpecialHVZK` recovery, exact `(Fintype.card Bool)⁻¹ = 1 / 2` guessing sharpness
(for both uniform and deterministic challenge samplers), and certified PPT broken-simulator and
witness-leakage separations with concrete runtime/state resource predicates and zero `False`
premises.
-/

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

namespace CslibFrontierTests.Crypto.ConcreteSigmaEfficient

private def parityRel (_ : Unit) (x : Bool × Bool) (y : Bool) : Prop :=
  xor x.1 x.2 = y

private def parityEnc :
    Encoding Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) where
  index := encUnit
  statement := fun _ => encBool
  commitment := fun _ => encBool
  challenge := fun _ => encBool
  response := fun _ => encProd encBool encBool

private def parityEncW : ∀ _ : Unit, (Bool × Bool) ↪ List Bool :=
  fun _ => encProd encBool encBool

private noncomputable def paritySigma :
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

private def x₀ : ∀ _ : Unit, Bool × Bool := fun _ => (true, false)
private def x₁ : ∀ _ : Unit, Bool × Bool := fun _ => (false, true)
private def y₀ : ∀ _ : Unit, Bool := fun _ => true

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
        (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBool := by
  let eval : Bool × Bool × Bool × Bool × Bool → Bool := fun q =>
    let zx := q.2.2.2.1 || q.2.2.2.2
    if q.2.2.1 then zx == xor q.2.1 q.1 else zx == q.2.1
  have hout : ComputableInPolyTime eval
      (encProd encBool (encProd encBool (encProd encBool (encProd encBool encBool)))) encBool :=
    ComputableInPolyTime.of_finite _
  have hprep : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool × List Bool × List Bool =>
        (p.2.1 == encBool true, p.2.2.1 == encBool true, p.2.2.2.1 == encBool true,
         p.2.2.2.2 == encProd encBool encBool (false, true),
         p.2.2.2.2 == encProd encBool encBool (true, false)))
      (encProd parityEnc.index
        (encProd encBits (encProd encBits (encProd encBits encBits))))
      (encProd encBool (encProd encBool (encProd encBool (encProd encBool encBool)))) := by
    unfold parityEnc
    polytime
  exact hout.comp hprep

private theorem verifierRealizedBy_parityVerWord :
    VerifierRealizedBy paritySigma parityEnc parityVerWord := by
  intro i y t c z
  rcases i with ⟨⟩
  rcases z with ⟨z1, z2⟩
  cases y <;> cases t <;> cases c <;> cases z1 <;> cases z2 <;>
    simp [parityVerWord, parityEnc, paritySigma]

private noncomputable def parityWordSim :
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
      (encProd encBits encBits) parityWordSim := by
  let encodeOut : Bool × Bool × Bool × Bool → List Bool × List Bool := fun q =>
    (encBool (if q.2.1 then xor (xor q.2.2.1 q.2.2.2) q.1 else xor q.2.2.1 q.2.2.2),
     encProd encBool encBool (q.2.2.1, q.2.2.2))
  have hout : ComputableInPolyTime encodeOut
      (encProd encBool (encProd encBool (encProd encBool encBool)))
      (encProd encBits encBits) :=
    ComputableInPolyTime.of_finite _
  have hfn : IsPPTOn (encSimulatorWordInput parityEnc.index) (encProd encBits encBits)
      (fun input => do
        let z₁ ← ProbComp.uniform Bool
        let z₂ ← ProbComp.uniform Bool
        pure (encodeOut (input.2.1 == encBool true, input.2.2 == encBool true, z₁, z₂))) := by
    unfold parityEnc
    ppt
  exact hfn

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

-- Concrete word-level transcript indistinguishability covering the `7`-bit framed transcript word.
example :
    Game.IndistinguishableWithin
      (wordTranscriptRealGame paritySigma parityEnc () (x₀ ()) (y₀ ()) false)
      (wordTranscriptSimGame parityWordSim parityEnc () (y₀ ()) false)
      (Game.WithinTimeUpTo encBool (fun _ => 7)) (fun _ _ => 0) :=
  wordTranscript_indistinguishableWithin (specialHVZK_paritySigma ())
    wordSimulatorRealizedBy_parityWordSim rel_x₀ false
    (Game.WithinTimeUpTo encBool (fun _ => 7)) (fun _ _ => 0) (fun _ _ => le_rfl)

example :
    ∃ program : Unit × List Bool × List Bool → ProbComp (List Bool × List Bool),
      IsPPTOn (encSimulatorWordInput parityEnc.index) (encProd encBits encBits) program ∧
      Game.IndistinguishableWithin
        (wordTranscriptRealGame paritySigma parityEnc () (x₀ ()) (y₀ ()) false)
        (wordTranscriptSimGame program parityEnc () (y₀ ()) false)
        (Game.WithinTimeUpTo encBool (fun _ => 7)) (fun _ _ => 0) := by
  obtain ⟨program, hprog, hwithin⟩ := wordTranscript_indistinguishableWithin_of_simulator
    (specialHVZK_paritySigma ()) isPPT_paritySim simulatorRealizedBy_paritySim
  exact ⟨program, hprog, hwithin rel_x₀ false
    (Game.WithinTimeUpTo encBool (fun _ => 7)) (fun _ _ => 0) (fun _ _ => le_rfl)⟩

-- Local concrete halting-step predicate over `(r.1, r.2)` input-length time envelopes for
-- statistical CHVZK recovery testing (`paritySigma` has `δ = 0`).
private def parityCHVZKStepWithin {τ : Type} (encτ : τ ↪ List Bool) (_ : ℕ)
    (r : (ℕ → ℕ) × (ℕ → ℕ))
    (A : CHVZKAdversary Unit (fun _ => Bool × Bool) (fun _ => Bool)
      (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) τ) : Prop :=
  ComputesInTimeOn (encProd encUnary parityEnc.index) (encProd (encProd encBits encBits) encτ)
    (fun p => r.1 (encProd encUnary parityEnc.index p).length)
    (fun ⟨n, i⟩ =>
      (fun out => ((parityEncW i out.1.1, parityEnc.statement i out.1.2), out.2)) <$>
        (A n i).choose ()) ∧
  ComputesInTimeOn (encCHVZKGuessInput parityEnc encτ) encBool
    (fun g => r.2 (encCHVZKGuessInput parityEnc encτ g).length)
    (fun g => (A g.secParam g.index).guess g.state (g.commitment, g.challenge, g.response))

example :
    Game.IndistinguishableWithin
      (chvzkRealGame paritySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
      (chvzkSimGame parityRel (fun _ => PMF.pure ()) paritySim (σ := Unit))
      (parityCHVZKStepWithin encUnit) (fun _ _ => 0) :=
  chvzk_indistinguishableWithin specialHVZK_paritySigma simulatorRealizedBy_paritySim
    (parityCHVZKStepWithin encUnit) (fun _ _ => 0) (fun _ _ _ _ => le_rfl)

example :
    ComputationalSpecialHVZK paritySigma parityRel parityEnc parityEncW (fun _ => PMF.pure ())
      paritySim (fun _ => 0) := by
  refine chvzk_computationalSpecialHVZK_of_indistinguishableWithin isPPT_paritySim
    (simulatorRealizedBy_paritySim.one_sub_le_accepts specialHVZK_paritySigma)
    parityCHVZKStepWithin
    (fun s => ∃ rc rg, s = (fun _ => (rc, rg)) ∧ PolyBounded id rc ∧ PolyBounded id rg)
    (fun _ _ => 0)
    (fun encτ => chvzk_indistinguishableWithin specialHVZK_paritySigma
      simulatorRealizedBy_paritySim (parityCHVZKStepWithin encτ) (fun _ _ => 0)
      (fun _ _ _ _ => le_rfl))
    ?_
    (fun _ _ => Cslib.Crypto.negligible_zero)
  intro τ encτ A hA
  obtain ⟨Tc, hTc, hcompC⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨Tg, hTg, hcompG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cg, dg, hleg⟩ := hTg.exists_le
  let rc : ℕ → ℕ := fun m => cc * (m + 1) ^ dc
  let rg : ℕ → ℕ := fun m => cg * (m + 1) ^ dg
  have hrc : PolyBounded id rc := PolyBounded.of_forall_le cc dc fun _ => le_rfl
  have hrg : PolyBounded id rg := PolyBounded.of_forall_le cg dg fun _ => le_rfl
  exact ⟨fun _ => (rc, rg), ⟨rc, rg, rfl, hrc, hrg⟩,
    fun _ => ⟨hcompC.mono hlec, hcompG.mono hleg⟩⟩

-- Exercise `EfficientSpecialHVZK.exists_chvzk_indistinguishableWithin` feeding straight into
-- `chvzk_computationalSpecialHVZK_of_indistinguishableWithin` (witnessing uniform `sim` across
-- all state types `τ`).
example :
    ∃ sim : Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool),
      ComputationalSpecialHVZK paritySigma parityRel parityEnc parityEncW (fun _ => PMF.pure ())
        sim (fun _ => 0) := by
  have heff : EfficientSpecialHVZK paritySigma parityRel parityEnc paritySimulate (fun _ => 0) :=
    ⟨specialHVZK_paritySigma, paritySim, isPPT_paritySim, simulatorRealizedBy_paritySim⟩
  obtain ⟨sim, hppt, hacc, hbound⟩ := heff.exists_chvzk_indistinguishableWithin
    (Resource := (ℕ → ℕ) × (ℕ → ℕ))
  refine ⟨sim, chvzk_computationalSpecialHVZK_of_indistinguishableWithin hppt hacc
    parityCHVZKStepWithin
    (fun s => ∃ rc rg, s = (fun _ => (rc, rg)) ∧ PolyBounded id rc ∧ PolyBounded id rg)
    (fun _ _ => 0)
    (fun encτ => hbound (fun _ => PMF.pure ()) (parityCHVZKStepWithin encτ) (fun _ _ => 0)
      (fun _ _ _ _ => le_rfl))
    ?_
    (fun _ _ => Cslib.Crypto.negligible_zero)⟩
  intro τ encτ A hA
  obtain ⟨Tc, hTc, hcompC⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨Tg, hTg, hcompG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cg, dg, hleg⟩ := hTg.exists_le
  let rc : ℕ → ℕ := fun m => cc * (m + 1) ^ dc
  let rg : ℕ → ℕ := fun m => cg * (m + 1) ^ dg
  exact ⟨fun _ => (rc, rg), ⟨rc, rg, rfl, PolyBounded.of_forall_le cc dc fun _ => le_rfl,
    PolyBounded.of_forall_le cg dg fun _ => le_rfl⟩,
    fun _ => ⟨hcompC.mono hlec, hcompG.mono hleg⟩⟩

private noncomputable def paritySampleChallenge : Unit → ProbComp Bool :=
  fun _ => ProbComp.uniform Bool

private noncomputable def parityConstChallenge : Unit → ProbComp Bool :=
  fun _ => pure true

private theorem isPPT_parityGuessingProver :
    MaliciousProver.IsPPT parityEnc.index
      (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) := by
  refine isPPT_wordGuessingProver ?_ isPPTOn_parityWordSim
  unfold paritySampleChallenge parityEnc
  ppt

private theorem isPPT_parityConstGuessingProver :
    MaliciousProver.IsPPT parityEnc.index
      (wordGuessingProver parityEnc parityConstChallenge parityWordSim) := by
  refine isPPT_wordGuessingProver ?_ isPPTOn_parityWordSim
  unfold parityConstChallenge parityEnc
  have hpure : ComputableInPolyTime (fun _ : Unit => encBool true) encUnit encBits :=
    ComputableInPolyTime.const _
  ppt

private theorem paritySimulate_accepts_unique :
    ∀ c₀ : Bool, ∀ tz ∈ (paritySimulate () (y₀ ()) c₀).support,
      ∀ c : Bool, (paritySigma ()).Accepts (y₀ ()) tz.1 c tz.2 ↔ c = c₀ := by
  intro c₀ ⟨t, z⟩ htz c
  simp only [paritySimulate, paritySim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
    PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at htz
  rcases htz with ⟨z₁, -, z₂, -, htz⟩
  cases htz
  cases c₀ <;> cases c <;> cases z₁ <;> cases z₂ <;> simp [paritySigma, Accepts, y₀]

private theorem parity_wordAcceptanceGame_eq (n : ℕ) :
    Game.succProbability
      (wordAcceptanceGame paritySigma parityEnc () (y₀ ())
        (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) n) = 1 / 2 := by
  have h := wordAcceptanceGame_wordGuessingProver_eq_inv_card
    (P := paritySigma) (enc := parityEnc) (simulate := paritySimulate)
    (sampleChallenge := paritySampleChallenge) (wordSim := parityWordSim)
    (i := ()) (y := y₀ ())
    (fun c₀ _ => (wordSim_eval_eq () (y₀ ()) c₀).symm)
    (fun c₀ _ => paritySimulate_accepts_unique c₀) n
  simpa [Fintype.card_bool] using h

/-- Exact `1 / 2` acceptance sharpness and strict PPT certification for the parity
word-guessing prover. -/
public theorem parity_wordGuessing_sharpness_witness :
    ∃ (P : ∀ _ : Unit, SigmaProtocol (Bool × Bool) Bool Bool Bool (Bool × Bool))
      (enc : Encoding Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool))
      (sampleChallenge : Unit → ProbComp Bool)
      (wordSim : Unit × List Bool × List Bool → ProbComp (List Bool × List Bool)),
      MaliciousProver.IsPPT enc.index (wordGuessingProver enc sampleChallenge wordSim) ∧
      ∀ n, Game.succProbability
        (wordAcceptanceGame P enc () true (wordGuessingProver enc sampleChallenge wordSim) n) =
          1 / 2 :=
  ⟨paritySigma, parityEnc, paritySampleChallenge, parityWordSim,
    isPPT_parityGuessingProver, parity_wordAcceptanceGame_eq⟩

-- Exact `1 / 2` sharpness and PPT certification also hold for a deterministic challenge sampler.
example (n : ℕ) :
    MaliciousProver.IsPPT parityEnc.index
      (wordGuessingProver parityEnc parityConstChallenge parityWordSim) ∧
    Game.succProbability
      (wordAcceptanceGame paritySigma parityEnc () (y₀ ())
        (wordGuessingProver parityEnc parityConstChallenge parityWordSim) n) = 1 / 2 := by
  have h := wordAcceptanceGame_wordGuessingProver_eq_inv_card
    (P := paritySigma) (enc := parityEnc) (simulate := paritySimulate)
    (sampleChallenge := parityConstChallenge) (wordSim := parityWordSim)
    (i := ()) (y := y₀ ())
    (fun c₀ _ => (wordSim_eval_eq () (y₀ ()) c₀).symm)
    (fun c₀ _ => paritySimulate_accepts_unique c₀) n
  exact ⟨isPPT_parityConstGuessingProver, by simpa [Fintype.card_bool] using h⟩

private def parityProverTimeWithin (_ : ℕ) (t : ℕ) (A : MaliciousProver Unit) : Prop :=
  (∃ Tc, (∀ p : Unit × List Bool, (encProd parityEnc.index encBits p).length ≤ 2 → Tc p ≤ t) ∧
    ComputesInTimeOn (encProd parityEnc.index encBits) (encProd encBits encBits) Tc
      fun (i, y) => A.commit i y) ∧
  (∃ Tr, (∀ p : Unit × List Bool × List Bool,
      (encProd parityEnc.index (encProd encBits encBits) p).length ≤ 11 → Tr p ≤ t) ∧
    ComputesInTimeOn (encProd parityEnc.index (encProd encBits encBits)) encBits Tr
      fun (i, s, c) => A.respond i s c)

private theorem exists_parityProverTimeWithin_zero :
    ∃ t : ℕ, parityProverTimeWithin 0 t
      (wordGuessingProver parityEnc paritySampleChallenge parityWordSim) := by
  obtain ⟨Tc, hTc, hcompC⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPT_parityGuessingProver.commit
  obtain ⟨Tr, hTr, hcompR⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp isPPT_parityGuessingProver.respond
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cr, dr, hler⟩ := hTr.exists_le
  refine ⟨max (cc * (2 + 1) ^ dc) (cr * (11 + 1) ^ dr),
    ⟨Tc, fun p hp => (hlec p).trans ((Nat.mul_le_mul_left cc
        (Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) dc)).trans (le_max_left _ _)), hcompC⟩,
    ⟨Tr, fun p hp => (hler p).trans ((Nat.mul_le_mul_left cr
        (Nat.pow_le_pow_left (Nat.add_le_add_right hp 1) dr)).trans (le_max_right _ _)), hcompR⟩⟩

example :
    ¬ Game.SuccWithin (wordAcceptanceGame paritySigma parityEnc () (y₀ ()))
        parityProverTimeWithin (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨t, ht⟩ := exists_parityProverTimeWithin_zero
  exact not_wordAcceptanceGame_succWithin_lt_one_sub_div_card (y₀ ())
    (fun c _ tz htz => (specialHVZK_paritySigma ()).accepts (y₀ ()) c tz htz)
    wordSimulatorRealizedBy_parityWordSim (errBound := 0) le_rfl
    (ε := fun _ _ => (1 / 4 : ℝ≥0)) (κ := 0) (r := t) ht
    (by norm_num [Fintype.card_bool])

private def parityImpWithin (_ : ℕ) (sim : ∀ _ : Unit, Bool → Bool → PMF (Bool × (Bool × Bool)))
    (A : ℕ → (i : Unit) → Impersonator Bool Bool Bool (Bool × Bool)) : Prop :=
  A = familyGuessingImpersonator sim

example :
    ¬ Game.SuccWithin
        (impersonationDirectGame paritySigma (fun _ => PMF.pure (x₀ (), y₀ ()))
          (fun _ => PMF.pure ()))
        parityImpWithin (fun _ _ => (1 / 3 : ℝ≥0)) :=
  not_impersonationDirectGame_succWithin_lt_inv_card
    (fun _ => PMF.pure (x₀ (), y₀ ())) (fun _ => PMF.pure ())
    (fun _ _ y c tz htz => (specialHVZK_paritySigma ()).accepts y c tz htz)
    (M := 2) (κ := 0) (r := paritySimulate)
    (fun _ _ => by simp)
    rfl
    (by norm_num)

private noncomputable def leakParitySigma :
    ∀ _ : Unit, SigmaProtocol (Bool × Bool) Bool Bool Bool (Bool × Bool)
  | () =>
      { State := Unit
        commit := fun x _ => PMF.pure (x.1, ())
        respond := fun x _ _ _ => x
        verify := fun y t _ z => (t == z.1) && (xor z.1 z.2 == y) }

private def leakPredWord : Unit × List Bool × List Bool × List Bool → Bool
  | (_, tW, _, _) => tW == encBool true

private def parityVerConvPred : Unit × List Bool × List Bool × List Bool → Bool
  | (i, tW, cW, zW) => parityVerWord (i, parityEnc.statement i (y₀ i), tW, cW, zW)

private theorem computable_leakPredWord :
    ComputableInPolyTime leakPredWord
      (encProd parityEnc.index (encProd encBits (encProd encBits encBits)))
      encBool := by
  unfold leakPredWord parityEnc
  polytime

private theorem computable_parityVerConvPred :
    ComputableInPolyTime parityVerConvPred
      (encProd parityEnc.index (encProd encBits (encProd encBits encBits)))
      encBool := by
  have hc := computable_parityVerWord
  unfold parityEnc at hc
  have hprep : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool × List Bool =>
        (p.1, parityEnc.statement p.1 (y₀ p.1), p.2.1, p.2.2.1, p.2.2.2))
      (encProd encUnit (encProd encBits (encProd encBits encBits)))
      (encProd encUnit (encProd encBits (encProd encBits (encProd encBits encBits)))) := by
    unfold parityEnc y₀
    polytime
  exact hc.comp hprep

private theorem computable_x₀_word :
    ComputableInPolyTime (fun i : Unit => parityEncW i (x₀ i))
      parityEnc.index encBits :=
  ComputableInPolyTime.const (encProd encBool encBool (true, false))

private theorem computable_x₁_word :
    ComputableInPolyTime (fun i : Unit => parityEncW i (x₁ i))
      parityEnc.index encBits :=
  ComputableInPolyTime.const (encProd encBool encBool (false, true))

private theorem computable_y₀_word :
    ComputableInPolyTime (fun i : Unit => parityEnc.statement i (y₀ i))
      parityEnc.index encBits :=
  ComputableInPolyTime.const (encBool true)

private noncomputable def falseSimWord :
    Unit × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun _ => pure (encBool false, encProd encBool encBool (false, true))

example :
    ¬ Game.IndistinguishableWithin
        (wordTranscriptRealGame leakParitySigma parityEnc () (x₀ ()) (y₀ ()) false)
        (wordTranscriptSimGame falseSimWord parityEnc () (y₀ ()) false)
        (Game.WithinTimeUpTo encBool (fun _ => 7))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hreal :
      (leakParitySigma ()).transcript (x₀ ()) (y₀ ()) false = PMF.pure (true, (true, false)) := by
    simp [leakParitySigma, SigmaProtocol.transcript, x₀]
  have hsim : (parityEnc.commitment () true, parityEnc.response () (true, false)) ∉
      (ProbComp.eval (falseSimWord ((), parityEnc.statement () (y₀ ()),
        parityEnc.challenge () false))).support := by
    intro hmem
    simp [falseSimWord, parityEnc] at hmem
  have hppt : IsPPT encBool (fun _ w => pure (decide (w =
      encProd encBits encBits
        (parityEnc.commitment () true, parityEnc.response () (true, false))))) := by
    ppt
  obtain ⟨T, hT, hcomp⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hppt
  obtain ⟨c, d, hle⟩ := hT.exists_le
  exact not_wordTranscript_indistinguishableWithin_of_eq hreal hsim
    (Within := Game.WithinTimeUpTo encBool (fun _ => 7)) (κ := 0) (r := c * (0 + 7 + 1) ^ d)
    ⟨T, fun m hm => (hle (0, m)).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hm 0) 1) d)), hcomp⟩
    (by norm_num)

private def parityCHVZKTimeWithin (n t : ℕ)
    (A : CHVZKAdversary Unit (fun _ => Bool × Bool) (fun _ => Bool)
      (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) Unit) : Prop :=
  (∃ Tc, (∀ p : ℕ × Unit, p.1 = n → Tc p ≤ t) ∧
    ComputesInTimeOn (encProd encUnary parityEnc.index) (encProd (encProd encBits encBits) encUnit)
      Tc (fun ⟨n', i⟩ =>
        (fun out => ((parityEncW i out.1.1, parityEnc.statement i out.1.2), out.2)) <$>
          (A n' i).choose ())) ∧
  (∃ Tg, (∀ g : CHVZKGuessInput Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) Unit,
      (encCHVZKGuessInput parityEnc encUnit g).length ≤ 2 * n + 13 → Tg g ≤ t) ∧
    ComputesInTimeOn (encCHVZKGuessInput parityEnc encUnit) encBool Tg
      fun g => (A g.secParam g.index).guess g.state (g.commitment, g.challenge, g.response))

private theorem exists_parityCHVZKTimeWithin_zero
    {A : CHVZKAdversary Unit (fun _ => Bool × Bool) (fun _ => Bool)
      (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) Unit}
    (hA : CHVZKAdversary.IsPPT parityEnc parityEncW encUnit A) :
    ∃ t, parityCHVZKTimeWithin 0 t A := by
  obtain ⟨Tc, hTc, hcompC⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.choose
  obtain ⟨Tg, hTg, hcompG⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hA.guess
  obtain ⟨cc, dc, hlec⟩ := hTc.exists_le
  obtain ⟨cg, dg, hleg⟩ := hTg.exists_le
  refine ⟨max (cc * (1 + 1) ^ dc) (cg * (13 + 1) ^ dg),
    ⟨Tc, fun ⟨n', i⟩ hn => ?_, hcompC⟩, ⟨Tg, fun g hg => ?_, hcompG⟩⟩
  · subst hn
    have hlen : (encProd encUnary parityEnc.index (0, i)).length = 1 := by
      rcases i with ⟨⟩
      simp [parityEnc]
    exact (hlec (0, i)).trans ((Nat.mul_le_mul_left cc
      (Nat.pow_le_pow_left (by omega) dc)).trans (le_max_left _ _))
  · exact (hleg g).trans ((Nat.mul_le_mul_left cg
      (Nat.pow_le_pow_left (by omega) dg)).trans (le_max_right _ _))

private noncomputable def badRejectSim :
    Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) :=
  fun _ y c => pure (!(if c then y else false), (false, false))

example :
    ¬ Game.IndistinguishableWithin
        (chvzkRealGame paritySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
        (chvzkSimGame parityRel (fun _ => PMF.pure ()) badRejectSim (σ := Unit))
        parityCHVZKTimeWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨t, ht⟩ := exists_parityCHVZKTimeWithin_zero
    (isPPT_conversationPredAdversary computable_x₀_word computable_y₀_word
      computable_parityVerConvPred)
  refine not_chvzk_indistinguishableWithin_of_rejecting_sim verifierRealizedBy_parityVerWord
    (fun _ _ => complete_paritySigma ()) (fun _ _ => rel_x₀) ?_ (κ := 0) (r := t) ht
    (by norm_num)
  intro _ _ c tz htz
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
        parityCHVZKTimeWithin (fun _ _ => (1 / 4 : ℝ≥0)) := by
  obtain ⟨t₀, ht₀⟩ := exists_parityCHVZKTimeWithin_zero
    (isPPT_conversationPredAdversary computable_x₀_word computable_y₀_word computable_leakPredWord)
  obtain ⟨t₁, ht₁⟩ := exists_parityCHVZKTimeWithin_zero
    (isPPT_conversationPredAdversary computable_x₁_word computable_y₀_word computable_leakPredWord)
  let t := max t₀ t₁
  have hmono : ∀ {A t'}, parityCHVZKTimeWithin 0 t' A → t' ≤ t → parityCHVZKTimeWithin 0 t A := by
    rintro A t' ⟨⟨Tc, hTc, hcompC⟩, ⟨Tg, hTg, hcompG⟩⟩ hle
    exact ⟨⟨Tc, fun p hp => (hTc p hp).trans hle, hcompC⟩,
      ⟨Tg, fun g hg => (hTg g hg).trans hle, hcompG⟩⟩
  refine not_chvzk_indistinguishableWithin_of_witnessLeak (fun _ _ => rel_x₀) (fun _ _ => rel_x₁)
    ?_ ?_ sim (κ := 0) (r := t) (hmono ht₀ (le_max_left _ _)) (hmono ht₁ (le_max_right _ _))
    (by norm_num)
  · intro _ _ t' c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₀] using h1
  · intro _ _ t' c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₁] using h1

private noncomputable def falseWitnessSim :
    Simulator Unit (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) (fun _ => Bool × Bool) :=
  fun _ _ _ => pure (false, (false, true))

example :
    ¬ Game.IndistinguishableWithin
        (chvzkRealGame leakParitySigma parityRel (fun _ => PMF.pure ()) (σ := Unit))
        (chvzkSimGame parityRel (fun _ => PMF.pure ()) falseWitnessSim (σ := Unit))
        parityCHVZKTimeWithin (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨t, ht⟩ := exists_parityCHVZKTimeWithin_zero
    (isPPT_conversationPredAdversary computable_x₀_word computable_y₀_word computable_leakPredWord)
  refine not_chvzk_indistinguishableWithin_of_conversationPred (fun _ _ => rel_x₀) ?_
    (sim := falseWitnessSim) ?_ (κ := 0) (r := t) ht (by norm_num)
  · intro _ _ t' c z hconv
    obtain ⟨h1, _⟩ := leakParity_conv_mem hconv
    simpa [leakPredWord, parityEnc, x₀] using h1
  · intro _ _ c tz htz
    simp only [falseWitnessSim, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at htz
    cases htz
    simp [leakPredWord, parityEnc]

end CslibFrontierTests.Crypto.ConcreteSigmaEfficient
