/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.ABY
import CslibFrontier.Crypto.Protocols.MPC.ABY.Concrete
import CslibFrontier.Crypto.Protocols.MPC.WorldPerturbation

/-!
# Concrete and Boundary Tests for ABY 2PC Share Conversions

Concrete evaluations and non-vacuity boundary witnesses for `Cslib.Crypto.Protocols.MPC.ABY`:

1. **Concrete `k = 4` (`ZMod 16`), `x = 11` (`1011₂`, LSB-first `![true, true, false, true]`):**
   verifies `BitString.equivZModPow2`, `a2y`, `a2b`, `y2b`, explicit `b2a` `batchOTAnswer` trace
   (`![14, 12, 15, 3]`), `b2a` output shares `(15, 12)` summing to `11`, `y2a`, `y2aViaB2A`,
   and `b2y`.
2. **`PointPermute.decodeWord` concrete evaluation (`κ = 1`, `BitString 2` keys):** directly
   evaluates `PointPermute.decodeWord` on a 4-wire `YShare 4 (BitString 2)` encoding `1011₂`.
3. **Negative and boundary witnesses:**
   - Corrupted `YShare` fails `YShare.Valid` (`badYShare_not_valid`).
   - `k = 0` (`ZMod 1`, `BitString 0`) and `k = 1` (`ZMod 2`, `BitString 1`) concrete checks for
     `b2a` and `a2y`, plus concrete support witnesses for `b2aProtocol 0`, `b2aProtocol 4`, and
     `y2aViaB2AProtocol 4 (ZMod 16)`.
4. **Concrete security, perturbation, and sharpness checks (`ABY.Concrete`):**
   non-vacuous `example` witnesses for `y2b_indistinguishableWithin`,
   `b2yComposeSeqBatchOT_sub_indistinguishableWithin`, `b2a_worldPerturbed_indistinguishableWithin`
   paired with `closeTo_batchOTWorld_noisyZero`, exact breaks `advantage_b2y_leakyOT_eq` /
   `not_b2y_leakyOT_indistinguishableWithin_lt`, `advantage_unmaskedB2A_eq` /
   `not_unmaskedB2A_indistinguishableWithin_lt`, `advantage_b2a_noisyZero_eq`, and
   `y2b_flipYShareBit0_error`.
-/

namespace CslibFrontierTests.Crypto.ABY

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.ABY Cslib.Probability
open scoped NNReal ENNReal

public section

section ConcreteWitnessK4

/-- Target 4-bit vector for `x = 11` (`1011₂`, LSB first). -/
@[expose] def x11Bits : BitString 4 := ![true, true, false, true]

/-- Concrete arithmetic share `(7, 4)` of `x = 11` in `ZMod 16` (`k = 4`). -/
@[expose] def witnessAShare : AShare 4 where
  share0 := (7 : ZMod 16)
  share1 := (4 : ZMod 16)

/-- Concrete garbler wire keys and permutation bits for `k = 4` (`L = ZMod 16`). -/
@[expose] def witnessGarbler : YGarblerShare 4 (ZMod 16) where
  key j b := if b then (j.val + 5 : ZMod 16) else (j.val + 1 : ZMod 16)
  perm := ![true, false, true, false]

/-- Concrete `P₀` OT masking coins `r = ![3, 6, 1, 5]` in `ZMod 16` for `b2a`. -/
@[expose] def witnessOTCoins : Fin 4 → ZMod 16 := ![3, 6, 1, 5]

/-- Concrete `Y2A` additive mask `r = 9` in `ZMod 16`. -/
@[expose] def witnessY2AMask : ZMod 16 := 9

/-- Concrete `k = 4`, `x = 11` witness verifying `BitString.equivZModPow2`, `a2y`, `a2b`, `y2b`,
the exact `batchOTAnswer` trace `![14, 12, 15, 3]`, `b2a`, `y2a`, and `y2aViaB2A`. -/
theorem witness_k4_x11 :
    let y := a2y witnessAShare witnessGarbler
    let b := y2b y
    let otQuery : (s : Fin 2) → (batchOTSpec 4 (ZMod 16)).Query () s :=
      Fin.cases (fun j c => b2aBitOffer 4 j (b.share0 j) (witnessOTCoins j) c) (fun _ => b.share1)
    let otAns : Fin 4 → ZMod 16 := batchOTAnswer otQuery 1
    let aOut := b2a 4 b witnessOTCoins
    witnessAShare.secret = (11 : ZMod 16) ∧
      (BitString.equivZModPow2 4).symm (11 : ZMod 16) = x11Bits ∧
      y.Valid x11Bits ∧
      b.secret = x11Bits ∧
      (a2b witnessAShare witnessGarbler).secret = x11Bits ∧
      otAns = ![14, 12, 15, 3] ∧
      aOut = ⟨(15 : ZMod 16), (12 : ZMod 16)⟩ ∧
      aOut.secret = (11 : ZMod 16) ∧
      (y2b (a2y aOut witnessGarbler)).secret = x11Bits ∧
      (y2a 4 y witnessY2AMask).secret = (11 : ZMod 16) ∧
      (y2aViaB2A 4 y witnessOTCoins).secret = (11 : ZMod 16) := by
  have hx : (BitString.equivZModPow2 4).symm witnessAShare.secret = x11Bits := by
    ext j
    fin_cases j <;> decide
  have hy : (a2y witnessAShare witnessGarbler).Valid x11Bits :=
    hx ▸ a2y_correct witnessAShare witnessGarbler
  have hb : (y2b (a2y witnessAShare witnessGarbler)).secret = x11Bits := y2b_correct hy
  refine ⟨by decide, hx, hy, hb, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext j
    fin_cases j <;> decide
  · refine AShare.ext (by decide) (by decide)
  · decide
  · ext j
    fin_cases j <;> decide
  · decide
  · decide

/-- Concrete garbler with `BitString 2` keys (`κ = 1`) for testing `PointPermute.decodeWord`. -/
@[expose] def witnessBitStringGarbler : YGarblerShare 4 (BitString 2) where
  key j b := ![b, j.val % 2 == 1]
  perm := ![true, false, true, false]

/-- Concrete evaluation of `PointPermute.decodeWord` on `a2y witnessAShare witnessBitStringGarbler`
decodes the exact 4-bit list `[true, true, false, true]` (`x = 11`). -/
theorem witness_decodeWord_k4_x11 :
    let y := a2y witnessAShare witnessBitStringGarbler
    PointPermute.decodeWord (List.ofFn y.garbler.perm)
        (List.ofFn fun j => labelBits (y.active j)).flatten =
      some [true, true, false, true] := by
  dsimp only
  rw [y2b_decodeWord_eq]
  have hb : (y2b (a2y witnessAShare witnessBitStringGarbler)).secret = x11Bits := by
    rw [y2b_correct (a2y_correct witnessAShare witnessBitStringGarbler)]
    ext j
    fin_cases j <;> decide
  rw [hb]
  decide

end ConcreteWitnessK4

section NegativeAndBoundary

/-- Corrupted `YShare` obtained by flipping wire `0`'s active colour bit. -/
@[expose] def badYShare : YShare 4 (ZMod 16) where
  garbler := witnessGarbler
  active j :=
    let lbl := (a2y witnessAShare witnessGarbler).active j
    if j = 0 then (lbl.1, !lbl.2) else lbl

/-- Flipping wire `0`'s active colour bit violates `YShare.Valid x11Bits` and changes the decoded
secret. -/
theorem badYShare_not_valid :
    ¬ badYShare.Valid x11Bits ∧ badYShare.secret ≠ x11Bits := by
  have hneq : badYShare.secret 0 ≠ x11Bits 0 := by decide
  refine ⟨fun hv => hneq (congrFun (badYShare.secret_of_valid hv) 0),
    fun heq => hneq (congrFun heq 0)⟩

/-- Boundary `k = 0` (`ZMod 1`) concrete support execution of `b2aProtocol 0`: outputs sum to
`0 : ZMod 1`. -/
theorem witness_b2aProtocol_k0 :
    ∃ res ∈ ((b2aProtocol 0).evalWith (batchOTWorld 0 (ZMod 1)) (fun _ => Fin.elim0)).support,
      res.2 0 + res.2 1 = (0 : ZMod 1) := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((b2aProtocol 0).evalWith (batchOTWorld 0 (ZMod 1)) (fun _ => Fin.elim0))
  refine ⟨res, hres, ?_⟩
  rw [b2aProtocol_correct 0 _ hres]
  decide

/-- Boundary `k = 1` (`ZMod 2`) concrete `b2a` and `a2y` evaluation on bit `true`. -/
theorem witness_k1_true :
    let b : BShare 1 := ⟨![true], ![false]⟩
    let r : Fin 1 → ZMod 2 := ![1]
    let g : YGarblerShare 1 Bool := ⟨fun _ x => x, ![true]⟩
    (b2a 1 b r).secret = (1 : ZMod 2) ∧
      (b2y b g).Valid ![true] ∧
      (a2b (b2a 1 b r) g).secret = ![true] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro j
    fin_cases j
    decide
  · ext j
    fin_cases j
    decide

/-- End-to-end support execution witness for `b2aProtocol 4` on `b = y2b (a2y witnessAShare ...)`:
every supported run outputs arithmetic shares summing to `11 : ZMod 16`. -/
theorem witness_b2aProtocol_k4 :
    let b := y2b (a2y witnessAShare witnessGarbler)
    let x : Fin 2 → BitString 4 := Fin.cases b.share0 (fun _ => b.share1)
    ∃ res ∈ ((b2aProtocol 4).evalWith (batchOTWorld 4 (ZMod 16)) x).support,
      res.2 0 + res.2 1 = (11 : ZMod 16) := by
  let b := y2b (a2y witnessAShare witnessGarbler)
  let x : Fin 2 → BitString 4 := Fin.cases b.share0 (fun _ => b.share1)
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((b2aProtocol 4).evalWith (batchOTWorld 4 (ZMod 16)) x)
  refine ⟨res, hres, ?_⟩
  rw [b2aProtocol_correct 4 x hres]
  have hsec : x 0 + x 1 = (BitString.equivZModPow2 4).symm witnessAShare.secret := by
    change b.secret = _
    exact y2b_correct (a2y_correct witnessAShare witnessGarbler)
  rw [hsec, Equiv.apply_symm_apply]
  decide

/-- End-to-end support execution witness for the interactive `Y2A = B2A ∘ Y2B` protocol
`y2aViaB2AProtocol 4 (ZMod 16)` on `y = a2y witnessAShare witnessGarbler`: outputs sum to
`11 : ZMod 16`. -/
theorem witness_y2aViaB2AProtocol_k4 :
    let y := a2y witnessAShare witnessGarbler
    let x : (i : Fin 2) → YaoPartyType 4 (ZMod 16) i := Fin.cases y.garbler (fun _ => y.active)
    ∃ res ∈ ((y2aViaB2AProtocol 4 (ZMod 16)).evalWith (batchOTWorld 4 (ZMod 16)) x).support,
      res.2 0 + res.2 1 = (11 : ZMod 16) := by
  let y := a2y witnessAShare witnessGarbler
  let x : (i : Fin 2) → YaoPartyType 4 (ZMod 16) i := Fin.cases y.garbler (fun _ => y.active)
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((y2aViaB2AProtocol 4 (ZMod 16)).evalWith (batchOTWorld 4 (ZMod 16)) x)
  refine ⟨res, hres, ?_⟩
  rw [y2aViaB2AProtocol_correct 4 (ZMod 16) y _ (a2y_correct witnessAShare witnessGarbler) hres,
    Equiv.apply_symm_apply]
  decide

end NegativeAndBoundary

end

section ConcreteSecurityAndSeparations

example :
    let y := a2y witnessAShare witnessGarbler
    let x : (n : ℕ) → (i : Fin 2) → YaoPartyType 4 (ZMod 16) i :=
      fun _ => Fin.cases y.garbler (fun _ => y.active)
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => y2bFunctionality 4 (ZMod 16)) (fun _ => {1})
        (fun _ => y2bSim 4 (ZMod 16) {1}) x)
      (composeOuterRealGame (fun _ => y2bProtocol 4 (ZMod 16)) (fun _ => noOracleWorld)
        (fun _ => {1}) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  y2b_indistinguishableWithin (fun _ => 4) (fun _ => ZMod 16) {1} _ _

example (x : (n : ℕ) → (i : Fin 2) → BitString 2) :
    let M := BitString 2 × Bool
    let scOT : Schedule 2 (otSpec M) :=
      [Round.oracle (spec := otSpec M) () (Function.Embedding.refl (Fin 2))]
    let otSub : Protocol 2 (otSpec M) scOT (OTIn M) (fun _ => Unit) (OTOut M) :=
      { sampleCoins _ := pure ()
        steps := Steps.oracle (spec := otSpec M) (op := ())
          (parties := Function.Embedding.refl (Fin 2))
          (fun s st => (st.1 : (otSpec M).Query () s)) (Steps.done fun _ p => p.2 _ rfl) }
    let noisySingleOTWorld : MultiOracleWorld (otSpec M) := fun _ q => do
      let fail ← (fun u : Fin 4 => decide (u.val < 1)) <$> ProbComp.unifFin 3
      pure (if fail then fun s => Fin.cases (motive := fun s => (otSpec M).Answer () s)
        () (fun _ => (fun _ => false, false)) s else otOutputs q)
    let otSubSim (J : Finset (Fin 2)) :
        CoalitionSimulator scOT (OTIn M) (fun _ => Unit) (OTOut M) J :=
      fun q out => pure fun i =>
        { input := q i
          coins := ()
          received := (fun s (hs : Function.Embedding.refl (Fin 2) s = i.val) =>
            (show s = i.val from hs).symm ▸ out i, ()) }
    Game.IndistinguishableWithin
      (composeIdealGame (fun _ => b2yProtocol 2 (BitString 2))
        (fun _ => b2yFunctionality 2 (BitString 2)) (fun _ => {1})
        (fun _ J => b2ySim 2 (BitString 2) J)
        (fun _ _ J => composeSim (seqBatchOT 2 M) (seqBatchOTSim 2 M J) (fun _ => otSubSim)) x)
      (composeRealGame (fun _ => b2yProtocol 2 (BitString 2)) (fun _ => noisySingleOTWorld)
        (fun _ _ => (seqBatchOT 2 M).compose fun _ => otSub) (fun _ => {1}) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => ((2 : ℕ) : ℝ≥0) * (1 / 4 : ℝ≥0)) := by
  intro M scOT otSub noisySingleOTWorld otSubSim
  have hSub : ∀ (_ : ℕ) (J : Finset (Fin 2)) q d,
      semiHonestAdvantage otSub noisySingleOTWorld (otFunctionality M) J (otSubSim J) q d ≤
        (1 / 4 : ℝ≥0) := by
    intro _ J q d
    have hid : ∀ J q',
        otSub.realJoint (otWorld M) J q' =
          ProbComp.eval (idealJoint (otFunctionality M) J (otSubSim J) q') := fun J q' => by
      rw [Protocol.realJoint, Protocol.evalWith_eq]
      have hpi : OracleComp.pi otSub.sampleCoins = pure (fun _ => ()) := by
        simp [otSub, OracleComp.pi]
      rw [hpi, ProbComp.eval_pure, PMF.pure_bind]
      dsimp only [otSub]
      erw [Steps.evalWith_oracle]
      dsimp only [idealJoint, otFunctionality, Functionality.ofDeterministic, otWorld, otSubSim]
      simp only [Steps.evalWith_done, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · have hr :
            Round.deliverOracle (spec := otSpec M) (op := ())
                (Function.Embedding.refl (Fin 2)) (otOutputs q') i.val =
              fun s (hs : Function.Embedding.refl (Fin 2) s = i.val) =>
                (show s = i.val from hs).symm ▸ (J.restrict (otOutputs q') i) := by
          funext s hs
          have h0 : ∀ {a b : Fin 2} (h : Function.Embedding.refl (Fin 2) a = b)
              (f : ∀ x, OTOut M x),
              Round.deliverOracle (spec := otSpec M) (op := ())
                (Function.Embedding.refl (Fin 2)) f b a h =
                (show a = b from h).symm ▸ f b := by
            rintro a _ rfl _
            rfl
          exact h0 hs (otOutputs q')
        refine congrArg (fun recv =>
          ({ input := q' i.val
             coins := ()
             received := (recv, ()) } : PartyView (OTIn M) (fun _ => Unit) scOT i.val)) hr
      · dsimp only [Protocol.outputOfView, Steps.outputAt, Round.deliverOracle]
        fin_cases i <;> rfl
    have h0 : semiHonestAdvantage otSub (otWorld M) (otFunctionality M) J (otSubSim J) q d = 0 := by
      simp [semiHonestAdvantage, ProbComp.eval_bind, hid J q]
    have hclose : ∀ op q', CloseTo (ProbComp.eval (otWorld M op q'))
        (ProbComp.eval (noisySingleOTWorld op q')) ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      intro _ q'
      refine (CloseTo.of_one_sub_mul_le fun ans => ?_).symm
      dsimp only [otWorld, otFunctionality, Functionality.ofDeterministic]
      rw [ProbComp.eval_pure]
      by_cases hans : ans = otOutputs q'
      · subst hans
        have hfalse :
            (ProbComp.eval ((fun u : Fin 4 => decide (u.val < 1)) <$> ProbComp.unifFin 3)) false =
              1 - ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
          have hsum := (ProbComp.eval
            ((fun u : Fin 4 => decide (u.val < 1)) <$> ProbComp.unifFin 3)).tsum_coe
          rw [tsum_bool] at hsum
          have htrue :
              (ProbComp.eval ((fun u : Fin 4 => decide (u.val < 1)) <$> ProbComp.unifFin 3)) true =
                ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
            rw [ProbComp.eval_map, ProbComp.eval_unifFin, uniformFin_decide_lt]
            norm_num
          rw [htrue] at hsum
          exact ENNReal.eq_sub_of_add_eq (by simp) hsum
        rw [PMF.pure_apply_self, mul_one]
        dsimp only [noisySingleOTWorld]
        rw [ProbComp.eval_bind, PMF.bind_apply, tsum_bool]
        refine le_trans (le_of_eq hfalse.symm) ?_
        have h1 :
            (ProbComp.eval ((fun u : Fin 4 => decide (u.val < 1)) <$> ProbComp.unifFin 3)) false *
              1 =
            (ProbComp.eval ((fun u : Fin 4 => decide (u.val < 1)) <$> ProbComp.unifFin 3)) false *
              (ProbComp.eval (pure (if false = true then
                fun s => Fin.cases (motive := fun s => (otSpec M).Answer () s)
                  () (fun _ => (fun _ => false, false)) s
              else otOutputs q'))) (otOutputs q') := by
          simp [ProbComp.eval_pure]
        rw [mul_one] at h1
        exact h1.le.trans (le_add_of_nonneg_right bot_le)
      · simp [PMF.pure_apply, hans]
    have hle := semiHonestAdvantage_le_add_mul_of_oracleCloseTo otSub (otWorld M) noisySingleOTWorld
      (otFunctionality M) J (otSubSim J) q d hclose
    have hr : scOT.oracleRounds = 1 := rfl
    exact hle.trans_eq (by rw [h0, hr, Nat.cast_one, one_mul, zero_add])
  exact b2yComposeSeqBatchOT_sub_indistinguishableWithin (fun _ => 2) (fun _ => BitString 2)
    (fun _ => noisySingleOTWorld) (fun _ => otSub) (fun _ => otSubSim) {1} x (fun _ => 1 / 4)
    hSub (fun _ (_ : Unit) _ => True)

example (x : (n : ℕ) → (i : Fin 2) → BitString 4) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => b2aFunctionality 4) (fun _ => {1})
        (fun _ => b2aSim 4 {1}) x)
      (composeOuterRealGame (fun _ => b2aProtocol 4)
        (fun _ => noisyZeroBatchOTWorld 4 (ZMod (2 ^ 4)) 1 3) (fun _ => {1}) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  refine b2a_worldPerturbed_indistinguishableWithin (fun _ => 4)
    (fun _ => noisyZeroBatchOTWorld 4 (ZMod (2 ^ 4)) 1 3) (fun _ => (1 / 4 : ℝ≥0))
    (fun _ q => ?_) {1} x (fun _ (_ : Unit) _ => True)
  have hc := closeTo_batchOTWorld_noisyZero 4 (ZMod (2 ^ 4)) 1 3 (by decide) q
  convert hc using 1
  rw [ENNReal.coe_div (by norm_num)]
  norm_num

example
    (S : CoalitionSimulator
      (Schedule.compose
        (fun _ => Schedule.compose (fun _ => [Round.message (spec := noOracleSpec) 0 1
          ((BitString 2 × Bool) × BitString 2 × Bool)])
          (seqBatchOTSchedule 2 (BitString 2 × Bool)))
        (b2ySchedule 2 (BitString 2)))
      (fun _ => BitString 2)
      (Schedule.ComposedCoins
        (fun _ => Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Unit)
          (seqBatchOTSchedule 2 (BitString 2 × Bool)))
        (TwoPartyCoins (YGarblerShare 2 (BitString 2))) (b2ySchedule 2 (BitString 2)))
      (YaoPartyType 2 (BitString 2)) {1}) :
    semiHonestAdvantage (b2yLeakyProtocol 1 2) noOracleWorld (b2yFunctionality 2 (BitString 2))
        {1} S (b2yLeakyInput 1) (b2yLeakyDist 1 2) = (3 / 4 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
          (fun (D : ℕ → _ → ProbComp Bool) n =>
            ProbComp.eval (idealJoint (b2yFunctionality 2 (BitString 2)) {1} S
              (b2yLeakyInput 1) >>= D n))
          (fun (D : ℕ → _ → ProbComp Bool) n =>
            ((b2yLeakyProtocol 1 2).realJoint noOracleWorld {1}
              (b2yLeakyInput 1)).bind fun r => ProbComp.eval (D n r))
          (fun _ (_ : Unit) D => D 0 = b2yLeakyDist 1 2) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, not_b2y_leakyOT_indistinguishableWithin_lt 1 2 0 () rfl S ?_⟩
  · rw [advantage_b2y_leakyOT_eq 1 2 S]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast
    norm_num
  · rw [← NNReal.coe_lt_coe,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast
    norm_num

example (x : (i : Fin 2) → BitString 2)
    (S : CoalitionSimulator (b2aSchedule 2) (fun _ => BitString 2) (fun _ => Unit)
      (fun _ => ZMod (2 ^ 2)) ∅) :
    semiHonestAdvantage (unmaskedB2AProtocol 2) (batchOTWorld 2 (ZMod (2 ^ 2)))
        (b2aFunctionality 2) ∅ S x (unmaskedB2ADist 2 ∅) = (3 / 4 : ℝ≥0) ∧
      ¬ Game.IndistinguishableWithin
          (fun (D : ℕ → _ → ProbComp Bool) n =>
            ProbComp.eval (idealJoint (b2aFunctionality 2) ∅ S x >>= D n))
          (fun (D : ℕ → _ → ProbComp Bool) n =>
            ((unmaskedB2AProtocol 2).realJoint (batchOTWorld 2 (ZMod (2 ^ 2))) ∅ x).bind
              fun r => ProbComp.eval (D n r))
          (fun _ (_ : Unit) D => D 0 = unmaskedB2ADist 2 ∅) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine ⟨?_, not_unmaskedB2A_indistinguishableWithin_lt 2 0 () ∅ x rfl S ?_⟩
  · rw [advantage_unmaskedB2A_eq 2 ∅ x S]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast
    norm_num
  · rw [← NNReal.coe_lt_coe,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast
    norm_num

example
    (S : CoalitionSimulator (b2aSchedule 2) (fun _ => BitString 2)
      (TwoPartyCoins (Fin 2 → ZMod (2 ^ 2))) (fun _ => ZMod (2 ^ 2)) {1}) :
    semiHonestAdvantage (b2aProtocol 2) (noisyZeroBatchOTWorld 2 (ZMod (2 ^ 2)) 1 3)
        (b2aFunctionality 2) {1} S (fun _ _ => false) (b2aNoisyDist 2 {1}) = (3 / 16 : ℝ≥0) := by
  rw [advantage_b2a_noisyZero_eq 2 1 3 (by decide) {1} S]
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
  push_cast
  norm_num

example :
    let y := a2y witnessAShare witnessGarbler
    ¬ (flipYShareBit0 y).Valid x11Bits ∧
      ((y2bProtocol 4 (ZMod 16)).evalWith noOracleWorld
          (Fin.cases (motive := fun i => YaoPartyType 4 (ZMod 16) i) (flipYShareBit0 y).garbler
            (fun _ => (flipYShareBit0 y).active))).map
          (fun res => decide (res.2 0 + res.2 1 = x11Bits)) =
        PMF.pure false := by
  have hx : (BitString.equivZModPow2 4).symm witnessAShare.secret = x11Bits := by
    ext j
    fin_cases j <;> decide
  exact y2b_flipYShareBit0_error x11Bits (a2y witnessAShare witnessGarbler)
    (hx ▸ a2y_correct witnessAShare witnessGarbler)

end ConcreteSecurityAndSeparations

end CslibFrontierTests.Crypto.ABY
