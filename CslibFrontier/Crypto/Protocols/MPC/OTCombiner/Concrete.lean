/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner

/-!
# Concrete security and leakage refutations for OT combiners

This module lifts the exact semi-honest privacy and impossibility results from
`CslibFrontier/Crypto/Protocols/MPC/OTCombiner.lean` into concrete
`Game.IndistinguishableWithin` security bounds and refutations.

* **Positive `0`-error bounds:** `unleakOTProtocol`, `senderOTCombiner`, `senderBatchOTCombiner`,
  `receiverOTCombiner`, `receiverBatchOTCombiner`, and `robust23OTBatchProtocol` (under
  `AtMostOneFaulty mode`) achieve `Game.IndistinguishableWithin` with concrete error `0` over any
  resource predicate `Within` between `otJointIdealGame` and `otJointRealGame`, as well as
  `0`-error real-vs-real input privacy for agreeing functionality evaluations.
* **Concrete impossibility lifts and oracle attacks:** `rcOfSCProtocol`, `senderBatchOTCombiner`
  (when both candidates leak to the receiver), and `scOfRCProtocol` cannot achieve `0`-error
  `Game.IndistinguishableWithin` for any coalition simulator whenever `Within` admits
  point-equality tests, and single-oracle `candidateOTChoiceBitGame` /
  `candidateOTSenderTableGame` admit `0`-coin distinguishers achieving exact advantage `1`, refuting
  `< 1` bounds over any admitting `Within`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.otJointIdealGame`, `Cslib.Crypto.Protocols.MPC.otJointRealGame`:
  concrete `Game` wrappers for ideal vs real joint view-and-output experiments.
* `Cslib.Crypto.Protocols.MPC.candidateOTChoiceBitGame`,
  `Cslib.Crypto.Protocols.MPC.leakyChoiceDistinguisher`: corrupt-sender oracle game and
  `1`-advantage choice-bit distinguisher against `.receiverLeaky` candidates.
* `Cslib.Crypto.Protocols.MPC.candidateOTSenderTableGame`,
  `Cslib.Crypto.Protocols.MPC.leakySenderTableDistinguisher`: corrupt-receiver oracle game and
  `1`-advantage message-table distinguisher against `.senderLeaky` candidates.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_robust23OTBatchProtocol`: concrete `0`-error
  semi-honest privacy of `robust23OTBatchProtocol` under `AtMostOneFaulty mode`.
* `Cslib.Crypto.Protocols.MPC.inputIndistinguishableWithin_robust23OTBatchProtocol`: concrete
  `0`-error real-vs-real input indistinguishability for `robust23OTBatchProtocol`.
* `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_rcOfSCProtocol`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_senderBatchOTCombiner`,
  `Cslib.Crypto.Protocols.MPC.not_indistinguishableWithin_scOfRCProtocol`: concrete
  impossibility lifts for leaky OT compositions.
* `Cslib.Crypto.Protocols.MPC.not_candidateOTChoiceBitGame_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.not_candidateOTSenderTableGame_indistinguishableWithin`: explicit
  advantage-`1` leakage separations over arbitrary `Within`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability
open scoped NNReal

/-! ### Concrete joint view-and-output games -/

/-- Joint view-and-output distinguisher for a 2-party protocol and static coalition `I`. -/
abbrev TwoPartyJointDistinguisher {spec : MultiOracleSpec} (sc : Schedule 2 spec)
    (In Coins Out : Fin 2 → Type) (I : Finset (Fin 2)) :=
  (((i : I) → PartyView In Coins sc i) × ((i : Fin 2) → Out i)) → ProbComp Bool

/-- Classical point-equality distinguisher returning `pure (decide (v = a))`. -/
noncomputable def pointEqDistinguisher {α : Type} (a v : α) : ProbComp Bool :=
  open Classical in pure (decide (v = a))

/-- Concrete ideal joint view-and-output game for a 2-party functionality `f` and simulator
`S`. -/
noncomputable def otJointIdealGame {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {In Coins Out : Fin 2 → Type} (f : Functionality 2 In Out)
    (I : Finset (Fin 2)) (S : CoalitionSimulator sc In Coins Out I) (x : (i : Fin 2) → In i)
    (D : TwoPartyJointDistinguisher sc In Coins Out I) (_n : ℕ) : Game :=
  ProbComp.eval (idealJoint f I S x >>= D)

/-- Concrete real joint view-and-output game for a 2-party protocol `proto` in oracle world
`W`. -/
noncomputable def otJointRealGame {spec : MultiOracleSpec} {sc : Schedule 2 spec}
    {In Coins Out : Fin 2 → Type} (proto : Protocol 2 spec sc In Coins Out)
    (W : MultiOracleWorld spec) (I : Finset (Fin 2)) (x : (i : Fin 2) → In i)
    (D : TwoPartyJointDistinguisher sc In Coins Out I) (_n : ℕ) : Game :=
  (proto.realJoint W I x).bind fun r => ProbComp.eval (D r)

/-- Any `PerfectSemiHonestPrivate` 2-party protocol satisfies `Game.IndistinguishableWithin` with
concrete error `0` against arbitrary `Within`. -/
theorem perfectSemiHonestPrivate_otIndistinguishableWithin {spec : MultiOracleSpec}
    {sc : Schedule 2 spec} {In Coins Out : Fin 2 → Type}
    {proto : Protocol 2 spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality 2 In Out} {S : (I : Finset (Fin 2)) → CoalitionSimulator sc In Coins Out I}
    (hpriv : PerfectSemiHonestPrivate proto W f S)
    {Resource : Type*} (I : Finset (Fin 2))
    (Within : ℕ → Resource → TwoPartyJointDistinguisher sc In Coins Out I → Prop)
    (x : (i : Fin 2) → In i) :
    Game.IndistinguishableWithin (otJointIdealGame f I (S I) x) (otJointRealGame proto W I x)
      Within (fun _ _ => 0) := by
  intro _ _ D _
  exact le_of_eq (hpriv.semiHonestAdvantage_eq_zero I x D)

/-- Any `PerfectSemiHonestPrivate` 2-party protocol makes real executions on `x₀` and `x₁`
`0`-indistinguishable whenever `I.restrict x₀ = I.restrict x₁` and `f x₀ = f x₁`. -/
theorem inputIndistinguishableWithin_of_perfectSemiHonestPrivate {spec : MultiOracleSpec}
    {sc : Schedule 2 spec} {In Coins Out : Fin 2 → Type}
    {proto : Protocol 2 spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality 2 In Out} {S : (I : Finset (Fin 2)) → CoalitionSimulator sc In Coins Out I}
    (hpriv : PerfectSemiHonestPrivate proto W f S)
    {Resource : Type*} (I : Finset (Fin 2))
    (Within : ℕ → Resource → TwoPartyJointDistinguisher sc In Coins Out I → Prop)
    {x₀ x₁ : (i : Fin 2) → In i}
    (hres : I.restrict x₀ = I.restrict x₁) (hf : f x₀ = f x₁) :
    Game.IndistinguishableWithin (otJointRealGame proto W I x₀) (otJointRealGame proto W I x₁)
      Within (fun _ _ => 0) := by
  have hideal : ∀ D n, otJointIdealGame f I (S I) x₀ D n = otJointIdealGame f I (S I) x₁ D n := by
    intro D _
    simp only [otJointIdealGame, idealJoint, hres, hf]
  have h₀ := (perfectSemiHonestPrivate_otIndistinguishableWithin hpriv I Within x₀).symm
  have h₁ := perfectSemiHonestPrivate_otIndistinguishableWithin hpriv I Within x₁
  have hmid : Game.IndistinguishableWithin (otJointIdealGame f I (S I) x₀)
      (otJointRealGame proto W I x₁) Within (fun _ _ => 0) := by
    intro n r D hD
    rw [hideal D n]
    exact h₁ n r D hD
  simpa using h₀.trans hmid

/-! ### Positive `0`-error concrete bounds for OT combiners -/

/-- When `mode op = .ideal`, `unleakOTProtocol` achieves `0`-error
`Game.IndistinguishableWithin`. -/
theorem indistinguishableWithin_unleakOT (Op : Type) (op : Op) (k : ℕ) (L : Type)
    (mode : Op → OTLeakage) (hideal : mode op = .ideal)
    {Resource : Type*} (I : Finset (Fin 2))
    (Within : ℕ → Resource → TwoPartyJointDistinguisher (singleOTSchedule Op op k L)
      ((batchOTSpec k L).Query ()) (fun _ => PUnit)
      ((batchOTSpec k L).Answer ()) I → Prop)
    (x : (i : Fin 2) → (batchOTSpec k L).Query () i) :
    Game.IndistinguishableWithin
      (otJointIdealGame (batchOTFunctionality k L) I (unleakOTSim Op op k L I) x)
      (otJointRealGame (unleakOTProtocol Op op k L) (otBehaviorWorld k L mode) I x)
      Within (fun _ _ => 0) :=
  perfectSemiHonestPrivate_otIndistinguishableWithin
    (perfectSemiHonestPrivate_unleakOT Op op k L mode hideal) I Within x

/-- Concrete `0`-error `Game.IndistinguishableWithin` privacy for `senderOTCombiner`. -/
theorem indistinguishableWithin_senderOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp : (mode op₀).senderPrivate = true ∨ (mode op₁).senderPrivate = true)
    {Resource : Type*} (I : Finset (Fin 2))
    (Within : ℕ → Resource → _ → Prop)
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    Game.IndistinguishableWithin
      (otJointIdealGame
        (fun y => otBehaviorWorld k R (fun _ => scLeakage (mode op₀) (mode op₁)) () y)
        I (senderOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁) I) x)
      (otJointRealGame (senderOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode) I x)
      Within (fun _ _ => 0) :=
  perfectSemiHonestPrivate_otIndistinguishableWithin
    (perfectSemiHonestPrivate_senderOTCombiner Op op₀ op₁ k R mode hsp) I Within x

/-- Concrete `0`-error `Game.IndistinguishableWithin` privacy for `senderBatchOTCombiner`. -/
theorem indistinguishableWithin_senderBatchOTCombiner (Op : Type) (op₀ op₁ : Op)
    (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp : (mode op₀).senderPrivate = true ∨ (mode op₁).senderPrivate = true)
    (hrp0 : (mode op₀).receiverPrivate = true) (hrp1 : (mode op₁).receiverPrivate = true)
    {Resource : Type*} (I : Finset (Fin 2)) (Within : ℕ → Resource → _ → Prop)
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    Game.IndistinguishableWithin
      (otJointIdealGame (batchOTFunctionality k R) I
        (composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R I)
          (fun _ => senderOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁))) x)
      (otJointRealGame (senderBatchOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode) I x)
      Within (fun _ _ => 0) :=
  perfectSemiHonestPrivate_otIndistinguishableWithin
    (perfectSemiHonestPrivate_senderBatchOTCombiner Op op₀ op₁ k R mode hsp hrp0 hrp1) I Within x

/-- Concrete `0`-error `Game.IndistinguishableWithin` privacy for `receiverOTCombiner`. -/
theorem indistinguishableWithin_receiverOTCombiner (Op : Type) (op₀ op₁ : Op) (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true)
    {Resource : Type*} (I : Finset (Fin 2)) (Within : ℕ → Resource → _ → Prop)
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    Game.IndistinguishableWithin
      (otJointIdealGame
        (fun y => otBehaviorWorld k R (fun _ => rcLeakage (mode op₀) (mode op₁)) () y)
        I (receiverOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁) I) x)
      (otJointRealGame (receiverOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode) I x)
      Within (fun _ _ => 0) :=
  perfectSemiHonestPrivate_otIndistinguishableWithin
    (perfectSemiHonestPrivate_receiverOTCombiner Op op₀ op₁ k R mode hsp0 hsp1) I Within x

/-- Concrete `0`-error `Game.IndistinguishableWithin` privacy for `receiverBatchOTCombiner`. -/
theorem indistinguishableWithin_receiverBatchOTCombiner (Op : Type) (op₀ op₁ : Op)
    (k : ℕ) (R : Type) [AddCommGroup R] [Fintype R] (mode : Op → OTLeakage)
    (hsp0 : (mode op₀).senderPrivate = true) (hsp1 : (mode op₁).senderPrivate = true)
    (hrp : (mode op₀).receiverPrivate = true ∨ (mode op₁).receiverPrivate = true)
    {Resource : Type*} (I : Finset (Fin 2)) (Within : ℕ → Resource → _ → Prop)
    (x : (i : Fin 2) → (batchOTSpec k R).Query () i) :
    Game.IndistinguishableWithin
      (otJointIdealGame (batchOTFunctionality k R) I
        (composeSim (unleakOTProtocol Unit () k R) (unleakOTSim Unit () k R I)
          (fun _ => receiverOTCombinerSim Op op₀ op₁ k R (mode op₀) (mode op₁))) x)
      (otJointRealGame (receiverBatchOTCombiner Op op₀ op₁ k R) (otBehaviorWorld k R mode) I x)
      Within (fun _ _ => 0) :=
  perfectSemiHonestPrivate_otIndistinguishableWithin
    (perfectSemiHonestPrivate_receiverBatchOTCombiner Op op₀ op₁ k R mode hsp0 hsp1 hrp)
    I Within x

/-- Under `AtMostOneFaulty mode`, `robust23OTBatchProtocol` achieves `0`-error
`Game.IndistinguishableWithin` realizing `batchOTFunctionality k R`. -/
theorem indistinguishableWithin_robust23OTBatchProtocol (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Fin 3 → OTLeakage)
    (hfault : AtMostOneFaulty mode)
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      TwoPartyJointDistinguisher _ _ _ _ I → Prop) :
    ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (otJointIdealGame (batchOTFunctionality k R) I (S I) x)
        (otJointRealGame (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode) I x)
        (Within I) (fun _ _ => 0) := by
  obtain ⟨S, hS⟩ := perfectSemiHonestPrivate_robust23OTBatchProtocol k R mode hfault
  exact ⟨S, fun I x => perfectSemiHonestPrivate_otIndistinguishableWithin hS I (Within I) x⟩

/-- Under `AtMostOneFaulty mode`, real executions of `robust23OTBatchProtocol` on `x₀` and `x₁`
are `0`-indistinguishable whenever `I.restrict x₀ = I.restrict x₁` and
`batchOTAnswer x₀ = batchOTAnswer x₁`. -/
theorem inputIndistinguishableWithin_robust23OTBatchProtocol (k : ℕ) (R : Type)
    [AddCommGroup R] [Fintype R] (mode : Fin 3 → OTLeakage)
    (hfault : AtMostOneFaulty mode)
    {Resource : Type*} (I : Finset (Fin 2)) (Within : ℕ → Resource → _ → Prop)
    {x₀ x₁ : (i : Fin 2) → (batchOTSpec k R).Query () i}
    (hres : I.restrict x₀ = I.restrict x₁) (hans : batchOTAnswer x₀ = batchOTAnswer x₁) :
    Game.IndistinguishableWithin
      (otJointRealGame (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode) I x₀)
      (otJointRealGame (robust23OTBatchProtocol k R) (otBehaviorWorld k R mode) I x₁)
      Within (fun _ _ => 0) := by
  obtain ⟨S, hS⟩ := perfectSemiHonestPrivate_robust23OTBatchProtocol k R mode hfault
  exact inputIndistinguishableWithin_of_perfectSemiHonestPrivate hS I Within hres
    (congrArg pure hans)

/-! ### Concrete impossibility lifts and explicit oracle-leakage attacks -/

private theorem bind_pointEqDistinguisher_true {α : Type} (p : PMF α) (a : α) :
    (p.bind fun v => ProbComp.eval (pointEqDistinguisher a v)) true = p a := by
  rw [PMF.bind_apply]
  refine (tsum_eq_single a fun v hv => ?_).trans ?_
  · simp [pointEqDistinguisher, hv]
  · simp [pointEqDistinguisher]

private theorem not_zeroError_of_not_perfectSemiHonestPrivate {spec : MultiOracleSpec}
    {sc : Schedule 2 spec} {In Coins Out : Fin 2 → Type}
    {proto : Protocol 2 spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality 2 In Out}
    (hnot : ¬ ∃ S, PerfectSemiHonestPrivate proto W f S)
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      TwoPartyJointDistinguisher sc In Coins Out I → Prop)
    (hadmit : ∀ (I : Finset (Fin 2))
      (a : ((i : I) → PartyView In Coins sc i) × ((i : Fin 2) → Out i)),
      ∃ n r, Within I n r (pointEqDistinguisher a)) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator sc In Coins Out I),
      ∀ (I : Finset (Fin 2)) x,
        Game.IndistinguishableWithin
          (otJointIdealGame f I (S I) x) (otJointRealGame proto W I x)
          (Within I) (fun _ _ => 0) := by
  rintro ⟨S, hS⟩
  refine hnot ⟨S, fun I x => ?_⟩
  refine (semiHonestAdvantage_eq_zero_iff proto W f I (S I) x).mp fun D => ?_
  suffices hpt : ProbComp.eval (idealJoint f I (S I) x) = proto.realJoint W I x by
    exact (semiHonestAdvantage_eq_zero_iff proto W f I (S I) x).mpr hpt D
  ext a
  obtain ⟨n, r, hr⟩ := hadmit I a
  have hadv := hS I x n r (pointEqDistinguisher a) hr
  rw [nonpos_iff_eq_zero] at hadv
  change Game.advantage (ProbComp.eval (idealJoint f I (S I) x >>= pointEqDistinguisher a))
    ((proto.realJoint W I x).bind fun v => ProbComp.eval (pointEqDistinguisher a v)) = 0 at hadv
  rw [Game.advantage, nndist_eq_zero, ProbComp.eval_bind] at hadv
  have hadv' := (ENNReal.toNNReal_eq_toNNReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).mp hadv
  rw [bind_pointEqDistinguisher_true, bind_pointEqDistinguisher_true] at hadv'
  exact hadv'

/-- Concrete lift of `rcOfSC_leaks_to_corrupt_sender`: `rcOfSCProtocol 1 (ZMod 2)` cannot achieve
`0`-error `Game.IndistinguishableWithin` under any `Within` admitting point tests. -/
theorem not_indistinguishableWithin_rcOfSCProtocol
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      TwoPartyJointDistinguisher _ _ _ _ I → Prop)
    (hadmit : ∀ (I : Finset (Fin 2)) a, ∃ n r, Within I n r (pointEqDistinguisher a)) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (otJointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (otJointRealGame (rcOfSCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) I x)
        (Within I) (fun _ _ => 0) :=
  not_zeroError_of_not_perfectSemiHonestPrivate rcOfSC_leaks_to_corrupt_sender Within hadmit

/-- Concrete lift of `senderBatchOTCombiner_leaks_to_corrupt_receiver`: whenever both candidates
leak to the receiver (`senderPrivate = false`), `senderBatchOTCombiner` cannot achieve `0`-error
`Game.IndistinguishableWithin` under any `Within` admitting point tests. -/
theorem not_indistinguishableWithin_senderBatchOTCombiner (mode : Bool → OTLeakage)
    (hsp0 : (mode false).senderPrivate = false) (hsp1 : (mode true).senderPrivate = false)
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      TwoPartyJointDistinguisher _ _ _ _ I → Prop)
    (hadmit : ∀ (I : Finset (Fin 2)) a, ∃ n r, Within I n r (pointEqDistinguisher a)) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (otJointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (otJointRealGame (senderBatchOTCombiner Bool false true 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) mode) I x)
        (Within I) (fun _ _ => 0) :=
  not_zeroError_of_not_perfectSemiHonestPrivate
    (senderBatchOTCombiner_leaks_to_corrupt_receiver mode hsp0 hsp1) Within hadmit

/-- Concrete lift of `scOfRC_leaks_to_corrupt_receiver`: `scOfRCProtocol 1 (ZMod 2)` cannot
achieve `0`-error `Game.IndistinguishableWithin` under any `Within` admitting point tests. -/
theorem not_indistinguishableWithin_scOfRCProtocol
    {Resource : Type*}
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      TwoPartyJointDistinguisher _ _ _ _ I → Prop)
    (hadmit : ∀ (I : Finset (Fin 2)) a, ∃ n r, Within I n r (pointEqDistinguisher a)) :
    ¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (otJointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (otJointRealGame (scOfRCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) I x)
        (Within I) (fun _ _ => 0) :=
  not_zeroError_of_not_perfectSemiHonestPrivate scOfRC_leaks_to_corrupt_receiver Within hadmit

/-- Concrete corrupt-sender view game querying `candidateOTAnswer mode` on fixed sender table
`0` and receiver choice `b`. -/
noncomputable def candidateOTChoiceBitGame (mode : OTLeakage) (b : Bool)
    (D : Option (Fin 1 → Bool) → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (D (candidateOTAnswer (L := ZMod 2) mode
    (Fin.cases (fun _ _ => (0 : ZMod 2)) (fun _ _ => b)) 0))

/-- Explicit deterministic corrupt-sender distinguisher returning the leaked choice bit `0`. -/
def leakyChoiceDistinguisher : Option (Fin 1 → Bool) → ProbComp Bool
  | some c => pure (c 0)
  | none => pure false

/-- Against any `.receiverLeaky` candidate (`mode.receiverPrivate = false`),
`leakyChoiceDistinguisher` distinguishes `b = false` from `b = true` with advantage `1`. -/
theorem advantage_leakyChoiceDistinguisher {mode : OTLeakage}
    (hrp : mode.receiverPrivate = false) (n : ℕ) :
    Game.advantage (candidateOTChoiceBitGame mode false leakyChoiceDistinguisher n)
      (candidateOTChoiceBitGame mode true leakyChoiceDistinguisher n) = 1 := by
  have hfalse :
      candidateOTChoiceBitGame mode false leakyChoiceDistinguisher n = PMF.pure false := by
    change ProbComp.eval (leakyChoiceDistinguisher
      (if mode.receiverPrivate then none else some (fun _ => false))) = PMF.pure false
    simp [hrp, leakyChoiceDistinguisher]
  have htrue :
      candidateOTChoiceBitGame mode true leakyChoiceDistinguisher n = PMF.pure true := by
    change ProbComp.eval (leakyChoiceDistinguisher
      (if mode.receiverPrivate then none else some (fun _ => true))) = PMF.pure true
    simp [hrp, leakyChoiceDistinguisher]
  rw [hfalse, htrue]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- No resource predicate `Within` admitting `leakyChoiceDistinguisher` can certify
`Game.IndistinguishableWithin` below `1` against a `.receiverLeaky` oracle. -/
theorem not_candidateOTChoiceBitGame_indistinguishableWithin {mode : OTLeakage}
    (hrp : mode.receiverPrivate = false) {Resource : Type*}
    {Within : ℕ → Resource → (Option (Fin 1 → Bool) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hD : Within n r leakyChoiceDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (candidateOTChoiceBitGame mode false) (candidateOTChoiceBitGame mode true) Within ε := by
  intro hsec
  have hle := hsec n r leakyChoiceDistinguisher hD
  rw [advantage_leakyChoiceDistinguisher hrp n] at hle
  exact not_lt_of_ge hle hε

/-- Concrete corrupt-receiver view game querying `candidateOTAnswer mode` on sender table
`fun _ b => if b then s else 0` and receiver choice `false` (so chosen output is `0`). -/
noncomputable def candidateOTSenderTableGame (mode : OTLeakage) (s : ZMod 2)
    (D : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (D (candidateOTAnswer (L := ZMod 2) mode
    (Fin.cases (fun _ b => if b then s else 0) (fun _ _ => false)) 1))

/-- Explicit deterministic corrupt-receiver distinguisher checking whether the unchosen message
slot `true` equals `1`. -/
def leakySenderTableDistinguisher :
    (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) → ProbComp Bool
  | (_, some t) => pure (decide (t 0 true = 1))
  | (_, none) => pure false

/-- Against any `.senderLeaky` candidate (`mode.senderPrivate = false`),
`leakySenderTableDistinguisher` distinguishes `s = 0` from `s = 1` with advantage `1`. -/
theorem advantage_leakySenderTableDistinguisher {mode : OTLeakage}
    (hsp : mode.senderPrivate = false) (n : ℕ) :
    Game.advantage (candidateOTSenderTableGame mode 0 leakySenderTableDistinguisher n)
      (candidateOTSenderTableGame mode 1 leakySenderTableDistinguisher n) = 1 := by
  have hzero :
      candidateOTSenderTableGame mode 0 leakySenderTableDistinguisher n = PMF.pure false := by
    change ProbComp.eval (leakySenderTableDistinguisher
      (fun _ => (0 : ZMod 2),
        if mode.senderPrivate then none else some (fun _ b => if b then (0 : ZMod 2) else 0))) =
      PMF.pure false
    simp [hsp, leakySenderTableDistinguisher]
  have hone :
      candidateOTSenderTableGame mode 1 leakySenderTableDistinguisher n = PMF.pure true := by
    change ProbComp.eval (leakySenderTableDistinguisher
      (fun _ => (0 : ZMod 2),
        if mode.senderPrivate then none else some (fun _ b => if b then (1 : ZMod 2) else 0))) =
      PMF.pure true
    simp [hsp, leakySenderTableDistinguisher]
  rw [hzero, hone]
  simp [Game.advantage, Game.succProbability, PMF.pure_apply]

/-- No resource predicate `Within` admitting `leakySenderTableDistinguisher` can certify
`Game.IndistinguishableWithin` below `1` against a `.senderLeaky` oracle. -/
theorem not_candidateOTSenderTableGame_indistinguishableWithin {mode : OTLeakage}
    (hsp : mode.senderPrivate = false) {Resource : Type*}
    {Within : ℕ → Resource →
      ((Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hD : Within n r leakySenderTableDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
      (candidateOTSenderTableGame mode 0) (candidateOTSenderTableGame mode 1) Within ε := by
  intro hsec
  have hle := hsec n r leakySenderTableDistinguisher hD
  rw [advantage_leakySenderTableDistinguisher hsp n] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.MPC
