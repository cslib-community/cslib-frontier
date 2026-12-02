/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/
module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.OTCombiner

/-! # Tests for Information-Theoretic 1-out-of-2 OT Combiners

Concrete positive and negative witnesses over `ZMod 7` (`k = 2`) and `ZMod 2` (`k = 3`, `k = 1`)
for:
- `(1, 2)`-sender-privacy combiner (`senderBatchOTCombiner`);
- `(1, 2)`-receiver-privacy combiner (`receiverBatchOTCombiner`);
- `(2, 3)`-robust OT combiner (`robust23OTBatchProtocol`) with `.bothLeaky` fault at each index;
- `receiverOTMaskTable` algebraic masking/unmasking recovery;
- Negative witnesses: non-commuting `(1, 2)` composition counterexamples
  (`rcOfSC_leaks_to_corrupt_sender`, `scOfRC_leaks_to_corrupt_receiver`), two-fault
  `AtMostOneFaulty` violation, and single-layer combiner impossibility when both candidates leak
  the protected party's input.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.MPCOTCombiner

open Cslib Cslib.Crypto.Protocols.MPC

/-- Concrete `ZMod 7` sender input (`k = 2`) for positive batch OT combiner tests. -/
def senderSampleZ7 : Fin 2 → Bool → ZMod 7
  | ⟨0, _⟩, false => 2
  | ⟨0, _⟩, true => 5
  | ⟨1, _⟩, false => 4
  | ⟨1, _⟩, true => 1

/-- Concrete `ZMod 7` receiver choice vector (`k = 2`) for positive batch OT combiner tests. -/
def receiverSampleZ7 : Fin 2 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false

/-- Joint `2`-party OT query over `ZMod 7` (`k = 2`). -/
def otInputZ7 : (s : Fin 2) → (batchOTSpec 2 (ZMod 7)).Query () s :=
  Fin.cases senderSampleZ7 (fun _ => receiverSampleZ7)

/-- Concrete `ZMod 2` sender input (`k = 3`) for positive batch OT combiner tests. -/
def senderSampleZ2 : Fin 3 → Bool → ZMod 2
  | ⟨0, _⟩, false => 1
  | ⟨0, _⟩, true => 0
  | ⟨1, _⟩, false => 0
  | ⟨1, _⟩, true => 1
  | ⟨2, _⟩, false => 1
  | ⟨2, _⟩, true => 1

/-- Concrete `ZMod 2` receiver choice vector (`k = 3`) for positive batch OT combiner tests. -/
def receiverSampleZ2 : Fin 3 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => true

/-- Joint `2`-party OT query over `ZMod 2` (`k = 3`). -/
def otInputZ2 : (s : Fin 2) → (batchOTSpec 3 (ZMod 2)).Query () s :=
  Fin.cases senderSampleZ2 (fun _ => receiverSampleZ2)

/-- All four coalitions `∅`, `{0}`, `{1}`, and `{0, 1}` of `Fin 2`. -/
def allCoalitions : List (Finset (Fin 2)) :=
  [∅, {0}, {1}, {0, 1}]

/-- Positive witness: `senderBatchOTCombiner` over `ZMod 7` (`k = 2`) with one `.senderLeaky` and
one `.ideal` candidate achieves perfect semi-honest privacy across all coalitions and computes
expected `batchOTAnswer` values `(5, 4)` on `otInputZ7`. -/
theorem senderBatchOTCombiner_zmod7_witness :
    batchOTAnswer otInputZ7 1 0 = 5 ∧ batchOTAnswer otInputZ7 1 1 = 4 ∧
      ∃ S,
        PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 2 (ZMod 7))
          (otBehaviorWorld 2 (ZMod 7) (fun b => if b then .ideal else .senderLeaky))
          (batchOTFunctionality 2 (ZMod 7)) S ∧
        ∀ I ∈ allCoalitions,
          ProbComp.eval (idealJoint (batchOTFunctionality 2 (ZMod 7)) I (S I) otInputZ7) =
            (senderBatchOTCombiner Bool false true 2 (ZMod 7)).realJoint
              (otBehaviorWorld 2 (ZMod 7) (fun b => if b then .ideal else .senderLeaky)) I
              otInputZ7 := by
  have h := perfectSemiHonestPrivate_senderBatchOTCombiner Bool false true 2 (ZMod 7)
    (fun b => if b then .ideal else .senderLeaky) (by decide) (by decide) (by decide)
  exact ⟨rfl, rfl, _, h, fun I _ => h I otInputZ7⟩

/-- Positive witness: `senderBatchOTCombiner` over `ZMod 2` (`k = 3`) with swapped `.ideal` and
`.senderLeaky` candidates achieves perfect semi-honest privacy across all coalitions and computes
expected `batchOTAnswer` values `(1, 1, 1)` on `otInputZ2`. -/
theorem senderBatchOTCombiner_zmod2_witness :
    batchOTAnswer otInputZ2 1 0 = 1 ∧ batchOTAnswer otInputZ2 1 1 = 1 ∧
      batchOTAnswer otInputZ2 1 2 = 1 ∧
      ∃ S,
        PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 3 (ZMod 2))
          (otBehaviorWorld 3 (ZMod 2) (fun b => if b then .senderLeaky else .ideal))
          (batchOTFunctionality 3 (ZMod 2)) S ∧
        ∀ I ∈ allCoalitions,
          ProbComp.eval (idealJoint (batchOTFunctionality 3 (ZMod 2)) I (S I) otInputZ2) =
            (senderBatchOTCombiner Bool false true 3 (ZMod 2)).realJoint
              (otBehaviorWorld 3 (ZMod 2) (fun b => if b then .senderLeaky else .ideal)) I
              otInputZ2 := by
  have h := perfectSemiHonestPrivate_senderBatchOTCombiner Bool false true 3 (ZMod 2)
    (fun b => if b then .senderLeaky else .ideal) (by decide) (by decide) (by decide)
  exact ⟨rfl, rfl, rfl, _, h, fun I _ => h I otInputZ2⟩

/-- Positive witness: `receiverBatchOTCombiner` over `ZMod 7` (`k = 2`) with one `.receiverLeaky`
and one `.ideal` candidate achieves perfect semi-honest privacy across all coalitions on
`otInputZ7`. -/
theorem receiverBatchOTCombiner_zmod7_witness :
    ∃ S,
      PerfectSemiHonestPrivate (receiverBatchOTCombiner Bool false true 2 (ZMod 7))
        (otBehaviorWorld 2 (ZMod 7) (fun b => if b then .ideal else .receiverLeaky))
        (batchOTFunctionality 2 (ZMod 7)) S ∧
      ∀ I ∈ allCoalitions,
        ProbComp.eval (idealJoint (batchOTFunctionality 2 (ZMod 7)) I (S I) otInputZ7) =
          (receiverBatchOTCombiner Bool false true 2 (ZMod 7)).realJoint
            (otBehaviorWorld 2 (ZMod 7) (fun b => if b then .ideal else .receiverLeaky)) I
            otInputZ7 := by
  have h := perfectSemiHonestPrivate_receiverBatchOTCombiner Bool false true 2 (ZMod 7)
    (fun b => if b then .ideal else .receiverLeaky) (by decide) (by decide) (by decide)
  exact ⟨_, h, fun I _ => h I otInputZ7⟩

/-- Positive witness: `receiverBatchOTCombiner` over `ZMod 2` (`k = 3`) with swapped `.ideal` and
`.receiverLeaky` candidates achieves perfect semi-honest privacy across all coalitions on
`otInputZ2`. -/
theorem receiverBatchOTCombiner_zmod2_witness :
    ∃ S,
      PerfectSemiHonestPrivate (receiverBatchOTCombiner Bool false true 3 (ZMod 2))
        (otBehaviorWorld 3 (ZMod 2) (fun b => if b then .receiverLeaky else .ideal))
        (batchOTFunctionality 3 (ZMod 2)) S ∧
      ∀ I ∈ allCoalitions,
        ProbComp.eval (idealJoint (batchOTFunctionality 3 (ZMod 2)) I (S I) otInputZ2) =
          (receiverBatchOTCombiner Bool false true 3 (ZMod 2)).realJoint
            (otBehaviorWorld 3 (ZMod 2) (fun b => if b then .receiverLeaky else .ideal)) I
            otInputZ2 := by
  have h := perfectSemiHonestPrivate_receiverBatchOTCombiner Bool false true 3 (ZMod 2)
    (fun b => if b then .receiverLeaky else .ideal) (by decide) (by decide) (by decide)
  exact ⟨_, h, fun I _ => h I otInputZ2⟩

/-- Positive witness: `robust23OTBatchProtocol` tolerates a single `.bothLeaky` candidate at every
position `0`, `1`, `2` over `ZMod 7` (`k = 2`) and evaluates cleanly on all 4 coalitions. -/
theorem robust23OTBatchProtocol_zmod7_witness :
    (∀ idx : Fin 3,
      let mode : Fin 3 → OTLeakage := fun j => if j = idx then .bothLeaky else .ideal
      AtMostOneFaulty mode ∧
        ∃ S,
          PerfectSemiHonestPrivate (robust23OTBatchProtocol 2 (ZMod 7))
            (otBehaviorWorld 2 (ZMod 7) mode) (batchOTFunctionality 2 (ZMod 7)) S ∧
          ∀ I ∈ allCoalitions,
            ProbComp.eval (idealJoint (batchOTFunctionality 2 (ZMod 7)) I (S I) otInputZ7) =
              (robust23OTBatchProtocol 2 (ZMod 7)).realJoint
                (otBehaviorWorld 2 (ZMod 7) mode) I otInputZ7) := by
  intro idx mode
  have hfault : AtMostOneFaulty mode := by
    intro i j hij
    fin_cases idx <;> fin_cases i <;> fin_cases j <;> simp [mode] at hij ⊢
  refine ⟨hfault, ?_⟩
  obtain ⟨S, hS⟩ := perfectSemiHonestPrivate_robust23OTBatchProtocol 2 (ZMod 7) mode hfault
  exact ⟨S, hS, fun I _ => hS I otInputZ7⟩

/-- Positive witness: `robust23OTBatchProtocol` tolerates a single `.bothLeaky` candidate at every
position `0`, `1`, `2` over `ZMod 2` for both `k = 3` and `k = 1`. -/
theorem robust23OTBatchProtocol_zmod2_witness :
    (∀ idx : Fin 3,
      let mode : Fin 3 → OTLeakage := fun j => if j = idx then .bothLeaky else .ideal
      AtMostOneFaulty mode ∧
        (∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol 3 (ZMod 2))
            (otBehaviorWorld 3 (ZMod 2) mode) (batchOTFunctionality 3 (ZMod 2)) S ∧
          ∀ I ∈ allCoalitions,
            ProbComp.eval (idealJoint (batchOTFunctionality 3 (ZMod 2)) I (S I) otInputZ2) =
              (robust23OTBatchProtocol 3 (ZMod 2)).realJoint
                (otBehaviorWorld 3 (ZMod 2) mode) I otInputZ2) ∧
        (∃ S, PerfectSemiHonestPrivate (robust23OTBatchProtocol 1 (ZMod 2))
            (otBehaviorWorld 1 (ZMod 2) mode) (batchOTFunctionality 1 (ZMod 2)) S)) := by
  intro idx mode
  have hfault : AtMostOneFaulty mode := by
    intro i j hij
    fin_cases idx <;> fin_cases i <;> fin_cases j <;> simp [mode] at hij ⊢
  obtain ⟨S3, hS3⟩ := perfectSemiHonestPrivate_robust23OTBatchProtocol 3 (ZMod 2) mode hfault
  obtain ⟨S1, hS1⟩ := perfectSemiHonestPrivate_robust23OTBatchProtocol 1 (ZMod 2) mode hfault
  exact ⟨hfault, ⟨S3, hS3, fun I _ => hS3 I otInputZ2⟩, ⟨S1, hS1⟩⟩

/-- Positive witness: `receiverOTMaskTable` unmasking recovers the chosen batch OT messages over
`ZMod 7` (`k = 2`) and `ZMod 2` (`k = 3`) for concrete random pads and masking bits. -/
theorem receiverOTMaskTable_recovery_witness :
    (let r₀₀ : Fin 2 → Bool → ZMod 7 := fun j u => if u then j.val + 1 else j.val + 3
     let r₀₁ : Fin 2 → Bool → ZMod 7 := fun j u => if u then 2 * j.val + 5 else j.val + 6
     let t : Fin 2 → Bool → ZMod 7 := fun j u => if u then 3 * j.val + 1 else j.val + 2
     let b₀ : Fin 2 → Bool := fun j => j.val == 0
     ∀ j : Fin 2,
       let u₀ := xor (receiverSampleZ7 j) (b₀ j)
       let u₁ := b₀ j
       receiverOTMaskTable senderSampleZ7 r₀₀ r₀₁ t u₀ u₁ j -
           (if u₁ then r₀₁ j u₀ else r₀₀ j u₀) - t j u₁ =
         senderSampleZ7 j (receiverSampleZ7 j)) ∧
    (let r₀₀ : Fin 3 → Bool → ZMod 2 := fun j u => if u then j.val else 1
     let r₀₁ : Fin 3 → Bool → ZMod 2 := fun j u => if u then 1 else j.val
     let t : Fin 3 → Bool → ZMod 2 := fun j u => if u then 0 else j.val + 1
     let b₀ : Fin 3 → Bool := fun j => j.val == 1
     ∀ j : Fin 3,
       let u₀ := xor (receiverSampleZ2 j) (b₀ j)
       let u₁ := b₀ j
       receiverOTMaskTable senderSampleZ2 r₀₀ r₀₁ t u₀ u₁ j -
           (if u₁ then r₀₁ j u₀ else r₀₀ j u₀) - t j u₁ =
         senderSampleZ2 j (receiverSampleZ2 j)) := by
  constructor
  · intro r₀₀ r₀₁ t b₀ j u₀ u₁
    simp only [receiverOTMaskTable, u₀, u₁]
    fin_cases j <;> simp [b₀] <;> abel
  · intro r₀₀ r₀₁ t b₀ j u₀ u₁
    simp only [receiverOTMaskTable, u₀, u₁]
    fin_cases j <;> simp [b₀] <;> abel

/-- Negative witness: two `.senderLeaky` candidates fail sender privacy in `senderBatchOTCombiner`
(`I = {1}` recovers both `(r₀, m - r₀)` tables), non-commuting `(1, 2)` compositions (`RC(SC, SC)`
and `SC(RC, RC)`) fail privacy, two faulty candidates violate `AtMostOneFaulty`, and
`scLeakage`/`rcLeakage` preserve residual leakage on the non-protected party. -/
theorem negative_admissibility_and_leakage_witness :
    (¬ ∃ S, PerfectSemiHonestPrivate (senderBatchOTCombiner Bool false true 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) ∧
    (¬ ∃ S, PerfectSemiHonestPrivate (rcOfSCProtocol 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) ∧
    (¬ ∃ S, PerfectSemiHonestPrivate (scOfRCProtocol 1 (ZMod 2))
      (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky))
      (batchOTFunctionality 1 (ZMod 2)) S) ∧
    (¬ AtMostOneFaulty (Fin.cases .receiverLeaky (Fin.cases .bothLeaky (fun _ => .ideal)))) ∧
    (¬ AtMostOneFaulty (fun _ : Fin 3 => .senderLeaky)) ∧
    scLeakage .ideal .receiverLeaky = .receiverLeaky ∧
    rcLeakage .ideal .senderLeaky = .ideal := by
  refine ⟨?_, rcOfSC_leaks_to_corrupt_sender, scOfRC_leaks_to_corrupt_receiver,
    ?_, ?_, by decide, by decide⟩
  · rintro ⟨S, hS⟩
    let m₀ : Fin 1 → Bool → ZMod 2 := fun _ bit => if bit then 0 else 0
    let m₁ : Fin 1 → Bool → ZMod 2 := fun _ bit => if bit then 1 else 0
    let x₀ : (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s :=
      Fin.cases m₀ (fun _ _ => false)
    let x₁ : (s : Fin 2) → (batchOTSpec 1 (ZMod 2)).Query () s :=
      Fin.cases m₁ (fun _ _ => false)
    have hideal :
        ProbComp.eval (idealJoint (batchOTFunctionality 1 (ZMod 2)) {1} (S {1}) x₀) =
          ProbComp.eval (idealJoint (batchOTFunctionality 1 (ZMod 2)) {1} (S {1}) x₁) := by
      have hx : ({1} : Finset (Fin 2)).restrict x₀ = ({1} : Finset (Fin 2)).restrict x₁ := by
        funext ⟨i, hi⟩
        fin_cases i
        · exact absurd hi (by decide)
        · rfl
      have hout : batchOTAnswer x₀ = batchOTAnswer x₁ := by
        funext s
        fin_cases s <;> rfl
      simp only [idealJoint, batchOTFunctionality, Functionality.ofDeterministic, pure_bind,
        hx, hout]
    have hreal :
        (senderBatchOTCombiner Bool false true 1 (ZMod 2)).realJoint
            (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) {1} x₀ =
          (senderBatchOTCombiner Bool false true 1 (ZMod 2)).realJoint
            (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) {1} x₁ := by
      rw [← hS {1} x₀, ← hS {1} x₁, hideal]
    let extractUnchosen :
        ((i : ({1} : Finset (Fin 2))) →
          PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
            (Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2)) (fun _ => Unit)
              (singleOTSchedule Unit () 1 (ZMod 2)))
            (Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
              (singleOTSchedule Unit () 1 (ZMod 2))) i.val) → Option (ZMod 2) :=
      fun v =>
        let (r0, r1, ()) := (v ⟨1, Finset.mem_singleton_self 1⟩).received
        let p0 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := r0 1 rfl
        let p1 : (Fin 1 → ZMod 2) × Option (Fin 1 → Bool → ZMod 2) := r1 1 rfl
        match p0.snd, p1.snd with
        | some t0, some t1 => some (t0 0 true + t1 0 true)
        | _, _ => none
    have hextract (m : Fin 1 → Bool → ZMod 2) :
        ∀ y ∈ (((senderBatchOTCombiner Bool false true 1 (ZMod 2)).realJoint
            (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) {1}
            (Fin.cases m (fun _ _ => false))).map (extractUnchosen ∘ Prod.fst)).support,
          y = some (m 0 true) := by
      intro y hy
      obtain ⟨res, hres, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      rw [Protocol.realJoint] at hres
      obtain ⟨out, hout, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hres
      rw [Protocol.evalWith_eq, PMF.mem_support_bind_iff] at hout
      obtain ⟨coins, _, hstep⟩ := hout
      rw [PMF.mem_support_map_iff] at hstep
      obtain ⟨recv, hrecv, rfl⟩ := hstep
      simp only [senderBatchOTCombiner, Protocol.compose, unleakOTProtocol, senderOTCombiner,
        senderOTSteps, Composition.Steps.compose, Composition.Steps.embed, Steps.evalWith_append,
        Steps.evalWith_mapState, Steps.evalWith_oracle, Steps.evalWith_done, otBehaviorWorld,
        ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff] at hrecv
      dsimp only [Function.comp_def, Prod.map, Finset.restrict_def, extractUnchosen]
      rw [hrecv]
      let r : Fin 1 → Bool → ZMod 2 := (coins 0).snd.fst 0 rfl
      change some (r 0 true + (m 0 true - r 0 true)) = some (m 0 true)
      refine congrArg some ?_
      abel
    have hmem0 : ∃ y, y ∈ (((senderBatchOTCombiner Bool false true 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) {1} x₀).map
        (extractUnchosen ∘ Prod.fst)).support := PMF.support_nonempty _
    obtain ⟨y, hy0⟩ := hmem0
    have hy1 : y ∈ (((senderBatchOTCombiner Bool false true 1 (ZMod 2)).realJoint
        (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) {1} x₁).map
        (extractUnchosen ∘ Prod.fst)).support := by
      rw [← hreal]
      exact hy0
    have h0eq : y = some (0 : ZMod 2) := hextract m₀ y hy0
    have h1eq : y = some (1 : ZMod 2) := hextract m₁ y hy1
    have hcontra : (some (0 : ZMod 2)) = some 1 := h0eq.symm.trans h1eq
    exact absurd hcontra (by decide)
  · intro h
    have h01 := h 0 1 (by decide)
    change OTLeakage.receiverLeaky = .ideal ∨ OTLeakage.bothLeaky = .ideal at h01
    revert h01
    decide
  · intro h
    have h01 := h 0 1 (by decide)
    simp at h01

end CslibFrontierTests.Crypto.MPCOTCombiner
