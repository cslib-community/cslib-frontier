/-
Copyright (c) 2026 Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Threshold.DKG
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.Threshold.DKG.GJKR
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman.Asymptotic
import CslibFrontier.Crypto.Computational.FROST.Scheme
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Distributed Key Generation, Feldman VSS, and Word-Level FROST Scheme Tests

Consolidated concrete tests for DKG, GJKR, asymptotic Feldman VSS, and the word-level
FROST threshold Schnorr scheme.
-/

set_option linter.privateModule false

section

section

namespace CslibFrontierTests.DKG

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.Threshold.DKG
open Cslib.Probability
open Finset

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/- ### Malicious-dealer negative witnesses (test-only protocol variants) -/

section NegativeWitnesses

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- Tamper with a dealer's broadcast by adding `shift : G` to its Phase-2 constant commitment
`phase2 0`, leaving `phase1` and all higher-degree Phase-2 commitments untouched. -/
private def tamperPhase2Zero {params : Params F Party} (b : DealerBroadcast params G)
    (shift : G) : DealerBroadcast params G where
  phase1 := b.phase1
  phase2 k := if k = 0 then b.phase2 0 + shift else b.phase2 k

private theorem sum_pow_smul_tamperPhase2Zero (params : Params F Party)
    (b : DealerBroadcast params G) (shift : G) (i : Party) :
    Feldman.evalCommit (tamperPhase2Zero b shift).phase2 (params.point i) =
      Feldman.evalCommit b.phase2 (params.point i) + shift := by
  simp only [Feldman.evalCommit, Fin.sum_univ_succ, tamperPhase2Zero, ↓reduceIte, Fin.val_zero,
    pow_zero, one_smul, Fin.succ_ne_zero]
  abel

/-- Tampering only with `phase2 0` leaves the Phase-1 Pedersen check intact. -/
theorem tamperPhase2Zero_phase1Holds (params : Params F Party) (g h : G)
    (coins : DealerCoins params) (shift : G) (i : Party) :
    Pedersen.verifyShare params g h (tamperPhase2Zero (coins.broadcast params g h) shift).phase1 i
      (share params coins.secretTail coins.secret i)
      (share params coins.blindTail coins.blind i) :=
  Pedersen.verifyShare_commit params g h coins.secretTail coins.secret coins.blindTail coins.blind i

/-- For any nonzero `shift ≠ 0`, `tamperPhase2Zero` breaks `Feldman.verifyShare` at every party
`i`. -/
theorem tamperPhase2Zero_not_phase2Holds (params : Params F Party) (g h : G)
    (coins : DealerCoins params) {shift : G} (hshift : shift ≠ 0) (i : Party) :
    ¬ Feldman.verifyShare params g (tamperPhase2Zero (coins.broadcast params g h) shift).phase2 i
      (share params coins.secretTail coins.secret i) := by
  intro hchk
  rw [Feldman.verifyShare, sum_pow_smul_tamperPhase2Zero] at hchk
  have hhon := Feldman.verifyShare_commit params g coins.secretTail coins.secret i
  rw [Feldman.verifyShare] at hhon
  change _ = Feldman.evalCommit (coins.broadcast params g h).phase2 (params.point i) at hhon
  rw [← hhon] at hchk
  exact hshift (add_left_cancel ((add_zero _).trans hchk)).symm

/-- Distinguisher returning `true` iff honest party `i`'s output satisfies `sk • g = vk i`. -/
private noncomputable def keyConsistencyDistinguisher [DecidableEq G] {View : Type*}
    {C : Finset Party} (g : G) (i : {p : Party // p ∉ C}) :
    Distinguisher Party G (Party → G) F View C :=
  fun outcome => PMF.pure (decide ((outcome.honest i).sk • g = (outcome.honest i).vk i.val))

private theorem idealGame_keyConsistency_eq_pure_true [Fintype F] [DecidableEq G]
    {View : Type*} (params : Params F Party) (g : G) {C : Finset Party}
    (sim : Simulator Party G (Party → G) F View C) (i : {p : Party // p ∉ C}) :
    idealGame (dlKeyGen params g) C sim (keyConsistencyDistinguisher g i) = PMF.pure true := by
  simp only [idealGame, idealExecution, dlKeyGen, dlKeyGenOf, KeyGenOutput.honestOutputs,
    keyConsistencyDistinguisher, PMF.bind_bind, PMF.bind_map, Function.comp_def, decide_true,
    PMF.bind_const]

private def mergeTestCoins [DecidableEq Party] {params : Params F Party} (Q C : Finset Party)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params) :
    Q → DealerCoins params :=
  fun j =>
    if hjC : j.val ∈ C then
      corruptCoins ⟨j.val, Finset.mem_inter.mpr ⟨j.property, hjC⟩⟩
    else
      honestCoins ⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hjC⟩⟩

/-- Unchecked variant of `sdkgStaticRealExec` omitting Phase-2 verification: corrupt dealer
`jStar ∈ C` shifts its `phase2 0` by `shift`. -/
private noncomputable def uncheckedTamperRealExec [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) (Q : Finset Party) (jStar : Party) (shift : G) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ Q ∩ C} → DealerCoins params)
      (fun C => SDKGView params G Q C) :=
  fun C corruptCoins =>
    (PMF.uniformOfFintype ({j : Party // j ∈ Q \ C} → DealerCoins params)).map fun honestCoins =>
      let allCoins := mergeTestCoins Q C corruptCoins honestCoins
      let bOf : Q → DealerBroadcast params G := fun j =>
        if j.val = jStar ∧ jStar ∈ C then
          tamperPhase2Zero ((allCoins j).broadcast params g h) shift
        else
          (allCoins j).broadcast params g h
      { view :=
          { broadcast := bOf
            corruptShares := fun j => (allCoins j).corruptShares params C }
        honest := fun i =>
          { pk := ∑ j : Q, (bOf j).phase2 0
            vk := fun p => ∑ j : Q, Feldman.evalCommit (bOf j).phase2 (params.point p)
            sk := ∑ j : Q, share params (allCoins j).secretTail (allCoins j).secret i.val } }

/-- When `jStar ∈ Q ∩ C` broadcasts `tamperPhase2Zero` with `shift ≠ 0` and Phase-2 checks are
omitted, `keyConsistencyDistinguisher g i` distinguishes from every simulator with advantage `1`. -/
theorem uncheckedTamper_dkgAdvantage_eq_one [Fintype F] [DecidableEq Party] [DecidableEq G]
    (params : Params F Party) (g h : G) (Q C : Finset Party) {jStar : Party}
    (hjStarQ : jStar ∈ Q) (hjStarC : jStar ∈ C) {shift : G} (hshift : shift ≠ 0)
    (corruptCoins : {j : Party // j ∈ Q ∩ C} → DealerCoins params)
    (sim : Simulator Party G (Party → G) F (SDKGView params G Q C) C)
    (i : {p : Party // p ∉ C}) :
    dkgAdvantage (dlKeyGen params g) (uncheckedTamperRealExec params g h Q jStar shift)
      C corruptCoins sim (keyConsistencyDistinguisher g i) = 1 := by
  have hreal : realGame (uncheckedTamperRealExec params g h Q jStar shift) C corruptCoins
      (keyConsistencyDistinguisher g i) = PMF.pure false := by
    simp only [realGame, uncheckedTamperRealExec, keyConsistencyDistinguisher,
      PMF.bind_map, Function.comp_def]
    have hfalse : ∀ honestCoins : {j : Party // j ∈ Q \ C} → DealerCoins params,
        decide
          ((∑ j : Q, share params (mergeTestCoins Q C corruptCoins honestCoins j).secretTail
              (mergeTestCoins Q C corruptCoins honestCoins j).secret i.val) • g =
            ∑ j : Q, Feldman.evalCommit
              (if j.val = jStar ∧ jStar ∈ C then
                tamperPhase2Zero
                  ((mergeTestCoins Q C corruptCoins honestCoins j).broadcast params g h) shift
              else
                (mergeTestCoins Q C corruptCoins honestCoins j).broadcast params g h).phase2
              (params.point i.val)) = false := by
      intro honestCoins
      let allCoins := mergeTestCoins Q C corruptCoins honestCoins
      rw [decide_eq_false_iff_not]
      intro heq
      have hterm : ∀ j : Q,
          Feldman.evalCommit
            (if j.val = jStar ∧ jStar ∈ C then
              tamperPhase2Zero ((allCoins j).broadcast params g h) shift
            else
              (allCoins j).broadcast params g h).phase2 (params.point i.val) =
            share params (allCoins j).secretTail (allCoins j).secret i.val • g +
              if j = ⟨jStar, hjStarQ⟩ then shift else 0 := by
        intro j
        by_cases hj : j = ⟨jStar, hjStarQ⟩
        · simp only [hj, hjStarC, and_self, ↓reduceIte, sum_pow_smul_tamperPhase2Zero,
            DealerCoins.broadcast, Feldman.evalCommit_commit]
        · have hv : j.val ≠ jStar := fun h' => hj (Subtype.ext h')
          simp only [hv, false_and, ↓reduceIte, hj, add_zero, DealerCoins.broadcast,
            Feldman.evalCommit_commit]
      dsimp only [allCoins] at hterm
      simp_rw [hterm] at heq
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨jStar, hjStarQ⟩ : Q),
        Finset.sum_smul] at heq
      simp only [Finset.mem_univ, ↓reduceIte] at heq
      exact hshift (add_left_cancel ((add_zero _).trans heq)).symm
    simp_rw [hfalse]
    exact PMF.bind_const _ _
  rw [dkgAdvantage, hreal, idealGame_keyConsistency_eq_pure_true, Game.advantage_pure_false_left]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- Explicit refutation of `PerfectlySecure` when Phase-2 verification is omitted and a corrupt
dealer `jStar ∈ Q` shifts `phase2 0` by `shift ≠ 0`. -/
theorem not_perfectlySecure_uncheckedTamper [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) (Q : Finset Party) {jStar iStar : Party}
    (hjStarQ : jStar ∈ Q) (hne : iStar ≠ jStar) (ht : 1 ≤ params.threshold)
    {shift : G} (hshift : shift ≠ 0) :
    ¬ PerfectlySecure params.threshold (dlKeyGen params g)
        (uncheckedTamperRealExec params g h Q jStar shift) := by
  classical
  intro hsec
  have hcard : ({jStar} : Finset Party).card ≤ params.threshold := by simpa using ht
  let adv : {j : Party // j ∈ Q ∩ {jStar}} → DealerCoins params := fun _ => ⟨0, 0, 0, 0⟩
  rcases hsec {jStar} hcard adv with ⟨sim, hzero⟩
  have hiNotMem : iStar ∉ ({jStar} : Finset Party) := by simpa [Finset.mem_singleton] using hne
  have h1 := uncheckedTamper_dkgAdvantage_eq_one params g h Q {jStar} hjStarQ
    (Finset.mem_singleton_self jStar) hshift adv sim ⟨iStar, hiNotMem⟩
  have h0 := hzero (keyConsistencyDistinguisher g ⟨iStar, hiNotMem⟩)
  rw [h0] at h1
  exact zero_ne_one h1

/-- Equivocation wrapper around a base DKG execution: when `jStar ∈ C`, adds `shift` to the `pk`
seen by `i₂` while leaving `i₁`'s view untouched. -/
private noncomputable def equivocatingRealExec {Adv View : Finset Party → Type*}
    (baseExec : RealExecution Party G (Party → G) F Adv View)
    (jStar i₂ : Party) (shift : G) :
    RealExecution Party G (Party → G) F Adv View :=
  fun C adv =>
    open scoped Classical in
    (baseExec C adv).map fun outcome =>
      { view := outcome.view
        honest := fun i =>
          let base := outcome.honest i
          if i.val = i₂ ∧ jStar ∈ C then
            ⟨base.pk + shift, base.vk, base.sk⟩
          else
            base }

/-- When `baseExec` makes honest parties `i₁` and `i₂` agree on `pk` across its support,
equivocating on `i₂` by `shift ≠ 0` gives `disagreementDistinguisher i₁ i₂` advantage `1`. -/
theorem equivocating_dkgAdvantage_eq_one [Fintype F] [DecidableEq G]
    {Adv View : Finset Party → Type*} (params : Params F Party) (g : G)
    (baseExec : RealExecution Party G (Party → G) F Adv View)
    (C : Finset Party) {jStar : Party} (hjStarC : jStar ∈ C)
    {i₁ i₂ : {p : Party // p ∉ C}} (hne : i₁.val ≠ i₂.val) {shift : G} (hshift : shift ≠ 0)
    (adv : Adv C) (sim : Simulator Party G (Party → G) F (View C) C)
    (hagree : ∀ outcome ∈ (baseExec C adv).support,
      (outcome.honest i₁).pk = (outcome.honest i₂).pk) :
    dkgAdvantage (dlKeyGen params g) (equivocatingRealExec baseExec jStar i₂.val shift)
      C adv sim (disagreementDistinguisher i₁ i₂) = 1 := by
  rw [← succProbability_disagreement_eq_dkgAdvantage]
  have hreal : realGame (equivocatingRealExec baseExec jStar i₂.val shift) C adv
      (disagreementDistinguisher i₁ i₂) = PMF.pure true := by
    rw [realGame, equivocatingRealExec, PMF.bind_map]
    have hconst : (baseExec C adv).bind (disagreementDistinguisher i₁ i₂ ∘ fun outcome =>
        { view := outcome.view
          honest := fun i =>
            let base := outcome.honest i
            open scoped Classical in
            if i.val = i₂.val ∧ jStar ∈ C then
              ⟨base.pk + shift, base.vk, base.sk⟩
            else
              base }) = (baseExec C adv).bind (fun _ => PMF.pure true) := by
      ext b
      simp only [PMF.bind_apply]
      refine tsum_congr fun outcome => ?_
      by_cases hp : (baseExec C adv) outcome = 0
      · simp [hp]
      · have hout : outcome ∈ (baseExec C adv).support := hp
        have hdis : (disagreementDistinguisher i₁ i₂
            { view := outcome.view
              honest := fun i =>
                let base := outcome.honest i
                open scoped Classical in
                if i.val = i₂.val ∧ jStar ∈ C then
                  ⟨base.pk + shift, base.vk, base.sk⟩
                else
                  base }) = PMF.pure true := by
          simp only [disagreementDistinguisher, hne, hjStarC, false_and, and_self, ↓reduceIte,
            hagree outcome hout]
          congr 1
          rw [decide_eq_true_iff]
          left
          exact fun heq => hshift (add_left_cancel ((add_zero _).trans heq)).symm
        simp only [Function.comp_def, hdis]
    rw [hconst, PMF.bind_const]
  rw [hreal]
  simp [Game.succProbability]

/-- Explicit refutation of `PerfectlySecure` under corrupt-dealer equivocation across two distinct
honest parties `i₁ ≠ i₂` on `sdkgStaticRealExec params g h Finset.univ`. -/
theorem not_perfectlySecure_equivocating [Fintype F] [DecidableEq Party]
    (params : Params F Party) (g h : G) {jStar i₁ i₂ : Party}
    (h1 : i₁ ≠ jStar) (h2 : i₂ ≠ jStar) (h12 : i₁ ≠ i₂) (ht : 1 ≤ params.threshold)
    {shift : G} (hshift : shift ≠ 0) :
    ¬ PerfectlySecure params.threshold (dlKeyGen params g)
        (equivocatingRealExec (sdkgStaticRealExec params g h Finset.univ) jStar i₂ shift) := by
  classical
  intro hsec
  have hcard : ({jStar} : Finset Party).card ≤ params.threshold := by simpa using ht
  let adv : {j : Party // j ∈ Finset.univ ∩ {jStar}} → DealerCoins params :=
    fun _ => ⟨0, 0, 0, 0⟩
  rcases hsec {jStar} hcard adv with ⟨sim, hzero⟩
  have hi₁ : i₁ ∉ ({jStar} : Finset Party) := by simpa [Finset.mem_singleton] using h1
  have hi₂ : i₂ ∉ ({jStar} : Finset Party) := by simpa [Finset.mem_singleton] using h2
  have hagree : ∀ outcome ∈ (sdkgStaticRealExec params g h Finset.univ {jStar} adv).support,
      (outcome.honest ⟨i₁, hi₁⟩).pk = (outcome.honest ⟨i₂, hi₂⟩).pk := by
    intro outcome hout
    have heq := sdkgStaticRealExec_eq_idealExecution params g h Finset.univ {jStar}
      (Finset.mem_univ i₁) hi₁ (le_of_lt params.threshold_lt_card) adv
    exact (honest_agree_of_eq (realExec := sdkgStaticRealExec params g h Finset.univ)
      heq hout ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩).left
  have hone := equivocating_dkgAdvantage_eq_one params g
    (sdkgStaticRealExec params g h Finset.univ) {jStar} (Finset.mem_singleton_self jStar)
    (i₁ := ⟨i₁, hi₁⟩) (i₂ := ⟨i₂, hi₂⟩) h12 hshift adv sim hagree
  have h0 := hzero (disagreementDistinguisher ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩)
  rw [h0] at hone
  exact zero_ne_one hone

end NegativeWitnesses

/- ### 2-of-3 boundary checks over `ZMod 7` -/

private def params3 : Params (ZMod 7) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 7)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private def dealer0 : DealerCoins params3 :=
  ⟨2, ![4], 5, ![1]⟩

private def dealer2 : DealerCoins params3 :=
  ⟨4, ![5], 1, ![2]⟩

private def secretShares3 : Fin 3 → Fin 3 → ZMod 7
  | 0 => ![6, 3, 0]
  | 1 => ![4, 5, 6]
  | 2 => ![2, 0, 5]

private def blindShares3 : Fin 3 → Fin 3 → ZMod 7
  | 0 => ![6, 0, 1]
  | 1 => ![1, 0, 6]
  | 2 => ![3, 5, 0]

/-- Shifting `dealer2`'s `phase2 0` by `2 ≠ 0` preserves `Pedersen.verifyShare` while breaking
`Feldman.verifyShare`; shifting by `0` preserves `Feldman.verifyShare`. -/
theorem sdkg_zmod7_tamper_boundary :
    let bHon := dealer2.broadcast params3 (1 : ZMod 7) 3
    let bBad := tamperPhase2Zero bHon (2 : ZMod 7)
    let bZero := tamperPhase2Zero bHon (0 : ZMod 7)
    (∀ i : Fin 3, Pedersen.verifyShare params3 1 3 bBad.phase1 i
      (secretShares3 2 i) (blindShares3 2 i)) ∧
    (∀ i : Fin 3, ¬ Feldman.verifyShare params3 1 bBad.phase2 i (secretShares3 2 i)) ∧
    (∀ i : Fin 3, Feldman.verifyShare params3 1 bZero.phase2 i (secretShares3 2 i)) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;>
    fin_cases i <;>
    simp only [Pedersen.verifyShare, Feldman.verifyShare, Feldman.evalCommit, tamperPhase2Zero,
      DealerCoins.broadcast, Pedersen.commit, Feldman.commit, dealer2, secretShares3, blindShares3,
      params3, smul_eq_mul] <;>
    decide

/-- Trapdoor collision test (`h = 3 • g` in `ZMod 7`): opening `dealer0`'s commitment at party `0`
with the forged pair `(3, 0)` instead of `(6, 6)` still passes `Pedersen.verifyShare`, whereas
`Feldman.verifyShare` rejects `3 ≠ 6`. -/
theorem sdkg_zmod7_trapdoor_phase1_passes_phase2_rejects :
    let b0 := dealer0.broadcast params3 (1 : ZMod 7) 3
    Pedersen.verifyShare params3 1 3 b0.phase1 0 (3 : ZMod 7) (0 : ZMod 7) ∧
    ¬ Feldman.verifyShare params3 1 b0.phase2 0 (3 : ZMod 7) ∧
    ¬ Pedersen.verifyShare params3 1 3 b0.phase1 0 (5 : ZMod 7) (6 : ZMod 7) ∧
    ¬ Feldman.verifyShare params3 1 b0.phase2 0 (5 : ZMod 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Pedersen.verifyShare, Feldman.verifyShare, Feldman.evalCommit,
      DealerCoins.broadcast, Pedersen.commit, Feldman.commit, dealer0, params3, Fin.val_zero,
      smul_eq_mul] <;>
    decide

/-- Under-sized node set `L = ∅` (`0 < 1 = threshold`) fails to recover degree-1 commitment `4`. -/
theorem sdkg_zmod7_interpCoeffCommit_undersized_boundary :
    interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 = 0 ∧
    interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 ≠ 4 := by
  have hne : Finset.insertNone (∅ : Finset (Fin 3)) = {none} := by decide
  have hempty :
      interpCoeffCommit params3 (∅ : Finset (Fin 3)) (2 : ZMod 7) (secretShares3 0) 1 = 0 := by
    simp only [interpCoeffCommit, hne, Lagrange.basis, Finset.erase_singleton, Finset.prod_empty,
      Finset.sum_empty, add_zero, _root_.Polynomial.coeff_one]
    decide
  exact ⟨hempty, by rw [hempty]; decide⟩

/- ### `threshold = 0` (1-of-2) boundary over `ZMod 5` -/

private def params2 : Params (ZMod 5) (Fin 2) where
  threshold := 0
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 5)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- At the `threshold = 0` boundary over `ZMod 5`, honest constant broadcasts verify, tampering by
`1` breaks `Feldman.verifyShare` while preserving `Pedersen.verifyShare`, and `interpCoeffCommit`
at `L = ∅` recovers `3`. -/
theorem sdkg_zmod5_threshold_zero_boundary :
    let c : DealerCoins params2 := ⟨3, ![], 4, ![]⟩
    let b := c.broadcast params2 (1 : ZMod 5) 2
    let bBad := tamperPhase2Zero b (1 : ZMod 5)
    (∀ i : Fin 2, Pedersen.verifyShare params2 1 2 b.phase1 i 3 4) ∧
    (∀ i : Fin 2, Feldman.verifyShare params2 1 b.phase2 i 3) ∧
    (∀ i : Fin 2, Pedersen.verifyShare params2 1 2 bBad.phase1 i 3 4) ∧
    (∀ i : Fin 2, ¬ Feldman.verifyShare params2 1 bBad.phase2 i 3) ∧
    interpCoeffCommit params2 (∅ : Finset (Fin 2)) (3 : ZMod 5) (fun _ => 3) 0 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
      simp only [Pedersen.verifyShare, Feldman.evalCommit, DealerCoins.broadcast, Pedersen.commit,
        Feldman.commit, params2, smul_eq_mul] <;> decide
  · intro i; fin_cases i <;>
      simp only [Feldman.verifyShare, Feldman.evalCommit, DealerCoins.broadcast, Feldman.commit,
        params2, smul_eq_mul] <;> decide
  · intro i; fin_cases i <;>
      simp only [Pedersen.verifyShare, Feldman.evalCommit, tamperPhase2Zero, DealerCoins.broadcast,
        Pedersen.commit, Feldman.commit, params2, smul_eq_mul] <;> decide
  · intro i; fin_cases i <;>
      simp only [Feldman.verifyShare, Feldman.evalCommit, tamperPhase2Zero, DealerCoins.broadcast,
        Feldman.commit, params2, smul_eq_mul] <;> decide
  · have hne : Finset.insertNone (∅ : Finset (Fin 2)) = {none} := by decide
    simp [interpCoeffCommit, hne, Lagrange.basis]

/- ### Under-sized degree-2 boundary over `ZMod 11` -/

private def params4 : Params (ZMod 11) (Fin 4) where
  threshold := 2
  threshold_lt_card := by decide
  point i := ((i.val + 1 : ℕ) : ZMod 11)
  point_nonzero i := by fin_cases i <;> decide
  point_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

private def quadSecretShares : Fin 4 → ZMod 11 :=
  ![6, 6, 1, 2]

/-- Under-sized `L' = {3}` (`1 < 2 = threshold`) fails to recover the degree-2 coefficient `3`,
producing `0 ≠ 3` at `k = 2`. -/
theorem sdkg_zmod11_interpCoeffCommit_undersized_boundary :
    interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 2 = 0 ∧
    interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 2 ≠ 3 := by
  have hdeg_le : ∀ x ∈ Finset.insertNone ({3} : Finset (Fin 4)),
      (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero x).natDegree ≤ 1 := by
    intro x hx
    have hcard : (Finset.insertNone ({3} : Finset (Fin 4))).card = 2 := by decide
    have hd := Lagrange.degree_basis
      (params4.pointOrZero_injective.injOn
        (s := ↑(Finset.insertNone ({3} : Finset (Fin 4))))) hx
    rw [hcard] at hd
    exact _root_.Polynomial.natDegree_le_of_degree_le (by simpa using hd.le)
  have hc0 : (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
      params4.pointOrZero none).coeff 2 = 0 :=
    _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt (hdeg_le none (by decide)) (by decide))
  have hc3 : (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
      params4.pointOrZero (some 3)).coeff 2 = 0 :=
    _root_.Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt (hdeg_le (some 3) (by decide)) (by decide))
  have hunder :
      interpCoeffCommit params4 ({3} : Finset (Fin 4)) (1 : ZMod 11) quadSecretShares 2 = 0 := by
    rw [interpCoeffCommit, Finset.sum_singleton]
    change (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero none).coeff 2 • (1 : ZMod 11) +
      (Lagrange.basis (Finset.insertNone ({3} : Finset (Fin 4)))
        params4.pointOrZero (some 3)).coeff 2 • quadSecretShares 3 = 0
    rw [hc0, hc3, zero_smul, zero_smul, add_zero]
  exact ⟨hunder, by rw [hunder]; decide⟩

/- ### Concrete distinguisher evaluation witnesses over `ZMod 7` -/

/-- Concrete `JointOutcome` evaluation over `ZMod 7` for `keyConsistencyDistinguisher` and
`disagreementDistinguisher` on honest, tampered, and equivocated outcomes. -/
theorem sdkg_zmod7_distinguisher_witnesses :
    let C : Finset (Fin 3) := {2}
    have h0 : (0 : Fin 3) ∉ C := by decide
    have h1 : (1 : Fin 3) ∉ C := by decide
    let i0 : {p : Fin 3 // p ∉ C} := ⟨0, h0⟩
    let i1 : {p : Fin 3 // p ∉ C} := ⟨1, h1⟩
    let vkHon : Fin 3 → ZMod 7 := ![5, 1, 4]
    let vkTamper : Fin 3 → ZMod 7 := ![0, 3, 6]
    let honestOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => ⟨2, vkHon, vkHon i.val⟩⟩
    let tamperOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => ⟨4, vkTamper, vkHon i.val⟩⟩
    let equivOut : JointOutcome (Fin 3) (ZMod 7) (Fin 3 → ZMod 7) (ZMod 7) Unit C :=
      ⟨(), fun i => if i.val = 0 then ⟨2, vkHon, vkHon 0⟩ else ⟨4, vkHon, vkHon i.val⟩⟩
    keyConsistencyDistinguisher (1 : ZMod 7) i0 honestOut = PMF.pure true ∧
    disagreementDistinguisher i0 i1 honestOut = PMF.pure false ∧
    keyConsistencyDistinguisher (1 : ZMod 7) i0 tamperOut = PMF.pure false ∧
    disagreementDistinguisher i0 i1 tamperOut = PMF.pure false ∧
    disagreementDistinguisher i0 i1 equivOut = PMF.pure true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [keyConsistencyDistinguisher, smul_eq_mul, mul_one, decide_true]
  · simp only [disagreementDistinguisher, ne_eq, not_true_eq_false, or_self, decide_false]
  · simp only [keyConsistencyDistinguisher, smul_eq_mul, mul_one, Matrix.cons_val_zero]
    congr 1
  · simp only [disagreementDistinguisher, ne_eq, not_true_eq_false, or_self, decide_false]
  · simp only [disagreementDistinguisher, ne_eq, ↓reduceIte]
    congr 1

/- ### Complaint-based disqualification -/

section Complaints

variable {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]

/-- A dealer that sends honest shares but shifts its Phase-2 constant commitment by `shift ≠ 0` is
disqualified as soon as there is one honest party. -/
theorem tamperPhase2Zero_notMem_qualified (params : Params F Party) (g h : G) (C : Finset Party)
    (msgs : Party → DealerMessages params G) (coins : DealerCoins params) {shift : G}
    (hshift : shift ≠ 0) {i j : Party} (hi : i ∉ C)
    (hj : msgs j = { coins.messages params g h with
      broadcast := tamperPhase2Zero (coins.broadcast params g h) shift }) :
    j ∉ qualified params g h C msgs := by
  intro hmem
  simp only [qualified, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hchk := (hmem i hi).right
  rw [hj] at hchk
  exact tamperPhase2Zero_not_phase2Holds params g h coins hshift i hchk

end Complaints

/-- The non-rushing, disqualify-on-complaint 2-of-3 `Π_sdkg` step over `ZMod 7` (`g = 1`, `h = 3`)
satisfies `PerfectlySecure` against every static coalition of at most one party, whatever
non-rushing messages its corrupt dealers send. -/
example :
    PerfectlySecure params3.threshold (dlKeyGen params3 (1 : ZMod 7))
      (sdkgNonRushingDisqualRealExec params3 (1 : ZMod 7) 3) :=
  sdkgNonRushingDisqual_perfectlySecure params3 one_ne_zero 3 (by decide)

end CslibFrontierTests.DKG

end

namespace CslibFrontierTests.Crypto.Merged.GJKR

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.DKG
open Cslib.Crypto.Protocols.Threshold.DKG.GJKR
open scoped ENNReal

/-- Balanced predicate on `ZMod 4` (`P x = decide (x.val < 2)`): rushing bias reaches `3/4`
instead of `1/2`, the distribution is non-uniform, and the 3-dealer Joint-Feldman attack equals
`rushingBiasKeyDist`. -/
example :
    let P : ZMod 4 → Bool := fun x => decide (x.val < 2)
    ((rushingBiasKeyDist (ZMod 4) (1 : ZMod 4) P).toOuterMeasure {y | P y = true}).toReal =
        3 / 4 ∧
      ((PMF.uniformOfFintype (ZMod 4)).toOuterMeasure {y | P y = true}).toReal = 1 / 2 ∧
      rushingBiasKeyDist (ZMod 4) (1 : ZMod 4) P ≠ PMF.uniformOfFintype (ZMod 4) ∧
      (PMF.uniformOfFintype (Fin 3 → ZMod 4)).map (fun z =>
          let A0 := fun i => z i • (1 : ZMod 4)
          jointPublicKey A0 (if P (jointPublicKey A0 Finset.univ) = true then Finset.univ
            else Finset.univ.erase (0 : Fin 3))) =
        rushingBiasKeyDist (ZMod 4) (1 : ZMod 4) P := by
  intro P
  have hg : Function.Surjective fun a : ZMod 4 => a • (1 : ZMod 4) := fun a => ⟨a, by simp⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 4 => P y = true).card =
      Fintype.card (ZMod 4) := by decide
  have hpos : 0 < (Finset.univ.filter fun y : ZMod 4 => P y = true).card := by decide
  have hlt : (Finset.univ.filter fun y : ZMod 4 => P y = true).card <
      Fintype.card (ZMod 4) := by decide
  have hH : (Finset.univ.erase (0 : Fin 3)).Nonempty := ⟨1, by decide⟩
  have ⟨h1, h2⟩ := rushingBias_balanced (1 : ZMod 4) hg P hbal
  exact ⟨h1, h2, rushingBiasKeyDist_ne_uniform (1 : ZMod 4) hg P hpos hlt,
    rushingJointPublicKeyDist_eq (1 : ZMod 4) hg P 0 hH⟩

/-- Non-injective surjective action (`F = ZMod 4`, `G = ZMod 2`, `g = 1`): `rushingBias_balanced`
still yields `3/4` vs `1/2` without bijectivity. -/
example :
    letI : Module (ZMod 4) (ZMod 2) :=
      Module.compHom (ZMod 2) (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))
    let P : ZMod 2 → Bool := fun x => decide (x = 0)
    ¬ Function.Injective (fun a : ZMod 4 => a • (1 : ZMod 2)) ∧
      ((rushingBiasKeyDist (ZMod 4) (1 : ZMod 2) P).toOuterMeasure {y | P y = true}).toReal =
        3 / 4 ∧
      ((PMF.uniformOfFintype (ZMod 2)).toOuterMeasure {y | P y = true}).toReal = 1 / 2 := by
  let _ : Module (ZMod 4) (ZMod 2) :=
    Module.compHom (ZMod 2) (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2))
  let P : ZMod 2 → Bool := fun x => decide (x = 0)
  have hnotinj : ¬ Function.Injective fun a : ZMod 4 => a • (1 : ZMod 2) := fun hinj => by
    have h02 : (0 : ZMod 4) • (1 : ZMod 2) = (2 : ZMod 4) • (1 : ZMod 2) := by decide
    exact absurd (hinj h02) (by decide)
  have hsurj : Function.Surjective fun a : ZMod 4 => a • (1 : ZMod 2) := fun y => by
    fin_cases y
    · exact ⟨0, by dsimp; rw [zero_smul]; rfl⟩
    · exact ⟨1, by dsimp; rw [one_smul]; rfl⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 2 => P y = true).card =
      Fintype.card (ZMod 2) := by decide
  exact ⟨hnotinj, rushingBias_balanced (1 : ZMod 2) hsurj P hbal⟩

/-- Odd-order near-balanced predicate on `ZMod 11` (`P x = decide (x.val < 5)`): rushing bias
reaches `10 * 34 / (4 * 121) = 85 / 121` instead of `5 / 11`. -/
example :
    let P : ZMod 11 → Bool := fun x => decide (x.val < 5)
    ((rushingBiasKeyDist (ZMod 11) (1 : ZMod 11) P).toOuterMeasure {y | P y = true}).toReal =
        85 / 121 ∧
      ((PMF.uniformOfFintype (ZMod 11)).toOuterMeasure {y | P y = true}).toReal = 5 / 11 := by
  intro P
  have hg : Function.Surjective fun a : ZMod 11 => a • (1 : ZMod 11) := fun a => ⟨a, by simp⟩
  have hbal : 2 * (Finset.univ.filter fun y : ZMod 11 => P y = true).card + 1 =
      Fintype.card (ZMod 11) := by decide
  have ⟨h1, h2⟩ := rushingBias_balanced_odd (1 : ZMod 11) hg P hbal
  have hcard : (Fintype.card (ZMod 11) : ℝ) = 11 := by norm_num
  rw [hcard] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Boundary check: a constant predicate (`Finset.dens = 1`) exhibits zero rushing bias. -/
example :
    ((rushingBiasKeyDist (ZMod 5) (1 : ZMod 5) (fun _ => true)).toOuterMeasure
        {_y | true = true}).toReal -
      ((PMF.uniformOfFintype (ZMod 5)).toOuterMeasure {_y | true = true}).toReal = 0 := by
  have hg : Function.Surjective fun a : ZMod 5 => a • (1 : ZMod 5) := fun a => ⟨a, by simp⟩
  rw [rushingBias_sub_uniform (1 : ZMod 5) hg (fun _ => true)]
  have hd : ((Finset.univ.filter fun _ : ZMod 5 => true = true).dens : ℝ) = 1 := by
    simp [Finset.dens]
  rw [hd]
  norm_num

private def d23 : schnorrGroups.Desc := ⟨(23, 11, 2), {
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide
}⟩

private def params11 : Shamir.Params (ZMod (schnorrGroups.order d23)) (Fin 5) :=
  ({ threshold := 2
     threshold_lt_card := by decide
     point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
     point_injective := by
       intro i j hij
       fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
     point_nonzero := by
       intro i
       fin_cases i <;> decide } : Shamir.Params (ZMod 11) (Fin 5))

/-- Non-vacuity witness for the abstracted Phase-1 rushing `New-DKG` step on `schnorrGroups`
(`p = 23`, `q = 11`, `g = 2`, `h = 3 • g`, `Party = Fin 5`, threshold `t = 2`, corrupt coalition
`I = {0, 1}`, honest dealer `i₀ = 2`) with a genuinely input-reading rushing adversary `adv`: it
inspects honest dealer `2`'s Phase-1 share for party `0`, dropping corrupt dealer `0` from `QUAL`
iff that share is `0` and setting `out.secret 0` to that share value (verified non-constant on
actual `phase1View` outputs from distinct `DealerCoins`). Exercises
`newDKGPhase1_jointSecret_uniform_of_keepsHonest`,
`newDKGPhase1_publicKey_uniform_of_keepsHonest`,
`newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest`, and
`newDKGPhase1_viewDist_eq_simDist_of_keepsHonest`. -/
example :
    ∃ (d : schnorrGroups.Desc),
      letI : Fintype (schnorrGroups.Carrier d) :=
        Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective d)
      ∃ (params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5))
        (h : schnorrGroups.Carrier d)
        (I : Finset (Fin 5))
        (i₀ : Fin 5)
        (adv : Adversary params (schnorrGroups.Carrier d) I),
        h ≠ 0 ∧
        KeepsHonest adv ∧
        (∃ ω₁ ω₂ : Fin 5 → DealerCoins params,
          adv (phase1View params (schnorrGroups.generator d) h I ω₁) ≠
            adv (phase1View params (schnorrGroups.generator d) h I ω₂)) ∧
        jointSecretDist params (schnorrGroups.generator d) h I adv =
          PMF.uniformOfFintype (ZMod (schnorrGroups.order d)) ∧
        publicKeyDist params (schnorrGroups.generator d) h I adv =
          PMF.uniformOfFintype (schnorrGroups.Carrier d) ∧
        realViewKeyDist params (schnorrGroups.generator d) h I adv =
          ((PMF.uniformOfFintype (schnorrGroups.Carrier d)).bind fun y =>
            (simViewDist params (schnorrGroups.generator d) h I I i₀ adv y).map (·, y)) ∧
        ∀ v y, realViewKeyDist params (schnorrGroups.generator d) h I adv (v, y) =
          (Fintype.card (schnorrGroups.Carrier d) : ℝ≥0∞)⁻¹ *
            simViewDist params (schnorrGroups.generator d) h I I i₀ adv y v := by
  let _ : Fintype (schnorrGroups.Carrier d23) :=
    Fintype.ofBijective _ (schnorrGroups.smul_generator_bijective d23)
  let h : schnorrGroups.Carrier d23 :=
    (3 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
  have h3 : (3 : ZMod (schnorrGroups.order d23)) ≠ 0 := by change (3 : ZMod 11) ≠ 0; decide
  have hh : h ≠ 0 := fun h0 =>
    h3 (schnorrGroups.smul_generator_injective d23 (by simpa [h] using h0))
  let I : Finset (Fin 5) := {0, 1}
  have hI : I.card = params11.threshold := by change ({0, 1} : Finset (Fin 5)).card = 2; decide
  have h0I : (0 : Fin 5) ∈ I := by decide
  have h2H : (2 : Fin 5) ∈ (Finset.univ \ I : Finset (Fin 5)) := by decide
  have hi₀ : (2 : Fin 5) ∉ I := by decide
  let outOf : Phase1View params11 (schnorrGroups.Carrier d23) I →
      Phase1Outcome (ZMod (schnorrGroups.order d23)) (Fin 5) params11.threshold := fun v =>
    let s20 := ((v ⟨2, h2H⟩).shares ⟨0, h0I⟩).value
    { qual := if s20 = 0 then Finset.univ.erase 0 else Finset.univ
      secret := fun i => if i = 0 then s20 else 0
      tail := 0 }
  let adv : Adversary params11 (schnorrGroups.Carrier d23) I := fun v => PMF.pure (outOf v)
  have hadv : KeepsHonest adv := fun v out hout => by
    simp only [adv, PMF.mem_support_pure_iff] at hout
    rw [hout]
    dsimp only [outOf]
    split_ifs
    · intro i hi
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ i⟩
      exact (Finset.mem_sdiff.mp hi).2 (h0 ▸ h0I)
    · exact Finset.subset_univ _
  have hnonconst : ∃ ω₁ ω₂,
      adv (phase1View params11 (schnorrGroups.generator d23) h I ω₁) ≠
        adv (phase1View params11 (schnorrGroups.generator d23) h I ω₂) := by
    let ω₁ : Fin 5 → DealerCoins params11 := fun _ => ⟨0, 0, 0, 0⟩
    let ω₂ : Fin 5 → DealerCoins params11 := fun _ => ⟨1, 0, 0, 0⟩
    refine ⟨ω₁, ω₂, fun heq => ?_⟩
    have hout : outOf (phase1View params11 (schnorrGroups.generator d23) h I ω₁) ∈
        (adv (phase1View params11 (schnorrGroups.generator d23) h I ω₂)).support :=
      heq ▸ by simp [adv]
    simp only [adv, PMF.mem_support_pure_iff] at hout
    have hq := congrArg Phase1Outcome.qual hout
    have h10 : (1 : ZMod (schnorrGroups.order d23)) ≠ 0 := by change (1 : ZMod 11) ≠ 0; decide
    simp only [outOf, phase1View, ω₁, ω₂, Shamir.share, Shamir.Polynomial.sharingPolynomial,
      Shamir.Polynomial.tailPolynomial, map_zero, ZeroMemClass.coe_zero, Polynomial.eval_C,
      Polynomial.eval_zero, mul_zero, add_zero, ↓reduceIte, h10] at hq
    have hmem : (0 : Fin 5) ∈ Finset.univ.erase (0 : Fin 5) :=
      hq.symm ▸ Finset.mem_univ (0 : Fin 5)
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hsurj := schnorrGroups.smul_generator_surjective d23
  exact ⟨d23, params11, h, I, 2, adv, hh, hadv, hnonconst,
    newDKGPhase1_jointSecret_uniform_of_keepsHonest params11 (schnorrGroups.generator d23) h hI.le
      ⟨3, h3, rfl⟩ adv hadv,
    newDKGPhase1_publicKey_uniform_of_keepsHonest params11 (schnorrGroups.generator d23) h hsurj
      hI.le ⟨3, h3, rfl⟩ adv hadv,
    newDKGPhase1_realViewKeyDist_eq_simulated_of_keepsHonest params11 (schnorrGroups.generator d23)
      h hsurj ⟨3, h3, rfl⟩ Finset.Subset.rfl hI hi₀ adv hadv,
    newDKGPhase1_viewDist_eq_simDist_of_keepsHonest params11 (schnorrGroups.generator d23) h
      hsurj ⟨3, h3, rfl⟩ Finset.Subset.rfl hI hi₀ adv hadv⟩

end CslibFrontierTests.Crypto.Merged.GJKR

namespace CslibFrontierTests.Crypto.Merged.FeldmanAsymptotic

open scoped ENNReal NNReal
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman

private def schnorr23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2),
    { prime_modulus := by decide
      prime_order := by decide
      one_lt_generator := by decide
      generator_lt := by decide
      generator_pow := by decide }⟩

/-- Unconditional non-vacuity witness on `schnorrGroups` (`p = 23, q = 11, g = 2`, threshold `2`,
coalition `[1, 2]`, secret `7`), including `isPPTOn_simViewWord`,
`closeTo_realWordViewDist_simViewWord`, `isPPTOn_recoveryToDLWord`, and
`succProbability_secretRecoveryGame_le`. -/
example :
    schnorrGroups.order schnorr23 = 11 ∧
    ComputableInPolyTime (fun _ : schnorrGroups.Desc => 2) schnorrGroups.encDesc encUnary ∧
    ComputableInPolyTime (fun _ : schnorrGroups.Desc => ([1, 2] : List ℕ))
      schnorrGroups.encDesc (encList encNat) ∧
    (∀ d' ∈ (PMF.pure schnorr23 : PMF schnorrGroups.Desc).support,
      ([1, 2] : List ℕ).length ≤ 2 ∧
        ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0) ∧
    ((1 : ZMod (schnorrGroups.order schnorr23)) ≠ 2) ∧
    IsPPTOn schnorrGroups.encDiscreteLogInput encWordView (fun inp =>
      simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) inp.1 inp.2.1 inp.2.2) ∧
    (∀ n, CloseTo (realWordViewDist schnorrGroups schnorr23 2 [1, 2] 7)
      (ProbComp.eval (simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) n schnorr23
        (schnorrGroups.encode schnorr23 ((7 : ZMod (schnorrGroups.order schnorr23)) •
          schnorrGroups.generator schnorr23))))
      ((2 : ℝ≥0∞)⁻¹ ^ n)) ∧
    IsPPTOn schnorrGroups.encDiscreteLogInput encBits (fun inp =>
      recoveryToDLWord schnorrGroups (fun _ => 2) (fun _ => [1, 2])
        (fun _ _ => pure (7 : ℕ).bits) inp.1 inp.2) ∧
    (∀ n, Game.succProbability (secretRecoveryGame schnorrGroups (fun _ => PMF.pure schnorr23)
        (fun _ => 2) (fun _ => [1, 2]) (fun _ _ => pure (7 : ℕ).bits) n) ≤
      Game.succProbability (schnorrGroups.discreteLogGame (fun _ => PMF.pure schnorr23)
        (recoveryToDLWord schnorrGroups (fun _ => 2) (fun _ => [1, 2])
          (fun _ _ => pure (7 : ℕ).bits)) n) + (2 : ℝ≥0)⁻¹ ^ n) := by
  have hvalid : ∀ d' ∈ (PMF.pure schnorr23 : PMF schnorrGroups.Desc).support,
      ([1, 2] : List ℕ).length ≤ 2 ∧
        ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0 := by
    intro d' hd'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd'
    subst hd'
    refine ⟨by decide, fun x hx => ?_⟩
    change (x : ZMod 11) ≠ 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  have hA : IsPPTOn (encAdvInput schnorrGroups) encBits
      (fun _ => (pure (7 : ℕ).bits : ProbComp (List Bool))) :=
    (ComputableInPolyTime.const (7 : ℕ).bits).isPPTOn
  refine ⟨rfl, .const 2, .const _, hvalid, ?_, ?_, fun n => ?_, ?_, fun n => ?_⟩
  · change (1 : ZMod 11) ≠ 2
    decide
  · exact isPPTOn_simViewWord schnorrGroups (threshold := fun _ => 2)
      (coalition := fun _ => [1, 2]) (.const 2) (.const _)
  · exact closeTo_realWordViewDist_simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) n
      schnorr23 (by decide) (hvalid schnorr23 (by simp)).2 7
  · exact isPPTOn_recoveryToDLWord schnorrGroups (.const 2) (.const _) hA
  · exact succProbability_secretRecoveryGame_le schnorrGroups (fun _ => PMF.pure schnorr23)
      (fun _ => 2) (fun _ => [1, 2]) (fun _ _ => pure (7 : ℕ).bits) n hvalid

/-- Typed-to-word view faithfulness witness (`realWordView_eq_commit_share`) on `schnorr23`. -/
example :
    ∃ (params : Shamir.Params (ZMod (schnorrGroups.order schnorr23)) (Fin 3)),
      params.threshold = 2 ∧
      ∀ (s : ZMod (schnorrGroups.order schnorr23)) (r : Shamir.Randomness params),
        realWordView schnorrGroups schnorr23 params.threshold [1, 2] s r =
          { commitments := List.ofFn fun j =>
              schnorrGroups.encode schnorr23
                (commit params (schnorrGroups.generator schnorr23) r s j)
            shares := ([0, 1] : List (Fin 3)).map fun i =>
              { node := (params.point i).val, value := (Shamir.share params r s i).val } } := by
  let params11 : Shamir.Params (ZMod 11) (Fin 3) := {
    threshold := 2
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    point_nonzero := by
      intro i
      fin_cases i <;> decide
  }
  have hpts : ([0, 1] : List (Fin 3)).map (fun i => (params11.point i).val) = [1, 2] := by decide
  refine ⟨params11, rfl, fun s r => ?_⟩
  rw [← hpts]
  exact realWordView_eq_commit_share schnorrGroups schnorr23 params11 [0, 1] s r

/-- Negative coalition-size boundary: for threshold `2`, a coalition of size `3 > 2` (`[1, 2, 3]`)
linearly recovers every secret `s` via Lagrange combination `3·y₁ - 3·y₂ + y₃ = s` for all tail
randomness `r`, so the precondition `xs.length ≤ threshold d` is necessary. -/
example (s : ZMod (schnorrGroups.order schnorr23))
    (r : Fin 2 → ZMod (schnorrGroups.order schnorr23)) :
    let sh := (realWordView schnorrGroups schnorr23 2 [1, 2, 3] s r).shares
    3 * ((sh.getD 0 ⟨0, 0⟩).value : ZMod (schnorrGroups.order schnorr23)) -
      3 * ((sh.getD 1 ⟨0, 0⟩).value : ZMod (schnorrGroups.order schnorr23)) +
      ((sh.getD 2 ⟨0, 0⟩).value : ZMod (schnorrGroups.order schnorr23)) = s := by
  simp only [realWordView, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
    ZMod.natCast_zmod_val, Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.cast_ofNat,
    pow_zero, mul_one]
  ring

/-- Negative zero-node boundary: node `x = 0` directly exposes the secret `s` in `realWordView`
for any tail randomness `r`, so the nonzero-node precondition `∀ x ∈ xs, (x : ZMod q) ≠ 0` is
necessary. -/
example (s : ZMod (schnorrGroups.order schnorr23))
    (r : Fin 2 → ZMod (schnorrGroups.order schnorr23)) :
    (realWordView schnorrGroups schnorr23 2 [0] s r).shares = [{ node := 0, value := s.val }] := by
  simp [realWordView, Fin.sum_univ_succ]

end CslibFrontierTests.Crypto.Merged.FeldmanAsymptotic

end

section

namespace CslibFrontierTests.Crypto.FROSTScheme

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily
open Cslib.Crypto.Protocols.FROST Turing.MultiTapeTM Probability

/- ### Wire codecs -/

example :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
        (decFROSTSignReq.decode p.1, decFROSTCommitWord.decode p.2))
      (encProd encBits encBits) (encProd encFROSTSignReq encFROSTCommitWord) := by
  have h1 := decFROSTSignReq.computableInPolyTime
  have h2 := decFROSTCommitWord.computableInPolyTime
  polytime

/- ### Executable checks on Shamir evaluation, quorum validation, and `SchnorrGroup.isElem` -/

private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

example :
    ((frostLagrangeWeight 11 [0, 2] 0 * Polynomial.evalCoeffListMod 11 1 [5, 3] +
      frostLagrangeWeight 11 [0, 2] 2 * Polynomial.evalCoeffListMod 11 3 [5, 3] : ℕ) :
        ZMod 11) = 5 := by
  have hnodes : (([0, 2].map (· + 1)).map (Nat.cast : ℕ → ZMod 11)).Nodup :=
    shamirNodes_nodup_zmod (q := 11) (by decide)
      (fun j hj => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)
  have hdeg : (Polynomial.ofCoeffList ([5, 3].map (Nat.cast : ℕ → ZMod 11))).degree <
      ([0, 2].map (· + 1)).length := by
    have hnat : (Polynomial.ofCoeffList ([5, 3].map (Nat.cast : ℕ → ZMod 11))).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_ofCoeffList_le ([5, 3].map (Nat.cast : ℕ → ZMod 11))
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (by simpa using hnat))
  have : Fact (11 : ℕ).Prime := ⟨by norm_num⟩
  have heval := eval_eq_sum_lagrangeWeightNat_mul_eval (q := 11) hnodes hdeg 0
  simp only [Nat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    frostLagrangeWeight, Nat.cast_add, Nat.cast_mul, Nat.reduceAdd] at heval ⊢
  rw [Polynomial.natCast_evalCoeffListMod, Polynomial.natCast_evalCoeffListMod]
  simp only [List.map_cons, List.map_nil]
  rw [← heval, Polynomial.ofCoeffList_eq_C_headD_add_X_mul_tail]
  simp

example : frostQuorumValid 3 2 [0, 2] = true := by decide
example : frostQuorumValid 3 2 [0, 1, 2] = true := by decide
example : frostQuorumValid 3 2 [1, 1] = false := by decide
example : frostQuorumValid 3 2 [0, 3] = false := by decide
example : frostQuorumValid 3 2 [0] = false := by decide
example : frostQuorumValid 3 2 [] = false := by decide

example : frostLookupCommit [(1, ⟨[true], [false]⟩)] 1 = ⟨[true], [false]⟩ := by decide
example : frostLookupCommit [(1, ⟨[true], [false]⟩)] 0 = ⟨[], []⟩ := by decide

-- Order-11 subgroup mod 23: `2` and `4` lie in the subgroup; `5` (unit order 22) and `[]` fail.
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(2 : ℕ).bits, (4 : ℕ).bits⟩)] = true := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨(2 : ℕ).bits, (5 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1]
      [(1, ⟨[], (2 : ℕ).bits⟩)] = false := by
  decide
example :
    schnorrGroups.frostCorruptCommitsValid SchnorrGroup.isElem d23 [1] [0, 1] [] = false := by
  decide

/- ### Word-algebraic bridges and negative share rejection -/

private theorem wrong_partial_rejected (F : PrimeOrderGroupFamily) (d : F.Desc)
    (dN eN rho lam share c : ℕ) :
    let vk := (share : ZMod (F.order d)) • F.generator d
    let badZ := partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c + 1
    F.frostVerifyShareWord d (F.frostCommitPair d dN eN) rho lam c
      (F.encode d vk) badZ.val.bits = false := by
  intro vk badZ
  rw [frostCommitPair_encode, Bool.eq_false_iff]
  intro h
  have hvs := (F.frostVerifyShareWord_encode_iff d
    (commitNonces (F.generator d) (⟨dN, eN⟩ : NoncePair (F.order d))) rho lam c vk badZ).mp h
  have hhon := verifyShare_partialSign (F.generator d)
    (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c
  have heq : badZ • F.generator d =
      partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c • F.generator d :=
    hvs.trans hhon.symm
  have hbad : badZ = partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c + 1 := rfl
  rw [hbad, add_smul, one_smul] at heq
  set lhs := partialSign (⟨dN, eN⟩ : NoncePair (F.order d)) rho lam share c • F.generator d
  have hzero : F.generator d = 0 := calc
    F.generator d = -lhs + (lhs + F.generator d) := (neg_add_cancel_left _ _).symm
    _ = -lhs + lhs := by rw [heq]
    _ = 0 := neg_add_cancel _
  exact (F.generator_ne_zero d) hzero

example (dN eN rho lam share c : ℕ) :
    let vk := (share : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    let badZ := partialSign (⟨dN, eN⟩ : NoncePair (schnorrGroups.order d23)) rho lam share c + 1
    schnorrGroups.frostVerifyShareWord d23
      (schnorrGroups.frostCommitPair d23 dN eN) rho lam c
      (schnorrGroups.encode d23 vk) badZ.val.bits = false :=
  wrong_partial_rejected schnorrGroups d23 dN eN rho lam share c

/- ### Efficiency certificates (`@[fun_prop]`, `IsOraclePPTOn`) and completeness -/

example {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → schnorrGroups.Desc} {parties threshold width : α → ℕ}
    {pk : α → List Bool} {corrupt shares : α → List ℕ} {reqWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc schnorrGroups.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hreq : ComputableInPolyTime reqWord enc encBits) :
    IsOraclePPTOn enc encBits (fun a =>
      schnorrGroups.frostSignSession schnorrDecodableGroups.isElem (n a) (d a)
        (parties a) (threshold a) (width a) (pk a) (corrupt a) (shares a) (reqWord a)) :=
  schnorrGroups.isOraclePPTOn_frostSignSession
    schnorrDecodableGroups.computableInPolyTime_isElem schnorrDecodableGroups.isElem_eq_true_iff
    hn hd hp ht hw hpk hcorr hsh hreq

example {α : Type} {enc : α ↪ List Bool}
    {d : α → schnorrGroups.Desc} {parties threshold : α → ℕ}
    {quorum corrupt shares : α → List ℕ}
    {pk msg : α → List Bool} {cc : α → List (ℕ × FROSTCommitWord)}
    {hn : α → List (ℕ × ℕ × ℕ)} {rhoNats : α → List ℕ} {cNat dN eN : α → ℕ}
    (hd : ComputableInPolyTime d enc schnorrGroups.encDesc)
    (hp : ComputableInPolyTime parties enc encUnary)
    (ht : ComputableInPolyTime threshold enc encUnary)
    (hq : ComputableInPolyTime quorum enc (encList encNat))
    (hcorr : ComputableInPolyTime corrupt enc (encList encNat))
    (hsh : ComputableInPolyTime shares enc (encList encNat))
    (hpk : ComputableInPolyTime pk enc encBits) (hmsg : ComputableInPolyTime msg enc encBits)
    (hcc : ComputableInPolyTime cc enc encFROSTCommitMap)
    (hhn : ComputableInPolyTime hn enc (encList (encProd encNat (encProd encNat encNat))))
    (hrho : ComputableInPolyTime rhoNats enc (encList encNat))
    (hc : ComputableInPolyTime cNat enc encNat) (hdn : ComputableInPolyTime dN enc encNat)
    (hen : ComputableInPolyTime eN enc encNat) :
    ComputableInPolyTime (fun a => frostQuorumValid (parties a) (threshold a) (quorum a))
      enc encBool ∧
    ComputableInPolyTime (fun a => frostLagrangeWeight (schnorrGroups.order (d a)) (quorum a) 0)
      enc encNat ∧
    ComputableInPolyTime (fun a => schnorrGroups.frostCommitPair (d a) (dN a) (eN a))
      enc encFROSTCommitWord ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostBindPayload (d a) (pk a) 0 (msg a) (cc a)) enc encBits ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostSessionReplies (d a) (quorum a) (corrupt a) (shares a)
          (schnorrGroups.frostSessionCommitsB (d a) (quorum a) (corrupt a) (cc a) (hn a))
          (hn a) (rhoNats a) (cNat a)) enc (encList encFROSTShareReply) ∧
    ComputableInPolyTime (fun a =>
        schnorrGroups.frostCorruptCommitsValid schnorrDecodableGroups.isElem (d a) (corrupt a)
          (quorum a) (cc a)) enc encBool := by
  have helem := schnorrDecodableGroups.computableInPolyTime_isElem
  refine ⟨by polytime, by polytime, by polytime, by polytime, by polytime, by polytime⟩

private theorem d23_honest_completeness_nonvacuous (n width : ℕ) (msg : List Bool)
    (store : List (List Bool × BitString width)) :
    ∃ (pk : List Bool) (vks : List (List Bool)) (shares : List ℕ)
      (replies : List FROSTShareReply) (R : schnorrGroups.Carrier d23) (c : BitString width)
      (store' : List (List Bool × BitString width)),
      (pk, vks, shares) ∈ (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support ∧
      store'.lookup (schnorrGroups.frostSigPayload d23 (schnorrGroups.encode d23 R) pk msg) =
        some c ∧
      ProbOracleComp.runWith (frostLazyROM width)
          (schnorrGroups.frostVerifyWord d23 width pk msg
            (schnorrGroups.frostAggregateWord d23 (schnorrGroups.encode d23 R)
              (replies.map FROSTShareReply.response))) store' =
        PMF.pure (true, store') := by
  obtain ⟨⟨pk, vks, shares⟩, hkey⟩ :=
    (ProbComp.eval (schnorrGroups.frostKeyGen n d23 3 2)).support_nonempty
  obtain ⟨⟨repliesWord, store'⟩, hsig⟩ :=
    (ProbOracleComp.runWith (frostLazyROM width)
      (schnorrGroups.frostSignSession schnorrDecodableGroups.isElem n d23 3 2 width
        pk [] shares (encFROSTSignReq ⟨[0, 2], msg, []⟩)) store).support_nonempty
  obtain ⟨replies, R, c, -, hlook, -, hver⟩ :=
    schnorrGroups.frost_honest_completeness schnorrDecodableGroups.isElem_eq_true_iff
      n d23 3 2 width (by decide) (by decide : 3 < schnorrGroups.order d23)
      hkey (by decide : frostQuorumValid 3 2 [0, 2] = true) msg hsig
  exact ⟨pk, vks, shares, replies, R, c, store', hkey, hlook, hver⟩

end CslibFrontierTests.Crypto.FROSTScheme

end
