/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ChaumBlindRSA.Concrete
import CslibFrontier.Crypto.Protocols.BlindSchnorr.Concrete
import CslibFrontier.Crypto.Protocols.Threshold.DKGConcrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Algebra.Field.ZMod

/-!
# Checked concrete security tests for Chaum Blind RSA, Blind Schnorr, and Threshold DKG

Verifies concrete `{Resource, Within}` instantiations, `Game.IndistinguishableWithin.of_reduction`
composition, query-logged attack enforcement, and direct non-vacuity boundary refutations across:

1. `Cslib.Crypto.Protocols.ChaumBlindRSA`: valid-key `(ZMod 15)ˣ` (`e = 3, d = 3`) concrete
   blindness, non-coprime `(ZMod 7)ˣ` (`e = 2`) disjoint-image refutation (`ε < 1`),
   `2`-query homomorphic one-more unforgeability attack (`ε < 1`) via `verify_mul`, and rejection of
   an honest `2`-query adversary returning only `2` signatures.
2. `Cslib.Crypto.Protocols.BlindSchnorr`: prime-order `ZMod 7` concrete two-message and
   single-session blindness, plus non-vacuity refutations for `g = 0` (`ZMod 7`) and non-cyclic
   `Fintype.card G ≠ q` (`ZMod 7 × ZMod 7`).
3. `Cslib.Crypto.Protocols.Threshold.DKG`: 2-of-4 (`threshold = 1`) over `ZMod 5` concrete static
   (`Q = Finset.univ`) and complaint-disqualification `Π_sdkg` intermediate simulation, downstream
   `Game.IndistinguishableWithin.of_reduction` composition, direct empty-`Q` (`Q = ∅`, advantage
   `4 / 5`) refutation on `DKG.sdkgStaticRealExec`, and direct zero-generator (`g = 0`, advantage
   `1`) nonlinear-share refutation on `DKG.sdkgNonRushingDisqualRealExec`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteDkgBlindSig

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open scoped ENNReal NNReal

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Chaum Blind RSA concrete security and refutations -/

private def unit15Two : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩

private def unit15Seven : (ZMod 15)ˣ := ⟨7, 13, by decide, by decide⟩

private def unit7Three : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

private theorem zmod15_blindness_indistinguishableWithin {St : ℕ → Type*}
    (m₀ m₁ : ℕ → (ZMod 15)ˣ)
    (Within : ℕ → ℕ → ChaumBlindRSA.BlindnessAdversary St (fun _ => (ZMod 15)ˣ) → Prop) :
    Game.IndistinguishableWithin
      (ChaumBlindRSA.blindnessExp (fun _ => 3) m₀ m₁ false)
      (ChaumBlindRSA.blindnessExp (fun _ => 3) m₀ m₁ true)
      Within (fun _ _ => 0) :=
  ChaumBlindRSA.blindness_indistinguishableWithin (fun _ => 3) (fun _ => 3) m₀ m₁
    (fun _ => ChaumBlindRSA.validKey_zmodUnits_of_mul_primes (p := 3) (q := 5)
      (by decide) (by decide) (by decide) (by decide))
    Within

private theorem zmod7_badExp_not_blindDist_indistinguishableWithin :
    ¬ Game.IndistinguishableWithin
      (ChaumBlindRSA.blindDistExp (G := fun _ => (ZMod 7)ˣ) (fun _ => 2) (fun _ => 1))
      (ChaumBlindRSA.blindDistExp (G := fun _ => (ZMod 7)ˣ) (fun _ => 2) (fun _ => unit7Three))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (ChaumBlindRSA.blindImageDist (G := fun _ => (ZMod 7)ˣ) (fun _ => 2) (fun _ => unit7Three))
    trivial ?_
  rw [ChaumBlindRSA.advantage_blindDist_eq_one_of_disjoint
    (G := fun _ => (ZMod 7)ˣ) (fun _ => 2) (fun _ => 1) (fun _ => unit7Three) 0 (by decide)]
  norm_num

private theorem zmod15_homomorphic_oneMore_withinQueries :
    Game.WithinQueries 0 2 (ChaumBlindRSA.homomorphicOneMoreAdversary unit15Two unit15Seven) :=
  ChaumBlindRSA.withinQueries_homomorphicOneMoreAdversary unit15Two unit15Seven le_rfl

private theorem zmod15_homomorphic_oneMore_succProbability :
    Game.succProbability
      (ChaumBlindRSA.oneMoreGame (G := (ZMod 15)ˣ) 3 3
        (ChaumBlindRSA.homomorphicOneMoreAdversary unit15Two unit15Seven) 0) = 1 :=
  ChaumBlindRSA.succProbability_oneMoreGame_homomorphic_eq_one
    (ChaumBlindRSA.validKey_zmodUnits_of_mul_primes (p := 3) (q := 5)
      (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) 0

private theorem zmod15_homomorphic_oneMore_refutation :
    ¬ Game.SuccWithin (ChaumBlindRSA.oneMoreGame (G := (ZMod 15)ˣ) 3 3)
      Game.WithinQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hkey : ChaumBlindRSA.ValidKey (G := (ZMod 15)ˣ) 3 3 :=
    ChaumBlindRSA.validKey_zmodUnits_of_mul_primes (p := 3) (q := 5)
      (by decide) (by decide) (by decide) (by decide)
  exact ChaumBlindRSA.not_oneMore_succWithin_of_two_queries hkey (m₁ := unit15Two)
    (m₂ := unit15Seven) (by decide) (by decide) (by decide) 0 2 le_rfl (by norm_num)

private def echoTwoAdversary {G : Type} (m₁ m₂ : G) :
    ℕ → List Bool → Cslib.ProbOracleComp (ChaumBlindRSA.oneMoreSpec G)
      (List (ChaumBlindRSA.SignedMessage G)) :=
  fun _ _ => do
    let s₁ ← Cslib.ProbOracleComp.query (spec := ChaumBlindRSA.oneMoreSpec G) m₁
    let s₂ ← Cslib.ProbOracleComp.query (spec := ChaumBlindRSA.oneMoreSpec G) m₂
    pure [⟨m₁, s₁⟩, ⟨m₂, s₂⟩]

private theorem zmod15_echoTwo_oneMore_rejected :
    Game.succProbability
      (ChaumBlindRSA.oneMoreGame (G := (ZMod 15)ˣ) 3 3
        (echoTwoAdversary unit15Two unit15Seven) 0) = 0 := by
  have hgame :
      ChaumBlindRSA.oneMoreGame (G := (ZMod 15)ˣ) 3 3
        (echoTwoAdversary unit15Two unit15Seven) 0 = PMF.pure false := by
    simp only [ChaumBlindRSA.oneMoreGame, echoTwoAdversary, Cslib.ProbOracleComp.runLog,
      Cslib.ProbOracleComp.runState_bind, Cslib.ProbOracleComp.runState_query,
      Cslib.ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure, map_pure]
    simp [StateT.run, ChaumBlindRSA.oneMoreAccept]
  simp [Game.succProbability, hgame]

/-! ### 2. Blind Schnorr concrete security and refutations -/

private theorem zmod7_blindSchnorr_indistinguishableWithin {St₁ St₂ : ℕ → Type} {M : ℕ → Type*}
    (H : ∀ n, ZMod 7 → M n → ZMod 7) (pk R : ℕ → ZMod 7) (m₀ m₁ : ∀ n, M n)
    (Within : ℕ → ℕ → BlindSchnorr.BlindnessAdversary St₁ St₂ (fun _ => ZMod 7) (fun _ => 7) →
      Prop)
    (WithinD : ℕ → ℕ → (ℕ → ZMod 7 → PMF Bool) → Prop) :
    Game.IndistinguishableWithin
        (BlindSchnorr.blindnessExp (fun _ => (1 : ZMod 7)) H pk m₀ m₁ false)
        (BlindSchnorr.blindnessExp (fun _ => (1 : ZMod 7)) H pk m₀ m₁ true)
        Within (fun _ _ => 0) ∧
      Game.IndistinguishableWithin
        (BlindSchnorr.blindChallengeExp (fun _ => (1 : ZMod 7)) H pk R m₀)
        (BlindSchnorr.blindChallengeExp (fun _ => (1 : ZMod 7)) H pk R m₁)
        WithinD (fun _ _ => 0) :=
  ⟨BlindSchnorr.blindness_indistinguishableWithin (fun _ => (1 : ZMod 7))
      (fun _ => by decide) (fun _ => ZMod.card 7) H pk m₀ m₁ Within,
    BlindSchnorr.blindChallenge_indistinguishableWithin (fun _ => (1 : ZMod 7))
      (fun _ => by decide) (fun _ => ZMod.card 7) H pk R m₀ m₁ WithinD⟩

private theorem zmod7_degenerate_g0_not_indistinguishableWithin :
    ¬ Game.IndistinguishableWithin
      (BlindSchnorr.blindnessExp (St₁ := fun _ => Unit) (St₂ := fun _ => Unit)
        (M := fun _ => Fin 2) (fun _ => (0 : ZMod 7))
        (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.id (ZMod 7)) (1 : Fin 2))
        (fun _ => (1 : ZMod 7)) (fun _ => 0) (fun _ => 1) false)
      (BlindSchnorr.blindnessExp (St₁ := fun _ => Unit) (St₂ := fun _ => Unit)
        (M := fun _ => Fin 2) (fun _ => (0 : ZMod 7))
        (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.id (ZMod 7)) (1 : Fin 2))
        (fun _ => (1 : ZMod 7)) (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (BlindSchnorr.challengeBitAdversary (fun _ => ZMod 7) (fun _ => 7)) trivial ?_
  rw [BlindSchnorr.advantage_blindness_eq_one_of_proj
    (fun _ => (0 : ZMod 7)) (fun _ => (1 : ZMod 7))
    (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.id (ZMod 7)) (1 : Fin 2))
    (fun _ => 0) (fun _ => 1) 0 (AddMonoidHom.id (ZMod 7)) rfl
    (by decide) (by decide) rfl rfl]
  norm_num

private theorem zmod7_prod_noncyclic_not_indistinguishableWithin :
    ¬ Game.IndistinguishableWithin
      (BlindSchnorr.blindnessExp (St₁ := fun _ => Unit) (St₂ := fun _ => Unit)
        (G := fun _ => ZMod 7 × ZMod 7) (M := fun _ => Fin 2)
        (fun _ => (1, 0))
        (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.snd (ZMod 7) (ZMod 7)) (1 : Fin 2))
        (fun _ => (0, 1)) (fun _ => 0) (fun _ => 1) false)
      (BlindSchnorr.blindnessExp (St₁ := fun _ => Unit) (St₂ := fun _ => Unit)
        (G := fun _ => ZMod 7 × ZMod 7) (M := fun _ => Fin 2)
        (fun _ => (1, 0))
        (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.snd (ZMod 7) (ZMod 7)) (1 : Fin 2))
        (fun _ => (0, 1)) (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (BlindSchnorr.challengeBitAdversary (fun _ => ZMod 7 × ZMod 7) (fun _ => 7)) trivial ?_
  rw [BlindSchnorr.advantage_blindness_eq_one_of_proj
    (fun _ => ((1, 0) : ZMod 7 × ZMod 7)) (fun _ => ((0, 1) : ZMod 7 × ZMod 7))
    (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.snd (ZMod 7) (ZMod 7)) (1 : Fin 2))
    (fun _ => 0) (fun _ => 1) 0 (AddMonoidHom.snd (ZMod 7) (ZMod 7)) rfl
    (by decide) (by decide) rfl rfl]
  norm_num

/-! ### 3. Threshold DKG concrete security, composition, and direct refutations -/

private def mkParams1 (F Party : Type*) [Field F] [Fintype Party]
    (hcard : 1 < Fintype.card Party) (point : Party → F) (hnz : ∀ i, point i ≠ 0)
    (hinj : Function.Injective point) : Params F Party where
  threshold := 1
  threshold_lt_card := hcard
  point := point
  point_nonzero := hnz
  point_injective := hinj

private def params4Mod5 :=
  mkParams1 (ZMod 5) (Fin 4) (by decide) (fun i => ((i.val + 1 : ℕ) : ZMod 5))
    (by decide) (by decide)

private theorem sdkg_zmod5_static_indistinguishableWithin
    (corruptCoins : ℕ → {j : Fin 4 // j ∈ Finset.univ ∩ ({0} : Finset (Fin 4))} →
      DKG.DealerCoins params4Mod5)
    (Within : ℕ → ℕ →
      (ℕ → DKG.Distinguisher (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
        (DKG.SDKGView params4Mod5 (ZMod 5) Finset.univ ({0} : Finset (Fin 4)))
        ({0} : Finset (Fin 4))) → Prop) :
    Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => DKG.sdkgStaticRealExec params4Mod5
        (1 : ZMod 5) (2 : ZMod 5) Finset.univ)
        (fun _ => ({0} : Finset (Fin 4))) corruptCoins)
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4)))
        (fun n => DKG.sdkgStaticSimulator params4Mod5
          (1 : ZMod 5) (2 : ZMod 5) Finset.univ (1 : Fin 4) ({1} : Finset (Fin 4))
          (corruptCoins n)))
      Within (fun _ _ => 0) :=
  DKG.sdkgStatic_indistinguishableWithin (fun _ => params4Mod5)
    (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    (fun _ => Finset.univ) (fun _ => ({0} : Finset (Fin 4))) (fun _ => ({1} : Finset (Fin 4)))
    (fun _ => (1 : Fin 4)) (fun _ => Finset.mem_univ _) (fun _ => by decide)
    (fun _ => by decide) corruptCoins Within

private theorem sdkg_zmod5_disqual_indistinguishableWithin
    (corruptMsgs : ℕ → {j : Fin 4 // j ∈ ({0} : Finset (Fin 4))} →
      DKG.DealerMessages params4Mod5 (ZMod 5))
    (WithinDist : ℕ → ℕ →
      (ℕ → DKG.Distinguisher (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
        (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
        ({0} : Finset (Fin 4))) → Prop) :
    Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => DKG.sdkgNonRushingDisqualRealExec params4Mod5
        (1 : ZMod 5) (2 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) corruptMsgs)
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4)))
        (fun n => DKG.sdkgNonRushingDisqualSimulator params4Mod5
          (1 : ZMod 5) (2 : ZMod 5) (1 : Fin 4) (corruptMsgs n)))
      WithinDist (fun _ _ => 0) :=
  DKG.sdkgNonRushingDisqual_indistinguishableWithin (fun _ => params4Mod5)
    (fun _ => (1 : ZMod 5)) (fun _ => by decide) (fun _ => (2 : ZMod 5))
    (fun _ => ({0} : Finset (Fin 4))) (fun _ => by rw [authorized]; decide)
    (fun _ => (1 : Fin 4)) (fun _ => by decide) corruptMsgs WithinDist

private theorem sdkg_zmod5_post_reduction
    (corruptMsgs : {j : Fin 4 // j ∈ ({0} : Finset (Fin 4))} →
      DKG.DealerMessages params4Mod5 (ZMod 5))
    {TargetAdversary TargetResource : Type*}
    (post : TargetAdversary → ℕ →
      DKG.JointOutcome (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
        (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
        ({0} : Finset (Fin 4)) → PMF Bool)
    (TargetWithin : ℕ → TargetResource → TargetAdversary → Prop) :
    Game.IndistinguishableWithin
      (fun A n => (DKG.sdkgNonRushingDisqualRealExec params4Mod5 (1 : ZMod 5) (2 : ZMod 5)
        ({0} : Finset (Fin 4)) corruptMsgs).bind (post A n))
      (fun A n => (DKG.idealExecution (DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
        ({0} : Finset (Fin 4))
        (DKG.sdkgNonRushingDisqualSimulator params4Mod5 (1 : ZMod 5) (2 : ZMod 5) (1 : Fin 4)
          corruptMsgs)).bind (post A n))
      TargetWithin (fun _ _ => 0) := by
  have hsim := sdkg_zmod5_disqual_indistinguishableWithin (fun _ => corruptMsgs)
    (fun _ (_ : ℕ) _ => True)
  simpa using Game.IndistinguishableWithin.of_reduction hsim post (fun _ _ => 0)
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ _ => trivial) (fun n _ A _ => le_of_eq (by
      simp [DKG.dkgRealGameFam, DKG.dkgIdealGameFam, DKG.realGame, DKG.idealGame]))

section DkgDirectRefutations

open DKG

private noncomputable def pkZeroDistinguisher
    {Party G F : Type*} {View : Finset Party → Type*} [Zero G]
    (C : Finset Party) (iStar : {i : Party // i ∉ C}) :
    Distinguisher Party G (Party → G) F (View C) C :=
  fun outcome =>
    open scoped Classical in
    PMF.pure (decide ((outcome.honest iStar).pk = 0))

private theorem emptyQStatic_ideal_pkZero_true
    {F Party G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (params : ∀ n, Params (F n) (Party n)) (g : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (iStar : ∀ n, {i : Party n // i ∉ C n})
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGView (params n) (G n) ∅ (C n)) (C n))
    (n₀ : ℕ) (hg : g n₀ ≠ 0) :
    (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀) true =
      (Fintype.card (F n₀) : ℝ≥0∞)⁻¹ := by
  classical
  have hdist : ∀ (v : SDKGView (params n₀) (G n₀) ∅ (C n₀))
      (ko : KeyGenOutput (Party n₀) (G n₀) (Party n₀ → G n₀) (F n₀)),
      pkZeroDistinguisher (View := SDKGView (params n₀) (G n₀) ∅)
          (C n₀) (iStar n₀) ⟨v, ko.honestOutputs (C n₀)⟩ =
        PMF.pure (decide (ko.pk = 0)) := by
    intro v ko
    by_cases h : ko.pk = 0 <;> simp [pkZeroDistinguisher, KeyGenOutput.honestOutputs, h]
  have h1 : dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
      (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀ =
      (PMF.uniformOfFintype (F n₀ × Randomness (params n₀))).bind fun p =>
        PMF.pure (decide (p.fst • g n₀ = 0)) := by
    simp only [dkgIdealGameFam, idealGame, idealExecution, dlKeyGen, dlKeyGenOf]
    rw [PMF.bind_bind, PMF.bind_map]
    congr 1
    funext a
    dsimp only [Function.comp_def]
    rw [PMF.bind_map]
    let ko : KeyGenOutput (Party n₀) (G n₀) (Party n₀ → G n₀) (F n₀) :=
      { pk := a.fst • g n₀
        vk := fun i => share (params n₀) a.snd a.fst i • g n₀
        sk := share (params n₀) a.snd a.fst }
    have hinner :
        (pkZeroDistinguisher (View := SDKGView (params n₀) (G n₀) ∅) (C n₀) (iStar n₀) ∘
          fun v =>
          ({ view := v, honest := ko.honestOutputs (C n₀) } :
            JointOutcome (Party n₀) (G n₀) (Party n₀ → G n₀) (F n₀)
              (SDKGView (params n₀) (G n₀) ∅ (C n₀)) (C n₀))) =
          fun _ => PMF.pure (decide (a.fst • g n₀ = 0)) :=
      funext fun v => hdist v ko
    rw [hinner, PMF.bind_const]
  have hmap : (PMF.uniformOfFintype (F n₀ × Randomness (params n₀))).bind
      (fun p => PMF.pure (decide (p.fst • g n₀ = 0))) =
      ((PMF.uniformOfFintype (F n₀ × Randomness (params n₀))).map Prod.fst).map
        (fun s : F n₀ => decide (s = 0)) := by
    rw [PMF.map_comp, ← _root_.PMF.bind_pure_comp]
    simp only [Function.comp_def, smul_eq_zero, hg, or_false]
  rw [h1, hmap, Cslib.Probability.PMF.uniformOfFintype_prod_map_fst, PMF.map_apply]
  simp [PMF.uniformOfFintype_apply, eq_comm (a := true)]

private theorem advantage_sdkgStatic_emptyQ
    {F Party G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, DecidableEq (Party n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (params : ∀ n, Params (F n) (Party n)) (g h : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (iStar : ∀ n, {i : Party n // i ∉ C n})
    (corruptCoins : ∀ n, {j : Party n // j ∈ (∅ : Finset (Party n)) ∩ C n} →
      DealerCoins (params n))
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGView (params n) (G n) ∅ (C n)) (C n))
    (n₀ : ℕ) (hg : g n₀ ≠ 0) :
    Game.advantage
      (dkgRealGameFam (fun n => sdkgStaticRealExec (params n) (g n) (h n) ∅) C corruptCoins
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀) =
      1 - (Fintype.card (F n₀) : ℝ≥0)⁻¹ := by
  classical
  have hreal :
      dkgRealGameFam (fun n => sdkgStaticRealExec (params n) (g n) (h n) ∅) C corruptCoins
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀ = PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun outcome hout => ?_
    have hpk := sdkgStaticRealExec_empty_honest_pk (params n₀) (g n₀) (h n₀) (C n₀)
      (corruptCoins n₀) hout (iStar n₀)
    simp [pkZeroDistinguisher, hpk]
  have hideal_true := emptyQStatic_ideal_pkZero_true params g C iStar sim n₀ hg
  refine NNReal.coe_injective ?_
  rw [hreal, Game.coe_advantage_pure_true_left, hideal_true,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, NNReal.coe_sub, NNReal.coe_one, NNReal.coe_inv,
    NNReal.coe_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)

private noncomputable def collinearSkewDistinguisher
    {F Party G : Type*} {View : Finset Party → Type*} [Field F] [Fintype Party] [DecidableEq F]
    (params : Params F Party) (C : Finset Party) (p₁ p₂ p₃ : {p : Party // p ∉ C}) :
    Distinguisher Party G (Party → G) F (View C) C :=
  fun outcome =>
    let x₁ := params.point p₁.val
    let x₂ := params.point p₂.val
    let x₃ := params.point p₃.val
    PMF.pure (decide ((x₂ - x₃) * (outcome.honest p₁).sk + (x₃ - x₁) * (outcome.honest p₂).sk +
      (x₁ - x₂) * (outcome.honest p₃).sk ≠ 0))

private def zeroGenSkewMsg {F Party G : Type*} [Field F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] (params : Params F Party) (p₃ : Party) : DealerMessages params G where
  broadcast := ⟨0, 0⟩
  secretShare i := if i = p₃ then 1 else 0
  blindShare _ := 0

private theorem zeroGenSkewMsg_accepted {F Party G : Type*} [Field F] [Fintype Party]
    [DecidableEq Party] [AddCommGroup G] [Module F G]
    (params : Params F Party) (h : G) (p₃ i : Party) :
    (zeroGenSkewMsg params p₃).Accepted params 0 h i := by
  simp only [DealerMessages.Accepted, zeroGenSkewMsg, Pedersen.verifyShare,
    Feldman.verifyShare, Feldman.evalCommit, Pi.zero_apply, smul_zero, zero_smul, add_zero,
    Finset.sum_const_zero, and_self]

private theorem share_collinear_zero {F Party : Type*} [Field F] [Fintype Party]
    (params : Params F Party) (ht : params.threshold = 1)
    (r : Randomness params) (s : F) (p₁ p₂ p₃ : Party) :
    (params.point p₂ - params.point p₃) * share params r s p₁ +
      (params.point p₃ - params.point p₁) * share params r s p₂ +
      (params.point p₁ - params.point p₂) * share params r s p₃ = 0 := by
  let f : Polynomial F := ((Polynomial.degreeLTEquiv F params.threshold).symm r).val
  have hdeg : f.degree ≤ 0 := by
    have hm : f.degree < ↑params.threshold :=
      Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F params.threshold).symm r).property
    rw [ht] at hm
    cases hd : f.degree with
    | bot => exact bot_le
    | coe d =>
      have hlt : d < 1 := WithBot.coe_lt_coe.mp (by simpa [hd] using hm)
      simp [Nat.lt_one_iff.mp hlt]
  have hval : ∀ p : Party, share params r s p = s + f.coeff 0 * params.point p := by
    intro p
    simp only [share, Polynomial.sharingPolynomial, Polynomial.tailPolynomial,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    change s + params.point p * f.eval (params.point p) = s + f.coeff 0 * params.point p
    conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero hdeg]
    rw [Polynomial.eval_C, mul_comm]
  rw [hval p₁, hval p₂, hval p₃]
  ring

private theorem sdkgNonRushingDisqual_ideal_collinear_false
    {F Party G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (g : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (p₁ p₂ p₃ : ∀ n, {p : Party n // p ∉ C n})
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGNonRushingDisqualFullView (params n) (G n) (C n)) (C n))
    (n₀ : ℕ) (ht : (params n₀).threshold = 1) :
    dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀ =
      PMF.pure false := by
  simp only [dkgIdealGameFam, idealGame, idealExecution, dlKeyGen, dlKeyGenOf,
    KeyGenOutput.honestOutputs, collinearSkewDistinguisher, pmf_norm]
  have hzero : ∀ pair : F n₀ × Randomness (params n₀),
      ((params n₀).point (p₂ n₀).val - (params n₀).point (p₃ n₀).val) *
          share (params n₀) pair.snd pair.fst (p₁ n₀).val +
        ((params n₀).point (p₃ n₀).val - (params n₀).point (p₁ n₀).val) *
          share (params n₀) pair.snd pair.fst (p₂ n₀).val +
        ((params n₀).point (p₁ n₀).val - (params n₀).point (p₂ n₀).val) *
          share (params n₀) pair.snd pair.fst (p₃ n₀).val = 0 := fun pair =>
    share_collinear_zero (params n₀) ht pair.snd pair.fst _ _ _
  simp_rw [hzero, ne_self_iff_false, decide_false, PMF.bind_const]

private theorem sdkgNonRushingDisqual_g_zero_skew_ne_zero
    {F Party G : Type*} [Field F] [Fintype Party] [AddCommGroup G] [Module F G]
    [DecidableEq Party]
    (params : Params F Party) (h : G) (j₀ : Party) (C : Finset Party) (hC : C = {j₀})
    (ht : params.threshold = 1) (p₁ p₂ p₃ : {p : Party // p ∉ C})
    (hp₁₂ : p₁ ≠ p₂) (hp₁₃ : p₁ ≠ p₃) (hp₂₃ : p₂ ≠ p₃)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G)
    (hmsg : corruptMsgs ⟨j₀, by simp [hC]⟩ = zeroGenSkewMsg params p₃.val)
    (honestCoins : {j : Party // j ∉ C} → DealerCoins params) :
    let msgs : Party → DealerMessages params G := fun j =>
      if hj : j ∈ C then corruptMsgs ⟨j, hj⟩ else (honestCoins ⟨j, hj⟩).messages params 0 h
    (params.point p₂.val - params.point p₃.val) *
        (∑ j ∈ qualified params 0 h C msgs, (msgs j).secretShare p₁.val) +
      (params.point p₃.val - params.point p₁.val) *
        (∑ j ∈ qualified params 0 h C msgs, (msgs j).secretShare p₂.val) +
      (params.point p₁.val - params.point p₂.val) *
        (∑ j ∈ qualified params 0 h C msgs, (msgs j).secretShare p₃.val) ≠ 0 := by
  intro msgs
  let Q := qualified params 0 h C msgs
  have hj₀Q : j₀ ∈ Q := by
    simp only [Q, qualified, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i _
    have hj0C : j₀ ∈ C := by simp [hC]
    simp [msgs, hj0C, hmsg, zeroGenSkewMsg_accepted]
  have hterm : ∀ j ∈ Q,
      (params.point p₂.val - params.point p₃.val) * (msgs j).secretShare p₁.val +
        (params.point p₃.val - params.point p₁.val) * (msgs j).secretShare p₂.val +
        (params.point p₁.val - params.point p₂.val) * (msgs j).secretShare p₃.val =
        if j = j₀ then params.point p₁.val - params.point p₂.val else 0 := by
    intro j _
    by_cases hj : j = j₀
    · subst hj
      have hjC : j ∈ C := by simp [hC]
      have h13 : p₁.val ≠ p₃.val := fun h' => hp₁₃ (Subtype.ext h')
      have h23 : p₂.val ≠ p₃.val := fun h' => hp₂₃ (Subtype.ext h')
      simp [msgs, hjC, hmsg, zeroGenSkewMsg, h13, h23]
    · have hjC : j ∉ C := by simp [hC, hj]
      simp only [msgs, hjC, ↓reduceDIte, DealerCoins.messages, hj, ↓reduceIte]
      exact share_collinear_zero params ht _ _ _ _ _
  have hsum :
      (params.point p₂.val - params.point p₃.val) * (∑ j ∈ Q, (msgs j).secretShare p₁.val) +
        (params.point p₃.val - params.point p₁.val) * (∑ j ∈ Q, (msgs j).secretShare p₂.val) +
        (params.point p₁.val - params.point p₂.val) * (∑ j ∈ Q, (msgs j).secretShare p₃.val) =
        params.point p₁.val - params.point p₂.val := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Q j₀]
    simp [hj₀Q]
  rw [hsum]
  intro hzero
  exact hp₁₂ (Subtype.ext (params.point_injective (sub_eq_zero.mp hzero)))

private theorem advantage_sdkgNonRushingDisqual_g_zero_eq_one
    {F Party G : ℕ → Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (g h : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (p₁ p₂ p₃ : ∀ n, {p : Party n // p ∉ C n})
    (corruptMsgs : ∀ n, {j : Party n // j ∈ C n} → DealerMessages (params n) (G n))
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGNonRushingDisqualFullView (params n) (G n) (C n)) (C n))
    (n₀ : ℕ) (ht : (params n₀).threshold = 1) (hg : g n₀ = 0)
    (j₀ : Party n₀) (hC : C n₀ = {j₀})
    (hmsg : corruptMsgs n₀ ⟨j₀, by simp [hC]⟩ = zeroGenSkewMsg (params n₀) (p₃ n₀).val)
    (hp₁₂ : p₁ n₀ ≠ p₂ n₀) (hp₁₃ : p₁ n₀ ≠ p₃ n₀) (hp₂₃ : p₂ n₀ ≠ p₃ n₀) :
    Game.advantage
      (dkgRealGameFam (fun n => sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) C
        corruptMsgs
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀) = 1 := by
  classical
  have hideal := sdkgNonRushingDisqual_ideal_collinear_false params g C p₁ p₂ p₃ sim n₀ ht
  have hreal :
      dkgRealGameFam (fun n => sdkgNonRushingDisqualRealExec (params n) (g n) (h n)) C
        corruptMsgs
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀ =
        PMF.pure true := by
    refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun outcome hout => ?_
    obtain ⟨honestCoins, hsk⟩ := mem_support_sdkgNonRushingDisqualRealExec
      (params n₀) (g n₀) (h n₀) (C n₀) (corruptMsgs n₀) hout
    have hne := sdkgNonRushingDisqual_g_zero_skew_ne_zero (params n₀) (h n₀) j₀
      (C n₀) hC ht (p₁ n₀) (p₂ n₀) (p₃ n₀) hp₁₂ hp₁₃ hp₂₃ (corruptMsgs n₀) hmsg honestCoins
    rw [hg] at hsk
    simp [collinearSkewDistinguisher, hsk, hne]
  rw [hreal, hideal, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply]
  simp

private theorem sdkgStatic_emptyQ_zmod5_not_indistinguishableWithin
    (corruptCoins : ℕ → {j : Fin 4 // j ∈ (∅ : Finset (Fin 4)) ∩ {0}} →
      DKG.DealerCoins params4Mod5)
    (sim : ℕ → DKG.Simulator (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
      (DKG.SDKGView params4Mod5 (ZMod 5) ∅ ({0} : Finset (Fin 4))) ({0} : Finset (Fin 4))) :
    ¬ Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => DKG.sdkgStaticRealExec params4Mod5 (1 : ZMod 5) (2 : ZMod 5) ∅)
        (fun _ => ({0} : Finset (Fin 4))) corruptCoins)
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) sim)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (3 : ℝ≥0) / 5) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => pkZeroDistinguisher ({0} : Finset (Fin 4)) ⟨1, by decide⟩) trivial ?_
  rw [advantage_sdkgStatic_emptyQ (fun _ => params4Mod5) (fun _ => (1 : ZMod 5))
    (fun _ => (2 : ZMod 5)) (fun _ => ({0} : Finset (Fin 4)))
    (fun _ => ⟨1, by decide⟩) corruptCoins sim 0 (by decide), ZMod.card 5]
  refine NNReal.coe_lt_coe.mp ?_
  rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  push_cast
  norm_num

private theorem sdkgNonRushingDisqual_g0_zmod5_not_indistinguishableWithin
    (sim : ℕ → DKG.Simulator (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
      (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
      ({0} : Finset (Fin 4))) :
    ¬ Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => DKG.sdkgNonRushingDisqualRealExec params4Mod5
        (0 : ZMod 5) (2 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) (fun _ _ => zeroGenSkewMsg params4Mod5 (3 : Fin 4)))
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (0 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) sim)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine Game.IndistinguishableWithin.not_of_lt 0 0
    (fun _ => collinearSkewDistinguisher params4Mod5 ({0} : Finset (Fin 4))
      ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) trivial ?_
  rw [advantage_sdkgNonRushingDisqual_g_zero_eq_one (fun _ => params4Mod5)
    (fun _ => (0 : ZMod 5)) (fun _ => (2 : ZMod 5)) (fun _ => ({0} : Finset (Fin 4)))
    (fun _ => ⟨1, by decide⟩) (fun _ => ⟨2, by decide⟩) (fun _ => ⟨3, by decide⟩)
    (fun _ _ => zeroGenSkewMsg params4Mod5 (3 : Fin 4)) sim 0 rfl rfl (0 : Fin 4) rfl rfl
    (by decide) (by decide) (by decide)]
  norm_num

end DkgDirectRefutations

end CslibFrontierTests.Crypto.ConcreteDkgBlindSig
