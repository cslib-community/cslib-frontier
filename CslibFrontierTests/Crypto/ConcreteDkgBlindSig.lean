/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.ChaumBlindRSA.Concrete
public import CslibFrontier.Crypto.Protocols.BlindSchnorr.Concrete
public import CslibFrontier.Crypto.Protocols.Threshold.DKGConcrete
import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Checked concrete security tests for Chaum Blind RSA, Blind Schnorr, and Threshold DKG

Verifies concrete `{Resource, Within}` instantiations, conditional reduction transfers, and
non-vacuity boundary refutations across:

1. `Cslib.Crypto.Protocols.ChaumBlindRSA`: valid-key `(ZMod 15)ˣ` (`e = 3, d = 3`) concrete
   blindness, non-coprime `(ZMod 7)ˣ` (`e = 2`) disjoint-image refutation (`ε < 1`), and
   `2`-query homomorphic one-more unforgeability refutation (`ε < 1`) via `verify_mul`.
2. `Cslib.Crypto.Protocols.BlindSchnorr`: prime-order `ZMod 7` concrete two-message and
   single-session blindness, plus non-vacuity refutations for `g = 0` (`ZMod 7`) and non-cyclic
   `Fintype.card G ≠ q` (`ZMod 7 × ZMod 7`).
3. `Cslib.Crypto.Protocols.Threshold.DKG`: 2-of-4 (`threshold = 1`) over `ZMod 5` concrete static
   and complaint-disqualification `Π_sdkg` simulation and agreement, downstream post-DKG
   `_of_reduction_le` composition, empty-`Q` (`Q = ∅`, advantage `4 / 5`) refutation, and
   zero-generator (`g = 0`, advantage `1`) nonlinear-share refutation.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteDkgBlindSig

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Probability
open scoped ENNReal NNReal

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Chaum Blind RSA concrete security and refutations -/

/-- The unit `2` in `(ZMod 15)ˣ`. -/
@[expose] def unit15Two : (ZMod 15)ˣ := ⟨2, 8, by decide, by decide⟩

/-- The unit `7` in `(ZMod 15)ˣ`. -/
@[expose] def unit15Seven : (ZMod 15)ˣ := ⟨7, 13, by decide, by decide⟩

/-- The unit `3` in `(ZMod 7)ˣ`. -/
@[expose] def unit7Three : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩

/-- Concrete two-message blindness on `(ZMod 15)ˣ` with valid key `(e = 3, d = 3)`. -/
theorem zmod15_blindness_indistinguishableWithin {St : ℕ → Type*}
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

/-- Non-coprime exponent `e = 2` on `(ZMod 7)ˣ`: `1` blinds only to quadratic residues while `3`
blinds only to non-residues, refuting `Game.IndistinguishableWithin` for any `ε < 1`. -/
theorem zmod7_badExp_not_blindDist_indistinguishableWithin :
    ¬ Game.IndistinguishableWithin
      (ChaumBlindRSA.blindDistExp (G := fun _ => (ZMod 7)ˣ) (fun _ => 2) (fun _ => 1))
      (ChaumBlindRSA.blindDistExp (G := fun _ => (ZMod 7)ˣ) (fun _ => 2) (fun _ => unit7Three))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) := by
  refine ChaumBlindRSA.not_blindDist_indistinguishableWithin_of_disjoint
    (G := fun _ => (ZMod 7)ˣ) (fun _ => 2) (fun _ => 1) (fun _ => unit7Three)
    0 0 trivial (by norm_num) ?_
  decide

/-- Textbook unhashed Chaum blind RSA on `(ZMod 15)ˣ` fails `2`-query one-more unforgeability
with probability `1` (`ε = 1 / 2 < 1` refuted). -/
theorem zmod15_homomorphic_oneMore_refutation :
    ¬ Game.SuccWithin (ChaumBlindRSA.oneMoreGame (G := (ZMod 15)ˣ) 3 3)
      Game.WithinQueries (fun _ _ => (1 : ℝ≥0) / 2) := by
  have hkey : ChaumBlindRSA.ValidKey (G := (ZMod 15)ˣ) 3 3 :=
    ChaumBlindRSA.validKey_zmodUnits_of_mul_primes (p := 3) (q := 5)
      (by decide) (by decide) (by decide) (by decide)
  exact ChaumBlindRSA.not_oneMore_succWithin_of_two_queries hkey (m₁ := unit15Two)
    (m₂ := unit15Seven) (by decide) (by decide) (by decide) 0 2 le_rfl (by norm_num)

/-! ### 2. Blind Schnorr concrete security and refutations -/

/-- Concrete parallel two-message blindness and joint/challenge uniformity over `ZMod 7`. -/
theorem zmod7_blindSchnorr_indistinguishableWithin {St₁ St₂ : ℕ → Type} {M : ℕ → Type*}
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

/-- Non-vacuity refutation of `g ≠ 0`: on `ZMod 7` with `g = 0, pk = 1`, `cancelChallengeHash id 1`
breaks two-message blindness with advantage `1`. -/
theorem zmod7_degenerate_g0_not_indistinguishableWithin :
    ¬ Game.IndistinguishableWithin
      (BlindSchnorr.blindnessExp (St₁ := fun _ => Unit) (St₂ := fun _ => Unit)
        (M := fun _ => Fin 2) (fun _ => (0 : ZMod 7))
        (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.id (ZMod 7)) (1 : Fin 2))
        (fun _ => (1 : ZMod 7)) (fun _ => 0) (fun _ => 1) false)
      (BlindSchnorr.blindnessExp (St₁ := fun _ => Unit) (St₂ := fun _ => Unit)
        (M := fun _ => Fin 2) (fun _ => (0 : ZMod 7))
        (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.id (ZMod 7)) (1 : Fin 2))
        (fun _ => (1 : ZMod 7)) (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) :=
  BlindSchnorr.not_blindness_indistinguishableWithin_of_proj
    (fun _ => (0 : ZMod 7)) (fun _ => (1 : ZMod 7))
    (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.id (ZMod 7)) (1 : Fin 2))
    (fun _ => 0) (fun _ => 1) 0 0 (AddMonoidHom.id (ZMod 7)) rfl
    (by decide) (by decide) (fun _ => by simp) (fun _ => by simp) trivial (by norm_num)

/-- Non-vacuity refutation of `Fintype.card G = q`: on `G = ZMod 7 × ZMod 7` (`|G| = 49 ≠ 7`)
with `g = (1, 0), pk = (0, 1)`, `cancelChallengeHash Prod.snd 1` breaks blindness with advantage
`1`. -/
theorem zmod7_prod_noncyclic_not_indistinguishableWithin :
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
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) :=
  BlindSchnorr.not_blindness_indistinguishableWithin_of_proj
    (fun _ => ((1, 0) : ZMod 7 × ZMod 7)) (fun _ => ((0, 1) : ZMod 7 × ZMod 7))
    (fun _ => BlindSchnorr.cancelChallengeHash (AddMonoidHom.snd (ZMod 7) (ZMod 7)) (1 : Fin 2))
    (fun _ => 0) (fun _ => 1) 0 0 (AddMonoidHom.snd (ZMod 7) (ZMod 7)) rfl
    (by decide) (by decide) (fun _ => by simp) (fun _ => by simp) trivial (by norm_num)

/-! ### 3. Threshold DKG concrete security, composition, and refutations -/

/-- Construct Shamir parameters with `threshold = 1` over a field `F`. -/
@[expose] def mkParams1 (F Party : Type*) [Field F] [Fintype Party]
    (hcard : 1 < Fintype.card Party) (point : Party → F) (hnz : ∀ i, point i ≠ 0)
    (hinj : Function.Injective point) : Params F Party where
  threshold := 1
  threshold_lt_card := hcard
  point := point
  point_nonzero := hnz
  point_injective := hinj

/-- Shamir parameters for `4` parties over `ZMod 5` with `threshold = 1` (`point i = i + 1`). -/
@[expose] def params4Mod5 :=
  mkParams1 (ZMod 5) (Fin 4) (by decide) (fun i => ((i.val + 1 : ℕ) : ZMod 5))
    (by decide) (by decide)

/-- Concrete static and complaint-disqualification `Π_sdkg` simulation security and honest
agreement for `params4Mod5` (`g = 1, h = 2, C = {0}`). -/
theorem sdkg_zmod5_indistinguishableWithin_and_agreement
    (corruptMsgs : ℕ → {j : Fin 4 // j ∈ ({0} : Finset (Fin 4))} →
      DKG.DealerMessages params4Mod5 (ZMod 5))
    (WithinDist : ℕ → ℕ →
      (ℕ → DKG.Distinguisher (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
        (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
        ({0} : Finset (Fin 4))) → Prop)
    (WithinAdv : ℕ → ℕ →
      (ℕ → {j : Fin 4 // j ∈ ({0} : Finset (Fin 4))} →
        DKG.DealerMessages params4Mod5 (ZMod 5)) → Prop) :
    Game.IndistinguishableWithin
        (DKG.dkgRealGameFam (fun _ => DKG.sdkgNonRushingDisqualRealExec params4Mod5
          (1 : ZMod 5) (2 : ZMod 5))
          (fun _ => ({0} : Finset (Fin 4))) corruptMsgs)
        (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
          (fun _ => ({0} : Finset (Fin 4)))
          (fun n => DKG.sdkgNonRushingDisqualSimulator params4Mod5
            (1 : ZMod 5) (2 : ZMod 5) (1 : Fin 4) (corruptMsgs n)))
        WithinDist (fun _ _ => 0) ∧
      Game.SuccWithin
        (DKG.dkgDisagreementGameFam (fun _ => DKG.sdkgNonRushingDisqualRealExec params4Mod5
          (1 : ZMod 5) (2 : ZMod 5))
          (fun _ => ({0} : Finset (Fin 4))) (fun _ => ⟨1, by decide⟩) (fun _ => ⟨2, by decide⟩))
        WithinAdv (fun _ _ => 0) :=
  ⟨DKG.sdkgNonRushingDisqual_indistinguishableWithin (fun _ => params4Mod5) (fun _ => (1 : ZMod 5))
      (fun _ => by decide) (fun _ => (2 : ZMod 5)) (fun _ => ({0} : Finset (Fin 4)))
      (fun _ => by rw [authorized]; decide) (fun _ => (1 : Fin 4)) (fun _ => by decide)
      corruptMsgs WithinDist,
    DKG.sdkgNonRushingDisqual_disagreement_succWithin (fun _ => params4Mod5)
      (fun _ => (1 : ZMod 5)) (fun _ => by decide) (fun _ => (2 : ZMod 5)) (fun _ => by decide)
      (fun _ => ({0} : Finset (Fin 4))) (fun _ => by decide)
      (fun _ => ⟨1, by decide⟩) (fun _ => ⟨2, by decide⟩) WithinAdv⟩

/-- Downstream post-DKG composition check via `dkgPost_indistinguishableWithin_of_reduction_le`. -/
theorem sdkg_zmod5_post_composition
    (corruptMsgs : {j : Fin 4 // j ∈ ({0} : Finset (Fin 4))} →
      DKG.DealerMessages params4Mod5 (ZMod 5))
    {TargetAdversary TargetResource : Type*}
    (post : TargetAdversary → ℕ →
      DKG.JointOutcome (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
        (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
        ({0} : Finset (Fin 4)) → PMF Bool)
    (TargetWithin : ℕ → TargetResource → TargetAdversary → Prop) :
    Game.IndistinguishableWithin
      (DKG.dkgPostRealGame (DKG.sdkgNonRushingDisqualRealExec params4Mod5
        (1 : ZMod 5) (2 : ZMod 5))
        ({0} : Finset (Fin 4)) corruptMsgs post)
      (DKG.dkgPostIdealGame (DKG.dlKeyGen params4Mod5 (1 : ZMod 5)) ({0} : Finset (Fin 4))
        (DKG.sdkgNonRushingDisqualSimulator params4Mod5 (1 : ZMod 5) (2 : ZMod 5) (1 : Fin 4)
          corruptMsgs) post)
      TargetWithin (fun _ _ => 0) := by
  have hsim := (sdkg_zmod5_indistinguishableWithin_and_agreement (fun _ => corruptMsgs)
    (fun _ _ _ => True) (fun _ _ _ => True)).1
  exact DKG.dkgPost_indistinguishableWithin_of_reduction_le hsim (fun n _ => n)
    (fun _ _ _ _ => trivial)

section DkgCopyRefutations

open DKG

private noncomputable def pkZeroDistinguisher
    {Party G F : Type*} {View : Finset Party → Type*} [Zero G]
    (C : Finset Party) (iStar : {i : Party // i ∉ C}) :
    Distinguisher Party G (Party → G) F (View C) C :=
  fun outcome =>
    open scoped Classical in
    PMF.pure (decide ((outcome.honest iStar).pk = 0))

/-- Test-local empty-qualified-set (`Q = ∅`) DKG execution outputting zero keys `(0, 0, 0)`. -/
@[expose] noncomputable def emptyQStaticExec {F Party G : Type*}
    [Field F] [Fintype Party] [DecidableEq Party] [Zero G]
    (params : Params F Party) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ (∅ : Finset Party) ∩ C} → DealerCoins params)
      (fun C => SDKGView params G ∅ C) :=
  fun _C _corruptCoins =>
    PMF.pure
      { view :=
          { broadcast := fun j => False.elim (Finset.notMem_empty j.val j.property)
            corruptShares := fun j => False.elim (Finset.notMem_empty j.val j.property) }
        honest _ := ⟨0, 0, 0⟩ }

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

private theorem not_emptyQStaticExec_indistinguishableWithin
    {F Party G : ℕ → Type*} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, DecidableEq (Party n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (params : ∀ n, Params (F n) (Party n)) (g : ∀ n, G n)
    (C : ∀ n, Finset (Party n)) (iStar : ∀ n, {i : Party n // i ∉ C n})
    (corruptCoins : ∀ n, {j : Party n // j ∈ (∅ : Finset (Party n)) ∩ C n} →
      DealerCoins (params n))
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGView (params n) (G n) ∅ (C n)) (C n))
    {Within : ℕ → Resource →
      (∀ n, Distinguisher (Party n) (G n) (Party n → G n) (F n)
        (SDKGView (params n) (G n) ∅ (C n)) (C n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (n₀ : ℕ) (r₀ : Resource) (hg : g n₀ ≠ 0)
    (hw : Within n₀ r₀ (fun k => pkZeroDistinguisher (C k) (iStar k)))
    (hε : ε n₀ r₀ < 1 - (Fintype.card (F n₀) : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (dkgRealGameFam (fun n => emptyQStaticExec (G := G n) (params n)) C corruptCoins)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim) Within ε := by
  classical
  have hreal :
      dkgRealGameFam (fun n => emptyQStaticExec (G := G n) (params n)) C corruptCoins
        (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀ = PMF.pure true := by
    simp [dkgRealGameFam, realGame, emptyQStaticExec, pkZeroDistinguisher]
  have hideal_true := emptyQStatic_ideal_pkZero_true params g C iStar sim n₀ hg
  have hadv :
      (Game.advantage
        (dkgRealGameFam (fun n => emptyQStaticExec (G := G n) (params n)) C corruptCoins
          (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀)
        (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim
          (fun k => pkZeroDistinguisher (C k) (iStar k)) n₀) : ℝ) =
        (1 - (Fintype.card (F n₀) : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [hreal, Game.coe_advantage_pure_true_left, hideal_true,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, NNReal.coe_sub, NNReal.coe_one, NNReal.coe_inv,
      NNReal.coe_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  intro hsec
  have hle := hsec n₀ r₀ (fun k => pkZeroDistinguisher (C k) (iStar k)) hw
  have hleR := NNReal.coe_le_coe.mpr hle
  rw [hadv] at hleR
  exact not_lt_of_ge (NNReal.coe_le_coe.mp hleR) hε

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

/-- Test-local malicious non-rushing `DealerMessages` for `g = 0` setting share `p₃` to `1`. -/
@[expose] def zeroGenSkewMsg {F Party G : Type*} [Field F] [Fintype Party] [DecidableEq Party]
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

/-- Test-local combined messages combining corrupt `corruptMsgs` with honest `DealerCoins`. -/
@[expose] noncomputable def combinedDealerMessages {F Party G : Type*}
    [Field F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]
    (params : Params F Party) (g h : G) (C : Finset Party)
    (corruptMsgs : {j : Party // j ∈ C} → DealerMessages params G)
    (honestCoins : {j : Party // j ∉ C} → DealerCoins params) :
    Party → DealerMessages params G :=
  fun j => if hj : j ∈ C then corruptMsgs ⟨j, hj⟩ else (honestCoins ⟨j, hj⟩).messages params g h

/-- Test-local exposed complaint-disqualification execution matching
`sdkgNonRushingDisqualRealExec`. -/
@[expose] noncomputable def disqualRealExecExposed {F Party G : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [AddCommGroup G] [Module F G]
    (params : Params F Party) (g h : G) :
    RealExecution Party G (Party → G) F
      (fun C => {j : Party // j ∈ C} → DealerMessages params G)
      (fun C => SDKGNonRushingDisqualFullView params G C) :=
  fun C corruptMsgs =>
    (PMF.uniformOfFintype ({j : Party // j ∉ C} → DealerCoins params)).map fun honestCoins =>
      let msgs := combinedDealerMessages params g h C corruptMsgs honestCoins
      { view :=
          { broadcast := fun j => (msgs j).broadcast
            corruptShares := fun j => ⟨fun c => (msgs j).secretShare c.val,
              fun c => (msgs j).blindShare c.val⟩ }
        honest i :=
          { pk := ∑ j ∈ qualified params g h C msgs, (msgs j).broadcast.phase2 0
            vk := fun p => ∑ j ∈ qualified params g h C msgs,
              Feldman.evalCommit (msgs j).broadcast.phase2 (params.point p)
            sk := ∑ j ∈ qualified params g h C msgs, (msgs j).secretShare i.val } }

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
    (params.point p₂.val - params.point p₃.val) *
        (∑ j ∈ qualified params 0 h C
            (combinedDealerMessages params 0 h C corruptMsgs honestCoins),
          (combinedDealerMessages params 0 h C corruptMsgs honestCoins j).secretShare p₁.val) +
      (params.point p₃.val - params.point p₁.val) *
        (∑ j ∈ qualified params 0 h C
            (combinedDealerMessages params 0 h C corruptMsgs honestCoins),
          (combinedDealerMessages params 0 h C corruptMsgs honestCoins j).secretShare p₂.val) +
      (params.point p₁.val - params.point p₂.val) *
        (∑ j ∈ qualified params 0 h C
            (combinedDealerMessages params 0 h C corruptMsgs honestCoins),
          (combinedDealerMessages params 0 h C corruptMsgs honestCoins j).secretShare
            p₃.val) ≠ 0 := by
  let msgs := combinedDealerMessages params 0 h C corruptMsgs honestCoins
  let Q := qualified params 0 h C msgs
  have hj₀Q : j₀ ∈ Q := by
    simp only [Q, qualified, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i _
    have hj0C : j₀ ∈ C := by simp [hC]
    simp [msgs, combinedDealerMessages, hj0C, hmsg, zeroGenSkewMsg_accepted]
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
      simp [msgs, combinedDealerMessages, hjC, hmsg, zeroGenSkewMsg, h13, h23]
    · have hjC : j ∉ C := by simp [hC, hj]
      simp only [msgs, combinedDealerMessages, hjC, ↓reduceDIte, DealerCoins.messages, hj,
        ↓reduceIte]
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

private theorem not_disqualRealExec_indistinguishableWithin_of_g_zero
    {F Party G : ℕ → Type*} {Resource : Type*}
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, Fintype (Party n)]
    [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    [∀ n, DecidableEq (Party n)] [∀ n, DecidableEq (F n)]
    (params : ∀ n, Params (F n) (Party n)) (g h : ∀ n, G n)
    (C : ∀ n, Finset (Party n))
    (p₁ p₂ p₃ : ∀ n, {p : Party n // p ∉ C n})
    (corruptMsgs : ∀ n, {j : Party n // j ∈ C n} → DealerMessages (params n) (G n))
    (sim : ∀ n, Simulator (Party n) (G n) (Party n → G n) (F n)
      (SDKGNonRushingDisqualFullView (params n) (G n) (C n)) (C n))
    {Within : ℕ → Resource →
      (∀ n, Distinguisher (Party n) (G n) (Party n → G n) (F n)
        (SDKGNonRushingDisqualFullView (params n) (G n) (C n)) (C n)) → Prop}
    {ε : ℕ → Resource → ℝ≥0}
    (n₀ : ℕ) (r₀ : Resource)
    (ht : (params n₀).threshold = 1) (hg : g n₀ = 0)
    (j₀ : Party n₀) (hC : C n₀ = {j₀})
    (hmsg : corruptMsgs n₀ ⟨j₀, by simp [hC]⟩ = zeroGenSkewMsg (params n₀) (p₃ n₀).val)
    (hp₁₂ : p₁ n₀ ≠ p₂ n₀) (hp₁₃ : p₁ n₀ ≠ p₃ n₀) (hp₂₃ : p₂ n₀ ≠ p₃ n₀)
    (hw : Within n₀ r₀
      (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)))
    (hε : ε n₀ r₀ < 1) :
    ¬ Game.IndistinguishableWithin
      (dkgRealGameFam (fun n => disqualRealExecExposed (params n) (g n) (h n)) C
        corruptMsgs)
      (dkgIdealGameFam (fun n => dlKeyGen (params n) (g n)) C sim) Within ε := by
  classical
  have hideal := sdkgNonRushingDisqual_ideal_collinear_false params g C p₁ p₂ p₃ sim n₀ ht
  have hreal :
      dkgRealGameFam (fun n => disqualRealExecExposed (params n) (g n) (h n)) C corruptMsgs
        (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) n₀ =
        PMF.pure true := by
    simp only [dkgRealGameFam, realGame, disqualRealExecExposed, PMF.bind_map,
      Function.comp_def, collinearSkewDistinguisher, hg]
    have htrue : ∀ honestCoins : {j : Party n₀ // j ∉ C n₀} → DealerCoins (params n₀),
        decide (_ ≠ (0 : F n₀)) = true := fun honestCoins => decide_eq_true
      (sdkgNonRushingDisqual_g_zero_skew_ne_zero (params n₀) (h n₀) j₀ (C n₀) hC ht
        (p₁ n₀) (p₂ n₀) (p₃ n₀) hp₁₂ hp₁₃ hp₂₃ (corruptMsgs n₀) hmsg honestCoins)
    simp_rw [htrue, PMF.bind_const]
  intro hsec
  have hle :=
    hsec n₀ r₀ (fun k => collinearSkewDistinguisher (params k) (C k) (p₁ k) (p₂ k) (p₃ k)) hw
  rw [hreal, hideal, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte, ENNReal.toNNReal_one] at hle
  exact not_lt_of_ge hle hε

/-- Non-vacuity refutation of `hStar ∈ Q \ C`: for `Q = ∅` over `ZMod 5`, `emptyQStaticExec`
is distinguished from every simulator with advantage `4 / 5` (`ε = 3 / 5` refuted). -/
theorem sdkgStatic_emptyQ_zmod5_not_indistinguishableWithin
    (corruptCoins : ℕ → {j : Fin 4 // j ∈ (∅ : Finset (Fin 4)) ∩ {0}} →
      DKG.DealerCoins params4Mod5)
    (sim : ℕ → DKG.Simulator (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
      (DKG.SDKGView params4Mod5 (ZMod 5) ∅ ({0} : Finset (Fin 4))) ({0} : Finset (Fin 4))) :
    ¬ Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => emptyQStaticExec (G := ZMod 5) params4Mod5)
        (fun _ => ({0} : Finset (Fin 4))) corruptCoins)
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (1 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) sim)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (3 : ℝ≥0) / 5) := by
  refine not_emptyQStaticExec_indistinguishableWithin
    (fun _ => params4Mod5) (fun _ => (1 : ZMod 5)) (fun _ => ({0} : Finset (Fin 4)))
    (fun _ => ⟨1, by decide⟩) corruptCoins sim 0 0 (by decide) trivial ?_
  rw [ZMod.card 5]
  refine NNReal.coe_lt_coe.mp ?_
  rw [NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
  push_cast
  norm_num

/-- Non-vacuity refutation of `g ≠ 0`: for `g = 0` over `ZMod 5` with `C = {0}` and honest
parties `1, 2, 3`, `zeroGenSkewMsg params4Mod5 3` achieves advantage `1` against every simulator. -/
theorem sdkgNonRushingDisqual_g0_zmod5_not_indistinguishableWithin
    (sim : ℕ → DKG.Simulator (Fin 4) (ZMod 5) (Fin 4 → ZMod 5) (ZMod 5)
      (DKG.SDKGNonRushingDisqualFullView params4Mod5 (ZMod 5) ({0} : Finset (Fin 4)))
      ({0} : Finset (Fin 4))) :
    ¬ Game.IndistinguishableWithin
      (DKG.dkgRealGameFam (fun _ => disqualRealExecExposed params4Mod5
        (0 : ZMod 5) (2 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) (fun _ _ => zeroGenSkewMsg params4Mod5 (3 : Fin 4)))
      (DKG.dkgIdealGameFam (fun _ => DKG.dlKeyGen params4Mod5 (0 : ZMod 5))
        (fun _ => ({0} : Finset (Fin 4))) sim)
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_disqualRealExec_indistinguishableWithin_of_g_zero
    (fun _ => params4Mod5) (fun _ => (0 : ZMod 5)) (fun _ => (2 : ZMod 5))
    (fun _ => ({0} : Finset (Fin 4)))
    (fun _ => ⟨1, by decide⟩) (fun _ => ⟨2, by decide⟩) (fun _ => ⟨3, by decide⟩)
    (fun _ _ => zeroGenSkewMsg params4Mod5 (3 : Fin 4)) sim 0 0
    rfl rfl (0 : Fin 4) rfl rfl (by decide) (by decide) (by decide) trivial (by norm_num)

end DkgCopyRefutations

end CslibFrontierTests.Crypto.ConcreteDkgBlindSig
