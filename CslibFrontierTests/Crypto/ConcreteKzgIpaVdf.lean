/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.KZG.Concrete
public import CslibFrontier.Crypto.Protocols.BulletproofIPA.Concrete
public import CslibFrontier.Crypto.Protocols.PietrzakVDF.Concrete
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontierTests.Crypto.KZG
public import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Security and Non-Vacuity Tests for KZG, Bulletproofs IPA, and Pietrzak VDF

Concrete `(t, q, ε)` instantiations, SRS input-length coverage, concrete resource-budgeted KZG
step transfers, non-vacuity refutations, and unconditional / uniform asymptotic security exercising:
1. `CslibFrontier.Crypto.Protocols.KZG.Concrete`
2. `CslibFrontier.Crypto.Protocols.BulletproofIPA.Concrete`
3. `CslibFrontier.Crypto.Protocols.PietrzakVDF.Concrete`
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.ConcreteKzgIpaVdf

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open Cslib.Crypto.Protocols.KZG
open Cslib.Crypto.Protocols.BulletproofIPA
open Cslib.Crypto.Protocols.PietrzakVDF
open CslibFrontierTests.Crypto.KZG
open NNReal

section KzgTests

/-- Concrete SRS encoding length cover on `testPairing` at `d11 = ZMod 11`: proves every
`KzgSrsInput testPairing d` word sampled in `kzgEvalBindingGame` / `kzgSdhGame` has length at
most `kzgSrsInputLengthBound d n 4 4 4`. Instantiated completely (`testPairing`, `d11`) with zero
assumed premises. -/
theorem kzg_testPairing_srsLen_covers (d : ℕ → ℕ) (n : ℕ)
    (τ : ZMod (testPairing.G₀.order d11)) :
    (encKzgSrsInput testPairing d
      ⟨n, d11, KZGSRS.setup testPairing d11 (d n) τ⟩).length ≤
      kzgSrsInputLengthBound d n 4 4 4 := by
  have hdesc : (testPairing.G₀.encDesc d11).length ≤ 4 := by
    change (Nat.bits 11).length ≤ 4
    decide
  have hel : ∀ a : ZMod 11, (a.val.bits).length ≤ 4 := by
    have hfin : ∀ a : Fin 11, (a.val.bits).length ≤ 4 := by decide
    intro a; exact hfin a
  exact length_encKzgSrsInput_le testPairing d
    ⟨n, d11, KZGSRS.setup testPairing d11 (d n) τ⟩ hdesc
    (fun i => hel _) (hel _) (fun i => hel _)

/-- Concrete finite-control KZG binding transfer on `testPairing` (`d11`) using the covering
SRS schedule `L n = kzgSrsInputLengthBound d n 4 4 4` and the concrete `(time, tapes, states)`
witness of `kzgZeroTauAttacker`.
- **Instantiated:** `P = testPairing`, `setup = fun _ => PMF.pure d11`, covering schedule `L`,
  concrete budget `r` for `kzgZeroTauAttacker`, and non-vacuity lower bound `1 / 11`.
- **Assumed:** the concrete `t`-SDH (`d(n)`-SDH) bound `hSdh : testPairing.TSDHWithin ...` at
  `kzgSdhBudget testPairing d (L n) r` (which must satisfy `1 / 11 ≤ εSdh n ...`). -/
theorem kzg_d11_zeroTau_concrete_transfer (d : ℕ → ℕ) :
    let L : ℕ → ℕ := fun n => kzgSrsInputLengthBound d n 4 4 4
    ∃ c dexp tapes states : ℕ, ∀ (εSdh : ℕ → KzgBudget → ℝ≥0),
      testPairing.TSDHWithin (fun _ => PMF.pure d11) d L εSdh →
      ∀ n : ℕ,
        let r : KzgBudget := ⟨c * (L n + 1) ^ dexp, tapes, states⟩
        KzgBindWithin testPairing d L n r (kzgZeroTauAttacker testPairing d) ∧
          (1 : ℝ≥0) / 11 ≤ εSdh n (kzgSdhBudget testPairing d (L n) r) := by
  intro L
  obtain ⟨c, dexp, tapes, states, hwit⟩ := exists_kzgBudget_kzgZeroTauAttacker testPairing d
  refine ⟨c, dexp, tapes, states, fun εSdh hSdh n => ?_⟩
  let r : KzgBudget := ⟨c * (L n + 1) ^ dexp, tapes, states⟩
  refine ⟨hwit L n, ?_⟩
  have hlow : (1 : ℝ≥0) / 11 ≤ Game.succProbability
      (kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d
        (kzgZeroTauAttacker testPairing d) n) := by
    simpa [d11] using succProbability_kzgZeroTauAttacker_ge testPairing d11 d n
  exact hlow.trans (kzgEvalBinding_succWithin testPairing (fun _ => PMF.pure d11) d L hSdh
    n r (kzgZeroTauAttacker testPairing d) (hwit L n))

/-- Concrete `ZMod 11` nodal polynomial vanishing check on `S = {0, 1, 2}`: `≤ 3 / 11`.
Instantiated completely (`testPairing`, `d11`, `S = {0, 1, 2}`) with zero assumed premises. -/
theorem kzg_testPairing_nodal_d11 :
    let S : Finset (ZMod (testPairing.G₀.order d11)) := {0, 1, 2}
    Game.succProbability (do
        let τ ← PMF.uniformOfFintype (ZMod (testPairing.G₀.order d11))
        return decide ((_root_.Lagrange.nodal S id).eval τ = 0)) ≤
      (3 : ℝ≥0) / 11 := by
  intro S
  refine (kzgVerifyMulti_nodal_vanish_prob_le testPairing d11 S).trans ?_
  have hcard : S.card ≤ 3 := by
    refine (Finset.card_insert_le _ _).trans ?_
    exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))
  have hord : (testPairing.G₀.order d11 : ℝ≥0) = 11 := by norm_num [d11]
  rw [hord]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)

/-- Non-vacuity check on `testPairing` with constant group `d11`: `kzgZeroTauAttacker` is PPT,
succeeds with probability `≥ 1 / 11`, and refutes asymptotic KZG binding.
Instantiated completely (`testPairing`, `d11`, `kzgZeroTauAttacker`) with zero assumed premises. -/
theorem kzg_zeroTau_nonVacuity (d : ℕ → ℕ) (n : ℕ) :
    (kzgZeroTauAttacker testPairing d).IsPPT ∧
      (1 : ℝ≥0) / 11 ≤ Game.succProbability (kzgEvalBindingGame testPairing
        (fun _ => PMF.pure d11) d (kzgZeroTauAttacker testPairing d) n) ∧
      ¬ Game.Indistinguishable (kzgEvalBindingGame testPairing (fun _ => PMF.pure d11) d)
        (fun _ _ => PMF.pure false) KzgBindAdversary.IsPPT :=
  ⟨isPPT_kzgZeroTauAttacker testPairing d,
    by simpa [d11] using succProbability_kzgZeroTauAttacker_ge testPairing d11 d n,
    not_kzgEvalBinding_const_group testPairing d11 d⟩

/-- Non-vacuity refutations for `PairingGroupFamily.TSDH` and `PairingGroupFamily.TSDHWithin`
on `testPairing` with constant group `d11`: both assumptions fail on fixed `d11`.
Instantiated completely (`testPairing`, `d11`) with zero assumed premises. -/
theorem not_tsdh_const_d11 (d : ℕ → ℕ) :
    ¬ testPairing.TSDH (fun _ => PMF.pure d11) d :=
  not_tsdh_const_group testPairing d11 d

theorem not_tsdhWithin_const_d11 (d : ℕ → ℕ) :
    let L : ℕ → ℕ := fun n => kzgSrsInputLengthBound d n 4 4 4
    ∃ r : KzgBudget, ∀ εSdh : ℕ → KzgBudget → ℝ≥0,
      εSdh 0 (kzgSdhBudget testPairing d (L 0) r) < (1 : ℝ≥0) / 11 →
      ¬ testPairing.TSDHWithin (fun _ => PMF.pure d11) d L εSdh := by
  intro L
  obtain ⟨c, dexp, tapes, states, hwit⟩ := exists_kzgBudget_kzgZeroTauAttacker testPairing d
  refine ⟨⟨c * (L 0 + 1) ^ dexp, tapes, states⟩, fun εSdh hlt => ?_⟩
  exact not_tsdhWithin_const_group testPairing d11 d L 0 _ (hwit L 0)
    (by simpa [d11] using hlt)

/-- Uniform strict-PPT asymptotic KZG reduction check.
- **Instantiated:** `kzgBindToSdhAdversary` uniform PPT reduction via
  `kzgEvalBinding_indistinguishable_of_sdh`.
- **Assumed:** `(P, setup, d)` and uniform strict-PPT `t`-SDH (`d(n)`-SDH) hardness
  `hSdh : P.TSDH setup d`. -/
theorem kzg_uniform_ppt_asymptotic_reduction (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (d : ℕ → ℕ)
    (hSdh : P.TSDH setup d) :
    Game.Indistinguishable (kzgEvalBindingGame P setup d) (fun _ _ => PMF.pure false)
      KzgBindAdversary.IsPPT :=
  kzgEvalBinding_indistinguishable_of_sdh P setup d hSdh

end KzgTests

section BulletproofIpaTests

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete `ZMod 7` square-collision check at `m = 2`: `ipaChallengeCollisionGame` wins with
probability at most `2.choose 2 * 2 / (7 - 1) = 1 / 3`.
Instantiated completely (`ZMod 7`, `m = 2`) with zero assumed premises. -/
theorem ipa_challengeCollision_zmod7_bound (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame (fun _ => ZMod 7) (fun _ => 2) n) ≤
      (1 : ℝ≥0) / 3 := by
  have hbound := ipaChallengeCollision_succWithin (fun _ => ZMod 7) (fun _ => 2)
    (fun _ _ _ => True) n () () trivial
  refine hbound.trans_eq ?_
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  rw [hcard]
  norm_num

/-- Concrete `128`-bit (`|F n| ≥ 2^128 + 1`) challenge-collision bound for `m = 4`:
`4.choose 2 * 2 / 2^128 = 12 / 2^128`.
- **Instantiated:** sample count `m = 4` and binomial evaluation `12`.
- **Assumed:** arbitrary field family `F` satisfying `hCard : ∀ n, 2^128 + 1 ≤ |F n|`. -/
theorem ipa_challengeCollision_128bit_bound (F : ℕ → Type) [∀ n, Field (F n)]
    [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hCard : ∀ n, 2 ^ 128 + 1 ≤ Fintype.card (F n)) (n : ℕ) :
    Game.succProbability (ipaChallengeCollisionGame F (fun _ => 4) n) ≤
      (12 : ℝ≥0) / (2 ^ 128 : ℕ) := by
  have hbound := ipaChallengeCollision_succWithin F (fun _ => 4) (fun _ _ _ => True) n () () trivial
  refine hbound.trans ?_
  have hnum : ((Nat.choose 4 2 * 2 : ℕ) : ℝ≥0) = 12 := by
    exact_mod_cast (by decide : Nat.choose 4 2 * 2 = 12)
  have hden : ((2 ^ 128 : ℕ) : ℝ≥0) ≤ ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hCard n))
  rw [hnum]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- Standard-basis IPA generators in the free `F`-module `(Fin m → F) × (Fin m → F) × F`,
satisfying `IsEmpty (DLRelation ...)` genuinely (dimension `2 * m + 1` equal to generator
count). -/
def stdIpaGens (F : Type) [CommSemiring F] (m : ℕ) :
    IPAGens F ((Fin m → F) × (Fin m → F) × F) m where
  g i := (Pi.single i 1, 0, 0)
  h i := (0, Pi.single i 1, 0)
  u := (0, 0, 1)

private theorem isEmpty_dlRelation_stdIpaGens (F : Type) [Field F] (m : ℕ) :
    IsEmpty (DLRelation (stdIpaGens F m)) := by
  refine ⟨fun rel => ?_⟩
  have hsum := rel.sum_eq_zero
  have ha0 : ∀ i, rel.coeffs.a i = 0 := fun i => by
    have hi := congrFun (congrArg Prod.fst hsum) i
    simpa [ipaBasisCommit, stdIpaGens, Prod.fst_sum, Finset.sum_apply, Pi.single_apply,
      Finset.sum_ite_eq'] using hi
  have hb0 : ∀ i, rel.coeffs.b i = 0 := fun i => by
    have hi := congrFun (congrArg (fun p => p.2.1) hsum) i
    simpa [ipaBasisCommit, stdIpaGens, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      Pi.single_apply, Finset.sum_ite_eq'] using hi
  have hz0 : rel.coeffs.z = 0 := by
    have hz := congrArg (fun p => p.2.2) hsum
    simpa [ipaBasisCommit, stdIpaGens, Prod.snd_sum] using hz
  rcases rel.nontrivial with ⟨i, hi⟩ | ⟨i, hi⟩ | hz'
  · exact hi (ha0 i)
  · exact hi (hb0 i)
  · exact hz' hz0

/-- Concrete information-theoretic `4`-round IPA soundness in the relation-free standard-basis
module `stdIpaGens F (2 ^ 4)` (`IsEmpty (DLRelation ...)` proved, not assumed).
- **Instantiated:** `k = 4`, generator family `stdIpaGens F (2 ^ 4)`, and `hNo`.
- **Assumed:** arbitrary field family `F` and adaptive prover `prover`. -/
theorem ipa_stdBasis_concrete (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)]
    (prover : IpaProver F (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4))
    (n : ℕ) :
    Game.succProbability (ipaSoundnessGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)) prover n) ≤
      (24 : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
  have h := ipaInteractive_succWithin_of_noRelation F
    (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
    (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4))
    (fun n => isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4))
    (fun _ (_ : Unit) _ => True) n () prover trivial
  simpa using h

/-- Information-theoretic `4`-round IPA soundness in a relation-free module (`k = 4`):
every prover succeeds with probability at most `24 / (|F n| - 1)`.
- **Instantiated:** round count `k = 4` and unconstrained `Within = True`.
- **Assumed:** arbitrary relation-free module `(F, G, gens)` (`hNo`, e.g., `stdIpaGens`) and
  `prover`. -/
theorem ipa_relationFree_concrete (F G : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (gens : ∀ n, IPAGens (F n) (G n) (2 ^ 4))
    (hNo : ∀ n, IsEmpty (DLRelation (gens n))) (prover : IpaProver F G (fun _ => 4)) (n : ℕ) :
    Game.succProbability (ipaSoundnessGame F G (fun _ => 4) gens prover n) ≤
      (24 : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
  have h := ipaInteractive_succWithin_of_noRelation F G (fun _ => 4) gens hNo
    (fun _ (_ : Unit) _ => True) n () prover trivial
  simpa using h

/-- Conditional step-helper test for `1`-round (`k = 1`) and `2`-round (`k = 2`) IPA
extraction via `ipaStep_succWithin_of_reduction_le` and `ipaTree_succWithin_of_reduction_le`.
- **Instantiated:** round schedules `k = 1`, `k = 2`.
- **Assumed:** `(F, G, gens1, gens2)`, resource predicates `(WithinP*, WithinDL*, lift)`, extractor
  preservation `hMap1`, `hMap2`, and `ipaDLRelationGame` bounds `hDL1`, `hDL2`. -/
theorem ipa_computational_step_and_tree (F G : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (gens1 : ∀ n, IPAGens (F n) (G n) (2 ^ 1))
    (gens2 : ∀ n, IPAGens (F n) (G n) (2 ^ 2))
    {ResP ResDL : Type*}
    (WithinP1 : ℕ → ResP → IpaProver F G (fun _ => 1) → Prop)
    (WithinDL1 : ℕ → ResDL → IpaDLAdversary F (fun _ => 1) → Prop)
    (WithinP2 : ℕ → ResP → IpaProver F G (fun _ => 2) → Prop)
    (WithinDL2 : ℕ → ResDL → IpaDLAdversary F (fun _ => 2) → Prop)
    (lift : ℕ → ResP → ResDL)
    (hMap1 : ∀ {n r prover}, WithinP1 n r prover →
      WithinDL1 n (lift n r) (ipaTreeExtractor gens1 prover))
    (hMap2 : ∀ {n r prover}, WithinP2 n r prover →
      WithinDL2 n (lift n r) (ipaTreeExtractor gens2 prover))
    {εDL1 εDL2 : ℕ → ResDL → ℝ≥0}
    (hDL1 : Game.SuccWithin (ipaDLRelationGame F G (fun _ => 1) gens1) WithinDL1 εDL1)
    (hDL2 : Game.SuccWithin (ipaDLRelationGame F G (fun _ => 2) gens2) WithinDL2 εDL2) :
    Game.SuccWithin (ipaSoundnessGame F G (fun _ => 1) gens1) WithinP1
        (fun n r => (6 : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) +
          NNReal.sqrt (NNReal.sqrt (εDL1 n (lift n r)))) ∧
      Game.SuccWithin (ipaSoundnessGame F G (fun _ => 2) gens2) WithinP2
        (fun n r => ipaTreeErrorBound ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) 2
          (εDL2 n (lift n r))) :=
  ⟨ipaStep_succWithin_of_reduction_le F G gens1 WithinP1 WithinDL1 lift hMap1 hDL1,
    ipaTree_succWithin_of_reduction_le F G (fun _ => 2) gens2 WithinP2 WithinDL2 lift hMap2 hDL2⟩

/-- Explicit non-vacuity checks for IPA: `(gens n).u = 0` breaks `ipaZeroUInnerProdGame` with
advantage `1`, and `(ZMod 3)ˣ` collides with probability `1` at `m = 2`.
Instantiated completely (`ZMod 7`, `ZMod 3`) with zero assumed premises. -/
theorem ipa_nonVacuity_checks (n : ℕ) :
    (¬ Game.Indistinguishable
        (ipaZeroUInnerProdGame (fun _ => ZMod 7) (fun _ => ZMod 7) (fun _ => ⟨0, 0, 0⟩))
        (fun _ _ => PMF.pure false) (fun _ => True)) ∧
      Game.succProbability
        (ipaChallengeCollisionGame (fun _ => ZMod 3) (fun _ => 2) n) = 1 :=
  ⟨not_ipaInnerProduct_zeroU (fun _ => ZMod 7) (fun _ => ZMod 7) (fun _ => ⟨0, 0, 0⟩)
      (fun _ => rfl),
    succProbability_ipaChallengeCollision_zmod3 n⟩

/-- Information-theoretic asymptotic IPA soundness in a `4`-round relation-free growing field
family.
- **Instantiated:** round schedule `k = 4` and geometric `Negligible` decay `24 * (1 / 2) ^ n`.
- **Assumed:** `(F, G, gens)` with `hNo : ∀ n, IsEmpty (DLRelation (gens n))` and field growth
  `hGrow : ∀ n, 2 ^ n + 1 ≤ |F n|`. -/
theorem ipa_asymptotic_recovery (F G : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
    (gens : ∀ n, IPAGens (F n) (G n) (2 ^ 4))
    (hNo : ∀ n, IsEmpty (DLRelation (gens n)))
    (hGrow : ∀ n, 2 ^ n + 1 ≤ Fintype.card (F n)) :
    Game.Indistinguishable (ipaSoundnessGame F G (fun _ => 4) gens)
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine ipaInteractive_indistinguishable_of_noRelation F G (fun _ => 4) gens hNo ?_
  have hgeom : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) := negligible_geometric (by norm_num)
  have h24 : Negligible (fun n => (24 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) := by
    simpa only [mul_comm, Nat.cast_ofNat] using
      hgeom.polynomiallyBounded_mul (PolynomiallyBounded.const 24)
  refine negligible_of_le h24 fun n => ?_
  have hden : ((2 ^ n : ℕ) : ℝ≥0) ≤ ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hGrow n))
  have hle : ((6 * 4 : ℕ) : ℝ≥0) / ((Fintype.card (F n) - 1 : ℕ) : ℝ≥0) ≤
      (24 : ℝ≥0) / ((2 ^ n : ℕ) : ℝ≥0) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  refine hle.trans_eq ?_
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← one_div, ← one_div_pow]

/-- Information-theoretic asymptotic IPA soundness in relation-free standard-basis modules
`stdIpaGens (F n) (2 ^ 4)` (`hNo` proved, not assumed).
- **Instantiated:** round schedule `k = 4`, generator family `stdIpaGens`, and `hNo`.
- **Assumed:** growing field family `F` with `hGrow : ∀ n, 2 ^ n + 1 ≤ |F n|`. -/
theorem ipa_stdBasis_asymptotic (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)]
    [∀ n, DecidableEq (F n)] (hGrow : ∀ n, 2 ^ n + 1 ≤ Fintype.card (F n)) :
    Game.Indistinguishable (ipaSoundnessGame F
      (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
      (fun _ => 4) (fun n => stdIpaGens (F n) (2 ^ 4)))
      (fun _ _ => PMF.pure false) (fun _ => True) :=
  ipa_asymptotic_recovery F (fun n => (Fin (2 ^ 4) → F n) × (Fin (2 ^ 4) → F n) × F n)
    (fun n => stdIpaGens (F n) (2 ^ 4))
    (fun n => isEmpty_dlRelation_stdIpaGens (F n) (2 ^ 4)) hGrow

end BulletproofIpaTests

section PietrzakVdfTests

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete `128`-bit Pietrzak VDF soundness in a group with `NoSmallOrder (G n) (2 ^ 128)` over
`k = 32` halving rounds (`32 / 2 ^ 128 = 1 / 2 ^ 123`).
- **Instantiated:** round count `k = 32`, challenge bound `M = 2 ^ 128`, `Within = True`.
- **Assumed:** arbitrary `(G, hNo : ∀ n, NoSmallOrder (G n) (2 ^ 128), prover)`. -/
theorem vdf_noLowOrder_128bit (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (hNo : ∀ n, NoSmallOrder (G n) (2 ^ 128))
    (prover : VdfProver G (fun _ => 32)) (n : ℕ) :
    Game.succProbability (vdfSoundnessGame G (fun _ => 32) (fun _ => 2 ^ 128) prover n) ≤
      (32 : ℝ≥0) / (2 ^ 128 : ℕ) := by
  have h := vdfProtocol_succWithin_of_noLowOrder G (fun _ => 32) (fun _ => 2 ^ 128) hNo
    (fun _ (_ : Unit) _ => True) n () prover trivial
  simpa using h

/-- Conditional step-helper check for `32`-round `128`-bit Pietrzak VDF extraction via
`vdfProtocol_succWithin_of_reduction_le`: `32 / 2 ^ 128 + 32 * √εLO`.
- **Instantiated:** `k = 32`, `M = 2 ^ 128`.
- **Assumed:** `(G, WithinP, WithinLO, lift, hMap, hLO)`. -/
theorem vdf_computational_lowOrder_128bit (G : ℕ → Type) [∀ n, CommGroup (G n)]
    {ResP ResLO : Type*}
    (WithinP : ℕ → ResP → VdfProver G (fun _ => 32) → Prop)
    (WithinLO : ℕ → ResLO → VdfLowOrderAdversary G → Prop)
    (lift : ℕ → ResP → ResLO)
    (hMap : ∀ {n r prover}, WithinP n r prover →
      WithinLO n (lift n r) (vdfForkExtractor (M := fun _ => 2 ^ 128) prover))
    {εLO : ℕ → ResLO → ℝ≥0}
    (hLO : Game.SuccWithin (vdfLowOrderGame G (fun _ => 2 ^ 128)) WithinLO εLO) :
    Game.SuccWithin (vdfSoundnessGame G (fun _ => 32) (fun _ => 2 ^ 128)) WithinP
      (fun n r => ((32 : ℕ) : ℝ≥0) / ((2 ^ 128 : ℕ) : ℝ≥0) +
        ((32 : ℕ) : ℝ≥0) * Real.toNNReal (Real.sqrt (εLO n (lift n r)))) :=
  vdfProtocol_succWithin_of_reduction_le G (fun _ => 32) (fun _ => 2 ^ 128) WithinP WithinLO lift
    hMap hLO

/-- Non-vacuity refutation in `(ZMod 7)ˣ` at `M = 2`: element `-1` has order `2` (`-1 ≠ 1` and
`(-1)^2 = 1`), letting `vdfOrderTwoProver` cheat with probability `1 / 2`.
Instantiated completely (`(ZMod 7)ˣ`, `ω = -1`) with zero assumed premises. -/
theorem vdf_orderTwo_zmod7_nonVacuity :
    ¬ Game.Indistinguishable
        (vdfSoundnessGame (fun _ => (ZMod 7)ˣ) (fun _ => 1) (fun _ => 2))
        (fun _ _ => PMF.pure false) (fun _ => True) := by
  exact not_vdf_succWithin_orderTwo_half (fun _ => (ZMod 7)ˣ) (fun _ => -1)
    (fun _ => by decide) (fun _ => by decide)

/-- Unconditional asymptotic `32`-round Pietrzak VDF soundness from `NoSmallOrder (G n) (2 ^ n)`.
- **Instantiated:** `k = 32`, `M n = 2 ^ n`, geometric `Negligible` decay `32 * (1 / 2) ^ n`.
- **Assumed:** `(G, hNo : ∀ n, NoSmallOrder (G n) (2 ^ n))`. -/
theorem vdf_asymptotic_recovery (G : ℕ → Type) [∀ n, CommGroup (G n)]
    (hNo : ∀ n, NoSmallOrder (G n) (2 ^ n)) :
    Game.Indistinguishable (vdfSoundnessGame G (fun _ => 32) (fun n => 2 ^ n))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine vdfProtocol_indistinguishable_of_noLowOrder G (fun _ => 32) (fun n => 2 ^ n) hNo ?_
  have hgeom : Negligible (fun n => (1 / 2 : ℝ≥0) ^ n) := negligible_geometric (by norm_num)
  have h32 : Negligible (fun n => (32 : ℝ≥0) * ((1 / 2 : ℝ≥0) ^ n)) := by
    simpa only [mul_comm, Nat.cast_ofNat] using
      hgeom.polynomiallyBounded_mul (PolynomiallyBounded.const 32)
  refine negligible_of_le h32 fun n => ?_
  refine le_of_eq ?_
  rw [div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← one_div, ← one_div_pow]
  norm_num

end PietrzakVdfTests

end CslibFrontierTests.Crypto.ConcreteKzgIpaVdf
