/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxyReEncryption.Scheme
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Asymptotic IND-CPA Security of `BBS` and `AFGH` Proxy Re-Encryption

This module proves asymptotic concrete-parameter word-level IND-CPA security for the `BBS` and
`AFGH` schemes defined in `CslibFrontier.Crypto.Computational.ProxyReEncryption.Scheme` in two
fixed-party settings:

* **One published re-encryption key (fixed two-party model):** the key generator publishes a single
  static key bundle containing one re-encryption key between two fixed parties, with no
  re-encryption or re-key oracle, no adaptive corruptions, and no further users.
* **Single-key encryption:** derived directly from the published-re-key theorems by projecting out
  the target public key (`undelimit pkBundle`).

Concretely, for a deterministic group-parameter schedule `d`:

1. **`BBS` (`Cslib.Crypto.PrimeOrderGroupFamily.DDH`)**: under `PrimeOrderGroupFamily.DDH`,
   `(bbsPreKeyGen F d, bbsPreEncryptEncoded F d)` and its bitwise word scheme satisfy `INDCPAOn`
   and `WordINDCPAOracle` when `(pkA, pkB, rk_{A → B})` is published for two fixed honest parties,
   and `(bbsKeyGen F d, bbsEncryptEncoded F d)` / `bbsWordEncrypt F d` follow by projection.
2. **`AFGH` Level 1 (`Cslib.Crypto.PairingGroupFamily.DecisionBDH`)**: for symmetric pairings
   `P.G₁ = P.G₀.self`, under `PairingGroupFamily.DecisionBDH`, `(afghLevel1PreKeyGen P d,
   afghLevel1PreEncryptEncoded P d)` and its bitwise word scheme satisfy `INDCPAOn` and
   `WordINDCPAOracle` when `(pkB, skC, pkC, rk_{C → B})` is published for an honest target
   delegatee `B` and one fixed corrupted delegator `C`; single-key level-1 security follows by
   projection.
3. **`AFGH` Level 2 (`Cslib.Crypto.ProxyReEncryption.InvDBDH`)**: for any `PairingGroupFamily` `P`
   (without requiring pairing symmetry `P.G₁ = P.G₀.self`), under the novel inverse-exponent
   assumption `InvDBDH`, `(afghLevel2PreKeyGen P d, afghLevel2PreEncryptEncoded P d)` and its
   bitwise word scheme satisfy `INDCPAOn` and `WordINDCPAOracle` when `(pkA, pkB, rk_{A → B})` is
   published for two fixed honest parties; single-key level-2 security follows by projection. Under
   a public key `α • g₀`, a level-2 ciphertext `(r • (α • g₀), m + r • gT)` rewrites (for `α ≠ 0`,
   setting `ρ = r * α`) as `(ρ • g₀, m + ρ • (α⁻¹ • gT))`, so `InvDBDH` and single-key `AFGH`
   level-2 IND-CPA are essentially equivalent up to the `1 / order` and `2⁻ⁿ` exponent-sampling
   gaps.

Inverse group-order negligibility comes directly from `DDH.negligible_inv_order`
(`CslibFrontier/Crypto/Computational/DiffieHellman/Order.lean`), `DecisionBDH.negligible_inv_order`
(`CslibFrontier/Crypto/Computational/Pairing/Assumptions.lean`), and `InvDBDH.negligible_inv_order`,
so no separate group-order decay hypothesis is needed.

## Main definitions

* `Cslib.Crypto.ProxyReEncryption.InvDBDHInput`, `Cslib.Crypto.ProxyReEncryption.encInvDBDHInput`,
  `Cslib.Crypto.ProxyReEncryption.InvDBDHDistinguisher`,
  `Cslib.Crypto.ProxyReEncryption.invDbdhRealExperiment`,
  `Cslib.Crypto.ProxyReEncryption.invDbdhRandomExperiment`,
  `Cslib.Crypto.ProxyReEncryption.invDbdhRealGame`,
  `Cslib.Crypto.ProxyReEncryption.invDbdhRandomGame`,
  `Cslib.Crypto.ProxyReEncryption.InvDBDH`: the novel inverse-exponent assumption for `AFGH`
  level-2 security.
* `Cslib.Crypto.ProxyReEncryption.bbsPreWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.afghLevel1PreWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.afghLevel2PreWordEncrypt`: multi-bit bitwise encryption under the
  fixed-party published-re-key bundles.

## Main results

* `Cslib.Crypto.ProxyReEncryption.InvDBDH.negligible_expected_inv_order`,
  `Cslib.Crypto.ProxyReEncryption.InvDBDH.negligible_inv_order`: inverse group-order negligibility
  under `InvDBDH`.
* `Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsPreEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_bbsPreWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.indcpaOn_bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_bbsWordEncrypt`: encoded and multi-challenge
  word IND-CPA security for `BBS` under `DDH` (with one published re-key and single-key).
* `Cslib.Crypto.ProxyReEncryption.indcpaOn_afghLevel1PreEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghLevel1PreWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.indcpaOn_afghEncrypt₁Encoded`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghWordEncrypt₁`: encoded and multi-challenge
  word IND-CPA security for `AFGH` level 1 under `DecisionBDH` for symmetric pairings.
* `Cslib.Crypto.ProxyReEncryption.indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghLevel2PreWordEncrypt_of_invDBDH`,
  `Cslib.Crypto.ProxyReEncryption.indcpaOn_afghEncrypt₂Encoded_of_invDBDH`,
  `Cslib.Crypto.ProxyReEncryption.wordINDCPAOracle_afghWordEncrypt₂_of_invDBDH`: encoded and
  multi-challenge word IND-CPA security steps for `AFGH` level 2 under `InvDBDH`.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared PMF, uniform-bijection, and `INDCPAOn` reduction helpers -/

section Helpers

private theorem pmf_bind_swap_third {α β γ δ : Type*} (p : PMF α) (q : PMF β)
    (r : PMF γ) (f : α → β → γ → PMF δ) :
    (p.bind fun a => q.bind fun b => r.bind fun c => f a b c) =
      r.bind fun c => p.bind fun a => q.bind fun b => f a b c := by
  trans p.bind fun a => r.bind fun c => q.bind fun b => f a b c
  · refine PMF.bind_congr_on_support _ _ _ fun a _ => PMF.bind_comm _ _ _
  · exact PMF.bind_comm _ _ _

private theorem bind_uniform_mul_left {q : ℕ} [Fact q.Prime] {a : ZMod q} (ha : a ≠ 0)
    (f : ZMod q → Game) :
    (PMF.uniformOfFintype (ZMod q)).bind (fun x => f (a * x)) =
      (PMF.uniformOfFintype (ZMod q)).bind f :=
  Probability.PMF.uniformOfFintype_bind_bijective (mul_right_injective₀ ha).bijective_of_finite
    fun _ => rfl

private theorem bind_uniform_add_mul_smul_eq (q : ℕ) [Fact q.Prime] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] (g m : G) (hm : ∃ x₀ : ZMod q, x₀ • g = m) {c : ZMod q} (hc : c ≠ 0)
    (k : G → Game) :
    (PMF.uniformOfFintype (ZMod q)).bind (fun x => k (m + (c * x) • g)) =
      (PMF.uniformOfFintype (ZMod q)).bind (fun y => k (y • g)) := by
  obtain ⟨x₀, rfl⟩ := hm
  have hinj : Function.Injective (fun x : ZMod q => x₀ + c * x) := fun x y h =>
    mul_left_cancel₀ hc (add_left_cancel h)
  refine Probability.PMF.uniformOfFintype_bind_bijective hinj.bijective_of_finite fun x => ?_
  rw [add_smul]

/-- Generic bit-guessing reduction wrapper: runs `adversary.choose n pk`, filters by `valid`,
constructs a challenge ciphertext via `mkCt` on `if bit then m₁ else m₀`, and runs
`adversary.guess`. -/
private noncomputable def runCPAOnReduction {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (mkCt : Msg → ProbComp (List Bool)) : ProbComp Bool := do
  let choice ← adversary.choose n pk
  if valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
    let ct ← mkCt (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)
    adversary.guess n (ChoiceOut.state choice) ct
  else pure false

private noncomputable def runCPAOnGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (ctLaw : Msg → PMF (List Bool)) : Game :=
  (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
    if valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
      (ctLaw (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)).bind fun ct =>
        ProbComp.eval (adversary.guess n (ChoiceOut.state choice) ct)
    else PMF.pure false

private theorem eval_runCPAOnReduction {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (mkCt : Msg → ProbComp (List Bool)) :
    ProbComp.eval (runCPAOnReduction valid bit adversary pk n mkCt) =
      runCPAOnGame valid bit adversary pk n (fun m => ProbComp.eval (mkCt m)) := by
  simp only [runCPAOnReduction, runCPAOnGame, pmf_norm, apply_ite ProbComp.eval]

private theorem eval_gameOn_eq_bind_runCPAOnGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid keyGen encrypt adversary bit n) =
      ((ProbComp.eval (keyGen n)).map Prod.fst).bind fun pk =>
        runCPAOnGame valid bit adversary pk n fun m => ProbComp.eval (encrypt n pk m) := by
  simp only [gameOn, runCPAOnGame, pmf_norm, apply_ite ProbComp.eval]

private theorem runCPAOnGame_bind_right {Msg α : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (bit : Bool)
    (adversary : AdversaryOf Msg) (pk : List Bool) (n : ℕ)
    (p : PMF α) (ctLaw : Msg → α → PMF (List Bool)) :
    runCPAOnGame valid bit adversary pk n (fun m => p.bind (ctLaw m)) =
      p.bind fun x => runCPAOnGame valid bit adversary pk n (fun m => ctLaw m x) := by
  simp only [runCPAOnGame]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  by_cases hv : valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte, PMF.bind_bind]
  · simp [hv, PMF.bind_const]

private theorem runCPAOnGame_bind_sampleExp
    (valid : ℕ → List Bool → List Bool → List Bool → Bool) (bit : Bool)
    (adversary : AdversaryOf (List Bool)) (pk : List Bool) (n : ℕ)
    {enc : List Bool → ProbComp (List Bool)} {F : PrimeOrderGroupFamily} {d : F.Desc}
    {ctOf : List Bool → ℕ → List Bool}
    (henc : ∀ m, ProbComp.eval (enc m) =
      (ProbComp.eval (F.sampleExp n d)).bind fun r => PMF.pure (ctOf m r)) :
    runCPAOnGame valid bit adversary pk n (fun m => ProbComp.eval (enc m)) =
      (ProbComp.eval (F.sampleExp n d)).bind fun r =>
        runCPAOnGame valid bit adversary pk n fun m => PMF.pure (ctOf m r) := by
  trans runCPAOnGame valid bit adversary pk n fun m =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r => PMF.pure (ctOf m r)
  · congr 1
    exact funext henc
  · exact runCPAOnGame_bind_right valid bit adversary pk n (ProbComp.eval (F.sampleExp n d)) _

private theorem runCPAOnGame_bind_uniform_hide (F : PrimeOrderGroupFamily) (d : F.Desc)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (adversary : AdversaryOf (List Bool)) (pk : List Bool) (n : ℕ)
    (hsound : ∀ m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode d) ∧ m₁ ∈ Set.range (F.encode d))
    {c : ZMod (F.order d)} (hc : c ≠ 0) (wrap : List Bool → PMF (List Bool)) (bit : Bool) :
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun x =>
      runCPAOnGame valid bit adversary pk n fun m =>
        wrap (F.add (d, m, F.encode d ((c * x) • F.generator d)))) =
      (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
        if valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (wrap (F.encode d (y • F.generator d))).bind fun ct =>
              ProbComp.eval (adversary.guess n (ChoiceOut.state choice) ct)
        else PMF.pure false := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [runCPAOnGame]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
  by_cases hv : valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) = true
  · simp only [hv, ↓reduceIte]
    obtain ⟨⟨e₀, he₀⟩, ⟨e₁, he₁⟩⟩ :=
      hsound (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) hv
    let e := if bit then e₁ else e₀
    have he :
        (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice) = F.encode d e := by
      cases bit <;> simp [e, he₀, he₁]
    simp only [he, F.add_encode]
    exact bind_uniform_add_mul_smul_eq (F.order d) (F.generator d) e
      (F.smul_generator_surjective d e) hc fun g =>
        (wrap (F.encode d g)).bind fun ct =>
          ProbComp.eval (adversary.guess n (ChoiceOut.state choice) ct)
  · simp [hv, PMF.bind_const]

private theorem advantage_uniform_hide_ne_zero_le (F : PrimeOrderGroupFamily) (d : F.Desc)
    {α : Type*} (outer : PMF α) (pkOf : α → List Bool)
    (wrap : ZMod (F.order d) → α → List Bool → PMF (List Bool))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (adversary : AdversaryOf (List Bool)) (n : ℕ)
    (hsound : ∀ pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode d) ∧ m₁ ∈ Set.range (F.encode d)) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        outer.bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
            runCPAOnGame valid false adversary (pkOf x) n fun m =>
              wrap c x (F.add (d, m, F.encode d ((c * γ) • F.generator d))))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
        outer.bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
            runCPAOnGame valid true adversary (pkOf x) n fun m =>
              wrap c x (F.add (d, m, F.encode d ((c * γ) • F.generator d)))) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simpa only [Finset.card_singleton, Nat.cast_one, ZMod.card, one_div] using
    Game.advantage_bind_uniformOfFintype_of_notMem_le ({0} : Finset (ZMod (F.order d)))
      (fun c => outer.bind fun x => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        runCPAOnGame valid false adversary (pkOf x) n fun m =>
          wrap c x (F.add (d, m, F.encode d ((c * γ) • F.generator d))))
      (fun c => outer.bind fun x => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
        runCPAOnGame valid true adversary (pkOf x) n fun m =>
          wrap c x (F.add (d, m, F.encode d ((c * γ) • F.generator d))))
      fun c hc => PMF.bind_congr_on_support _ _ _ fun x _ => by
        have hc0 : c ≠ 0 := by simpa only [Finset.mem_singleton] using hc
        exact (runCPAOnGame_bind_uniform_hide F d adversary (pkOf x) n (hsound (pkOf x)) hc0
          (wrap c x) false).trans
          (runCPAOnGame_bind_uniform_hide F d adversary (pkOf x) n (hsound (pkOf x)) hc0
            (wrap c x) true).symm

private theorem isPPTOn_runCPAOnReduction {Chall Msg : Type} {encC : Chall ↪ List Bool}
    {encMsg : Msg ↪ List Bool}
    {sec : Chall → ℕ} {pk : Chall → List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {bit : Bool}
    {adversary : AdversaryOf Msg}
    {mkCt : Chall → Msg → ProbComp (List Bool)}
    (hsec : ComputableInPolyTime sec encC encUnary)
    (hpk : ComputableInPolyTime pk encC encBits)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool)
    (hmkCt : IsPPTOn (encProd encC encMsg) encBits fun x => mkCt x.1 x.2)
    (hA : adversary.IsPPT encMsg) :
    IsPPTOn encC encBool fun x =>
      runCPAOnReduction valid bit adversary (pk x) (sec x) (mkCt x) := by
  have hchoose := hA.choose.on
  have hguess := hA.guess
  dsimp only [encChallengePairInput, encChoiceOut] at hvalid hchoose hguess ⊢
  cases bit <;> dsimp only [runCPAOnReduction] <;>
    realize_ppt [ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.state]

private theorem isPPTOn_mkPkRunCPAOn {Chall : Type} {encC : Chall ↪ List Bool}
    {sec : Chall → ℕ} {mkPk : Chall → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {bit : Bool}
    {adversary : AdversaryOf (List Bool)}
    {mkCt : Chall → List Bool → ProbComp (List Bool)}
    (hsec : ComputableInPolyTime sec encC encUnary)
    (hmkPk : IsPPTOn encC encBits mkPk)
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hmkCt : IsPPTOn (encProd encC encBits) encBits fun p => mkCt p.1 p.2)
    (hA : adversary.IsPPT encBits) :
    IsPPTOn encC encBool (fun x => do
      let pk ← mkPk x
      runCPAOnReduction valid bit adversary pk (sec x) (mkCt x)) := by
  have hrun : IsPPTOn (encProd encC encBits) encBool (fun p =>
      runCPAOnReduction valid bit adversary p.2 (sec p.1) (mkCt p.1)) :=
    isPPTOn_runCPAOnReduction (by polytime) (by polytime) hvalid
      (hmkCt.preprocess (by polytime : ComputableInPolyTime
        (fun p : (Chall × List Bool) × List Bool => (p.1.1, p.2))
        (encProd (encProd encC encBits) encBits) (encProd encC encBits))) hA
  realize_ppt

private theorem advantage_indcpaOn_of_symmetric_hop (gF gT rF rT iF iT : Game)
    {B R : ℝ≥0} (hRF : Game.advantage gF rF ≤ B) (hRT : Game.advantage gT rT ≤ B)
    (hI : Game.advantage iF iT ≤ R) :
    Game.advantage gF gT ≤ Game.advantage rF iF + Game.advantage rT iT + (R + (B + B)) := by
  have h1 : Game.advantage gF rT ≤
      Game.advantage gF iF + (Game.advantage iF iT + Game.advantage iT rT) :=
    (Game.advantage_triangle gF iF rT).trans (add_le_add le_rfl (Game.advantage_triangle iF iT rT))
  have h2 : Game.advantage gF gT ≤ Game.advantage gF rT + Game.advantage rT gT :=
    Game.advantage_triangle gF rT gT
  have h3 : Game.advantage gF iF ≤ B + Game.advantage rF iF :=
    (Game.advantage_triangle gF rF iF).trans (add_le_add hRF le_rfl)
  rw [Game.advantage_comm iT rT] at h1
  rw [Game.advantage_comm rT gT] at h2
  calc Game.advantage gF gT
      ≤ Game.advantage gF rT + Game.advantage gT rT := h2
    _ ≤ (Game.advantage gF iF + (Game.advantage iF iT + Game.advantage rT iT)) + B :=
          add_le_add h1 hRT
    _ ≤ ((B + Game.advantage rF iF) + (R + Game.advantage rT iT)) + B :=
          add_le_add (add_le_add h3 (add_le_add hI le_rfl)) le_rfl
    _ = Game.advantage rF iF + Game.advantage rT iT + (R + (B + B)) := by ring

private theorem indcpaOn_of_symmetric_reduction
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (adv : AdversaryOf (List Bool))
    (realG randG : Bool → ℕ → Game) {B R : ℕ → ℝ≥0}
    (hB : Negligible B) (hR : Negligible R)
    (hReal : ∀ bit n, Game.advantage (ProbComp.eval (gameOn valid keyGen encrypt adv bit n))
      (realG bit n) ≤ B n)
    (hRand : ∀ n, Game.advantage (randG false n) (randG true n) ≤ R n)
    (hF : Negligible fun n => Game.advantage (realG false n) (randG false n))
    (hT : Negligible fun n => Game.advantage (realG true n) (randG true n)) :
    Negligible (Encryption.advantage (gameOn valid keyGen encrypt adv)) := by
  negligible using fun n =>
    advantage_indcpaOn_of_symmetric_hop _ _ _ _ _ _ (hReal false n) (hReal true n) (hRand n)

/-- Project single-key `INDCPAOn` security directly from a published-re-key bundle whose
`undelimit` marginal equals `keyGen`'s public-key marginal. -/
private theorem indcpaOn_of_undelimit_pkBundle
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen preKeyGen : ℕ → ProbComp (List Bool × List Bool)}
    {enc : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hmarg : ∀ n, (ProbComp.eval (preKeyGen n)).map (undelimit ∘ Prod.fst) =
      (ProbComp.eval (keyGen n)).map Prod.fst)
    (hpre : INDCPAOn (fun n pk m₀ m₁ => valid n (undelimit pk) m₀ m₁) encBits preKeyGen
      (fun n pk m => enc n (undelimit pk) m)) :
    INDCPAOn valid encBits keyGen enc := by
  intro adv hA
  let advPre : AdversaryOf (List Bool) :=
    { choose := fun n pk => adv.choose n (undelimit pk)
      guess := adv.guess }
  have hAPre : advPre.IsPPT encBits :=
    ⟨hA.choose.on.preprocess (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.1, undelimit p.2))
      (encProd encUnary encBits) (encProd encUnary encBits)), hA.guess⟩
  have hgame (bit : Bool) (n : ℕ) :
      ProbComp.eval (gameOn valid keyGen enc adv bit n) =
        ProbComp.eval (gameOn (fun n pk m₀ m₁ => valid n (undelimit pk) m₀ m₁)
          preKeyGen (fun n pk m => enc n (undelimit pk) m) advPre bit n) := by
    rw [eval_gameOn_eq_bind_runCPAOnGame, eval_gameOn_eq_bind_runCPAOnGame, ← hmarg n,
      PMF.bind_map, PMF.bind_map]
    rfl
  have _ := hvalid
  simpa only [Encryption.advantage, hgame false, hgame true] using hpre advPre hAPre

private theorem computableInPolyTime_valid_undelimit
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool) :
    ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n (undelimit pk) m₀ m₁)
      (encChallengePairInput encBits) encBool := by
  dsimp only [encChallengePairInput] at hvalid ⊢
  polytime

private theorem bbs_rekey_natCast_val_eq (q : ℕ) (hq : q.Prime) {a t : ZMod q} (ha : a ≠ 0) :
    BinaryGcd.modInv a.val q * (a * t).val % q = t.val := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : 0 < a.val := ZMod.val_pos.mpr ha
  have halt : a.val < q := ZMod.val_lt a
  have hinv : ((BinaryGcd.modInv a.val q : ℕ) : ZMod q) = (a.val : ZMod q)⁻¹ :=
    BinaryGcd.natCast_modInv_eq_inv hq.pos
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha0 halt)).symm
  have h1 : ((BinaryGcd.modInv a.val q * (a * t).val % q : ℕ) : ZMod q) = t := by
    push_cast [ZMod.natCast_mod, hinv, ZMod.natCast_zmod_val]
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  calc BinaryGcd.modInv a.val q * (a * t).val % q
      = ((BinaryGcd.modInv a.val q * (a * t).val % q : ℕ) : ZMod q).val :=
          (ZMod.val_cast_of_lt (Nat.mod_lt _ hq.pos)).symm
    _ = t.val := congrArg ZMod.val h1

private def validGroupBit (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ) (_ : List Bool)
    (m₀ m₁ : List Bool) : Bool :=
  decide (m₀ = F.encodeBit (d n) false ∨ m₀ = F.encodeBit (d n) true) &&
    decide (m₁ = F.encodeBit (d n) false ∨ m₁ = F.encodeBit (d n) true)

private theorem computableInPolyTime_validGroupBit {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
      validGroupBit F d p.1 p.2.1 p.2.2.1 p.2.2.2) (encChallengePairInput encBits) encBool := by
  have := F.computableInPolyTime_encodeBit
  dsimp only [validGroupBit, encChallengePairInput]
  polytime

private theorem sound_validGroupBit {F : PrimeOrderGroupFamily} (d : ℕ → F.Desc)
    (n : ℕ) (pk m₀ m₁ : List Bool) (hv : validGroupBit F d n pk m₀ m₁ = true) :
    m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n)) := by
  simp only [validGroupBit, Bool.and_eq_true, decide_eq_true_eq,
    F.encodeBit_eq_encode_bitElement] at hv
  constructor
  · rcases hv.1 with rfl | rfl <;> exact ⟨_, rfl⟩
  · rcases hv.2 with rfl | rfl <;> exact ⟨_, rfl⟩

private theorem indcpaBit_of_indcpaOn_encoded
    {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encEncoded : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (henc : ∀ valid : ℕ → List Bool → List Bool → List Bool → Bool,
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
        valid p.1 p.2.1 p.2.2.1 p.2.2.2) (encChallengePairInput encBits) encBool →
      (∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
        m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) →
      INDCPAOn valid encBits keyGen encEncoded) :
    INDCPA keyGen (fun n pk b => encEncoded n pk (F.encodeBit (d n) b)) := by
  have hEnc := henc (validGroupBit F d) (computableInPolyTime_validGroupBit hd)
    (sound_validGroupBit d)
  intro adv hA
  let advEnc : AdversaryOf (List Bool) :=
    { choose := fun n pk => (fun c => ((F.encodeBit (d n) (ChoiceOut.msg₀ c),
          F.encodeBit (d n) (ChoiceOut.msg₁ c)), ChoiceOut.state c)) <$> adv.choose n pk
      guess := adv.guess }
  have hAEnc : advEnc.IsPPT encBits := by
    refine ⟨hA.choose.on.map_with ?_, hA.guess⟩
    have := F.computableInPolyTime_encodeBit
    dsimp only [encChoiceOut]
    polytime [ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.state]
  have hgame (bit : Bool) (n : ℕ) :
      ProbComp.eval (game keyGen (fun n pk b => encEncoded n pk (F.encodeBit (d n) b))
        adv bit n) =
        ProbComp.eval (gameOn (validGroupBit F d) keyGen encEncoded advEnc bit n) := by
    simp only [game, gameOn, advEnc, pmf_norm, apply_ite ProbComp.eval]
    refine PMF.bind_congr_on_support _ _ _ fun keys _ =>
      PMF.bind_congr_on_support _ _ _ fun choice _ => ?_
    have hv : validGroupBit F d n keys.1 (F.encodeBit (d n) (ChoiceOut.msg₀ choice))
        (F.encodeBit (d n) (ChoiceOut.msg₁ choice)) = true := by
      cases hm0 : ChoiceOut.msg₀ choice <;> cases hm1 : ChoiceOut.msg₁ choice <;>
        simp [validGroupBit]
    rw [hv]
    cases bit <;> simp
  simpa only [Encryption.advantage, hgame false, hgame true] using hEnc advEnc hAEnc

private theorem wordINDCPAOracle_of_indcpaOn_encoded
    {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encEncoded : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hkg : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencBit : IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => encEncoded x.1 x.2.1 (F.encodeBit (d x.1) x.2.2)))
    (henc : ∀ valid : ℕ → List Bool → List Bool → List Bool → Bool,
      ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
        valid p.1 p.2.1 p.2.2.1 p.2.2.2) (encChallengePairInput encBits) encBool →
      (∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
        m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) →
      INDCPAOn valid encBits keyGen encEncoded) :
    WordINDCPAOracle keyGen
      (bitwiseEncrypt fun n pk b => encEncoded n pk (F.encodeBit (d n) b)) :=
  ((indcpaBit_of_indcpaOn_encoded hd henc).wordINDCPA_bitwiseEncrypt hkg hencBit).wordINDCPAOracle
    (isPPTOn_bitwiseEncrypt hencBit)

end Helpers

/-! ### Novel inverse-exponent assumption `InvDBDH` for `AFGH` level-2 security -/

/-- The input of an `InvDBDH` distinguisher: security parameter `n`, group parameters `d`, base
public key element `u₀ : P.G₀.Carrier d`, and candidate target element `z : P.GT.Carrier d`. -/
structure InvDBDHInput (P : PairingGroupFamily) where
  /-- Security parameter passed in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Public element `α • g₀`. -/
  basePublic : P.G₀.Carrier groupParameters
  /-- Candidate target element (`α⁻¹ • gT` in real, independent `δ • gT` in random). -/
  candidateTarget : P.GT.Carrier groupParameters

/-- Framing encoding of `InvDBDHInput P`. -/
enc_structure encInvDBDHInput (P : PairingGroupFamily) : InvDBDHInput P where
  secParam : encUnary, groupParameters : P.G₀.encDesc,
  basePublic : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  candidateTarget : (P.GT.encode groupParameters) using (P.GT.encode_injective groupParameters)

/-- Distinguisher for `InvDBDH`. -/
abbrev InvDBDHDistinguisher (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool

/-- Uniform strict-PPT predicate on `InvDBDHDistinguisher P`. -/
def InvDBDHDistinguisher.IsPPT {P : PairingGroupFamily}
    (distinguisher : InvDBDHDistinguisher P) : Prop :=
  IsPPTOn (encInvDBDHInput P) encBool fun x =>
    distinguisher x.secParam x.groupParameters x.basePublic x.candidateTarget

/-- Composition lemma: an `InvDBDHDistinguisher.IsPPT` distinguisher run on polytime-computed
inputs is uniform strict PPT. -/
theorem InvDBDHDistinguisher.IsPPT.comp {P : PairingGroupFamily}
    {distinguisher : InvDBDHDistinguisher P} (hD : distinguisher.IsPPT)
    {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {d : α → P.G₀.Desc}
    {u : (a : α) → P.G₀.Carrier (d a)} {z : (a : α) → P.GT.Carrier (d a)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hu : ComputableInPolyTime (fun a => P.G₀.encode (d a) (u a)) enc encBits)
    (hz : ComputableInPolyTime (fun a => P.GT.encode (d a) (z a)) enc encBits) :
    IsPPTOn enc encBool fun a => distinguisher (n a) (d a) (u a) (z a) :=
  IsPPTOn.preprocess hD (encInvDBDHInput_mk_polyTime P hn hd hu hz)

/-- Real experiment of `InvDBDH` inside one group `d`: draws `α ← ZMod (P.G₀.order d)` uniformly
and runs `D` on `(α • g₀, α⁻¹ • gT)` (where `0⁻¹ = 0`). -/
noncomputable def invDbdhRealExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    ProbComp.eval (D (α • P.G₀.generator d) (α⁻¹ • P.GT.generator d))

/-- Random experiment of `InvDBDH` inside one group `d`: draws independent `α, δ ← ZMod q` and
runs `D` on `(α • g₀, δ • gT)`. -/
noncomputable def invDbdhRandomExperiment (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : P.G₀.Carrier d → P.GT.Carrier d → ProbComp Bool) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
      ProbComp.eval (D (α • P.G₀.generator d) (δ • P.GT.generator d))

/-- Real `InvDBDH` game averaged over `setup n`. -/
noncomputable def invDbdhRealGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (D : InvDBDHDistinguisher P) (n : ℕ) : Game :=
  (setup n).bind fun d => invDbdhRealExperiment P d (D n d)

/-- Random `InvDBDH` game averaged over `setup n`. -/
noncomputable def invDbdhRandomGame (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (D : InvDBDHDistinguisher P) (n : ℕ) : Game :=
  (setup n).bind fun d => invDbdhRandomExperiment P d (D n d)

/-- The Decisional Inverse Bilinear Diffie–Hellman assumption (`InvDBDH`) for pairing family `P`
and setup law `setup`: every uniform strict-PPT distinguisher has negligible advantage separating
`(1ⁿ, d, α • g₀, α⁻¹ • gT)` from `(1ⁿ, d, α • g₀, δ • gT)` for uniform `α, δ ← ZMod (order d)`
(with `0⁻¹ = 0` in `ZMod (order d)`).

This assumption is novel to this library:
* **Relation to `q`-DBDHI and `PairingGroupFamily.DecisionBDH`:** it is the `degree = 1`
  specialization of `PairingGroupFamily.QDBDHI` with `α • g₁` omitted, matching the symmetric
  `1`-DBDHI target problem of Dodis and Yampolskiy (PKC 2005) when `G₀ = G₁` and `setup` is
  efficiently samplable, up to including `α = 0` via `0⁻¹ = 0`. No implication to or from
  `PairingGroupFamily.DecisionBDH` is proved here.
* **Plausibility:** in the generic bilinear group model on cryptographic pairing families with
  efficiently samplable nondegenerate `setup`, pairing `g₀` or `α • g₀` with `g₁` produces only
  target-group multiples `c₀ • gT + c₁ • (α • gT)` of degree at most `1` in `α`, never `α⁻¹ • gT`.
* **Near-equivalence to `AFGH` level-2 IND-CPA:** under `pk = α • g₀`, a level-2 ciphertext
  `(r • (α • g₀), m + r • gT)` rewrites via `ρ = r * α` (for `α ≠ 0`) as
  `(ρ • g₀, m + ρ • (α⁻¹ • gT))`, so `InvDBDH` and single-key `AFGH` level-2 IND-CPA are
  essentially equivalent up to the `1 / order` and `2⁻ⁿ` exponent-sampling gaps. -/
def InvDBDH (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  Game.Indistinguishable (invDbdhRealGame P setup) (invDbdhRandomGame P setup)
    InvDBDHDistinguisher.IsPPT

/-- Private identity test for `InvDBDH`: accepts iff `u = 0` and `z = 0`. -/
private def invDbdhIdentityTest (P : PairingGroupFamily) : InvDBDHDistinguisher P :=
  fun _ _ u z => pure (decide (u = 0) && decide (z = 0))

private theorem isPPT_invDbdhIdentityTest (P : PairingGroupFamily) :
    (invDbdhIdentityTest P).IsPPT := by
  have hd := encInvDBDHInput_groupParameters_polyTime P .id'
  refine (((encInvDBDHInput_basePublic_polyTime P .id').beq
    (P.G₀.computableInPolyTime_encode_zero hd)).bool_and'
    ((encInvDBDHInput_candidateTarget_polyTime P .id').beq
      (P.GT.toFamily.computableInPolyTime_encode_zero hd))).isPPTOn.congr fun x => ?_
  simp only [invDbdhIdentityTest, ProbComp.eval_pure, Bool.beq_eq_decide_eq,
    (P.G₀.encode_injective _).eq_iff, (P.GT.encode_injective _).eq_iff]

/-- Helper deriving negligible expected inverse group order from `InvDBDH` over arbitrary `setup`.
-/
theorem InvDBDH.negligible_expected_inv_order {P : PairingGroupFamily}
    {setup : ℕ → PMF P.G₀.Desc} (hInv : InvDBDH P setup) :
    Negligible fun n => (∑' d, setup n d * (P.G₀.order d : ℝ≥0∞)⁻¹).toNNReal := by
  refine negligible_of_le ((hInv (invDbdhIdentityTest P) (isPPT_invDbdhIdentityTest P)).const_mul 2)
    fun n => P.G₀.expected_inv_order_le_two_mul_advantage_of_inv_sq (setup n) _ _
      (fun d => ?_) (fun d => ?_)
  · simp only [invDbdhRealExperiment, invDbdhIdentityTest, ProbComp.eval_pure, smul_eq_zero,
      P.G₀.generator_ne_zero, P.GT.generator_ne_zero, or_false, inv_eq_zero, ← Bool.decide_and,
      and_self]
    simpa only [ZMod.card, eq_comm (a := (0 : ZMod (P.G₀.order d)))] using
      Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (P.G₀.order d))
  · simp [invDbdhRandomExperiment, invDbdhIdentityTest, ProbComp.eval_pure, smul_eq_zero,
      P.G₀.generator_ne_zero, P.GT.generator_ne_zero, PMF.bind_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, PMF.pure_apply, ite_and, Finset.sum_ite_eq', ZMod.card]

/-- Helper deriving negligible `(P.G₀.order (d n))⁻¹` from `InvDBDH` on `fun n => PMF.pure (d n)`.
-/
theorem InvDBDH.negligible_inv_order {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P fun n => PMF.pure (d n)) :
    Negligible fun n => (P.G₀.order (d n) : ℝ≥0)⁻¹ := by
  refine hInv.negligible_expected_inv_order.congr fun n => ?_
  simp [PMF.pure_apply]

/-! ### `BBS` IND-CPA security under `DDH` (one published re-key and single-key) -/

section BBS

private noncomputable def bbsPreMkPk (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u : F.Carrier d) : ProbComp (List Bool) := do
  let rkRaw ← F.sampleExp n d
  let rkMod := rkRaw % F.order d
  let pkA := encProd F.encDesc encBits (d, F.encode d u)
  let pkB := encProd F.encDesc encBits (d, F.smul (d, rkMod, F.encode d u))
  return encProd encBits (encProd encBits encBits) (pkA, pkB, encNat rkMod)

private noncomputable def bbsDDHDistinguisher (F : PrimeOrderGroupFamily)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let pk ← bbsPreMkPk F n d u
    runCPAOnReduction valid bit adversary pk n fun m =>
      pure (encProd encBits encBits (F.encode d w, F.add (d, m, F.encode d v)))

private theorem isPPTOn_bbsPreMkPk (F : PrimeOrderGroupFamily) :
    IsPPTOn F.encDDHInput encBits fun x =>
      bbsPreMkPk F x.secParam x.groupParameters x.leftPublic := by
  unfold bbsPreMkPk
  have hsec := F.encDDHInput_secParam_polyTime .id'
  have hd := F.encDDHInput_groupParameters_polyTime .id'
  have hd1 := F.encDDHInput_groupParameters_polyTime (by polytime :
    ComputableInPolyTime Prod.fst (encProd F.encDDHInput encNat) F.encDDHInput)
  have hu1 := F.encDDHInput_leftPublic_polyTime (by polytime :
    ComputableInPolyTime Prod.fst (encProd F.encDDHInput encNat) F.encDDHInput)
  have hmod : ComputableInPolyTime (fun q : F.DDHInput × ℕ => q.2 % F.order q.1.groupParameters)
      (encProd F.encDDHInput encNat) encNat :=
    ComputableInPolyTime.binary_mod' (by polytime) (by polytime)
  have hpost : ComputableInPolyTime (fun q : F.DDHInput × ℕ =>
      let rkMod := q.2 % F.order q.1.groupParameters
      let pkA := encProd F.encDesc encBits
        (q.1.groupParameters, F.encode q.1.groupParameters q.1.leftPublic)
      let pkB := encProd F.encDesc encBits (q.1.groupParameters,
        F.smul (q.1.groupParameters, rkMod, F.encode q.1.groupParameters q.1.leftPublic))
      encProd encBits (encProd encBits encBits) (pkA, pkB, encNat rkMod))
      (encProd F.encDDHInput encNat) encBits := by
    polytime
  exact (F.isPPTOn_sampleExp hsec hd).bind_with hpost.isPPTOn

private theorem isPPT_bbsDDHDistinguisher (F : PrimeOrderGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (bbsDDHDistinguisher F valid adversary bit).IsPPT := by
  have hx : ComputableInPolyTime Prod.fst (encProd F.encDDHInput encBits) F.encDDHInput := by
    polytime
  have hd := F.encDDHInput_groupParameters_polyTime hx
  have hw := F.encDDHInput_candidateShared_polyTime hx
  have hv := F.encDDHInput_rightPublic_polyTime hx
  have hct : ComputableInPolyTime (fun q : F.DDHInput × List Bool =>
      encProd encBits encBits (F.encode q.1.groupParameters q.1.candidateShared,
        F.add (q.1.groupParameters, q.2, F.encode q.1.groupParameters q.1.rightPublic)))
      (encProd F.encDDHInput encBits) encBits := by
    polytime
  exact isPPTOn_mkPkRunCPAOn
    (mkCt := fun (x : F.DDHInput) (m : List Bool) => pure (encProd encBits encBits
      (F.encode x.groupParameters x.candidateShared,
        F.add (x.groupParameters, m, F.encode x.groupParameters x.rightPublic))))
    (F.encDDHInput_secParam_polyTime .id') (isPPTOn_bbsPreMkPk F) hvalid
    (hct.isPPTOn.congr fun _ => rfl) hA

private theorem ddhRandomGame_bbsDDHDistinguisher_eq (F : PrimeOrderGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {d : ℕ → F.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisher F valid adversary false) n =
    F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisher F valid adversary true) n := by
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  have hside (bit : Bool) :
      F.ddhRandomGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisher F valid adversary bit) n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun γ =>
          (ProbComp.eval (bbsPreMkPk F n (d n) (α • F.generator (d n)))).bind fun pk =>
            (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
              if valid n pk (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
                (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun y =>
                  ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
                    (encProd encBits encBits
                      (F.encode (d n) (γ • F.generator (d n)),
                        F.encode (d n) (y • F.generator (d n)))))
              else PMF.pure false := by
    simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup_pure,
      eval_ddhRandomExperiment, bbsDDHDistinguisher, pmf_norm, eval_runCPAOnReduction]
    refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun γ _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun pk _ => ?_
    simpa only [one_mul, PMF.pure_bind] using
      runCPAOnGame_bind_uniform_hide F (d n) adversary pk n (hsound n pk)
        (c := (1 : ZMod (F.order (d n)))) one_ne_zero
        (fun c₂ => PMF.pure (encProd encBits encBits
          (F.encode (d n) (γ • F.generator (d n)), c₂))) bit
  rw [hside false, hside true]

private noncomputable def bbsPreKernel (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α : ZMod (F.order (d n))) (rkMod : ℕ) (β : ZMod (F.order (d n))) : Game :=
  let pkA := encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))
  let pkB := encProd F.encDesc encBits
    (d n, F.encode (d n) ((rkMod : ZMod (F.order (d n))) • (α • F.generator (d n))))
  let pkBundle := encProd encBits (encProd encBits encBits) (pkA, pkB, encNat rkMod)
  runCPAOnGame valid bit adversary pkBundle n fun m => PMF.pure (encProd encBits encBits
    (F.encode (d n) ((α * β) • F.generator (d n)),
      F.add (d n, m, F.encode (d n) (β • F.generator (d n)))))

private noncomputable def bbsPreMidB (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a : ℕ) (bZ β : ZMod (F.order (d n))) : Game :=
  let pkA := encProd F.encDesc encBits
    (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
  let pkB := encProd F.encDesc encBits (d n, F.encode (d n) (bZ • F.generator (d n)))
  let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * bZ.val % F.order (d n))
  runCPAOnGame valid bit adversary
    (encProd encBits (encProd encBits encBits) (pkA, pkB, rk)) n fun m =>
    PMF.pure (encProd encBits encBits
      (F.encode (d n) (((a : ZMod (F.order (d n))) * β) • F.generator (d n)),
        F.add (d n, m, F.encode (d n) (β • F.generator (d n)))))

private theorem eval_bbsPre_gameOn_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (gameOn valid (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) adversary bit n) =
    (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun b =>
          bbsPreMidB F d valid adversary bit n a
            (b : ZMod (F.order (d n))) (r : ZMod (F.order (d n))) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame, BBS.eval_bbsPreKeyGen_fst]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ _ fun a _ =>
    PMF.bind_congr_on_support _ _ _ fun b hb => ?_).trans (pmf_bind_swap_third _ _ _ _)
  have hblt := (F.mem_support_sampleNonzeroExp n (d n) hb).2
  simpa only [bbsPreMidB, ZMod.val_cast_of_lt hblt] using
    runCPAOnGame_bind_sampleExp valid bit adversary _ n fun m => by
      rw [BBS.eval_bbsPreEncryptEncoded_bundle,
        BBS.eval_bbsEncryptEncoded d n (a : ZMod (F.order (d n))) m]

private theorem bbsPre_uniform_rekey_bijection (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    {a : ℕ} (haq : a < F.order (d n)) (ha : (a : ZMod (F.order (d n))) ≠ 0)
    (β : ZMod (F.order (d n))) :
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind
        (fun bZ => bbsPreMidB F d valid adversary bit n a bZ β) =
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun t =>
        bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n))) t.val β := by
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  let aZ : ZMod (F.order (d n)) := a
  have haVal : aZ.val = a := ZMod.val_cast_of_lt haq
  rw [← bind_uniform_mul_left ha]
  refine PMF.bind_congr_on_support _ _ _ fun t _ => ?_
  have hrk : BinaryGcd.modInv a (F.order (d n)) * (aZ * t).val % F.order (d n) = t.val := by
    rw [← haVal]
    exact bbs_rekey_natCast_val_eq (F.order (d n)) (F.prime_order (d n)) ha
  have hpkB : (aZ * t) • F.generator (d n) =
      (t.val : ZMod (F.order (d n))) • (aZ • F.generator (d n)) := by
    rw [ZMod.natCast_zmod_val, mul_comm aZ t, mul_smul]
  dsimp only [bbsPreMidB, bbsPreKernel]
  rw [hrk, hpkB]

private noncomputable def bbsPreG1 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
    (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun b =>
        bbsPreMidB F d valid adversary bit n a (b : ZMod (F.order (d n))) β

private noncomputable def bbsPreG2 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
    (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun bZ =>
        bbsPreMidB F d valid adversary bit n a bZ β

private noncomputable def bbsPreG3 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
    (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
        bbsPreKernel F d valid adversary bit n
          (a : ZMod (F.order (d n))) (rkRaw % F.order (d n)) β

private theorem advantage_bbsPre_hop12 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) adversary bit n))
      (bbsPreG2 F d valid adversary bit n) ≤
      1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  refine (Game.advantage_triangle _ (bbsPreG1 F d valid adversary bit n) _).trans (add_le_add ?_ ?_)
  · rw [eval_bbsPre_gameOn_eq]
    exact F.advantage_bind_sampleExp_le n (d n) fun β =>
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun b =>
          bbsPreMidB F d valid adversary bit n a (b : ZMod (F.order (d n))) β
  · rw [show bbsPreG1 F d valid adversary bit n = _ from pmf_bind_swap_third _ _ _ _,
      show bbsPreG2 F d valid adversary bit n = _ from pmf_bind_swap_third _ _ _ _]
    exact F.advantage_bind_sampleNonzeroExp_le n (d n) fun bZ =>
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
        (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
          bbsPreMidB F d valid adversary bit n a bZ β

private theorem advantage_bbsPre_hop34 (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage (bbsPreG2 F d valid adversary bit n)
      (F.ddhRealGame (fun k => PMF.pure (d k))
        (bbsDDHDistinguisher F valid adversary bit) n) ≤
      1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  refine (Game.advantage_triangle _ (bbsPreG3 F d valid adversary bit n) _).trans (add_le_add ?_ ?_)
  · have hG2 : bbsPreG2 F d valid adversary bit n =
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun t =>
          (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
            (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
              bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n))) t.val β := by
      have hstep : bbsPreG2 F d valid adversary bit n =
          (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
            (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
              (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun t =>
                bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n))) t.val β :=
        PMF.bind_congr_on_support _ _ _ fun β _ =>
          PMF.bind_congr_on_support _ _ _ fun a ha =>
            bbsPre_uniform_rekey_bijection F d valid adversary bit n
              (F.mem_support_sampleNonzeroExp n (d n) ha).2
              (F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) ha) β
      rw [pmf_bind_swap_third] at hstep
      exact hstep.trans (PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_comm _ _ _)
    have hG3 : bbsPreG3 F d valid adversary bit n =
        (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
          (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
            (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
              bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n)))
                ((rkRaw : ZMod (F.order (d n))).val) β :=
      PMF.bind_congr_on_support _ _ _ fun _ _ => by simp only [ZMod.val_natCast]
    rw [hG2, hG3, Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le n (d n) fun t =>
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          bbsPreKernel F d valid adversary bit n (a : ZMod (F.order (d n))) t.val β
  · have hideal :
        F.ddhRealGame (fun k => PMF.pure (d k))
          (bbsDDHDistinguisher F valid adversary bit) n =
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
          (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
            (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
              bbsPreKernel F d valid adversary bit n α (rkRaw % F.order (d n)) β := by
      simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup_pure, eval_ddhRealExperiment,
        bbsDDHDistinguisher, bbsPreMkPk, pmf_norm, eval_runCPAOnReduction, F.smul_encode,
        bbsPreKernel]
      exact (pmf_bind_swap_third _ _ _ _).trans (PMF.bind_comm _ _ _)
    rw [show bbsPreG3 F d valid adversary bit n = _ from PMF.bind_comm _ _ _, hideal]
    exact F.advantage_bind_sampleNonzeroExp_le n (d n) fun α =>
      (ProbComp.eval (F.sampleExp n (d n))).bind fun rkRaw =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          bbsPreKernel F d valid adversary bit n α (rkRaw % F.order (d n)) β

/-- Multi-bit encryption for `BBS` under the fixed two-party `bbsPreKeyGen` public bundle
`(pkA, pkB, rk_{A → B})`. -/
noncomputable abbrev bbsPreWordEncrypt (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (BBS.bbsPreEncryptBit F d)

/-- **Encoded group-element IND-CPA security for `BBS` with one published re-encryption key under
`DDH`**: in the fixed two-party model where `(pkA, pkB, rk_{A → B})` is published (with no
re-encryption/re-key oracles or adaptive corruptions), `(bbsPreKeyGen F d,
bbsPreEncryptEncoded F d)` satisfies `INDCPAOn` for any polytime `valid` admitting only encoded
group elements. -/
theorem indcpaOn_bbsPreEncryptEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) :
    INDCPAOn valid encBits (BBS.bbsPreKeyGen F d) (BBS.bbsPreEncryptEncoded F d) := by
  intro adv hA
  have hB : Negligible fun n =>
      (1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) +
        (1 / 2 ^ n + ((F.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) :=
    (negligible_one_div_two_pow.add (hDDH.negligible_inv_order.add negligible_one_div_two_pow)).add
      (negligible_one_div_two_pow.add (hDDH.negligible_inv_order.add negligible_one_div_two_pow))
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => F.ddhRealGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisher F valid adv bit) n)
    (fun bit n => F.ddhRandomGame (fun k => PMF.pure (d k))
      (bbsDDHDistinguisher F valid adv bit) n)
    hB negligible_zero
    (fun bit n => (Game.advantage_triangle _ (bbsPreG2 F d valid adv bit n) _).trans
      (add_le_add (advantage_bbsPre_hop12 F d valid adv bit n)
        (advantage_bbsPre_hop34 F d valid adv bit n)))
    (fun n => by
      rw [ddhRandomGame_bbsDDHDistinguisher_eq F hsound adv n, Game.advantage_self])
    (hDDH _ (isPPT_bbsDDHDistinguisher F (bit := false) hvalid hA))
    (hDDH _ (isPPT_bbsDDHDistinguisher F (bit := true) hvalid hA))

/-- **Multi-challenge CPA-oracle word IND-CPA security for `BBS` with one published re-encryption
key under `DDH`** (fixed two-party model publishing `(pkA, pkB, rk_{A → B})`, no re-encryption or
re-key oracles). -/
theorem wordINDCPAOracle_bbsPreWordEncrypt {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (BBS.bbsPreKeyGen F d) (bbsPreWordEncrypt F d) :=
  wordINDCPAOracle_of_indcpaOn_encoded hd (BBS.isPPTOn_bbsPreKeyGen hd)
    (BBS.isPPTOn_bbsPreEncryptBit hd) fun _ hv hs => indcpaOn_bbsPreEncryptEncoded hDDH hv hs

/-- **Encoded group-element single-key IND-CPA security for `BBS` under `DDH`**: derived directly
from `indcpaOn_bbsPreEncryptEncoded` by projecting `undelimit pkBundle = pkA`. -/
theorem indcpaOn_bbsEncryptEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (F.encode (d n)) ∧ m₁ ∈ Set.range (F.encode (d n))) :
    INDCPAOn valid encBits (BBS.bbsKeyGen F d) (BBS.bbsEncryptEncoded F d) :=
  indcpaOn_of_undelimit_pkBundle hvalid (BBS.map_undelimit_bbsPreKeyGen d)
    (indcpaOn_bbsPreEncryptEncoded hDDH (computableInPolyTime_valid_undelimit hvalid)
      fun n pk m₀ m₁ h => hsound n (undelimit pk) m₀ m₁ h)

/-- **Multi-challenge CPA-oracle single-key word IND-CPA security for `BBS` (`bbsWordEncrypt`)
under `DDH`**. -/
theorem wordINDCPAOracle_bbsWordEncrypt {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (BBS.bbsKeyGen F d) (BBS.bbsWordEncrypt F d) :=
  wordINDCPAOracle_of_indcpaOn_encoded hd (BBS.isPPTOn_bbsKeyGen hd)
    (BBS.isPPTOn_bbsEncryptBit hd) fun _ hv hs => indcpaOn_bbsEncryptEncoded hDDH hv hs

end BBS

/-! ### `AFGH` Level-1 IND-CPA security under `DecisionBDH` (one published re-key and single-key) -/

section AFGHLevel1

private theorem advantage_bind_sampleExp_uniform_mul_le (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (k : ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun r => k (r : ZMod (F.order d)))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k (β * γ)) ≤
      1 / 2 ^ n + (F.order d : ℝ≥0)⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (Game.advantage_triangle _ ((PMF.uniformOfFintype (ZMod (F.order d))).bind k) _).trans
    (add_le_add (F.advantage_bind_sampleExp_le n d k) ?_)
  rw [Game.advantage_comm]
  simpa only [ZMod.card, one_div] using
    Game.advantage_bind_uniformOfFintype_of_ne_le (0 : ZMod (F.order d))
      (fun β => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ => k (β * γ))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind k)
      fun β hβ => bind_uniform_mul_left hβ k

private noncomputable def afghL1PreMkPk (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d) : ProbComp (List Bool) := do
  let c ← P.G₀.sampleNonzeroExp n d
  let invC := BinaryGcd.modInv c (P.G₀.order d)
  let pkB := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u₀)
  let pkC := encProd P.G₀.encDesc encBits
    (d, P.G₀.smul (d, c, P.G₀.encode d (P.G₀.generator d)))
  let rkCB := P.G₀.smul (d, invC, P.G₀.encode d u₀)
  return encProd encBits (encProd encBits (encProd encBits encBits)) (pkB, encNat c, pkC, rkCB)

private noncomputable def afghL1DBDHDistinguisher (P : PairingGroupFamily)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : P.DBDHDistinguisher :=
  fun n d u₀ _ v₀ w₁ z => do
    let pk ← afghL1PreMkPk P n d u₀
    runCPAOnReduction valid bit adversary pk n fun m =>
      pure (encProd encBits encBits
        (P.GT.encode d z,
          P.GT.toFamily.add (d, m, P.pairEncoded (d, P.G₀.encode d v₀, P.G₁.encode d w₁))))

private theorem isPPTOn_afghL1PreMkPk (P : PairingGroupFamily) :
    IsPPTOn P.encDBDHInput encBits fun x =>
      afghL1PreMkPk P x.secParam x.groupParameters x.leftZero := by
  unfold afghL1PreMkPk
  have hsec := P.encDBDHInput_secParam_polyTime .id'
  have hd := P.encDBDHInput_groupParameters_polyTime .id'
  have hx : ComputableInPolyTime Prod.fst (encProd P.encDBDHInput encNat) P.encDBDHInput := by
    polytime
  have hd1 := P.encDBDHInput_groupParameters_polyTime hx
  have hu1 := P.encDBDHInput_leftZero_polyTime hx
  have hinv := ComputableInPolyTime.binary_modInv' (by polytime :
    ComputableInPolyTime Prod.snd (encProd P.encDBDHInput encNat) encNat)
    (by polytime : ComputableInPolyTime (fun q : P.DBDHInput × ℕ =>
      P.G₀.order q.1.groupParameters) (encProd P.encDBDHInput encNat) encNat)
  have hbundle : ComputableInPolyTime (fun q : P.DBDHInput × ℕ =>
      let invC := BinaryGcd.modInv q.2 (P.G₀.order q.1.groupParameters)
      let pkB := encProd P.G₀.encDesc encBits
        (q.1.groupParameters, P.G₀.encode q.1.groupParameters q.1.leftZero)
      let pkC := encProd P.G₀.encDesc encBits (q.1.groupParameters,
        P.G₀.smul (q.1.groupParameters, q.2,
          P.G₀.encode q.1.groupParameters (P.G₀.generator q.1.groupParameters)))
      let rkCB := P.G₀.smul (q.1.groupParameters, invC,
        P.G₀.encode q.1.groupParameters q.1.leftZero)
      encProd encBits (encProd encBits (encProd encBits encBits)) (pkB, encNat q.2, pkC, rkCB))
      (encProd P.encDBDHInput encNat) encBits := by
    polytime
  exact (P.G₀.isPPTOn_sampleNonzeroExp hsec hd).bind_with hbundle.isPPTOn

private theorem isPPT_afghL1DBDHDistinguisher (P : PairingGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁) (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (afghL1DBDHDistinguisher P valid adversary bit).IsPPT := by
  have hx : ComputableInPolyTime Prod.fst (encProd P.encDBDHInput encBits) P.encDBDHInput := by
    polytime
  have hd := P.encDBDHInput_groupParameters_polyTime hx
  have hz := P.encDBDHInput_candidateTarget_polyTime hx
  have hv := P.encDBDHInput_rightZero_polyTime hx
  have hw := P.encDBDHInput_thirdOne_polyTime hx
  have hct : ComputableInPolyTime (fun q : P.DBDHInput × List Bool =>
      encProd encBits encBits (P.GT.encode q.1.groupParameters q.1.candidateTarget,
        P.GT.toFamily.add (q.1.groupParameters, q.2,
          P.pairEncoded (q.1.groupParameters, P.G₀.encode q.1.groupParameters q.1.rightZero,
            P.G₁.encode q.1.groupParameters q.1.thirdOne))))
      (encProd P.encDBDHInput encBits) encBits := by
    polytime
  exact isPPTOn_mkPkRunCPAOn
    (mkCt := fun (x : P.DBDHInput) (m : List Bool) => pure (encProd encBits encBits
      (P.GT.encode x.groupParameters x.candidateTarget,
        P.GT.toFamily.add (x.groupParameters, m,
          P.pairEncoded (x.groupParameters, P.G₀.encode x.groupParameters x.rightZero,
            P.G₁.encode x.groupParameters x.thirdOne)))))
    (P.encDBDHInput_secParam_polyTime .id') (isPPTOn_afghL1PreMkPk P) hvalid
    (hct.isPPTOn.congr fun _ => rfl) hA

private theorem pairEncoded_smul_smul_dbdh (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β γ : ZMod (P.G₀.order d)) :
    P.pairEncoded (d, P.G₀.encode d (β • P.G₀.generator d), P.G₁.encode d (γ • P.G₁.generator d)) =
      P.GT.encode d ((β * γ) • P.GT.generator d) := by
  rw [P.pairEncoded_encode, P.pair_smul_generator_smul_generator]

private theorem advantage_dbdhRandomGame_afghL1_le (P : PairingGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {d : ℕ → P.G₀.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    Game.advantage
      (P.dbdhRandomGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisher P valid adversary false) n)
      (P.dbdhRandomGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisher P valid adversary true) n) ≤
      (P.G₀.order (d n) : ℝ≥0)⁻¹ := by
  let q := P.G₀.order (d n)
  let outer : PMF (ZMod q × List Bool) :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
        (ProbComp.eval (afghL1PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
          PMF.pure (δ, pk)
  have hside (bit : Bool) :
      P.dbdhRandomGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisher P valid adversary bit) n =
      (PMF.uniformOfFintype (ZMod q)).bind fun β =>
        outer.bind fun x =>
          (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            runCPAOnGame valid bit adversary x.2 n fun m =>
              PMF.pure (encProd encBits encBits
                (P.GT.encode (d n) (x.1 • P.GT.generator (d n)),
                  P.GT.toFamily.add (d n, m,
                    P.GT.encode (d n) ((β * γ) • P.GT.generator (d n))))) := by
    simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup_pure, eval_dbdhRandomExperiment,
      afghL1DBDHDistinguisher, outer, pmf_norm, eval_runCPAOnReduction, pairEncoded_smul_smul_dbdh]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun β _ =>
      PMF.bind_congr_on_support _ _ _ fun α _ => ?_
    rw [PMF.bind_comm]
    exact PMF.bind_congr_on_support _ _ _ fun δ _ => PMF.bind_comm _ _ _
  rw [hside false, hside true]
  exact advantage_uniform_hide_ne_zero_le P.GT.toFamily (d n) outer Prod.snd
    (fun _ x c₂ => PMF.pure (encProd encBits encBits
      (P.GT.encode (d n) (x.1 • P.GT.generator (d n)), c₂)))
    adversary n (hsound n)

private theorem eval_afghL1Pre_gameOn_eq (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid (AFGH.afghLevel1PreKeyGen P d)
      (AFGH.afghLevel1PreEncryptEncoded P d) adversary bit n) =
    (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        (ProbComp.eval
            (afghL1PreMkPk P n (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))).bind
          fun pk =>
            runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
              (P.GT.encode (d n)
                (((b : ZMod (P.G₀.order (d n))) * (r : ZMod (P.G₀.order (d n)))) •
                  P.GT.generator (d n)),
                P.GT.toFamily.add (d n, m,
                  P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame, AFGH.eval_afghLevel1PreKeyGen_fst]
  simp only [afghL1PreMkPk, pmf_norm, P.G₀.smul_encode, smul_smul]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  obtain ⟨hc1, hcq⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) hc
  have hinv : ((BinaryGcd.modInv c (P.G₀.order (d n)) : ℕ) : ZMod (P.G₀.order (d n))) =
      (c : ZMod (P.G₀.order (d n)))⁻¹ :=
    BinaryGcd.natCast_modInv_eq_inv (P.G₀.prime_order (d n)).pos
      ((P.G₀.prime_order (d n)).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc1 hcq)).symm
  rw [hinv]
  exact runCPAOnGame_bind_sampleExp valid bit adversary _ n fun m => by
    rw [AFGH.eval_afghLevel1PreEncryptEncoded_bundle,
      AFGH.eval_afghEncrypt₁Encoded hsym d n (b : ZMod (P.G₀.order (d n))) m]

private theorem advantage_afghL1Pre_dbdhReal_le (P : PairingGroupFamily) (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (gameOn valid (AFGH.afghLevel1PreKeyGen P d)
        (AFGH.afghLevel1PreEncryptEncoded P d) adversary bit n))
      (P.dbdhRealGame (fun k => PMF.pure (d k))
        (afghL1DBDHDistinguisher P valid adversary bit) n) ≤
      (1 / 2 ^ n + (P.G₀.order (d n) : ℝ≥0)⁻¹) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  rw [eval_afghL1Pre_gameOn_eq P hsym d valid adversary bit n]
  let K (α r : ZMod (P.G₀.order (d n))) : Game :=
    (ProbComp.eval (afghL1PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
      runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
        (P.GT.encode (d n) ((α * r) • P.GT.generator (d n)),
          P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r • P.GT.generator (d n)))))
  let mid : Game :=
    (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun γ =>
          K (b : ZMod (P.G₀.order (d n))) (β * γ)
  refine (Game.advantage_triangle _ mid _).trans (add_le_add ?_ ?_)
  · rw [PMF.bind_comm, show mid =
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun γ =>
            (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
              K (b : ZMod (P.G₀.order (d n))) (β * γ) from
      (PMF.bind_comm _ _ _).trans (PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_comm _ _ _)]
    exact advantage_bind_sampleExp_uniform_mul_le P.G₀ n (d n) fun r =>
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
        K (b : ZMod (P.G₀.order (d n))) r
  · have hideal :
        P.dbdhRealGame (fun k => PMF.pure (d k))
          (afghL1DBDHDistinguisher P valid adversary bit) n =
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun β =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun γ =>
              K α (β * γ) := by
      simp only [PairingGroupFamily.dbdhRealGame, Game.withSetup_pure, eval_dbdhRealExperiment,
        afghL1DBDHDistinguisher, pmf_norm, eval_runCPAOnReduction, pairEncoded_smul_smul_dbdh,
        mul_assoc, K]
    rw [hideal]
    exact P.G₀.advantage_bind_sampleNonzeroExp_le n (d n) fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun γ => K α (β * γ)

/-- Multi-bit level-1 encryption for `AFGH` under `afghLevel1PreKeyGen`'s fixed-party public
bundle `(pkB, skC, pkC, rk_{C → B})`. -/
noncomputable abbrev afghLevel1PreWordEncrypt (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (AFGH.afghLevel1PreEncryptBit P d)

/-- **Encoded target-group IND-CPA security for `AFGH` level 1 with one published re-key from a
fixed corrupted delegator under `DecisionBDH`** (symmetric pairings `P.G₁ = P.G₀.self`): holds
when `(pkB, skC, pkC, rk_{C → B})` is published (single-challenge IND-CPA in the fixed-party
model, with no re-encryption/re-key oracles or adaptive corruptions). -/
theorem indcpaOn_afghLevel1PreEncryptEncoded {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghLevel1PreKeyGen P d)
      (AFGH.afghLevel1PreEncryptEncoded P d) := by
  intro adv hA
  have hB : Negligible fun n =>
      (1 / 2 ^ n + (P.G₀.order (d n) : ℝ≥0)⁻¹) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) :=
    (negligible_one_div_two_pow.add hDBDH.negligible_inv_order).add
      (hDBDH.negligible_inv_order.add negligible_one_div_two_pow)
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => P.dbdhRealGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisher P valid adv bit) n)
    (fun bit n => P.dbdhRandomGame (fun k => PMF.pure (d k))
      (afghL1DBDHDistinguisher P valid adv bit) n)
    hB hDBDH.negligible_inv_order
    (fun bit n => advantage_afghL1Pre_dbdhReal_le P hsym d valid adv bit n)
    (fun n => advantage_dbdhRandomGame_afghL1_le P hsound adv n)
    (hDBDH _ (isPPT_afghL1DBDHDistinguisher P (bit := false) hvalid hA))
    (hDBDH _ (isPPT_afghL1DBDHDistinguisher P (bit := true) hvalid hA))

/-- **Multi-challenge CPA-oracle word IND-CPA security for `AFGH` level 1 with one published re-key
from a fixed corrupted delegator under `DecisionBDH`** (symmetric pairings, publishing
`(pkB, skC, pkC, rk_{C → B})`, no re-encryption or re-key oracles). -/
theorem wordINDCPAOracle_afghLevel1PreWordEncrypt {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghLevel1PreKeyGen P d) (afghLevel1PreWordEncrypt P d) :=
  wordINDCPAOracle_of_indcpaOn_encoded (F := P.GT.toFamily) hd
    (AFGH.isPPTOn_afghLevel1PreKeyGen hd) (AFGH.isPPTOn_afghLevel1PreEncryptBit hd)
    fun _ hv hs => indcpaOn_afghLevel1PreEncryptEncoded hDBDH hsym hv hs

/-- **Encoded target-group single-key IND-CPA security for `AFGH` level 1 under `DecisionBDH`**
(symmetric pairings `P.G₁ = P.G₀.self`): derived directly from
`indcpaOn_afghLevel1PreEncryptEncoded` by projecting `undelimit pkBundle = pkB`. -/
theorem indcpaOn_afghEncrypt₁Encoded {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₁Encoded P d) :=
  indcpaOn_of_undelimit_pkBundle hvalid (AFGH.map_undelimit_afghLevel1PreKeyGen d)
    (indcpaOn_afghLevel1PreEncryptEncoded hDBDH hsym (computableInPolyTime_valid_undelimit hvalid)
      fun n pk m₀ m₁ h => hsound n (undelimit pk) m₀ m₁ h)

/-- **Multi-challenge CPA-oracle single-key word IND-CPA security for `AFGH` level 1
(`afghWordEncrypt₁`) under `DecisionBDH`** (symmetric pairings `P.G₁ = P.G₀.self`). -/
theorem wordINDCPAOracle_afghWordEncrypt₁ {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hDBDH : P.DecisionBDH (fun n => PMF.pure (d n))) (hsym : P.G₁ = P.G₀.self)
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghKeyGen P d) (AFGH.afghWordEncrypt₁ P d) :=
  wordINDCPAOracle_of_indcpaOn_encoded (F := P.GT.toFamily) hd
    (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd) (AFGH.isPPTOn_afghEncryptBit₁ hd)
    fun _ hv hs => indcpaOn_afghEncrypt₁Encoded hDBDH hsym hv hs

end AFGHLevel1

/-! ### `AFGH` Level-2 IND-CPA security under `InvDBDH` (one published re-key and single-key) -/

section AFGHLevel2

private noncomputable def afghL2PreMkPk (P : PairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (u : P.G₀.Carrier d) : ProbComp (List Bool) := do
  let rkRaw ← P.G₀.sampleExp n d
  let rkMod := rkRaw % P.G₀.order d
  let pkA := encProd P.G₀.encDesc encBits (d, P.G₀.encode d u)
  let pkB := encProd P.G₀.encDesc encBits (d, P.G₀.smul (d, rkMod, P.G₀.encode d u))
  let rkAB := P.G₀.smul (d, rkMod, P.G₀.encode d (P.G₀.generator d))
  return encProd encBits (encProd encBits encBits) (pkA, pkB, rkAB)

private noncomputable def afghL2InvDBDHDistinguisher (P : PairingGroupFamily)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) : InvDBDHDistinguisher P :=
  fun n d u z => do
    let pk ← afghL2PreMkPk P n d u
    runCPAOnReduction valid bit adversary pk n fun m => do
      let r ← P.G₀.sampleExp n d
      let c₁ := P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))
      let c₂ := P.GT.toFamily.add (d, m, P.GT.toFamily.smul (d, r, P.GT.encode d z))
      return encProd encBits encBits (c₁, c₂)

private theorem isPPTOn_afghL2PreMkPk (P : PairingGroupFamily) :
    IsPPTOn (encInvDBDHInput P) encBits fun x =>
      afghL2PreMkPk P x.secParam x.groupParameters x.basePublic := by
  unfold afghL2PreMkPk
  have hsec := encInvDBDHInput_secParam_polyTime P .id'
  have hd := encInvDBDHInput_groupParameters_polyTime P .id'
  have hx : ComputableInPolyTime Prod.fst (encProd (encInvDBDHInput P) encNat)
      (encInvDBDHInput P) := by polytime
  have hd1 := encInvDBDHInput_groupParameters_polyTime P hx
  have hu1 := encInvDBDHInput_basePublic_polyTime P hx
  have hmod : ComputableInPolyTime
      (fun q : InvDBDHInput P × ℕ => q.2 % P.G₀.order q.1.groupParameters)
      (encProd (encInvDBDHInput P) encNat) encNat :=
    ComputableInPolyTime.binary_mod' (by polytime) (by polytime)
  have hpost : ComputableInPolyTime (fun q : InvDBDHInput P × ℕ =>
      let rkMod := q.2 % P.G₀.order q.1.groupParameters
      let pkA := encProd P.G₀.encDesc encBits
        (q.1.groupParameters, P.G₀.encode q.1.groupParameters q.1.basePublic)
      let pkB := encProd P.G₀.encDesc encBits (q.1.groupParameters,
        P.G₀.smul (q.1.groupParameters, rkMod, P.G₀.encode q.1.groupParameters q.1.basePublic))
      let rkAB := P.G₀.smul (q.1.groupParameters, rkMod,
        P.G₀.encode q.1.groupParameters (P.G₀.generator q.1.groupParameters))
      encProd encBits (encProd encBits encBits) (pkA, pkB, rkAB))
      (encProd (encInvDBDHInput P) encNat) encBits := by
    polytime
  exact (P.G₀.isPPTOn_sampleExp hsec hd).bind_with hpost.isPPTOn

private theorem isPPT_afghL2InvDBDHDistinguisher (P : PairingGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {adversary : AdversaryOf (List Bool)} {bit : Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁) (encChallengePairInput encBits) encBool)
    (hA : adversary.IsPPT encBits) :
    (afghL2InvDBDHDistinguisher P valid adversary bit).IsPPT := by
  have hx : ComputableInPolyTime Prod.fst (encProd (encInvDBDHInput P) encBits)
      (encInvDBDHInput P) := by polytime
  have hx2 : ComputableInPolyTime (fun q : (InvDBDHInput P × List Bool) × ℕ => q.1.1)
      (encProd (encProd (encInvDBDHInput P) encBits) encNat) (encInvDBDHInput P) := by polytime
  have hd2 := encInvDBDHInput_groupParameters_polyTime P hx2
  have hz2 := encInvDBDHInput_candidateTarget_polyTime P hx2
  have hct : ComputableInPolyTime (fun q : (InvDBDHInput P × List Bool) × ℕ =>
      let c₁ := P.G₀.smul (q.1.1.groupParameters, q.2,
        P.G₀.encode q.1.1.groupParameters (P.G₀.generator q.1.1.groupParameters))
      let c₂ := P.GT.toFamily.add (q.1.1.groupParameters, q.1.2,
        P.GT.toFamily.smul (q.1.1.groupParameters, q.2,
          P.GT.encode q.1.1.groupParameters q.1.1.candidateTarget))
      encProd encBits encBits (c₁, c₂))
      (encProd (encProd (encInvDBDHInput P) encBits) encNat) encBits := by
    polytime
  have hmkCt : IsPPTOn (encProd (encInvDBDHInput P) encBits) encBits fun p => do
      let r ← P.G₀.sampleExp p.1.secParam p.1.groupParameters
      let c₁ := P.G₀.smul (p.1.groupParameters, r,
        P.G₀.encode p.1.groupParameters (P.G₀.generator p.1.groupParameters))
      let c₂ := P.GT.toFamily.add (p.1.groupParameters, p.2,
        P.GT.toFamily.smul (p.1.groupParameters, r,
          P.GT.encode p.1.groupParameters p.1.candidateTarget))
      return encProd encBits encBits (c₁, c₂) :=
    (P.G₀.isPPTOn_sampleExp (encInvDBDHInput_secParam_polyTime P hx)
      (encInvDBDHInput_groupParameters_polyTime P hx)).bind_with hct.isPPTOn
  exact isPPTOn_mkPkRunCPAOn
    (mkCt := fun (x : InvDBDHInput P) (m : List Bool) => do
      let r ← P.G₀.sampleExp x.secParam x.groupParameters
      let c₁ := P.G₀.smul (x.groupParameters, r,
        P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters))
      let c₂ := P.GT.toFamily.add (x.groupParameters, m,
        P.GT.toFamily.smul (x.groupParameters, r, P.GT.encode x.groupParameters x.candidateTarget))
      return encProd encBits encBits (c₁, c₂))
    (encInvDBDHInput_secParam_polyTime P .id') (isPPTOn_afghL2PreMkPk P) hvalid hmkCt hA

private theorem advantage_invDbdhRandomGame_to_unif_le (P : PairingGroupFamily)
    (d : ℕ → P.G₀.Desc) (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary bit) n)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun α =>
          (ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun δ =>
              runCPAOnGame valid bit adversary pk n fun m =>
                PMF.pure (encProd encBits encBits
                  (P.G₀.encode (d n) (r • P.G₀.generator (d n)),
                    P.GT.toFamily.add (d n, m,
                      P.GT.encode (d n) ((r * δ) • P.GT.generator (d n)))))) ≤ 1 / 2 ^ n := by
  let q := P.G₀.order (d n)
  let K (r : ZMod q) : Game :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
        (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
          runCPAOnGame valid bit adversary pk n fun m =>
            PMF.pure (encProd encBits encBits
              (P.G₀.encode (d n) (r • P.G₀.generator (d n)),
                P.GT.toFamily.add (d n, m,
                  P.GT.encode (d n) ((r * δ) • P.GT.generator (d n)))))
  have h1 :
      invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary bit) n =
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r => K (r : ZMod q) := by
    simp only [invDbdhRandomGame, PMF.pure_bind, invDbdhRandomExperiment,
      afghL2InvDBDHDistinguisher, pmf_norm, eval_runCPAOnReduction, P.G₀.smul_encode,
      P.GT.smul_encode, PrimeOrderGroupFamily.Companion.toFamily, smul_smul, K]
    refine (PMF.bind_congr_on_support _ _ _ fun α _ => ?_).trans (PMF.bind_comm _ _ _)
    rw [PMF.bind_comm]
    refine (PMF.bind_congr_on_support _ _ _ fun pk _ =>
      PMF.bind_congr_on_support _ _ _ fun δ _ =>
        runCPAOnGame_bind_right valid bit adversary pk n
          (ProbComp.eval (P.G₀.sampleExp n (d n))) _).trans (pmf_bind_swap_third _ _ _ _)
  rw [h1]
  exact P.G₀.advantage_bind_sampleExp_le n (d n) K

private theorem advantage_invDbdhRandomGame_afghL2_le (P : PairingGroupFamily)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {d : ℕ → P.G₀.Desc}
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n)))
    (adversary : AdversaryOf (List Bool)) (n : ℕ) :
    Game.advantage
      (invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary false) n)
      (invDbdhRandomGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary true) n) ≤
      1 / 2 ^ n + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  let q := P.G₀.order (d n)
  let outer : PMF (List Bool) :=
    (PMF.uniformOfFintype (ZMod q)).bind fun α =>
      ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))
  let U (bit : Bool) (r : ZMod q) : Game :=
    outer.bind fun pk =>
      (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
        runCPAOnGame valid bit adversary pk n fun m =>
          PMF.pure (encProd encBits encBits
            (P.G₀.encode (d n) (r • P.G₀.generator (d n)),
              P.GT.toFamily.add (d n, m,
                P.GT.encode (d n) ((r * δ) • P.GT.generator (d n)))))
  have hU_eq (bit : Bool) :
      (PMF.uniformOfFintype (ZMod q)).bind (U bit) =
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).bind fun α =>
            (ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
              (PMF.uniformOfFintype (ZMod q)).bind fun δ =>
                runCPAOnGame valid bit adversary pk n fun m =>
                  PMF.pure (encProd encBits encBits
                    (P.G₀.encode (d n) (r • P.G₀.generator (d n)),
                      P.GT.toFamily.add (d n, m,
                        P.GT.encode (d n) ((r * δ) • P.GT.generator (d n))))) := by
    simp only [U, outer, PMF.bind_bind]
  have hunif_le : Game.advantage ((PMF.uniformOfFintype (ZMod q)).bind (U false))
      ((PMF.uniformOfFintype (ZMod q)).bind (U true)) ≤ (q : ℝ≥0)⁻¹ :=
    advantage_uniform_hide_ne_zero_le P.GT.toFamily (d n) outer id
      (fun (r : ZMod q) _ c₂ => PMF.pure (encProd encBits encBits
        (P.G₀.encode (d n) (r • P.G₀.generator (d n)), c₂)))
      adversary n (hsound n)
  refine (Game.advantage_triangle _ ((PMF.uniformOfFintype (ZMod q)).bind (U false)) _).trans
    (add_le_add ?_ ((Game.advantage_triangle _
      ((PMF.uniformOfFintype (ZMod q)).bind (U true)) _).trans (add_le_add hunif_le ?_)))
  · rw [hU_eq false]
    exact advantage_invDbdhRandomGame_to_unif_le P d valid adversary false n
  · rw [hU_eq true, Game.advantage_comm]
    exact advantage_invDbdhRandomGame_to_unif_le P d valid adversary true n

private noncomputable def afghL2EncGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α r : ZMod (P.G₀.order (d n))) : Game :=
  (ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
    runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) (r • (α • P.G₀.generator (d n))),
        P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r • P.GT.generator (d n)))))

private noncomputable def afghL2InvGame (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α r' : ZMod (P.G₀.order (d n))) : Game :=
  (ProbComp.eval (afghL2PreMkPk P n (d n) (α • P.G₀.generator (d n)))).bind fun pk =>
    runCPAOnGame valid bit adversary pk n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) (r' • P.G₀.generator (d n)),
        P.GT.toFamily.add (d n, m, P.GT.encode (d n) (r' • (α⁻¹ • P.GT.generator (d n))))))

private theorem afghL2Enc_uniform_eq_afghL2Inv_uniform (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    {a : ℕ} (ha : (a : ZMod (P.G₀.order (d n))) ≠ 0) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        (afghL2EncGame P d valid adversary bit n (a : ZMod (P.G₀.order (d n)))) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        (afghL2InvGame P d valid adversary bit n (a : ZMod (P.G₀.order (d n)))) := by
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  rw [← bind_uniform_mul_left (inv_ne_zero ha)]
  refine PMF.bind_congr_on_support _ _ _ fun r' _ => ?_
  dsimp only [afghL2EncGame, afghL2InvGame]
  have hc₁ : ((a : ZMod (P.G₀.order (d n)))⁻¹ * r') •
      ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) =
      r' • P.G₀.generator (d n) := by
    rw [smul_smul, mul_assoc, mul_comm r' (a : ZMod (P.G₀.order (d n))), ← mul_assoc,
      inv_mul_cancel₀ ha, one_mul]
  have hc₂ : ((a : ZMod (P.G₀.order (d n)))⁻¹ * r') • P.GT.generator (d n) =
      r' • ((a : ZMod (P.G₀.order (d n)))⁻¹ • P.GT.generator (d n)) := by
    rw [mul_comm (a : ZMod (P.G₀.order (d n)))⁻¹ r', smul_smul]
  rw [hc₁, hc₂]

private theorem advantage_afghL2_mkPk_invDbdhReal_le (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n))))
      (invDbdhRealGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary bit) n) ≤
      (1 / 2 ^ n + 1 / 2 ^ n) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) := by
  let G1 : Game :=
    (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
        (afghL2InvGame P d valid adversary bit n (a : ZMod (P.G₀.order (d n))))
  let G2 : Game :=
    (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r' =>
        afghL2InvGame P d valid adversary bit n
          (a : ZMod (P.G₀.order (d n))) (r' : ZMod (P.G₀.order (d n)))
  have h1 :
      Game.advantage
        ((ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
          (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
            afghL2EncGame P d valid adversary bit n
              (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n))))
        G1 ≤ 1 / 2 ^ n := by
    have hswap : G1 =
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind
            (afghL2EncGame P d valid adversary bit n (a : ZMod (P.G₀.order (d n)))) :=
      PMF.bind_congr_on_support _ _ _ fun a ha =>
        (afghL2Enc_uniform_eq_afghL2Inv_uniform P d valid adversary bit n
          (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) ha)).symm
    rw [hswap, PMF.bind_comm (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))),
      PMF.bind_comm (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n)))]
    exact P.G₀.advantage_bind_sampleExp_le n (d n) fun r =>
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        afghL2EncGame P d valid adversary bit n (a : ZMod (P.G₀.order (d n))) r
  have h2 : Game.advantage G1 G2 ≤ 1 / 2 ^ n := by
    dsimp only [G1, G2]
    rw [PMF.bind_comm, PMF.bind_comm (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))),
      Game.advantage_comm]
    exact P.G₀.advantage_bind_sampleExp_le n (d n) fun r' =>
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        afghL2InvGame P d valid adversary bit n (a : ZMod (P.G₀.order (d n))) r'
  have h3 :
      Game.advantage G2 (invDbdhRealGame P (fun k => PMF.pure (d k))
        (afghL2InvDBDHDistinguisher P valid adversary bit) n) ≤
        (P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
    have hreal :
        invDbdhRealGame P (fun k => PMF.pure (d k))
          (afghL2InvDBDHDistinguisher P valid adversary bit) n =
        (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun α =>
          (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r' =>
            afghL2InvGame P d valid adversary bit n α (r' : ZMod (P.G₀.order (d n))) := by
      simp only [invDbdhRealGame, PMF.pure_bind, invDbdhRealExperiment,
        afghL2InvDBDHDistinguisher, pmf_norm, eval_runCPAOnReduction, P.G₀.smul_encode,
        P.GT.smul_encode, PrimeOrderGroupFamily.Companion.toFamily, afghL2InvGame]
      refine PMF.bind_congr_on_support _ _ _ fun α _ =>
        (PMF.bind_congr_on_support _ _ _ fun pk _ =>
          runCPAOnGame_bind_right valid bit adversary pk n
            (ProbComp.eval (P.G₀.sampleExp n (d n))) _).trans (PMF.bind_comm _ _ _)
    rw [hreal]
    exact P.G₀.advantage_bind_sampleNonzeroExp_le n (d n) fun α =>
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r' =>
        afghL2InvGame P d valid adversary bit n α (r' : ZMod (P.G₀.order (d n)))
  exact (Game.advantage_triangle _ G2 _).trans
    (add_le_add ((Game.advantage_triangle _ G1 _).trans (add_le_add h1 h2)) h3)

private noncomputable def afghL2PreKernel (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (a : ZMod (P.G₀.order (d n))) (pkB rk : P.G₀.Carrier (d n)) : Game :=
  (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
    let pkAWord := encProd P.G₀.encDesc encBits
      (d n, P.G₀.encode (d n) (a • P.G₀.generator (d n)))
    let pkBWord := encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) pkB)
    let pkBundle := encProd encBits (encProd encBits encBits)
      (pkAWord, pkBWord, P.G₀.encode (d n) rk)
    runCPAOnGame valid bit adversary pkBundle n fun m => PMF.pure (encProd encBits encBits
      (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) • (a • P.G₀.generator (d n))),
        P.GT.toFamily.add (d n, m,
          P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)))))

private theorem eval_afghL2Pre_gameOn_eq (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn valid (AFGH.afghLevel2PreKeyGen P d)
      (AFGH.afghLevel2PreEncryptEncoded P d) adversary bit n) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
          afghL2PreKernel P d valid adversary bit n (a : ZMod (P.G₀.order (d n)))
            ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))
            (((a : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
              P.G₀.generator (d n)) := by
  rw [eval_gameOn_eq_bind_runCPAOnGame, AFGH.eval_afghLevel2PreKeyGen_fst]
  simp only [PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun b _ =>
    PMF.bind_congr_on_support _ _ _ fun a _ =>
      runCPAOnGame_bind_sampleExp valid bit adversary _ n fun m => by
        rw [AFGH.eval_afghLevel2PreEncryptEncoded_bundle,
          AFGH.eval_afghEncrypt₂Encoded d n
            ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) m]

private theorem advantage_afghL2Pre_to_mkPk_le (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc)
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (adversary : AdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (gameOn valid (AFGH.afghLevel2PreKeyGen P d)
        (AFGH.afghLevel2PreEncryptEncoded P d) adversary bit n))
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n)))) ≤
      ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) + 1 / 2 ^ n := by
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let K := afghL2PreKernel P d valid adversary bit n
  let mid1 : Game :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun bZ =>
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        K (a : ZMod (P.G₀.order (d n))) (bZ • P.G₀.generator (d n))
          (((a : ZMod (P.G₀.order (d n)))⁻¹ * bZ) • P.G₀.generator (d n))
  have h1 : Game.advantage
      (ProbComp.eval (gameOn valid (AFGH.afghLevel2PreKeyGen P d)
        (AFGH.afghLevel2PreEncryptEncoded P d) adversary bit n)) mid1 ≤
      (P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
    rw [eval_afghL2Pre_gameOn_eq]
    exact P.G₀.advantage_bind_sampleNonzeroExp_le n (d n) fun bZ =>
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        K (a : ZMod (P.G₀.order (d n))) (bZ • P.G₀.generator (d n))
          (((a : ZMod (P.G₀.order (d n)))⁻¹ * bZ) • P.G₀.generator (d n))
  have hmid : mid1 =
      (PMF.uniformOfFintype (ZMod (P.G₀.order (d n)))).bind fun t =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
          K (a : ZMod (P.G₀.order (d n)))
            (t • ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
            (t • P.G₀.generator (d n)) := by
    dsimp only [mid1]
    rw [PMF.bind_comm]
    refine (PMF.bind_congr_on_support _ _ _ fun a ha => ?_).trans (PMF.bind_comm _ _ _)
    have hane := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) ha
    rw [← bind_uniform_mul_left hane]
    refine PMF.bind_congr_on_support _ _ _ fun t _ => ?_
    rw [show ((a : ZMod (P.G₀.order (d n))) * t) • P.G₀.generator (d n) =
        t • ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) by rw [mul_comm, mul_smul],
      show ((a : ZMod (P.G₀.order (d n)))⁻¹ *
        ((a : ZMod (P.G₀.order (d n))) * t)) • P.G₀.generator (d n) =
        t • P.G₀.generator (d n) by rw [← mul_assoc, inv_mul_cancel₀ hane, one_mul]]
  have hend :
      ((ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
          afghL2EncGame P d valid adversary bit n
            (a : ZMod (P.G₀.order (d n))) (r : ZMod (P.G₀.order (d n)))) =
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun rkRaw =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
          K (a : ZMod (P.G₀.order (d n)))
            ((rkRaw : ZMod (P.G₀.order (d n))) •
              ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
            ((rkRaw : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)) := by
    simp only [afghL2EncGame, afghL2PreMkPk, pmf_norm, P.G₀.smul_encode, ZMod.natCast_mod, K,
      afghL2PreKernel]
    exact pmf_bind_swap_third _ _ _ _
  refine (Game.advantage_triangle _ mid1 _).trans (add_le_add h1 ?_)
  rw [hmid, hend, Game.advantage_comm]
  exact P.G₀.advantage_bind_sampleExp_le n (d n) fun t =>
    (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
      K (a : ZMod (P.G₀.order (d n)))
        (t • ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
        (t • P.G₀.generator (d n))

/-- Multi-bit level-2 encryption for `AFGH` under `afghLevel2PreKeyGen`'s fixed two-party public
bundle `(pkA, pkB, rk_{A → B})`. -/
noncomputable abbrev afghLevel2PreWordEncrypt (P : PairingGroupFamily) (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (AFGH.afghLevel2PreEncryptBit P d)

/-- Step reducing encoded target-group IND-CPA security for `AFGH` level 2 with one published
re-encryption key to `InvDBDH`: holds for any `PairingGroupFamily` `P` (without pairing symmetry)
in the fixed two-party model publishing `(pkA, pkB, rk_{A → B})`, with no re-encryption or re-key
oracles and no adaptive corruptions. Note that under `pkA = α • g₀`, a level-2 ciphertext
`(r • (α • g₀), m + r • gT)` rewrites as `(ρ • g₀, m + ρ • (α⁻¹ • gT))` (`ρ = r * α`), so
`InvDBDH` and single-key level-2 IND-CPA are essentially equivalent up to the `1 / order` and
`2⁻ⁿ` exponent-sampling gaps; this reduction additionally absorbs the re-key bijection
`(b • g₀, (a⁻¹ * b) • g₀) ↦ (t • pkA, t • g₀)`. -/
theorem indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH {P : PairingGroupFamily}
    {d : ℕ → P.G₀.Desc} (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghLevel2PreKeyGen P d)
      (AFGH.afghLevel2PreEncryptEncoded P d) := by
  intro adv hA
  have hB : Negligible fun n =>
      (((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) + 1 / 2 ^ n) +
        ((1 / 2 ^ n + 1 / 2 ^ n) + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n)) :=
    ((hInv.negligible_inv_order.add negligible_one_div_two_pow).add negligible_one_div_two_pow).add
      ((negligible_one_div_two_pow.add negligible_one_div_two_pow).add
        (hInv.negligible_inv_order.add negligible_one_div_two_pow))
  have hR : Negligible fun n => 1 / 2 ^ n + ((P.G₀.order (d n) : ℝ≥0)⁻¹ + 1 / 2 ^ n) :=
    negligible_one_div_two_pow.add (hInv.negligible_inv_order.add negligible_one_div_two_pow)
  exact indcpaOn_of_symmetric_reduction adv
    (fun bit n => invDbdhRealGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisher P valid adv bit) n)
    (fun bit n => invDbdhRandomGame P (fun k => PMF.pure (d k))
      (afghL2InvDBDHDistinguisher P valid adv bit) n)
    hB hR
    (fun bit n => (Game.advantage_triangle _ _ _).trans (add_le_add
      (advantage_afghL2Pre_to_mkPk_le P d valid adv bit n)
      (advantage_afghL2_mkPk_invDbdhReal_le P d valid adv bit n)))
    (fun n => advantage_invDbdhRandomGame_afghL2_le P hsound adv n)
    (hInv _ (isPPT_afghL2InvDBDHDistinguisher P (bit := false) hvalid hA))
    (hInv _ (isPPT_afghL2InvDBDHDistinguisher P (bit := true) hvalid hA))

/-- Step reducing multi-challenge CPA-oracle word IND-CPA security for `AFGH` level 2 with one
published re-key to `InvDBDH` (fixed two-party model publishing `(pkA, pkB, rk_{A → B})`, any
`PairingGroupFamily` without pairing symmetry, no re-encryption or re-key oracles). -/
theorem wordINDCPAOracle_afghLevel2PreWordEncrypt_of_invDBDH {P : PairingGroupFamily}
    {d : ℕ → P.G₀.Desc} (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghLevel2PreKeyGen P d) (afghLevel2PreWordEncrypt P d) :=
  wordINDCPAOracle_of_indcpaOn_encoded (F := P.GT.toFamily) hd
    (AFGH.isPPTOn_afghLevel2PreKeyGen hd) (AFGH.isPPTOn_afghLevel2PreEncryptBit hd)
    fun _ hv hs => indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH hInv hv hs

/-- Step reducing encoded target-group single-key IND-CPA security for `AFGH` level 2 to `InvDBDH`:
holds for any `PairingGroupFamily` `P` (without pairing symmetry), derived directly from
`indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH` by projecting `undelimit pkBundle = pkA`. As
noted in `InvDBDH`, single-key level-2 IND-CPA is essentially equivalent to `InvDBDH` up to the
`1 / order` and `2⁻ⁿ` exponent-sampling gaps. -/
theorem indcpaOn_afghEncrypt₂Encoded_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hsound : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀ ∈ Set.range (P.GT.encode (d n)) ∧ m₁ ∈ Set.range (P.GT.encode (d n))) :
    INDCPAOn valid encBits (AFGH.afghKeyGen P d) (AFGH.afghEncrypt₂Encoded P d) :=
  indcpaOn_of_undelimit_pkBundle hvalid (AFGH.map_undelimit_afghLevel2PreKeyGen d)
    (indcpaOn_afghLevel2PreEncryptEncoded_of_invDBDH hInv
      (computableInPolyTime_valid_undelimit hvalid)
      fun n pk m₀ m₁ h => hsound n (undelimit pk) m₀ m₁ h)

/-- Step reducing multi-challenge CPA-oracle single-key word IND-CPA security for `AFGH` level 2
(`afghWordEncrypt₂`) to `InvDBDH` (any `PairingGroupFamily`, without pairing symmetry). -/
theorem wordINDCPAOracle_afghWordEncrypt₂_of_invDBDH {P : PairingGroupFamily} {d : ℕ → P.G₀.Desc}
    (hInv : InvDBDH P (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    WordINDCPAOracle (AFGH.afghKeyGen P d) (AFGH.afghWordEncrypt₂ P d) :=
  wordINDCPAOracle_of_indcpaOn_encoded (F := P.GT.toFamily) hd
    (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd) (AFGH.isPPTOn_afghEncryptBit₂ hd)
    fun _ hv hs => indcpaOn_afghEncrypt₂Encoded_of_invDBDH hInv hv hs

end AFGHLevel2

end Cslib.Crypto.ProxyReEncryption
