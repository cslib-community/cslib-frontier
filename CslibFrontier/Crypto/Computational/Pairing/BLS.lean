/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Probability.IID.Marked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# The BLS signature scheme in the random-oracle model

This module formalizes the Boneh–Lynn–Shacham (BLS) signature scheme ([BonehShoup2023],
Section 15.5.1, pp. 627–629) in the random-oracle model, together with:

* `DecodablePairingGroupFamily`: a `PairingGroupFamily` whose first source group `G₀` admits a
  canonical polynomial-time recognizable encoding (`DecodablePrimeOrderGroupFamily`), enabling
  native word-level verification that rejects non-canonical group encodings without stand-in
  validity predicates.
* **Typed BLS (`PairingGroupFamily.blsTypedROMScheme`)**: keys `(α • g₁, α)` for uniform `α`,
  signing `σ := α • H(m)`, and verification `e(H(m), pk) = e(σ, g₁)`, proved correct
  (`blsTypedROMScheme_correct`), uniquely verifiable (`blsTypedROMScheme_unique`, yielding
  `sufCmaGame_blsTypedROMScheme_eq_eufCmaGame`), and bounded in the random-oracle EUF-CMA game via
  Coron's biased-coin co-CDH reduction (`succProbability_eufCmaGame_blsTypedROMScheme_le`, matching
  [BonehShoup2023], Theorem 15.1, eq. (15.9), `2.72 · (Q_s + 1)`).
* **Native word BLS (`DecodablePairingGroupFamily.blsNativeROMScheme`, `blsWordSign`,
  `blsWordVerify`)**: native strict-PPT key generation (`P.G₁.toFamily.schnorrSigKeyGen n d`),
  word-level signing and verification, canonical uniqueness
  (`blsNativeROMScheme_unique_of_canonical`), and equality of `wordSufCmaGame` and `wordEufCmaGame`
  (`wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame`).

Notice that `succProbability_eufCmaGame_blsTypedROMScheme_le` bounds a distribution-level reduction
for an explicit typed call-bounded forger with ideal key generation, while
`succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw` generalizes the exponent distribution
`expLaw` of `blsBankedReduction` to any law `CloseTo` uniform modulo the group order. The full
asymptotic `ROMSignature.EUFCMA` and `ROMSignature.SUFCMA` theorems with explicit uniform
strict-PPT co-CDH reductions and exact law equality are proved in
`CslibFrontier.Crypto.Computational.Pairing.BLSSecurity`.

## Main definitions

* `Cslib.Crypto.DecodablePairingGroupFamily`: pairing group family with decodable `G₀`.
* `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme`: typed ROM BLS scheme.
* `Cslib.Crypto.PairingGroupFamily.blsBankedReduction`: presampled Coron co-CDH reduction
  parameterized by coin law `coin` and exponent law `expLaw` (defaulting to uniform on `ZMod q`).
* `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeROMScheme`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsWordSign`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsWordVerify`: native word-level BLS scheme and
  strict oracle-PPT algorithms.

## Main results

* `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme_correct`,
  `Cslib.Crypto.PairingGroupFamily.blsTypedROMScheme_unique`,
  `Cslib.Crypto.PairingGroupFamily.sufCmaGame_blsTypedROMScheme_eq_eufCmaGame`: correctness and
  unique signatures for typed BLS.
* `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked`,
  `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le`: quantitative
  Coron co-CDH bound ([BonehShoup2023], Theorem 15.1, eq. (15.9)).
* `Cslib.Crypto.PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw`:
  helper generalizing the exponent law of
  `succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked` within statistical distance `δ` of
  uniform (`(Qs + Qro + 1) * δ` loss; library infrastructure, not a source inequality).
* `Cslib.Crypto.DecodablePairingGroupFamily.isOraclePPTOn_blsWordSign`,
  `Cslib.Crypto.DecodablePairingGroupFamily.isOraclePPTOn_blsWordVerify`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsNativeROMScheme_correct`,
  `Cslib.Crypto.DecodablePairingGroupFamily.wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame`,
  `Cslib.Crypto.DecodablePairingGroupFamily.sufCmaGame_blsNativeROMScheme_eq_eufCmaGame`:
  efficiency, correctness, and strong/existential equivalence for native word and `Forger` BLS.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 13.4.1 (Lemma 13.6, p. 543) and Section 15.5.1
  (pp. 627–629, Theorem 15.1).
-/

public section

namespace Cslib.Crypto

open Probability OracleComp Protocols Protocols.ROMSignature Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Pairing group families with decodable `G₀` -/

/-- A pairing group family whose first source group `G₀` admits a canonical polynomial-time
recognizable decoder (`DecodablePrimeOrderGroupFamily`), so arbitrary signature bit strings can be
tested and decoded in polynomial time without external validity stand-ins. -/
structure DecodablePairingGroupFamily extends PairingGroupFamily where
  /-- Decode a bit string as an element of `G₀.Carrier d`, returning `none` if the word is not
  the canonical encoding of any element. -/
  decode₀ : ∀ d : G₀.Desc, List Bool → Option (G₀.Carrier d)
  /-- Decoding the encoding of any element recovers it. -/
  decode₀_encode : ∀ (d : G₀.Desc) (x : G₀.Carrier d), decode₀ d (G₀.encode d x) = some x
  /-- `decode₀` rejects non-canonical encodings. -/
  encode_eq_of_decode₀_eq_some :
    ∀ {d : G₀.Desc} {w : List Bool} {x : G₀.Carrier d}, decode₀ d w = some x → w = G₀.encode d x
  /-- Testing membership in `Set.range (G₀.encode d)` is computable in polynomial time. -/
  computableInPolyTime_isElem₀ :
    ComputableInPolyTime (fun p : G₀.Desc × List Bool => (decode₀ p.1 p.2).isSome)
      (encProd G₀.encDesc encBits) encBool

namespace DecodablePairingGroupFamily

variable (P : DecodablePairingGroupFamily)

/-- View the first source group of `P` as a `DecodablePrimeOrderGroupFamily`. -/
@[expose] def toDecodableG₀ : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := P.G₀
  decode := P.decode₀
  decode_encode := P.decode₀_encode
  encode_eq_of_decode_eq_some := P.encode_eq_of_decode₀_eq_some
  computableInPolyTime_isElem := P.computableInPolyTime_isElem₀

/-- Boolean group-element membership test on `G₀`: `true` iff `P.decode₀ d w` succeeds. -/
@[expose] def isElem₀ (p : P.G₀.Desc × List Bool) : Bool :=
  P.toDecodableG₀.isElem p

@[fun_prop] theorem computableInPolyTime_isElem₀_app {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {w : α → List Bool} (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => P.isElem₀ (d a, w a)) enc encBool :=
  DecodablePrimeOrderGroupFamily.computableInPolyTime_isElem_app hd hw

/-- Build a `DecodablePairingGroupFamily` from a `DecodablePrimeOrderGroupFamily` for `G₀` and
the remaining pairing components. -/
abbrev ofDecodable (F₀ : DecodablePrimeOrderGroupFamily)
    (G₁ GT : F₀.toPrimeOrderGroupFamily.Companion)
    (pair : ∀ d,
      F₀.Carrier d →ₗ[ZMod (F₀.order d)] G₁.Carrier d →ₗ[ZMod (F₀.order d)] GT.Carrier d)
    (pair_generator : ∀ d, pair d (F₀.generator d) (G₁.generator d) = GT.generator d)
    (pairEncoded : F₀.Desc × List Bool × List Bool → List Bool)
    (pairEncoded_encode : ∀ d u v,
      pairEncoded (d, F₀.encode d u, G₁.encode d v) = GT.encode d (pair d u v))
    (computableInPolyTime_pairEncoded :
      ComputableInPolyTime pairEncoded (encDescBitsPair F₀.encDesc) encBits) :
    DecodablePairingGroupFamily where
  G₀ := F₀.toPrimeOrderGroupFamily
  G₁ := G₁
  GT := GT
  pair := pair
  pair_generator := pair_generator
  pairEncoded := pairEncoded
  pairEncoded_encode := pairEncoded_encode
  computableInPolyTime_pairEncoded := computableInPolyTime_pairEncoded
  decode₀ := F₀.decode
  decode₀_encode := F₀.decode_encode
  encode_eq_of_decode₀_eq_some := F₀.encode_eq_of_decode_eq_some
  computableInPolyTime_isElem₀ := F₀.computableInPolyTime_isElem

end DecodablePairingGroupFamily

/-! ### Shared unique-signature helper -/

/-- Generic `sufCma = eufCma` bridge for deterministic-verification unique-signature ROM schemes:
whenever `verify` checks `pred d sig` at the single hash query `m`, every `sign sk m` leaves `(m,
sig)` verifying against `m`'s cached digest, and at most one signature verifies per digest,
`sufCma` and `eufCma` coincide on `worldRealize`. -/
private theorem sufCma_worldRealize_eq_eufCma_of_unique {PK SK M Sig Digest : Type}
    [DecidableEq M] [DecidableEq Sig] [Fintype Digest] [Nonempty Digest]
    (scheme : ROMSignature.Scheme PK SK M Sig M Digest)
    (pk : PK) (sk : SK) (pred : Digest → Sig → Bool)
    (hverify : ∀ m σ, scheme.verify pk m σ = (fun d => pred d σ) <$> OracleComp.query m)
    (hsign : ∀ m coins cache res,
      coins ∈ (scheme.signCoins sk m).support →
      res ∈ ((interpret (oracle Digest) (scheme.sign sk m coins)).run cache).support →
        ∃ d, res.2.lookup m = some d ∧ pred d res.1 = true)
    (hunique : ∀ d σ₁ σ₂, pred d σ₁ = true → pred d σ₂ = true → σ₁ = σ₂)
    (forger : ProbOracleComp (ForgerSpec M M Sig Digest) (M × Sig)) :
    Interactive.World.eval (world scheme sk) (worldRealize scheme pk forger
      (fun verified msig pairs => verified && !pairs.contains msig)) =
    Interactive.World.eval (world scheme sk) (worldRealize scheme pk forger
      (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)) := by
  rw [eval_world_worldRealize, eval_world_worldRealize]
  simp only [pmf_norm]
  have hlogged :
      ∀ res ∈ (ProbOracleComp.runWith (forgerWorldImpl scheme sk)
          (runLoggedForger forger) []).support,
        ∀ p ∈ res.1.2, ∃ d, res.2.lookup p.1 = some d ∧ pred d p.2 = true := by
    intro res hres
    supp_cases hres [runLoggedForger, ProbOracleComp.runWith_run_interpret] with
      ⟨⟨msig, pairs, cache⟩, hmem, rfl⟩
    refine ProbOracleComp.runWith_invariant _
      (fun st : List (M × Sig) × List (M × Digest) =>
        ∀ p ∈ st.1, ∃ d, st.2.lookup p.1 = some d ∧ pred d p.2 = true)
      (fun q state hs a st' hstep => ?_) forger ([], []) (fun _ h => by cases h)
      msig (pairs, cache) hmem
    rcases q with m | x
    · supp_cases hstep [logSigning, StateT.run, forgerWorldImpl, runWith_norm] with
        ⟨_, ⟨⟨sig, cache₁⟩, ⟨coins, hcoins, hsig⟩, rfl⟩, ⟨rfl, rfl⟩⟩
      rintro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hsign m coins state.2 (sig, cache₁) hcoins hsig
      · obtain ⟨d, hd, hpred⟩ := hs p hp
        exact ⟨d, (interpret_oracle_mono_and_replay (scheme.sign sk m coins) hsig).1 p.1 d hd,
          hpred⟩
    · supp_cases hstep [logSigning, StateT.run, forgerWorldImpl, sumHandler, runWith_norm] with
        ⟨_, ⟨⟨d, cache₁⟩, hd, rfl⟩, ⟨rfl, rfl⟩⟩
      rintro p hp
      obtain ⟨dp, hdp, hpred⟩ := hs p hp
      exact ⟨dp, (lookup_mono_of_mem_support_oracle hd).1 p.1 dp hdp, hpred⟩
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨msg, sig⟩, pairs⟩, cache⟩ hmem => ?_
  have hinv := hlogged _ hmem
  refine PMF.bind_congr_on_support _ _ _ fun verified hver => ?_
  supp_cases hver [hverify, interp_norm] with ⟨⟨d, cache'⟩, hd, rfl⟩
  cases hpred : pred d sig
  · rfl
  · simp only [Bool.true_and]
    congr 2
    rw [Bool.eq_iff_iff]
    simp only [List.contains_iff_mem, List.mem_map, Prod.exists]
    refine ⟨fun hm => ⟨msg, sig, hm, rfl⟩, ?_⟩
    rintro ⟨m', sig₀, hpMem, rfl⟩
    obtain ⟨d₀, hd₀, hpred₀⟩ := hinv (m', sig₀) hpMem
    supp_cases hd [run_oracle_of_lookup_eq_some hd₀]
    simpa only [hunique d sig sig₀ hpred hpred₀] using hpMem

namespace PairingGroupFamily

variable (P : PairingGroupFamily)

/-- Canonical `Fintype` instance on `P.G₀.Carrier d`, matching `ZMod (P.G₀.order d)` via
`P.G₀.smul_generator_bijective d`. -/
@[instance_reducible]
noncomputable def fintypeG₀ (d : P.G₀.Desc) : Fintype (P.G₀.Carrier d) :=
  Fintype.ofBijective _ (P.G₀.smul_generator_bijective d)

/-! ### Typed BLS scheme in the random-oracle model -/

/-- The typed BLS signature scheme ([BonehShoup2023], Section 15.5.1, pp. 627–628) over `P` and
fixed parameters `d : P.G₀.Desc`, with `H : List Bool → P.G₀.Carrier d` modeled as a random
oracle returning uniform elements of `G₀`. -/
@[expose] noncomputable def blsTypedROMScheme (d : P.G₀.Desc) :
    ROMSignature.Scheme (P.G₁.Carrier d) (ZMod (P.G₀.order d)) (List Bool)
      (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  keyGen := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun α => (α • P.G₁.generator d, α)
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign α msg _ := (fun h => α • h) <$> OracleComp.query msg
  verify u msg σ :=
    (fun h => decide (P.pair d h u = P.pair d σ (P.G₁.generator d))) <$> OracleComp.query msg

/-- **Non-degeneracy / unique-pairing rule**: pairing with `g₁` is injective on `G₀`
(`e(σ₁, g₁) = e(σ₂, g₁) ↔ σ₁ = σ₂`). -/
theorem pair_right_generator_injective (d : P.G₀.Desc) :
    Function.Injective (fun σ : P.G₀.Carrier d => P.pair d σ (P.G₁.generator d)) := by
  intro σ₁ σ₂ h
  obtain ⟨a₁, rfl⟩ := P.G₀.smul_generator_surjective d σ₁
  obtain ⟨a₂, rfl⟩ := P.G₀.smul_generator_surjective d σ₂
  simp only [map_smul, LinearMap.smul_apply, P.pair_generator] at h
  rw [P.GT.toFamily.smul_generator_injective d h]

/-- **Correctness** of the typed BLS signature scheme: every honest signature verifies. -/
theorem blsTypedROMScheme_correct (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] :
    (P.blsTypedROMScheme d).Correct := by
  intro keys hkeys m _ _ cache signed hsigned verified hverified
  supp_cases hkeys [blsTypedROMScheme] with ⟨α, -, rfl⟩
  supp_cases hsigned [blsTypedROMScheme, interp_norm] with ⟨r, hr, rfl⟩
  supp_cases hverified [blsTypedROMScheme, interp_norm,
    run_oracle_of_lookup_eq_some (lookup_of_mem_support_oracle hr)]
  simp only [map_smul, LinearMap.smul_apply, decide_true]

/-- **Unique signatures** for typed BLS: for any public key `u`, hash point `h`, and candidate
signatures `σ₁, σ₂`, if both satisfy the verification equation for `(u, h)` then `σ₁ = σ₂`. -/
theorem blsTypedROMScheme_unique (d : P.G₀.Desc) (u : P.G₁.Carrier d) (h σ₁ σ₂ : P.G₀.Carrier d)
    (h₁ : P.pair d h u = P.pair d σ₁ (P.G₁.generator d))
    (h₂ : P.pair d h u = P.pair d σ₂ (P.G₁.generator d)) :
    σ₁ = σ₂ :=
  P.pair_right_generator_injective d (h₁.symm.trans h₂)

/-- **Strong = existential unforgeability for typed BLS**: because signatures are unique per `(u,
m, H(m))`, `sufCmaGame` and `eufCmaGame` define the exact same distribution for every forger. -/
theorem sufCmaGame_blsTypedROMScheme_eq_eufCmaGame (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d)) :
    sufCmaGame (P.blsTypedROMScheme d) A = eufCmaGame (P.blsTypedROMScheme d) A := by
  rw [eufCmaGame_eq_worldGame]
  unfold sufCmaGame
  peel_binds keys s
  supp_cases keys_mem [blsTypedROMScheme] with ⟨α, -, rfl⟩
  refine sufCma_worldRealize_eq_eufCma_of_unique (P.blsTypedROMScheme d) (α • P.G₁.generator d) α
    (fun h σ => decide (P.pair d h (α • P.G₁.generator d) = P.pair d σ (P.G₁.generator d)))
    (fun _ _ => rfl) (fun m _ cache res _ hres => ?_)
    (fun h σ₁ σ₂ h₁ h₂ => P.blsTypedROMScheme_unique d (α • P.G₁.generator d) h σ₁ σ₂
      (decide_eq_true_eq.mp h₁) (decide_eq_true_eq.mp h₂)) _
  supp_cases hres [blsTypedROMScheme, interp_norm] with ⟨r, hr, rfl⟩
  exact ⟨r.1, lookup_of_mem_support_oracle hr,
    by simp only [map_smul, LinearMap.smul_apply, decide_true]⟩

/-! ### Banked Coron reduction and typed Theorem 15.1 bound -/

/-- Shared handler collapsing signing and hash calls in `blsRunCore`. -/
private def blsCoreHandler (d : P.G₀.Desc) (α : ZMod (P.G₀.order d)) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool)) (OracleComp (fun _ : List Bool => P.G₀.Carrier d))
        (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl m => fun signed =>
    (fun h => (α • h, m :: signed)) <$>
      OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) m
  | .inr q => fun signed =>
    (fun h => (h, signed)) <$>
      OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) q

/-- Collapse a typed `Forger` run and its final verification query into a single program over
`List Bool → P.G₀.Carrier d`. -/
private def blsRunCore (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d)
      ((List Bool × P.G₀.Carrier d) × List (List Bool) × P.G₀.Carrier d) := do
  let res ← (OracleComp.interpret (P.blsCoreHandler d α) prog).run []
  let hstar ← OracleComp.query (spec := fun _ : List Bool => P.G₀.Carrier d) res.1.1
  return (res.1, res.2, hstar)

private theorem isQueryBounded_blsRunCore (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    {prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)}
    {Qs Qro : ℕ} (hs : prog.IsCostBounded signingCost Qs)
    (hh : prog.IsCostBounded hashCost Qro) :
    (P.blsRunCore d α prog).IsQueryBounded (Qs + Qro + 1) := by
  have htotal : prog.IsQueryBounded (Qs + Qro) :=
    (hs.add hh).of_le fun q => by cases q <;> simp [signingCost, hashCost]
  have hrun : ((OracleComp.interpret (P.blsCoreHandler d α) prog).run []).IsQueryBounded
      (Qs + Qro) :=
    IsCostBounded.run_interpret (cost' := fun _ => 1)
      (fun q _ => by cases q <;> exact (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _))
      htotal []
  exact (IsCostBounded.bind hrun fun _ =>
    IsCostBounded.bind (IsCostBounded.query _) fun _ => IsCostBounded.pure _ 0).mono (by omega)

private theorem run_interpret_blsRunCore (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d))
    (cache : List (List Bool × P.G₀.Carrier d)) :
    ((interpret (oracle (P.G₀.Carrier d)) (P.blsRunCore d α prog)).run cache).map
        (fun ((msig, signed, hstar), _) =>
          decide (P.pair d hstar (α • P.G₁.generator d) =
            P.pair d msig.2 (P.G₁.generator d)) && !(signed.contains msig.1)) =
      (do
        let forged ← (interpret (handler (P.blsTypedROMScheme d) α) prog).run (cache, [])
        let verified ← (interpret (oracle (P.G₀.Carrier d))
          ((P.blsTypedROMScheme d).verify (α • P.G₁.generator d) forged.1.1 forged.1.2)).run
            forged.2.1
        return verified.1 && !(forged.2.2.contains forged.1.1)) := by
  have hinner :
      ∀ (p : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
          (List Bool × P.G₀.Carrier d)) c signed,
      (interpret (oracle (P.G₀.Carrier d))
        ((interpret (P.blsCoreHandler d α) p).run signed)).run c =
      ((interpret (handler (P.blsTypedROMScheme d) α) p).run (c, signed)).map
        fun (res, c', s') => ((res, s'), c') := by
    intro p
    induction p using OracleComp.induction with
    | pure a => intro c s; simp [interp_norm, pmf_norm]
    | query_bind q cont ih =>
      intro c s
      change (interpret (oracle (P.G₀.Carrier d))
        ((interpret (P.blsCoreHandler d α) (OracleComp.query q >>= cont)).run s)).run c =
        ((interpret (handler (P.blsTypedROMScheme d) α)
          (OracleComp.query q >>= cont)).run (c, s)).map _
      cases q <;> (
        simp only [interp_norm, blsCoreHandler, handler, blsTypedROMScheme]
        dsimp only [StateT.run]
        simp only [interp_norm]
        dsimp only [Functor.map, StateT.map]
        simp only [pmf_norm]
        exact PMF.bind_congr_on_support _ _ _ fun hc _ => ih _ hc.2 _)
  simp only [blsRunCore, blsTypedROMScheme, interp_norm, pmf_norm, hinner]

/-- One step of the indexed banked oracle given a fresh candidate value `val`. -/
private def bankStep {Val H : Type} (proj : Val → H) (val : Val) (q : List Bool)
    (st : List (List Bool × (Val × ℕ)) × ℕ) : H × (List (List Bool × (Val × ℕ)) × ℕ) :=
  match st.1.lookup q with
  | some entry => (proj entry.1, (st.1, st.2 + 1))
  | none => (proj val, ((q, (val, st.2)) :: st.1, st.2 + 1))

/-- Indexed banked step over a fixed list `vals : List Val` and projection `proj : Val → H`,
consuming one step index per query (cache hit or miss) and inserting `(q, (val, step))` on cache
miss. -/
private def bankStepIndexed {Val H : Type} (proj : Val → H) (fallback : Val)
    (vals : List Val) (q : List Bool) (st : List (List Bool × (Val × ℕ)) × ℕ) :
    H × (List (List Bool × (Val × ℕ)) × ℕ) :=
  bankStep proj (vals.getD st.2 fallback) q st

private def bankStepHandler {Val H : Type} (proj : Val → H) (fallback : Val)
    (vals : List Val) (q : List Bool) :
    StateT (List (List Bool × (Val × ℕ)) × ℕ) Id H :=
  fun st => bankStepIndexed proj fallback vals q st

/-- Table invariant for `bankStepIndexed`: stored indices are `< count`, stored values match
`vals.getD i fallback`, and distinct keys never share an index. -/
private def BankInv {Val : Type} (fallback : Val) (vals : List Val)
    (table : List (List Bool × (Val × ℕ))) (count : ℕ) : Prop :=
  (∀ q v i, (q, (v, i)) ∈ table → i < count ∧ v = vals.getD i fallback) ∧
    (∀ q₁ v₁ q₂ v₂ i, table.lookup q₁ = some (v₁, i) →
      table.lookup q₂ = some (v₂, i) → q₁ = q₂)

private theorem bankStepIndexed_lookup_mono {Val H : Type} (proj : Val → H)
    (fallback : Val) (vals : List Val) (x : List Bool)
    (st : List (List Bool × (Val × ℕ)) × ℕ) :
    ∀ q e, st.1.lookup q = some e →
      (bankStepIndexed proj fallback vals x st).2.1.lookup q = some e := by
  rcases st with ⟨table, count⟩
  intro q e hq
  dsimp only [bankStepIndexed, bankStep]
  cases hlook : table.lookup x with
  | some _ => exact hq
  | none =>
    have hne : q ≠ x := fun h => by simp [h, hlook] at hq
    simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, hq]

private theorem bankStepIndexed_step_inv {Val H : Type} (proj : Val → H)
    (fallback : Val) (vals : List Val) (x : List Bool)
    {st : List (List Bool × (Val × ℕ)) × ℕ}
    (hinv : BankInv fallback vals st.1 st.2) :
    let r := bankStepIndexed proj fallback vals x st
    let vstar := match st.1.lookup x with
      | some (v, _) => v
      | none => vals.getD st.2 fallback
    BankInv fallback vals r.2.1 r.2.2 ∧
      (∃ i, r.2.1.lookup x = some (vstar, i) ∧ r.1 = proj vstar ∧ i < st.2 + 1) ∧
      r.2.2 = st.2 + 1 := by
  rcases st with ⟨table, count⟩
  dsimp only [bankStepIndexed, bankStep]
  cases hlook : table.lookup x with
  | some entry =>
    have hlt := (hinv.1 x entry.1 entry.2 (List.mem_of_lookup_eq_some hlook)).1
    exact ⟨⟨fun q v i h => ⟨Nat.lt_succ_of_lt (hinv.1 q v i h).1, (hinv.1 q v i h).2⟩, hinv.2⟩,
      ⟨entry.2, hlook, rfl, Nat.lt_succ_of_lt hlt⟩, rfl⟩
  | none =>
    refine ⟨⟨?_, ?_⟩, ⟨count, by simp, rfl, Nat.lt_succ_self _⟩, rfl⟩
    · rintro q v i h
      rcases List.mem_cons.mp h with heq | htail
      · cases heq; exact ⟨Nat.lt_succ_self _, rfl⟩
      · exact ⟨Nat.lt_succ_of_lt (hinv.1 q v i htail).1, (hinv.1 q v i htail).2⟩
    · intro q₁ v₁ q₂ v₂ i h1 h2
      rw [List.lookup_cons_eq_ite] at h1 h2
      split_ifs at h1 h2 with eq1 eq2 eq2
      · exact eq1.trans eq2.symm
      · cases h1
        exact absurd (hinv.1 q₂ v₂ count (List.mem_of_lookup_eq_some h2)).1 (lt_irrefl _)
      · cases h2
        exact absurd (hinv.1 q₁ v₁ count (List.mem_of_lookup_eq_some h1)).1 (lt_irrefl _)
      · exact hinv.2 q₁ v₁ q₂ v₂ i h1 h2

private theorem bankStepIndexed_eq_withSampleList {Val H : Type} (proj : Val → H)
    (fallback : Val) (all : List Val) {γ : Type}
    (prog : OracleComp (fun _ : List Bool => H) γ)
    (table : List (List Bool × (Val × ℕ))) (k : ℕ) :
    PMF.pure ((OracleComp.interpret (bankStepHandler proj fallback all) prog).run (table, k)) =
      ((OracleComp.interpret (withSampleList (spec := fun _ : List Bool => H) (m := PMF)
          fallback fun val q st => PMF.pure (bankStep proj val q st))
        prog).run ((table, k), all.drop k)).map fun (a, st, _) => (a, st) := by
  induction prog using OracleComp.induction generalizing table k with
  | pure a => simp only [interp_norm, pmf_norm]; rfl
  | query_bind q cont ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query (spec := fun _ : List Bool => H) q) cont =
        (OracleComp.query q >>= cont) := rfl
    rw [hbind]
    have hhead : (all.drop k).headD fallback = all.getD k fallback := by
      rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
    simp only [interp_norm]
    dsimp only [bankStepHandler, withSampleList, StateT.run, bankStepIndexed]
    simp only [pmf_norm, hhead, List.tail_drop]
    cases hlook : table.lookup q <;>
      simp only [bankStep, hlook, pmf_norm] <;> exact ih _ _ (k + 1)

/-- Online `(bankStep id)` with fresh uniform draws reproduces `oracle H` on projected caches. -/
private theorem interpret_online_bankStep_eq_oracle {H γ : Type} [Fintype H] [Nonempty H]
    (prog : OracleComp (fun _ : List Bool => H) γ)
    (table : List (List Bool × (H × ℕ))) (k : ℕ) :
    ((interpret (m := StateT (List (List Bool × (H × ℕ)) × ℕ) PMF)
        (fun q st => (PMF.uniformOfFintype H).bind fun val => PMF.pure (bankStep id val q st))
        prog).run (table, k)).map
      (fun (a, st) => (a, st.1.map fun (key, v, _) => (key, v))) =
      (interpret (oracle H) prog).run (table.map fun (key, v, _) => (key, v)) := by
  induction prog using OracleComp.induction generalizing table k with
  | pure a => simp [interp_norm, pmf_norm]
  | query_bind q cont ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query (spec := fun _ : List Bool => H) q) cont =
        (OracleComp.query q >>= cont) := rfl
    rw [hbind]
    simp only [interp_norm, pmf_norm]
    have hlook := (List.lookup_beq_congr List.instBEq instBEqOfDecidableEq q _).symm.trans
      (List.lookup_map_snd table Prod.fst q)
    cases htab : table.lookup q with
    | some entry =>
      simp only [htab] at hlook
      rw [run_oracle_of_lookup_eq_some hlook]
      dsimp only [StateT.run]
      simp only [bankStep, htab, id_eq, pmf_norm, PMF.bind_const]
      exact ih entry.1 table (k + 1)
    | none =>
      simp only [htab] at hlook
      rw [run_oracle_of_lookup_eq_none hlook]
      dsimp only [StateT.run]
      simp only [bankStep, htab, id_eq, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun val _ => ih val ((q, (val, k)) :: table) (k + 1)

/-- Presampling `K` uniform digests reproduces `oracle H` for any `K`-query-bounded program. -/
private theorem run_interpret_oracle_map_fst_eq_iid_bankStep {H γ : Type} [Fintype H] [Nonempty H]
    (fallback : H) {prog : OracleComp (fun _ : List Bool => H) γ} {K : ℕ}
    (hprog : prog.IsQueryBounded K) :
    ((interpret (oracle H) prog).run []).map Prod.fst =
      (PMF.iid (PMF.uniformOfFintype H) K).map fun hs =>
        ((OracleComp.interpret (bankStepHandler id fallback (List.ofFn hs)) prog).run
          ([], 0)).1 := by
  have hon := congrArg (PMF.map Prod.fst) (interpret_online_bankStep_eq_oracle prog [] 0)
  have hpre := congrArg (PMF.map Prod.fst) (hprog.run_interpret_presample
    (PMF.uniformOfFintype H) fallback (fun val q st => PMF.pure (bankStep id val q st)) ([], 0))
  simp only [List.map_nil, pmf_norm] at hon hpre
  rw [← hon, ← hpre]
  refine PMF.bind_congr_on_support _ _ _ fun hs _ => ?_
  have hdet := congrArg (PMF.map Prod.fst)
    (bankStepIndexed_eq_withSampleList id fallback (List.ofFn hs) prog [] 0)
  simpa only [List.drop_zero, pmf_norm] using hdet.symm

/-- Mapping values through `proj` commutes with `bankStepHandler`. -/
private theorem interpret_bankStepHandler_map {Val H γ : Type} (proj : Val → H)
    (fallback : Val) (vals : List Val) (p : OracleComp (fun _ : List Bool => H) γ)
    (t : List (List Bool × (Val × ℕ))) (cnt : ℕ) :
    (OracleComp.interpret (bankStepHandler id (proj fallback) (vals.map proj)) p).run
        (t.map fun e => (e.1, Prod.map proj id e.2), cnt) =
      let rs := (OracleComp.interpret (bankStepHandler proj fallback vals) p).run (t, cnt)
      (rs.1, (rs.2.1.map fun e => (e.1, Prod.map proj id e.2), rs.2.2)) := by
  induction p using OracleComp.induction generalizing t cnt with
  | pure a => rfl
  | query_bind q cont ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query (spec := fun _ : List Bool => H) q) cont =
        (OracleComp.query q >>= cont) := rfl
    rw [hbind]
    have hget : (vals.map proj).getD cnt (proj fallback) = proj (vals.getD cnt fallback) := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases vals[cnt]? <;> rfl
    simp only [interp_norm]
    dsimp only [bankStepHandler, StateT.run, bankStepIndexed, bankStep, id_eq]
    rw [List.lookup_map_snd]
    cases t.lookup q with
    | some e => exact ih (proj e.1) t (cnt + 1)
    | none =>
      simp only [Option.map_none, hget]
      exact ih (proj (vals.getD cnt fallback)) ((q, (vals.getD cnt fallback, cnt)) :: t) (cnt + 1)

private def runBankedHandler {Val : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool)) (StateT (List (List Bool × (Val × ℕ)) × ℕ) Id)
        (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl m => fun s st =>
    let r := bankStepIndexed proj fallback vals m st
    ((α • r.1, m :: s), r.2)
  | .inr q => fun s st =>
    let r := bankStepIndexed proj fallback vals q st
    ((r.1, s), r.2)

/-- Run the typed BLS forger `prog` with `bankStepIndexed` over `vals : List Val` projected via
`proj : Val → P.G₀.Carrier d`. -/
private def runBankedForge {Val : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d))
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ) :
    ((List Bool × P.G₀.Carrier d) × List (List Bool)) ×
      (List (List Bool × (Val × ℕ)) × ℕ) :=
  ((OracleComp.interpret (P.runBankedHandler d α proj fallback vals) prog).run signed).run
    (table, count)

private theorem runBankedForge_eq_interpret_blsRunCore_forge {Val : Type} (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d))
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ) :
    (OracleComp.interpret (bankStepHandler proj fallback vals)
      ((OracleComp.interpret (P.blsCoreHandler d α) prog).run signed)).run (table, count) =
      runBankedForge P d α proj fallback vals prog signed table count := by
  induction prog using OracleComp.induction generalizing signed table count with
  | pure a => rfl
  | query_bind q cont ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query q) cont =
        (OracleComp.query q >>= cont) := rfl
    rw [hbind]
    cases q <;> (
      simp only [runBankedForge, runBankedHandler, blsCoreHandler, interp_norm]
      exact ih _ _ _ _)

private theorem interpret_bankStep_blsRunCore {Val : Type} (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)) :
    (OracleComp.interpret (bankStepHandler proj fallback vals)
        (P.blsRunCore d α prog)).run ([], 0) =
      let f := P.runBankedForge d α proj fallback vals prog [] [] 0
      let last := bankStepIndexed proj fallback vals f.1.1.1 f.2
      ((f.1.1, f.1.2, last.1), last.2) := by
  simp only [blsRunCore, interp_norm, P.runBankedForge_eq_interpret_blsRunCore_forge]
  rfl

private theorem runBankedForge_mono {Val : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d))
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ) :
    let res := runBankedForge P d α proj fallback vals prog signed table count
    (∀ q e, table.lookup q = some e → res.2.1.lookup q = some e) ∧
      (∀ m ∈ signed, m ∈ res.1.2) := by
  induction prog using OracleComp.induction generalizing signed table count with
  | pure a => exact ⟨fun _ _ h => h, fun _ h => h⟩
  | query_bind q cont ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query q) cont =
        (OracleComp.query q >>= cont) := rfl
    rw [hbind]
    rcases q with m | x
    · let r := bankStepIndexed proj fallback vals m (table, count)
      have ⟨hp, hm⟩ := ih (α • r.1) (m :: signed) r.2.1 r.2.2
      exact ⟨fun q e hq => hp q e (bankStepIndexed_lookup_mono _ _ _ m (table, count) q e hq),
        fun q hq => hm q (List.mem_cons_of_mem _ hq)⟩
    · let r := bankStepIndexed proj fallback vals x (table, count)
      have ⟨hp, hm⟩ := ih r.1 signed r.2.1 r.2.2
      exact ⟨fun q e hq => hp q e (bankStepIndexed_lookup_mono _ _ _ x (table, count) q e hq), hm⟩

private theorem runBankedForge_bounds {Val : Type} (d : P.G₀.Desc) (α : ZMod (P.G₀.order d))
    (proj : Val → P.G₀.Carrier d) (fallback : Val) (vals : List Val)
    {prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d)}
    {Qs Qro : ℕ} (hs : prog.IsCostBounded signingCost Qs)
    (hh : prog.IsCostBounded hashCost Qro)
    (signed : List (List Bool)) (table : List (List Bool × (Val × ℕ))) (count : ℕ)
    (hinv : BankInv fallback vals table count) :
    let res := runBankedForge P d α proj fallback vals prog signed table count
    res.1.2.length ≤ signed.length + Qs ∧ res.2.2 ≤ count + Qs + Qro ∧
      BankInv fallback vals res.2.1 res.2.2 := by
  induction prog generalizing Qs Qro signed table count with
  | pure a =>
    exact ⟨Nat.le_add_right _ _, (Nat.le_add_right count Qs).trans (Nat.le_add_right _ Qro), hinv⟩
  | liftBind q cont ih =>
    obtain ⟨hQs, hcontS⟩ := IsCostBounded.liftBind_iff.mp hs
    obtain ⟨hQro, hcontH⟩ := IsCostBounded.liftBind_iff.mp hh
    have hbind : PFunctor.FreeM.liftBind q cont = (OracleComp.query q >>= cont) := rfl
    rcases q with m | x
    · simp only [signingCost, hashCost, Nat.sub_zero] at hQs hcontS hcontH
      simp only [hbind, runBankedForge, interp_norm, runBankedHandler]
      obtain ⟨hinv', _, hcnt⟩ :=
        bankStepIndexed_step_inv proj fallback vals m (st := (table, count)) hinv
      obtain ⟨hlen, htot, hinv1⟩ := ih _ (hcontS _) (hcontH _) (m :: signed) _ _ hinv'
      exact ⟨le_trans hlen (by simp only [List.length_cons]; omega),
        le_trans htot (by rw [hcnt]; omega), hinv1⟩
    · simp only [signingCost, hashCost, Nat.sub_zero] at hQro hcontS hcontH
      simp only [hbind, runBankedForge, interp_norm, runBankedHandler]
      obtain ⟨hinv', _, hcnt⟩ :=
        bankStepIndexed_step_inv proj fallback vals x (st := (table, count)) hinv
      obtain ⟨hlen, htot, hinv1⟩ := ih _ (hcontS _) (hcontH _) signed _ _ hinv'
      exact ⟨hlen, le_trans htot (by rw [hcnt]; omega), hinv1⟩

/-- Challenge element represented by a Coron sample `(c, ρ) : Bool × ZMod q` relative to
`v₀ : G₀`: `v₀ + ρ • g₀` when `c = true`, and `ρ • g₀` when `c = false`. -/
@[expose] def coronSampleElem (d : P.G₀.Desc) (v₀ : P.G₀.Carrier d)
    (x : Bool × ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  if x.1 then v₀ + x.2 • P.G₀.generator d else x.2 • P.G₀.generator d

@[simp] private theorem coronSampleElem_default (d : P.G₀.Desc) (v₀ : P.G₀.Carrier d) :
    P.coronSampleElem d v₀ (false, 0) = 0 := by
  simp [coronSampleElem]

/-- Presampled Coron co-CDH step: maintains `(table, aborted, count)` where each new hash point
draws the next `(c, ρ)` from `samples` (`(false, 0)` beyond `samples`). Hash queries return
`coronSampleElem d v₀ (c, ρ)`; signing queries return `ρ • u₀` when `c = false` and mark
`aborted = true` when `c = true`. -/
@[expose] noncomputable def blsBankedReductionStep (d : P.G₀.Desc) (u₀ v₀ : P.G₀.Carrier d)
    (samples : List (Bool × ZMod (P.G₀.order d))) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ) Id
        (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d) q)
  | .inl m => fun (table, aborted, count) =>
    match table.lookup m with
    | some ((c, ρ), _) =>
      if c then (0, (table, true, count + 1))
      else (ρ • u₀, (table, aborted, count + 1))
    | none =>
      let val := samples.getD count (false, 0)
      let table' := (m, (val, count)) :: table
      if val.1 then (0, (table', true, count + 1))
      else (val.2 • u₀, (table', aborted, count + 1))
  | .inr q => fun (table, aborted, count) =>
    match table.lookup q with
    | some (sample, _) => (P.coronSampleElem d v₀ sample, (table, aborted, count + 1))
    | none =>
      let val := samples.getD count (false, 0)
      let table' := (q, (val, count)) :: table
      (P.coronSampleElem d v₀ val, (table', aborted, count + 1))

/-- Finish the banked Coron co-CDH reduction after the forger outputs `msig`. -/
@[expose] def blsBankedReductionFinish (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d)
    (samples : List (Bool × ZMod (P.G₀.order d)))
    (msig : List Bool × P.G₀.Carrier d) :
    List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)) × Bool × ℕ → P.G₀.Carrier d
  | (table, aborted, count) =>
    if aborted then 0
    else
      let (cstar, rhostar) :=
        match table.lookup msig.1 with
        | some (sample, _) => sample
        | none => samples.getD count (false, 0)
      if cstar then msig.2 - rhostar • u₀ else 0

/-- Distribution-level banked Coron co-CDH reduction for an arbitrary typed `Forger`,
parameterized by the Bernoulli coin law `coin` and exponent law `expLaw` (defaulting to exact
uniform on `ZMod (P.G₀.order d)`). -/
@[expose] noncomputable def blsBankedReduction (d : P.G₀.Desc)
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d))
    (K : ℕ) (coin : PMF Bool)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (expLaw : PMF (ZMod (P.G₀.order d)) := PMF.uniformOfFintype (ZMod (P.G₀.order d))) :
    PMF (P.G₀.Carrier d) :=
  A.coins.bind fun s =>
    (PMF.iid coin K).bind fun cs =>
      (PMF.iid expLaw K).map fun rhos =>
        let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
        let res := (OracleComp.interpret (P.blsBankedReductionStep d u₀ v₀ samples)
          (A.forge u₁ s)).run ([], false, 0)
        P.blsBankedReductionFinish d u₀ samples res.1 res.2

/-- Exact deterministic agreement between `runBankedForge` and `blsBankedReductionStep` whenever
every signed message ends up in `table_final` with coin `false`. -/
private theorem blsBankedReductionStep_eq_runBankedForge (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d))
    (samples : List (Bool × ZMod (P.G₀.order d)))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (List Bool × P.G₀.Carrier d))
    (signed0 : List (List Bool))
    (table0 : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ))) (count0 : ℕ)
    (havoid : ∀ m ∈ (runBankedForge P d α (P.coronSampleElem d (β • P.G₀.generator d))
        (false, 0) samples prog signed0 table0 count0).1.2,
      ∀ c ρ i, (runBankedForge P d α (P.coronSampleElem d (β • P.G₀.generator d))
        (false, 0) samples prog signed0 table0 count0).2.1.lookup m = some ((c, ρ), i) →
        c = false) :
    (OracleComp.interpret
        (P.blsBankedReductionStep d (α • P.G₀.generator d) (β • P.G₀.generator d) samples)
        prog).run (table0, false, count0) =
      let r := runBankedForge P d α (P.coronSampleElem d (β • P.G₀.generator d))
        (false, 0) samples prog signed0 table0 count0
      (r.1.1, (r.2.1, false, r.2.2)) := by
  let proj := P.coronSampleElem d (β • P.G₀.generator d)
  have hsig (ρ : ZMod (P.G₀.order d)) : ρ • (α • P.G₀.generator d) = α • proj (false, ρ) := by
    simp [proj, coronSampleElem, smul_smul, mul_comm]
  induction prog using OracleComp.induction generalizing signed0 table0 count0 with
  | pure a => rfl
  | query_bind q cont ih =>
    have hbind : PFunctor.FreeM.bind (OracleComp.query q) cont =
        (OracleComp.query q >>= cont) := rfl
    rw [hbind] at havoid ⊢
    simp only [interp_norm, runBankedForge, runBankedHandler] at havoid ⊢
    dsimp only [blsBankedReductionStep, StateT.run, bankStepIndexed, bankStep] at havoid ⊢
    rcases q with m | x
    · cases hlook : table0.lookup m with
      | some e =>
        rcases e with ⟨⟨cm, ρm⟩, i'⟩
        simp only [hlook] at havoid ⊢
        have ⟨hpres, hmono⟩ := P.runBankedForge_mono d α proj (false, 0) samples
          (cont (α • proj (cm, ρm))) (m :: signed0) table0 (count0 + 1)
        have hcm : cm = false := havoid m (hmono m List.mem_cons_self) cm ρm i' (hpres m _ hlook)
        subst hcm
        simp only [Bool.false_eq_true, ↓reduceIte, hsig]
        exact ih (α • proj (false, ρm)) (m :: signed0) table0 (count0 + 1) havoid
      | none =>
        simp only [hlook] at havoid ⊢
        rcases hv : samples.getD count0 (false, 0) with ⟨cm, ρm⟩
        simp only [hv] at havoid ⊢
        have ⟨hpres, hmono⟩ := P.runBankedForge_mono d α proj (false, 0) samples
          (cont (α • proj (cm, ρm))) (m :: signed0) ((m, ((cm, ρm), count0)) :: table0) (count0 + 1)
        have hcm : cm = false :=
          havoid m (hmono m List.mem_cons_self) cm ρm count0 (hpres m _ (by simp))
        subst hcm
        simp only [Bool.false_eq_true, ↓reduceIte, hsig]
        exact ih (α • proj (false, ρm)) (m :: signed0) ((m, ((false, ρm), count0)) :: table0)
          (count0 + 1) havoid
    · cases hlook : table0.lookup x <;>
        (simp only [hlook] at havoid ⊢; exact ih _ signed0 _ _ havoid)

/-- Pushing `PMF.uniformOfFintype (ZMod q)` through `coronSampleElem` yields
`PMF.uniformOfFintype (P.G₀.Carrier d)` regardless of `c` and `v₀`. -/
private theorem map_coronSampleElem_uniform (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (v₀ : P.G₀.Carrier d) (c : Bool) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (fun ρ => P.coronSampleElem d v₀ (c, ρ)) =
      PMF.uniformOfFintype (P.G₀.Carrier d) := by
  have hbi : Function.Bijective fun ρ => P.coronSampleElem d v₀ (c, ρ) := by
    cases c
    · simpa [coronSampleElem] using P.G₀.smul_generator_bijective d
    · simpa [coronSampleElem] using
        (Equiv.addLeft v₀).bijective.comp (P.G₀.smul_generator_bijective d)
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbi)

private theorem mul_bind_apply_le {α β : Type} (c : ℝ≥0∞) (p : PMF α) (f g : α → PMF β) (y : β)
    (h : ∀ x, c * f x y ≤ g x y) :
    c * (p.bind f) y ≤ (p.bind g) y := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun x => ?_
  rw [← mul_assoc, mul_comm c, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) zero_le

/-- **Quantitative Coron bound for typed BLS (`blsTypedROMScheme`)**: for any typed call-bounded
forger `A` (`Qs` signing calls, `Qro` hash calls) and any Bernoulli coin `coin` with
`(coin true).toReal = a⁻¹` and `Qs + 1 ≤ a`, the EUF-CMA success probability is at most
`2.72 * a` times the co-CDH success probability of `P.blsBankedReduction d A (Qs + Qro + 1) coin`.
-/
theorem succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (coin : PMF Bool) {a : ℝ} (hcoin : (coin true).toReal = a⁻¹)
    (ha : (Qs + 1 : ℝ) ≤ a) :
    (Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  let K := Qs + Qro + 1
  have ha_pos : 0 < a := by linarith [Nat.cast_nonneg (α := ℝ) Qs]
  let resFn (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d) :=
    (OracleComp.interpret (bankStepHandler id 0 (List.ofFn hs))
      (P.blsRunCore d α (A.forge (α • P.G₁.generator d) s))).run ([], 0)
  let wonPred (α : ZMod (P.G₀.order d))
      (x : (List Bool × P.G₀.Carrier d) × List (List Bool) × P.G₀.Carrier d) : Bool :=
    decide (P.pair d x.2.2 (α • P.G₁.generator d) =
      P.pair d x.1.2 (P.G₁.generator d)) && !(x.2.1.contains x.1.1)
  let wonFn α s hs := wonPred α (resFn α s hs).1
  let RFn α s hs : Finset (Fin K) :=
    ((resFn α s hs).1.2.1.filterMap fun m =>
      ((resFn α s hs).2.1.lookup m).bind
        fun e => if h : e.2 < K then some ⟨e.2, h⟩ else none).toFinset
  let idxFn α s hs : Fin K :=
    match (resFn α s hs).2.1.lookup (resFn α s hs).1.1.1 with
    | some e => if h : e.2 < K then ⟨e.2, h⟩ else ⟨0, Nat.succ_pos _⟩
    | none => ⟨0, Nat.succ_pos _⟩
  let good α s hs (cs : Fin K → Bool) : Bool :=
    wonFn α s hs && decide (cs (idxFn α s hs) = true ∧ ∀ i ∈ RFn α s hs, cs i = false)
  let E_R : Game := do
    let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let z ← P.blsBankedReduction d A K coin
      (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
    return decide (z = (α * β) • P.G₀.generator d)
  -- Step 1: Express `eufCmaGame` via `blsRunCore` presampled with `K` uniform `G₀` elements.
  have heuf_eq :
      ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          A.coins.bind fun s =>
            (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map (wonFn α s) := by
    unfold ROMSignature.eufCmaGame
    rw [show (P.blsTypedROMScheme d).keyGen =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun α => (α • P.G₁.generator d, α) from rfl]
    simp only [pmf_norm]
    peel_binds α s
    have hcontainsMsg := @List.contains_beq_congr (List Bool) List.instBEq _ instBEqOfDecidableEq _
    simp only [← hcontainsMsg]
    have hcore := P.run_interpret_blsRunCore d α (A.forge (α • P.G₁.generator d) s) []
    simp only [pmf_norm] at hcore
    rw [← hcore]
    simpa only [pmf_norm] using congrArg (PMF.map (wonPred α))
      (run_interpret_oracle_map_fst_eq_iid_bankStep 0
        (P.isQueryBounded_blsRunCore d α
          (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2))
  -- Step 2: Pointwise recovery when `(won = true ∧ cs idxStar = true ∧ ∀ i ∈ R, cs i = false)`.
  have hpointwise (α β : ZMod (P.G₀.order d)) (s : A.Coins)
      (cs : Fin K → Bool) (rhos : Fin K → ZMod (P.G₀.order d)) :
      let samples := List.ofFn fun i : Fin K => (cs i, rhos i)
      let hs : Fin K → P.G₀.Carrier d :=
        fun i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)
      good α s hs cs = true →
        let res := (OracleComp.interpret (P.blsBankedReductionStep d (α • P.G₀.generator d)
          (β • P.G₀.generator d) samples) (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
        P.blsBankedReductionFinish d (α • P.G₀.generator d) samples res.1 res.2 =
          (α * β) • P.G₀.generator d := by
    intro samples hs hgood
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hgood
    obtain ⟨hwon, hcsStar, hcsR⟩ := hgood
    let proj := P.coronSampleElem d (β • P.G₀.generator d)
    have hhs : List.ofFn hs = samples.map proj := by
      simp [samples, hs, List.map_ofFn, proj, Function.comp_def]
    have hproj0 : proj (false, 0) = 0 := P.coronSampleElem_default d _
    have hr := interpret_bankStepHandler_map proj (false, 0) samples
      (P.blsRunCore d α (A.forge (α • P.G₁.generator d) s)) [] 0
    rw [hproj0, ← hhs, List.map_nil, P.interpret_bankStep_blsRunCore d α proj (false, 0) samples]
      at hr
    have ⟨_, htot, hinv1⟩ := P.runBankedForge_bounds d α proj (false, 0) samples
      (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0 ⟨by simp, by simp⟩
    set f1 := P.runBankedForge d α proj (false, 0) samples
      (A.forge (α • P.G₁.generator d) s) [] [] 0
    have ⟨hinvLast, ⟨iStar, hlast_look, hlast_val, hiStar_lt⟩, _⟩ :=
      bankStepIndexed_step_inv proj (false, 0) samples f1.1.1.1 hinv1
    have hget_samples {i : ℕ} (hi : i < K) :
        samples.getD i (false, 0) = (cs ⟨i, hi⟩, rhos ⟨i, hi⟩) := by
      dsimp only [samples]
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hi, ↓reduceDIte, Option.getD_some]
    have havoid : ∀ m ∈ f1.1.2, ∀ c ρ i, f1.2.1.lookup m = some ((c, ρ), i) → c = false := by
      intro m hm c ρ i hmLook
      have ⟨hi_lt, hval⟩ := hinv1.1 m (c, ρ) i (List.mem_of_lookup_eq_some hmLook)
      have hiK : i < K := by omega
      have hpres := bankStepIndexed_lookup_mono proj (false, 0) samples f1.1.1.1 f1.2 m _ hmLook
      have hmem : ⟨i, hiK⟩ ∈ RFn α s hs := by
        simp only [RFn, resFn, hr, List.mem_toFinset, List.mem_filterMap]
        exact ⟨m, hm, by
          simp only [List.lookup_map_snd, hpres, Option.map_some, Prod.map_apply, id_eq,
            Option.bind_some, hiK, ↓reduceDIte]⟩
      exact (Prod.mk.inj (hval.trans (hget_samples hiK))).1.trans (hcsR _ hmem)
    dsimp only
    rw [P.blsBankedReductionStep_eq_runBankedForge d α β samples _ [] [] 0 havoid]
    simp only [blsBankedReductionFinish, Bool.false_eq_true, ↓reduceIte]
    have hiK : iStar < K := by omega
    have hidx_eq : idxFn α s hs = ⟨iStar, hiK⟩ := by
      simp only [idxFn, resFn, hr, List.lookup_map_snd, hlast_look, Option.map_some,
        Prod.map_apply, id_eq, hiK, ↓reduceDIte]
    have hstar := (hinvLast.1 _ _ _ (List.mem_of_lookup_eq_some hlast_look)).2.trans
      (hget_samples hiK)
    rw [← hidx_eq, hcsStar] at hstar
    simp only [wonFn, wonPred, resFn, hr, Bool.and_eq_true, decide_eq_true_eq] at hwon
    have hsig_eq : f1.1.1.2 = α • (bankStepIndexed proj (false, 0) samples f1.1.1.1 f1.2).1 :=
      (P.pair_right_generator_injective d (by simpa [map_smul] using hwon.1)).symm
    change (let (cstar, rhostar) := match f1.2.1.lookup f1.1.1.1 with
        | some (sample, _) => sample | none => samples.getD f1.2.2 (false, 0)
      if cstar then f1.1.1.2 - rhostar • (α • P.G₀.generator d) else 0) = _
    rw [hsig_eq, hlast_val]
    cases hfl : f1.2.1.lookup f1.1.1.1 <;> (
      simp only [hfl] at hstar ⊢
      simp only [hstar]
      simp [proj, coronSampleElem, smul_add, ← mul_smul, smul_comm α (rhos _)])
  -- Step 3: Bound `won` from `one_div_le_toOuterMeasure_iid_marked`, then decouple and transfer.
  have hmarked (α : ZMod (P.G₀.order d)) (s : A.Coins) (hs : Fin K → P.G₀.Carrier d)
      (hwon : wonFn α s hs = true) :
      idxFn α s hs ∉ RFn α s hs ∧ ((RFn α s hs).card : ℝ) + 1 ≤ a := by
    have hcore0 := P.interpret_bankStep_blsRunCore d α id 0 (List.ofFn hs)
      (A.forge (α • P.G₁.generator d) s)
    have ⟨hlen0, htot0, hinv0⟩ := P.runBankedForge_bounds d α id 0 (List.ofFn hs)
      (hA (α • P.G₁.generator d) s).1 (hA (α • P.G₁.generator d) s).2 [] [] 0 ⟨by simp, by simp⟩
    set f0 := P.runBankedForge d α id 0 (List.ofFn hs)
      (A.forge (α • P.G₁.generator d) s) [] [] 0
    have ⟨hinvLast, ⟨iStar, hlookStar, _, hiStar_lt⟩, _⟩ :=
      bankStepIndexed_step_inv id 0 (List.ofFn hs) f0.1.1.1 hinv0
    have hiK : iStar < K := by omega
    have hidx0 : idxFn α s hs = ⟨iStar, hiK⟩ := by
      simp only [idxFn, resFn, hcore0, hlookStar, hiK, ↓reduceDIte]
    have hnotMem : f0.1.1.1 ∉ f0.1.2 := fun hm => by
      simp only [wonFn, wonPred, resFn, hcore0, List.contains_iff_mem.mpr hm, Bool.not_true,
        Bool.and_false, Bool.false_eq_true] at hwon
    refine ⟨?_, ?_⟩
    · intro hmem
      simp only [RFn, resFn, hcore0, hidx0, List.mem_toFinset, List.mem_filterMap,
        Option.bind_eq_some_iff] at hmem
      obtain ⟨m, hm_signed, ⟨v, j⟩, hml, hj⟩ := hmem
      split_ifs at hj with hjK
      have hji : j = iStar := Fin.mk.inj (Option.some.inj hj)
      subst hji
      exact hnotMem (hinvLast.2 m v f0.1.1.1 _ j hml hlookStar ▸ hm_signed)
    · have hcard_le : (RFn α s hs).card ≤ Qs := by
        simp only [RFn, resFn, hcore0]
        exact (List.toFinset_card_le _).trans
          ((List.length_filterMap_le _ _).trans (by simpa using hlen0))
      exact le_trans (by exact_mod_cast Nat.succ_le_succ hcard_le) ha
  have henn :
      ENNReal.ofReal (1 / (2.72 * a)) *
          (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A) true ≤
        E_R true := by
    rw [heuf_eq]
    dsimp only [E_R, blsBankedReduction]
    simp only [pmf_norm]
    refine mul_bind_apply_le _ _ _ _ true fun α => ?_
    have hconst := PMF.bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order d)))
      (A.coins.bind fun s =>
        (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map (wonFn α s))
    rw [← hconst]
    refine mul_bind_apply_le _ _ _ _ true fun β =>
      mul_bind_apply_le _ _ _ _ true fun s => ?_
    calc ENNReal.ofReal (1 / (2.72 * a)) *
            ((PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map (wonFn α s)) true
        ≤ ((PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).bind fun hs =>
            (PMF.iid coin K).map (good α s hs)) true := by
          refine mul_bind_apply_le _ _ _ _ true fun hs => ?_
          by_cases hwon : wonFn α s hs = true
          · obtain ⟨hnot, hcard⟩ := hmarked α s hs hwon
            have hle := ENNReal.ofReal_le_of_le_toReal
              (Cslib.Probability.PMF.one_div_le_toOuterMeasure_iid_marked coin hcoin
                (RFn α s hs) hcard hnot)
            simp only [Function.comp_apply, hwon, PMF.pure_apply_self, mul_one]
            rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
            exact hle.trans_eq (congrArg _ (by ext cs; simp [good, hwon]))
          · simp [hwon]
      _ = ((PMF.iid coin K).bind fun cs =>
            (PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K).map fun hs =>
              good α s hs cs) true :=
          congrArg (· true) (PMF.bind_comm _ _ _)
      _ ≤ _ := by
          refine PMF.bind_apply_mono_on_support _ true fun cs _ => ?_
          have hiid : (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) K).map
              (fun rhos i => P.coronSampleElem d (β • P.G₀.generator d) (cs i, rhos i)) =
              PMF.iid (PMF.uniformOfFintype (P.G₀.Carrier d)) K := by
            rw [← PMF.piFin_const,
              ← PMF.piFin_map (fun _ : Fin K => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
                (fun j ρ => P.coronSampleElem d (β • P.G₀.generator d) (cs j, ρ))]
            simp only [P.map_coronSampleElem_uniform, PMF.piFin_const]
          rw [← hiid, PMF.map_comp]
          exact PMF.map_true_mono _ fun rhos _ hpred =>
            decide_eq_true_eq.mpr (hpointwise α β s cs rhos hpred)
  have hreal := ENNReal.toReal_mono (E_R.apply_ne_top true) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_div_mul_eq_div,
    div_le_iff₀ (by positivity)] at hreal
  simpa only [Game.coe_succProbability, mul_comm (2.72 * a)] using hreal

/-- Helper generalizing the exponent law of
`succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked` to any `expLaw` within statistical
distance `δ` of uniform on `ZMod (P.G₀.order d)`: incurs `(Qs + Qro + 1) * δ` additional loss
inside the `2.72 * a` factor (library infrastructure, not a source inequality). -/
theorem succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (coin : PMF Bool) {a : ℝ} (hcoin : (coin true).toReal = a⁻¹)
    (ha : (Qs + 1 : ℝ) ≤ a)
    (expLaw : PMF (ZMod (P.G₀.order d))) {δ : ℝ≥0}
    (hexp : CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))) expLaw δ) :
    (Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A) : ℝ) ≤
      2.72 * a * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) expLaw
        return decide (z = (α * β) • P.G₀.generator d)) +
        ((Qs + Qro + 1 : ℕ) : ℝ) * (δ : ℝ)) := by
  have ha_pos : 0 < a := by linarith [Nat.cast_nonneg (α := ℝ) Qs]
  have hunif := P.succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked
    d A hA coin hcoin ha
  have hclose : CloseTo
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d))
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1) coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) expLaw
        return decide (z = (α * β) • P.G₀.generator d))
      (((Qs + Qro + 1 : ℕ) * δ : ℝ≥0)) := by
    simp only [blsBankedReduction, pmf_norm]
    refine CloseTo.bind_right _ fun α _ => CloseTo.bind_right _ fun β _ =>
      CloseTo.bind_right _ fun s _ => CloseTo.bind_right _ fun cs _ => ?_
    simpa only [← ENNReal.coe_natCast, ← ENNReal.coe_mul] using
      (hexp.iid (Qs + Qro + 1)).bind_left _
  have hadv := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hclose))
  rw [NNReal.coe_mul, NNReal.coe_natCast] at hadv
  exact hunif.trans (mul_le_mul_of_nonneg_left hadv (by positivity))

/-- **Quantitative Coron co-CDH bound for typed BLS** ([BonehShoup2023], Theorem 15.1, eq. (15.9),
p. 629): for any typed call-bounded forger `A` making at most `Qs` signing queries and `Qro` hash
queries, `succProbability (eufCmaGame (P.blsTypedROMScheme d) A) ≤ 2.72 * (Qs + 1) * ...` for
`P.blsBankedReduction`. -/
theorem succProbability_eufCmaGame_blsTypedROMScheme_le
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (ROMSignature.eufCmaGame (P.blsTypedROMScheme d) A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d A (Qs + Qro + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
  refine P.succProbability_eufCmaGame_blsTypedROMScheme_le_of_banked d A hA
    ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
    (a := (Qs + 1 : ℝ)) ?_ le_rfl
  rw [PMF.map_apply, tsum_eq_single ⟨0, Nat.succ_pos _⟩]
  · rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
    simp only [decide_true, ↓reduceIte, ENNReal.toReal_inv]
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
  · intro i hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hne]

end PairingGroupFamily

namespace DecodablePairingGroupFamily

variable (P : DecodablePairingGroupFamily)

/-! ### Native word-level BLS algorithms and scheme -/

/-- Native BLS signing on encoded hash digests: query `msg`, reading at most `limit` reply
bits, then scalar-multiply the encoded digest in `G₀` by `ofBits sk`. -/
@[expose] def blsWordSign (d : P.G₀.Desc) (limit : ℕ) (sk msg : List Bool) :
    WordOracleComp Unit (List Bool) := do
  let hBits ← List.take limit <$> ProbOracleComp.query ((), msg)
  return P.G₀.smul (d, ofBits sk, hBits)

/-- Native BLS verification on bit-string signatures: query `msg`, reading at most `limit` reply
bits, test `P.isElem₀ (d, sig)`, and check
`P.pairEncoded (d, hBits, pk) = P.pairEncoded (d, sig, encode g₁)`. -/
@[expose] def blsWordVerify (d : P.G₀.Desc) (limit : ℕ) (pk msg sig : List Bool) :
    WordOracleComp Unit Bool := do
  let hBits ← List.take limit <$> ProbOracleComp.query ((), msg)
  return P.isElem₀ (d, sig) &&
    decide (P.pairEncoded (d, hBits, pk) =
      P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)))

/-- `blsWordSign` is uniformly strict oracle-PPT in the description, unary reply limit, secret key
and message. -/
theorem isOraclePPTOn_blsWordSign :
    IsOraclePPTOn (encProd P.G₀.encDesc (encProd encUnary (encProd encBits encBits))) encBits
      (fun p : P.G₀.Desc × ℕ × List Bool × List Bool =>
        P.blsWordSign p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  ppt [DecodablePairingGroupFamily.blsWordSign]

/-- `blsWordVerify` is uniformly strict oracle-PPT in the description, unary reply limit, public
key, message and signature. -/
theorem isOraclePPTOn_blsWordVerify :
    IsOraclePPTOn
      (encProd P.G₀.encDesc (encProd encUnary (encProd encBits (encProd encBits encBits))))
      encBool
      (fun p : P.G₀.Desc × ℕ × List Bool × List Bool × List Bool =>
        P.blsWordVerify p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  ppt [DecodablePairingGroupFamily.blsWordVerify]

/-- **The native word-level BLS signature scheme in the random-oracle model**
([BonehShoup2023], Section 15.5.1, pp. 627–628) at security parameter `n` and group parameters
`d`. Key generation samples `sk ← P.G₁.toFamily.sampleExp n d` and sets `pk := encode (sk • g₁)`
via `P.G₁.toFamily.schnorrSigKeyGen n d`. Verification rejects non-canonical signature words via
`P.isElem₀`. -/
@[expose] noncomputable def blsNativeROMScheme (n : ℕ) (d : P.G₀.Desc) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (P.G₀.Carrier d) where
  keyGen := ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  SignCoins := Unit
  signCoins _ _ := PMF.pure ()
  sign sk msg _ :=
    (fun h => P.G₀.smul (d, ofBits sk, P.G₀.encode d h)) <$> OracleComp.query msg
  verify pk msg sig :=
    (fun h => P.isElem₀ (d, sig) &&
      decide (P.pairEncoded (d, P.G₀.encode d h, pk) =
        P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)))) <$>
      OracleComp.query msg

/-- Exact joint realization of `blsWordSign` against any stateful `G₀` oracle whenever every
canonical digest encoding has length at most `limit`. -/
theorem runWith_blsWordSign (n : ℕ) (d : P.G₀.Desc) {limit : ℕ}
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    {Store : Type} (reply : List Bool → StateT Store PMF (P.G₀.Carrier d))
    (sk msg : List Bool) (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map (P.G₀.encode d) id))
        (P.blsWordSign d limit sk msg) state =
      OracleComp.runWith reply ((P.blsNativeROMScheme n d).sign sk msg ()) state := by
  simp only [blsWordSign, blsNativeROMScheme, runWith_norm, pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => by simp [List.take_of_length_le (hlim h)]

/-- Exact joint realization of `blsWordVerify` against any stateful `G₀` oracle whenever every
canonical digest encoding has length at most `limit`. -/
theorem runWith_blsWordVerify (n : ℕ) (d : P.G₀.Desc) {limit : ℕ}
    (hlim : ∀ h : P.G₀.Carrier d, (P.G₀.encode d h).length ≤ limit)
    {Store : Type} (reply : List Bool → StateT Store PMF (P.G₀.Carrier d))
    (pk msg sig : List Bool) (state : Store) :
    ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map (P.G₀.encode d) id))
        (P.blsWordVerify d limit pk msg sig) state =
      OracleComp.runWith reply ((P.blsNativeROMScheme n d).verify pk msg sig) state := by
  simp only [blsWordVerify, blsNativeROMScheme, runWith_norm, pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ fun ⟨h, _⟩ _ => by simp [List.take_of_length_le (hlim h)]

private theorem ofBits_encScalar_eq (d : P.G₀.Desc) (α : ZMod (P.G₀.order d)) :
    (ofBits (P.G₁.toFamily.encScalar d α) : ZMod (P.G₀.order d)) = α :=
  (congrArg (Nat.cast : ℕ → ZMod _) (Turing.MultiTapeTM.Decoder.nat.decode_enc α.val)).trans
    (ZMod.natCast_zmod_val α)

private theorem blsNativeROMScheme_sign_verifies (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d)) (m : List Bool)
    (cache : List (List Bool × P.G₀.Carrier d))
    (res : List Bool × List (List Bool × P.G₀.Carrier d))
    (hres : res ∈ ((interpret (oracle (P.G₀.Carrier d))
      ((P.blsNativeROMScheme n d).sign (P.G₁.toFamily.encScalar d α) m ())).run cache).support) :
    ∃ h, @List.lookup _ _ instBEqOfDecidableEq m res.2 = some h ∧
      (P.isElem₀ (d, res.1) &&
        decide (P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d (α • P.G₁.generator d)) =
          P.pairEncoded (d, res.1, P.G₁.encode d (P.G₁.generator d)))) = true := by
  supp_cases hres [blsNativeROMScheme, interp_norm] with ⟨r, hr, rfl⟩
  refine ⟨r.1, lookup_of_mem_support_oracle hr, ?_⟩
  simp only [isElem₀, P.G₀.smul_encode, P.ofBits_encScalar_eq, P.pairEncoded_encode, map_smul,
    LinearMap.smul_apply, decide_true, Bool.and_true]
  exact DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (α • r.1)

/-- **Correctness** of `blsNativeROMScheme`: every generated key pair and signature verifies. -/
theorem blsNativeROMScheme_correct (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] :
    (P.blsNativeROMScheme n d).Correct := by
  intro keys hkeys m _ _ cache signed hsigned verified hverified
  supp_cases hkeys [blsNativeROMScheme, PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with
    ⟨α, -, rfl⟩
  obtain ⟨h, hlookup, hver⟩ := P.blsNativeROMScheme_sign_verifies n d α m cache signed hsigned
  supp_cases hverified [blsNativeROMScheme, interp_norm, run_oracle_of_lookup_eq_some hlookup]
  exact hver

/-- **Canonical unique signatures** for native BLS verification under a canonical `G₁` public key
`P.G₁.encode d u`: checking `P.isElem₀` and the pairing equation determines `sig : List Bool`
uniquely. -/
theorem blsNativeROMScheme_unique_of_canonical (d : P.G₀.Desc) (u : P.G₁.Carrier d)
    (h : P.G₀.Carrier d) (sig₁ sig₂ : List Bool)
    (h₁ : P.isElem₀ (d, sig₁) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d u) =
        P.pairEncoded (d, sig₁, P.G₁.encode d (P.G₁.generator d)))
    (h₂ : P.isElem₀ (d, sig₂) = true ∧
      P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d u) =
        P.pairEncoded (d, sig₂, P.G₁.encode d (P.G₁.generator d))) :
    sig₁ = sig₂ := by
  obtain ⟨σ₁, _, hσ₁⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h₁.1
  obtain ⟨σ₂, _, hσ₂⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem h₂.1
  change P.G₀.Carrier d at σ₁ σ₂
  change P.G₀.encode d σ₁ = sig₁ at hσ₁
  change P.G₀.encode d σ₂ = sig₂ at hσ₂
  have hp₁ := h₁.2
  have hp₂ := h₂.2
  rw [← hσ₁, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hp₁
  rw [← hσ₂, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hp₂
  rw [← hσ₁, ← hσ₂, P.blsTypedROMScheme_unique d u h σ₁ σ₂ hp₁ hp₂]

private theorem blsNative_sufCma_worldRealize_eq_eufCma (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (α : ZMod (P.G₀.order d))
    (forger : ProbOracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d))
      (List Bool × List Bool)) :
    Interactive.World.eval (world (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α))
      (worldRealize (P.blsNativeROMScheme n d) (P.G₁.encode d (α • P.G₁.generator d)) forger
        (fun verified msig pairs =>
          verified && !@List.contains _ (@instBEqProd _ _ instBEqOfDecidableEq
            instBEqOfDecidableEq) pairs msig)) =
    Interactive.World.eval (world (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α))
      (worldRealize (P.blsNativeROMScheme n d) (P.G₁.encode d (α • P.G₁.generator d)) forger
        (fun verified ⟨msg, _⟩ pairs =>
          verified && !@List.contains _ instBEqOfDecidableEq (pairs.map Prod.fst) msg)) :=
  sufCma_worldRealize_eq_eufCma_of_unique
    (P.blsNativeROMScheme n d) (P.G₁.encode d (α • P.G₁.generator d)) (P.G₁.toFamily.encScalar d α)
    (fun h sig => P.isElem₀ (d, sig) &&
      decide (P.pairEncoded (d, P.G₀.encode d h, P.G₁.encode d (α • P.G₁.generator d)) =
        P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d))))
    (fun _ _ => rfl)
    (fun m _ cache res _ hres => P.blsNativeROMScheme_sign_verifies n d α m cache res hres)
    (fun h sig₁ sig₂ h₁ h₂ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
      exact P.blsNativeROMScheme_unique_of_canonical d (α • P.G₁.generator d) h sig₁ sig₂ h₁ h₂)
    forger

/-- **Strong = existential unforgeability for native BLS**: for every word forger, `wordSufCmaGame`
and `wordEufCmaGame` coincide. -/
theorem wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)]
    (forger : List Bool → WordOracleComp Bool (List Bool × List Bool)) :
    wordSufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d) forger =
      wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        forger := by
  unfold wordSufCmaGame wordEufCmaGame worldGame
  peel_binds keys
  supp_cases keys_mem [blsNativeROMScheme, PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with
    ⟨α, -, rfl⟩
  have hcontains := @List.contains_beq_congr (List Bool × List Bool)
    (@instBEqProd _ _ List.instBEq List.instBEq) _
    (@instBEqProd _ _ instBEqOfDecidableEq instBEqOfDecidableEq) _
  have hcontainsMsg := @List.contains_beq_congr (List Bool) List.instBEq _ instBEqOfDecidableEq _
  simpa only [hcontains, hcontainsMsg] using P.blsNative_sufCma_worldRealize_eq_eufCma n d α
    (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
      (forger (P.G₁.encode d (α • P.G₁.generator d))))

/-- **Strong = existential unforgeability for native BLS `Forger` games**: for every native
`Forger`, `sufCmaGame` and `eufCmaGame` coincide. -/
theorem sufCmaGame_blsNativeROMScheme_eq_eufCmaGame (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)]
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) :
    sufCmaGame (P.blsNativeROMScheme n d) A = eufCmaGame (P.blsNativeROMScheme n d) A := by
  rw [eufCmaGame_eq_worldGame]
  unfold sufCmaGame
  peel_binds keys s
  supp_cases keys_mem [blsNativeROMScheme, PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with
    ⟨α, -, rfl⟩
  exact P.blsNative_sufCma_worldRealize_eq_eufCma n d α
    (liftOracleForger (A.forge (P.G₁.encode d (α • P.G₁.generator d)) s))

/-- **Native BLS SUF-CMA ↔ EUF-CMA**: strong unforgeability and existential unforgeability coincide
in the random-oracle model. -/
theorem sufCma_iff_eufCma_blsNativeROMScheme (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))] :
    ROMSignature.SUFCMA (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) ↔
    ROMSignature.EUFCMA (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) :=
  ⟨ROMSignature.SUFCMA.eufCma, fun hEuf => ROMSignature.SUFCMA.of_negligible fun prog hprog => by
    simpa only [wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame] using
      hEuf.negligible prog hprog⟩

end DecodablePairingGroupFamily

end Cslib.Crypto
