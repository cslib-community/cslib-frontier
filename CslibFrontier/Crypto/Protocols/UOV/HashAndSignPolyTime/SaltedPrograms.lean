/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Uses private `Basic.lean` helpers (`toBoundedTyped`, `computableInPolyTime_wordCheck_comp`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Salted ROM hash-and-sign word reductions and uniform PPT certificates

Defines `saltedPSDistinguisherWord` and `saltedInverterWord` together with their
uniform strict `IsOraclePPT` / `IsPPTOn` efficiency certificates and typed adapter.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

attribute [local fun_prop] computableInPolyTime_wordCheck_comp

/-! ### Section 2A: Salted ROM EUF-CMA word reductions and certificates -/

/-- Stateful bad-query simulator translating word-level salted `ForgerSpec` queries to typed
salted `ForgerSpec` queries while locally sampling malformed random-oracle queries. -/
private noncomputable def saltedBadHandler (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × BitString (sys.targetLen n)))
        (ProbOracleComp
          (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
            (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n))))
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
  fun q badCache =>
    match q with
    | Sum.inl m => do
      let rx ← ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n))) (Sum.inl m)
      pure (encProd encBits (encSilentOption encBits)
        (encBitString (saltLen n) rx.1, rx.2.map Subtype.val), badCache)
    | Sum.inr w =>
      match parseSaltedQuery? (saltLen n) w with
      | some mr => do
        let y ← ProbOracleComp.query
          (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
            (BitString (saltLen n) × Option (BoundedWord bound))
            (BitString (sys.targetLen n))) (Sum.inr mr)
        pure (y, badCache)
      | none =>
        match badCache.lookup w with
        | some y => pure (y, badCache)
        | none => do
          let y ← ProbOracleComp.sample
            (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
              (BitString (saltLen n) × Option (BoundedWord bound))
              (BitString (sys.targetLen n)))
            (ProbComp.uniform (BitString (sys.targetLen n)))
          pure (y, (w, y) :: badCache)

/-- Typed salted output decoder mapping a forged word `(mStar, sigWord)` to
`(mStar, rStar, xOpt)`. -/
private noncomputable def wordSaltedDecodeSig (sLen bound : ℕ)
    (msig : List Bool × List Bool) :
    List Bool × (BitString sLen × Option (BoundedWord bound)) :=
  let d := decodeSaltedSig sLen msig.2
  (msig.1, d.1, clipPreimageWord bound d.2)

/-- Typed-domain adapter mapping a saved-coin word forger `A` against `wordSaltedScheme` to a
probabilistic `ForgerSpec` adversary against `saltedScheme (toBoundedTyped sys n bound)
(BitString (saltLen n))`, routing well-formed hash queries to the external RO and simulating
malformed hash queries locally via lazy sampling. -/
private noncomputable def wordSaltedProbForgerToTyped (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) :
    List Bool → ProbOracleComp
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)))
      (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) :=
  fun pk => do
    let coins ← ProbOracleComp.sample coinSampler
    let res ← StateT.run (OracleComp.interpret (saltedBadHandler sys saltLen n bound)
      (A.forge pk coins)) []
    pure (wordSaltedDecodeSig (saltLen n) bound res.1)


private theorem wordSaltedProbForgerToTyped_callBounded (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) {q_S q_H : ℕ}
    (hA : A.CallBounded q_S q_H) :
    ProbForgerCallBounded (wordSaltedProbForgerToTyped sys saltLen n bound A coinSampler)
      q_S (dyadicSize q_H - 1) := by
  have hle : q_H ≤ dyadicSize q_H - 1 := by
    have := lt_dyadicSize q_H
    omega
  intro pk
  have hrun (b : ℕ) (costW : List Bool ⊕ List Bool → ℕ)
      (costS : List Bool ⊕ (List Bool × BitString (saltLen n)) → ℕ)
      (hcb : ∀ coins, OracleComp.IsCostBounded costW (A.forge pk coins) b)
      (hinl : ∀ m, costS (Sum.inl m) ≤ costW (Sum.inl m))
      (hinr : ∀ w mr, parseSaltedQuery? (saltLen n) w = some mr →
        costS (Sum.inr mr) ≤ costW (Sum.inr w)) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costS)
        (wordSaltedProbForgerToTyped sys saltLen n bound A coinSampler pk) b := by
    dsimp only [wordSaltedProbForgerToTyped]
    simpa only [Nat.zero_add, Nat.add_zero, ProbOracleComp.sample_eq_liftLeft] using
      (OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) coinSampler).bind
        fun coins =>
          (OracleComp.IsCostBounded.run_interpret (fun q st => by
            cases q with
            | inl m =>
              exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl m))).bind
                fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simpa using hinl m)
            | inr w =>
              dsimp only [saltedBadHandler, StateT.run]
              cases hq : parseSaltedQuery? (saltLen n) w with
              | some mr =>
                exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr mr))).bind
                  fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simpa using hinr w mr hq)
              | none =>
                cases st.lookup w with
                | some _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
                | none =>
                  simpa only [ProbOracleComp.sample_eq_liftLeft] using
                    ((OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl)
                      _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _))
            (hcb coins) []).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact ⟨hrun q_S ROMSignature.signingCost ROMSignature.signingCost
      (fun coins => (hA pk coins).1) (fun _ => le_rfl) (fun _ _ _ => le_rfl),
    (hrun q_H ROMSignature.hashCost ROMSignature.hashCost
      (fun coins => (hA pk coins).2) (fun _ => le_rfl) (fun _ _ _ => le_rfl)).mono hle⟩

/-- Replay output plus `(cache, signed)` state returned by `saltedPSDistinguisherWord`. -/
abbrev SaltedPSReplayOut :=
  (List Bool × List Bool) × (List (List Bool × List Bool) × List (List Bool))

/-- Forged message word from `SaltedPSReplayOut`. -/
abbrev SaltedPSReplayOut.msg (r : SaltedPSReplayOut) : List Bool := r.1.1

/-- Forged signature word from `SaltedPSReplayOut`. -/
abbrev SaltedPSReplayOut.sig (r : SaltedPSReplayOut) : List Bool := r.1.2

/-- Memoized salted random-oracle table from `SaltedPSReplayOut`. -/
abbrev SaltedPSReplayOut.cache (r : SaltedPSReplayOut) :
    List (List Bool × List Bool) := r.2.1

/-- Signed message list recorded by `SaltedPSReplayOut`. -/
abbrev SaltedPSReplayOut.signed (r : SaltedPSReplayOut) : List (List Bool) := r.2.2

/-- State handler for the word-level salted `PS` distinguisher `saltedPSDistinguisherWord`. -/
@[expose] noncomputable def wordSaltedPSHandler (targetLen saltLen psBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (req : Bool × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool)) :
    WordOracleComp Unit (List Bool × (List (List Bool × List Bool) × List (List Bool))) :=
  if req.1 then
    let yOpt := st.1.lookup req.2
    if yOpt.isSome then return (yOpt.getD [], st)
    else do
      let yBits ← ProbOracleComp.sample (BitString.sampleList (targetLen caller.1))
      return (yBits, ((req.2, yBits) :: st.1, st.2))
  else do
    let rBits ← ProbOracleComp.sample (BitString.sampleList (saltLen caller.1))
    let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
    let yx := decodeWordPSReplyList (targetLen caller.1) yxWord
    return (encProd encBits (encSilentOption encBits) (rBits, yx.2),
      ((encProd encBits encBits (req.2, rBits), yx.1) :: st.1, req.2 :: st.2))

/-- Word-level salted `PS` distinguisher corresponding to `UOV.HashAndSign.saltedPSDistinguisher`
for a saved-coin word forger `machine`. -/
@[expose] noncomputable def saltedPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (saltLen psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk => do
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res : SaltedPSReplayOut ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req st => wordSaltedPSHandler sys.targetLen saltLen psBound (n, pk) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], [])
    let parsed := parseSaltedSigWord (saltLen n) (SaltedPSReplayOut.sig res)
    let yOpt :=
      (SaltedPSReplayOut.cache res).lookup
        (encProd encBits encBits (SaltedPSReplayOut.msg res, parsed.1))
    let yStarBits ←
      if yOpt.isSome then pure (yOpt.getD [])
      else ProbOracleComp.sample (BitString.sampleList (sys.targetLen n))
    return (sys.wordCheck n pk yStarBits parsed.2 &&
      !(SaltedPSReplayOut.signed res).contains (SaltedPSReplayOut.msg res))

/-- State handler for the word-level salted `INV` inverter `saltedInverterWord`. -/
@[expose] noncomputable def wordSaltedInvHandler (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (caller : (ℕ × List Bool) × List Bool × ℕ) (req : Bool × List Bool)
    (st : List (List Bool × List Bool) × ℕ) :
    ProbComp (List Bool × (List (List Bool × List Bool) × ℕ)) :=
  match caller with
  | ((n, pk), yStarWord, jVal) =>
    if req.1 then
      let yOpt := st.1.lookup req.2
      if yOpt.isSome then return (yOpt.getD [], st)
      else
        if isValidSaltedQuery (saltLen n) req.2 then
          if st.2 = jVal then
            return (yStarWord, ((req.2, yStarWord) :: st.1, st.2 + 1))
          else do
            let yBits ← BitString.sampleList (sys.targetLen n)
            return (yBits, ((req.2, yBits) :: st.1, st.2 + 1))
        else do
          let yBits ← BitString.sampleList (sys.targetLen n)
          return (yBits, ((req.2, yBits) :: st.1, st.2))
    else do
      let rBits ← BitString.sampleList (saltLen n)
      let yx ← sys.wordSampleSimPair n pk
      return (encProd encBits (encSilentOption encBits) (rBits, yx.2),
        ((encProd encBits encBits (req.2, rBits), yx.1) :: st.1, st.2))

/-- Word-level salted `INV` reduction corresponding to `UOV.HashAndSign.saltedInverter` for a
saved-coin word forger `machine` using exact dyadic target-query guessing (`sampleDyadicIndex`). -/
@[expose] noncomputable def saltedInverterWord (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPreimageInverter :=
  fun n (pk, yStarWord) => do
    let jVal ← ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n)
    let coins ← BitString.sampleList (savedCoinBudget c d keyC keyD n)
    let ((_, sigStarWord), _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordSaltedInvHandler sys saltLen ((n, pk), yStarWord, jVal) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], 0)
    return (parseSaltedSigWord (saltLen n) sigStarWord).2


/-- Caller context for `saltedPSDistinguisherWord` after sampling the saved-forger coins. -/
private structure SaltedPSCaller where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Encoded public key word. -/
  pk : List Bool
  /-- Sampled random coin tape for the replayed word forger. -/
  coins : List Bool

/-- Purely private right-nested `encProd` layout of `SaltedPSCaller`:
`(secParam, (pk, coins))` encoded with `encUnary`, `encBits`, `encBits`. -/
private enc_structure encSaltedPSCaller : SaltedPSCaller where
  secParam : encUnary, pk : encBits, coins : encBits

/-- Caller context for `saltedInverterWord` after sampling the target-query guess and coins. -/
private structure SaltedInvCaller where
  /-- Security parameter in unary. -/
  secParam : ℕ
  /-- Encoded public key word. -/
  pk : List Bool
  /-- Encoded trapdoor challenge image `y⋆`. -/
  target : List Bool
  /-- Sampled dyadic guess for the forged random-oracle query index, in unary. -/
  guess : ℕ
  /-- Sampled random coin tape for the replayed word forger. -/
  coins : List Bool

/-- Purely private right-nested `encProd` layout of `SaltedInvCaller`:
`(secParam, (pk, (target, (guess, coins))))` encoded with `encUnary`, `encBits`, `encBits`,
`encUnary`, `encBits`. -/
private enc_structure encSaltedInvCaller : SaltedInvCaller where
  secParam : encUnary, pk : encBits, target : encBits, guess : encUnary, coins : encBits

theorem isOraclePPT_saltedPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (saltLen psBound : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsOraclePPT encBool
      (saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  have htLen := sys.targetLen_poly
  let stateEnc : List (List Bool × List Bool) × List (List Bool) ↪ List Bool :=
    encProd (encList (encProd encBits encBits)) (encList encBits)
  have hRun := hreplay.run_interpret_preprocess_open_of_bounded_growth
    (input := encSaltedPSCaller) (operationEncoding := encBool) (stateEncoding := stateEnc)
    (handler := fun a req st =>
      wordSaltedPSHandler sys.targetLen saltLen psBound (a.secParam, a.pk) req st)
    (prepare := fun a => (a.secParam, a.pk, a.coins)) (initial := fun _ => ([], []))
    (growth := fun a w =>
      20 * w.length + 12 * sys.targetLen a.secParam + 8 * saltLen a.secParam + 32)
    (by fun_prop) (by realize_ppt [wordSaltedPSHandler]) (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    (fun ⟨n, pk, coins⟩ req ⟨cache, signed⟩ _ res hres => by
      refine ⟨trivial, ?_⟩
      have hss : ∀ {α : Type} (p : ProbComp α),
          OracleComp.supportWith (fun _ => Set.univ)
            (ProbOracleComp.sample (spec := fun _ : Unit × List Bool => List Bool) p) =
          (ProbComp.eval p).support := ProbOracleComp.support_sample
      supp_cases hres [wordSaltedPSHandler, decodeWordPSReplyList, OracleComp.support, hss,
        ProbOracleComp.supportWith_query, BitString.eval_sampleList,
        BitString.mem_support_uniformList_iff]
      · exact Nat.le_add_right _ _
      · enc_len [stateEnc]
      · enc_len [stateEnc, List.length_take])
  have _ := hRun.preprocess (prepare := fun ((n, pk), coins) => (⟨n, pk, coins⟩ : SaltedPSCaller))
    (by realize_ppt)
  realize_ppt [saltedPSDistinguisherWord]

@[program_certificate]
theorem isPPT_saltedInverterWord (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsPPTOn encTrapdoorInput (encSilentOption encBits)
      (fun p => saltedInverterWord sys saltLen keyC keyD c d k Control machine p.1 p.2) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  have hsmp := sys.isPPTOn_wordSampleSimPair
  have htLen := sys.targetLen_poly
  let stateEnc : List (List Bool × List Bool) × ℕ ↪ List Bool :=
    encProd (encList (encProd encBits encBits)) encUnary
  have hRun := hreplay.run_interpret_preprocess_of_bounded_growth
    (input := encSaltedInvCaller) (operationEncoding := encBool) (stateEncoding := stateEnc)
    (handler := fun a req st =>
      wordSaltedInvHandler sys saltLen ((a.secParam, a.pk), a.target, a.guess) req st)
    (prepare := fun a => (a.secParam, a.pk, a.coins)) (initial := fun _ => ([], 0))
    (growth := fun a w =>
      16 * w.length + 12 * sys.targetLen a.secParam + 8 * saltLen a.secParam +
        4 * a.target.length + 32)
    (by fun_prop) (by realize_ppt [wordSaltedInvHandler]) (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    (fun ⟨n, pk, yStarWord, jVal, coins⟩ req ⟨cache, hCount⟩ _ res hres => by
      refine ⟨trivial, ?_⟩
      supp_cases hres [wordSaltedInvHandler, WordTrapdoorPreimageSystem.wordSampleSimPair,
        apply_ite ProbComp.eval, BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
      · exact Nat.le_add_right _ _
      · enc_len [stateEnc]
      · enc_len [stateEnc]
      · enc_len [stateEnc]
      · have := sys.eval_length n pk ‹_›; enc_len [stateEnc])
  have _ := hRun.preprocess
    (prepare := fun (((n, pk), yStarWord, jVal), coins) =>
      (⟨n, pk, yStarWord, jVal, coins⟩ : SaltedInvCaller))
    (by realize_ppt)
  realize_ppt [saltedInverterWord]

end Cslib.Crypto.UOV.HashAndSign
