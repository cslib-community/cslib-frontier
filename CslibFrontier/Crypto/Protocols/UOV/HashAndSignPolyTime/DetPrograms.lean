/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Uses private `Basic.lean` helpers (`toBoundedTyped`, `computableInPolyTime_wordCheck_comp`,
-- `length_encOption_decodePreimageWord_le`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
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
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Deterministic unsalted ROM hash-and-sign word reductions and certificates

Defines `detPSDistinguisherWord`, `detPSOneDistinguisherWord`, and `detInverterWord`
together with their uniform strict `IsOraclePPT` / `IsPPTOn` efficiency certificates
and typed forger adapter.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

attribute [local fun_prop] computableInPolyTime_wordCheck_comp

/-- Typed-domain query adapter mapping deterministic word `ForgerSpec` queries to typed
`ForgerSpec` queries. -/
private noncomputable def detAdaptHandler (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) :
    (q : List Bool ⊕ List Bool) →
      ProbOracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n)))
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
  fun q =>
    match q with
    | Sum.inl m => do
      let x ← ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n))) (Sum.inl m)
      pure (encSilentOption encBits (x.map Subtype.val))
    | Sum.inr w =>
      ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n))) (Sum.inr w)

/-- Typed deterministic output decoder mapping a forged word `(mStar, sigWord)` to
`(mStar, xOpt)`. -/
private noncomputable def wordDetDecodeSig (bound : ℕ) (msig : List Bool × List Bool) :
    List Bool × Option (BoundedWord bound) :=
  (msig.1, clipPreimageWord bound (decodePreimageWord msig.2))

/-- Typed-domain adapter mapping a saved-coin word forger `A` against `wordDetScheme` to a
probabilistic `ForgerSpec` adversary against `detScheme (toBoundedTyped sys n bound)`. -/
private noncomputable def wordDetProbForgerToTyped (sys : WordTrapdoorPreimageSystem)
    (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) :
    List Bool → ProbOracleComp
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n)))
      (List Bool × Option (BoundedWord bound)) :=
  fun pk => do
    let coins ← ProbOracleComp.sample coinSampler
    let res ← OracleComp.interpret (detAdaptHandler sys n bound) (A.forge pk coins)
    pure (wordDetDecodeSig bound res)

private theorem wordDetProbForgerToTyped_callBounded (sys : WordTrapdoorPreimageSystem)
    (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) {q_S q_H : ℕ}
    (hA : A.CallBounded q_S q_H) :
    ProbForgerCallBounded (wordDetProbForgerToTyped sys n bound A coinSampler)
      q_S (dyadicSize q_H - 1) := by
  have hle : q_H ≤ dyadicSize q_H - 1 := by
    have := lt_dyadicSize q_H
    omega
  intro pk
  have hrun (b : ℕ) (cost : List Bool ⊕ List Bool → ℕ)
      (hcb : ∀ coins, OracleComp.IsCostBounded cost (A.forge pk coins) b) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
        (wordDetProbForgerToTyped sys n bound A coinSampler pk) b := by
    dsimp only [wordDetProbForgerToTyped]
    simpa only [Nat.zero_add, Nat.add_zero, ProbOracleComp.sample_eq_liftLeft] using
      (OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) coinSampler).bind
        fun coins =>
          (OracleComp.IsCostBounded.interpret (fun q => by
            cases q with
            | inl m =>
              exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl m))).bind
                fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp)
            | inr w =>
              exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr w))).mono (by simp))
            (hcb coins)).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact ⟨hrun q_S ROMSignature.signingCost fun coins => (hA pk coins).1,
    (hrun q_H ROMSignature.hashCost fun coins => (hA pk coins).2).mono hle⟩

/-- Cache entry `(yBits, xOpt)` stored by `wordDetPSHandler`. -/
abbrev DetPSCacheEntry := List Bool × Option (List Bool)

/-- Replay output plus `(cache, signed)` state returned by `detPSDistinguisherWord`. -/
abbrev DetPSReplayOut :=
  (List Bool × List Bool) × (List (List Bool × DetPSCacheEntry) × List (List Bool))

/-- Forged message word from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.msg (r : DetPSReplayOut) : List Bool := r.1.1

/-- Forged signature word from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.sig (r : DetPSReplayOut) : List Bool := r.1.2

/-- Memoized deterministic random-oracle table from `DetPSReplayOut`. -/
abbrev DetPSReplayOut.cache (r : DetPSReplayOut) :
    List (List Bool × DetPSCacheEntry) := r.2.1

/-- Signed message list recorded by `DetPSReplayOut`. -/
abbrev DetPSReplayOut.signed (r : DetPSReplayOut) : List (List Bool) := r.2.2

/-- State handler for the word-level deterministic `PS` distinguisher
`detPSDistinguisherWord`. -/
@[expose] noncomputable def wordDetPSHandler (targetLen psBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (req : Bool × List Bool)
    (st : List (List Bool × DetPSCacheEntry) × List (List Bool)) :
    WordOracleComp Unit (List Bool × (List (List Bool × DetPSCacheEntry) × List (List Bool))) :=
  let yOpt := st.1.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD ([], none)).1, st)
    else do
      let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
      let yx := decodeWordPSReplyList (targetLen caller.1) yxWord
      return (yx.1, ((req.2, yx) :: st.1, st.2))
  else
    if yOpt.isSome then
      return (encSilentOption encBits (yOpt.getD ([], none)).2, (st.1, req.2 :: st.2))
    else do
      let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
      let yx := decodeWordPSReplyList (targetLen caller.1) yxWord
      return (encSilentOption encBits yx.2, ((req.2, yx) :: st.1, req.2 :: st.2))

/-- Word-level deterministic `PS` distinguisher corresponding to
`UOV.HashAndSign.detPSDistinguisher` for a saved-coin word forger `machine`. -/
@[expose] noncomputable def detPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk => do
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res : DetPSReplayOut ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req st => wordDetPSHandler sys.targetLen psBound (n, pk) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], [])
    let yOpt := (DetPSReplayOut.cache res).lookup (DetPSReplayOut.msg res)
    let yStarBits ←
      if yOpt.isSome then pure (yOpt.getD ([], none)).1
      else ProbOracleComp.sample (BitString.sampleList (sys.targetLen n))
    return (sys.wordCheck n pk yStarBits (decodePreimageWord (DetPSReplayOut.sig res)) &&
      !(DetPSReplayOut.signed res).contains (DetPSReplayOut.msg res))

theorem isOraclePPT_detPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsOraclePPT encBool
      (detPSDistinguisherWord sys psBound keyC keyD c d k Control machine) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  have htLen := sys.targetLen_poly
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget; fun_prop
  let entryEnc : DetPSCacheEntry ↪ List Bool := encProd encBits (encSilentOption encBits)
  let stateEnc : List (List Bool × DetPSCacheEntry) × List (List Bool) ↪ List Bool :=
    encProd (encList (encProd encBits entryEnc)) (encList encBits)
  let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  have hRun := hreplay.run_interpret_preprocess_open_of_bounded_growth
    (input := callerEnc) (operationEncoding := encBool) (stateEncoding := stateEnc)
    (handler := fun a req st => wordDetPSHandler sys.targetLen psBound a.1 req st)
    (prepare := fun a => (a.1.1, a.1.2, a.2)) (initial := fun _ => ([], []))
    (growth := fun a w => 16 * w.length + 12 * sys.targetLen a.1.1 + 8 * psBound a.1.1 + 64)
    (by fun_prop) (by ppt [wordDetPSHandler]) (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    (fun ⟨⟨n, pk⟩, coins⟩ req ⟨cache, signed⟩ _ res hres => by
      refine ⟨trivial, ?_⟩
      supp_cases hres [wordDetPSHandler, decodeWordPSReplyList, OracleComp.support,
        ProbOracleComp.supportWith_query]
      · exact Nat.le_add_right _ _
      · have := length_encOption_decodePreimageWord_le (dropDelimited (List.take (psBound n) ‹_›))
        have hdrop := length_dropDelimited_le (List.take (psBound n) ‹_›)
        enc_len [stateEnc, entryEnc, List.length_take] at hdrop ⊢
      · enc_len [stateEnc, entryEnc]
      · have := length_encOption_decodePreimageWord_le (dropDelimited (List.take (psBound n) ‹_›))
        have hdrop := length_dropDelimited_le (List.take (psBound n) ‹_›)
        enc_len [stateEnc, entryEnc, List.length_take] at hdrop ⊢)
  ppt [detPSDistinguisherWord]

/-- Caller context `(n, pk, yStarWord, jVal)` for target-embedding deterministic handlers. -/
abbrev DetTargetCaller := (ℕ × List Bool) × (List Bool × ℕ)

/-- Security parameter from `DetTargetCaller`. -/
abbrev DetTargetCaller.n (c : DetTargetCaller) : ℕ := c.1.1

/-- Public key from `DetTargetCaller`. -/
abbrev DetTargetCaller.pk (c : DetTargetCaller) : List Bool := c.1.2

/-- Challenge target bit word from `DetTargetCaller`. -/
abbrev DetTargetCaller.yStarWord (c : DetTargetCaller) : List Bool := c.2.1

/-- Guessed query index from `DetTargetCaller`. -/
abbrev DetTargetCaller.jVal (c : DetTargetCaller) : ℕ := c.2.2

/-- Cache entry `(yBits, isKnown, xOpt, matchedJ)` stored by `wordDetPSOneSimHandler`. -/
abbrev DetPSOneEntry := List Bool × (Bool × (Option (List Bool) × Option Bool))

/-- Target word in `DetPSOneEntry`. -/
abbrev DetPSOneEntry.yBits (e : DetPSOneEntry) : List Bool := e.1

/-- Whether `e` holds a known simulated preimage (`true`) or the embedded challenge (`false`). -/
abbrev DetPSOneEntry.isKnown (e : DetPSOneEntry) : Bool := e.2.1

/-- Simulated preimage slot in `DetPSOneEntry`. -/
abbrev DetPSOneEntry.xOpt (e : DetPSOneEntry) : Option (List Bool) := e.2.2.1

/-- Recorded match bit `some (idx == jVal)` for fresh `.inr` queries in `DetPSOneEntry`. -/
abbrev DetPSOneEntry.matchedJ (e : DetPSOneEntry) : Option Bool := e.2.2.2

/-- State `(cache, signed, hCount)` maintained by `wordDetPSOneSimHandler`. -/
abbrev DetPSOneState := List (List Bool × DetPSOneEntry) × (List (List Bool) × ℕ)

/-- Memoized random-oracle table from `DetPSOneState`. -/
abbrev DetPSOneState.cache (s : DetPSOneState) : List (List Bool × DetPSOneEntry) := s.1

/-- Signed message list from `DetPSOneState`. -/
abbrev DetPSOneState.signed (s : DetPSOneState) : List (List Bool) := s.2.1

/-- Fresh direct hash query counter from `DetPSOneState`. -/
abbrev DetPSOneState.hCount (s : DetPSOneState) : ℕ := s.2.2

/-- Replay output plus `DetPSOneState` returned by `detPSOneDistinguisherWord`. -/
abbrev DetPSOneReplayOut := (List Bool × List Bool) × DetPSOneState

/-- Forged message word from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.msg (r : DetPSOneReplayOut) : List Bool := r.1.1

/-- Forged signature word from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.sig (r : DetPSOneReplayOut) : List Bool := r.1.2

/-- Final state from `DetPSOneReplayOut`. -/
abbrev DetPSOneReplayOut.state (r : DetPSOneReplayOut) : DetPSOneState := r.2

/-- Stateful `ProbComp` handler for `detPSOneDistinguisherWord`: embeds `caller.yStarWord` at the
`caller.jVal`-th fresh `.inr` query and simulates all other fresh queries with
`sys.wordSampleSimPair`. -/
@[expose] noncomputable def wordDetPSOneSimHandler (sys : WordTrapdoorPreimageSystem)
    (caller : DetTargetCaller) (req : Bool × List Bool) (st : DetPSOneState) :
    ProbComp (List Bool × DetPSOneState) :=
  let yOpt := st.cache.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD ([], (false, (none, none)))).yBits, st)
    else
      if st.hCount = caller.jVal then
        return (caller.yStarWord,
          ((req.2, (caller.yStarWord, (false, (none, some true)))) :: st.cache,
            (st.signed, st.hCount + 1)))
      else do
        let yx ← sys.wordSampleSimPair caller.n caller.pk
        return (yx.1,
          ((req.2, (yx.1, (true, (yx.2, some false)))) :: st.cache,
            (st.signed, st.hCount + 1)))
  else
    if yOpt.isSome then
      return (encSilentOption encBits (yOpt.getD ([], (false, (none, none)))).xOpt,
        (st.cache, (req.2 :: st.signed, st.hCount)))
    else do
      let yx ← sys.wordSampleSimPair caller.n caller.pk
      return (encSilentOption encBits yx.2,
        ((req.2, (yx.1, (true, (yx.2, none)))) :: st.cache, (req.2 :: st.signed, st.hCount)))

/-- 1-query word-level `PS` distinguisher corresponding to
`UOV.HashAndSign.detPSOneDistinguisher` for a saved-coin word forger `machine`. -/
@[expose] noncomputable def detPSOneDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk => do
    let yxStarWord ← List.take (psBound n) <$> ProbOracleComp.query ((), [])
    let yStarBits := (decodeWordPSReplyList (sys.targetLen n) yxStarWord).1
    let jVal ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n))
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let res : DetPSOneReplayOut ← ProbOracleComp.sample
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetPSOneSimHandler sys ((n, pk), (yStarBits, jVal)) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], ([], 0)))
    let st := res.state
    let yOpt := st.cache.lookup res.msg
    if yOpt.isSome then
      let entry := yOpt.getD ([], (false, (none, none)))
      return (sys.wordCheck n pk entry.yBits (decodePreimageWord res.sig) &&
        !st.signed.contains res.msg) && entry.matchedJ.getD (st.hCount == jVal)
    else do
      let yBits ← ProbOracleComp.sample (BitString.sampleList (sys.targetLen n))
      return (sys.wordCheck n pk yBits (decodePreimageWord res.sig) &&
        !st.signed.contains res.msg) && (st.hCount == jVal)

private theorem isPPTOn_exists_mono_poly_length {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {prog : α → ProbComp β}
    (h : IsPPTOn encIn encOut prog) :
    ∃ B : ℕ → ℕ, Monotone B ∧ PolynomiallyBounded B ∧
      ∀ a x, x ∈ (ProbComp.eval (prog a)).support → (encOut x).length ≤ B (encIn a).length := by
  obtain ⟨c, d, hlen⟩ := h.length_le
  exact ⟨fun m => c * (m + 1) ^ d,
    fun _ _ hle => Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) d),
    by fun_prop, hlen⟩

theorem isOraclePPT_detPSOneDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (psBound : ℕ → ℕ)
    (hpsBound : ComputableInPolyTime psBound encUnary encUnary)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsOraclePPT encBool
      (detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  have hsmp := sys.isPPTOn_wordSampleSimPair
  have htLen := sys.targetLen_poly
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget; fun_prop
  obtain ⟨B, _, hBp, hB⟩ := isPPTOn_exists_mono_poly_length sys.isPPTOn_wordSampleSimPair
  let entryEnc : DetPSOneEntry ↪ List Bool :=
    encProd encBits (encProd encBool (encProd (encSilentOption encBits) (encSilentOption encBool)))
  let stateEnc : DetPSOneState ↪ List Bool :=
    encProd (encList (encProd encBits entryEnc)) (encProd (encList encBits) encUnary)
  let callerEnc : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool ↪ List Bool :=
    encProd (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBits
  have hRun := hreplay.run_interpret_preprocess_of_bounded_growth
    (input := callerEnc) (operationEncoding := encBool) (stateEncoding := stateEnc)
    (handler := fun a req st => wordDetPSOneSimHandler sys
      ((a.1.1.1.1, a.1.1.1.2),
        ((decodeWordPSReplyList (sys.targetLen a.1.1.1.1) a.1.1.2).1, a.1.2)) req st)
    (prepare := fun a => (a.1.1.1.1, a.1.1.1.2, a.2)) (initial := fun _ => ([], ([], 0)))
    (growth := fun a w =>
      16 * w.length + 16 * sys.targetLen a.1.1.1.1 +
        16 * B (encProd encUnary encBits a.1.1.1).length + 64)
    (by fun_prop) (by ppt [wordDetPSOneSimHandler]) (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    (fun ⟨⟨⟨⟨n, pk⟩, yxWord⟩, jVal⟩, coins⟩ req ⟨cache, signed, hCount⟩ _ res hres => by
      refine ⟨trivial, ?_⟩
      supp_cases hres [wordDetPSOneSimHandler, apply_ite ProbComp.eval]
      · exact Nat.le_add_right _ _
      · enc_len [stateEnc, entryEnc, decodeWordPSReplyList, DetTargetCaller.yStarWord,
          DetPSOneState.cache, DetPSOneState.signed, DetPSOneState.hCount, List.length_take]
      · have := hB (n, pk) _ ‹_›
        enc_len [stateEnc, entryEnc, encWordOptPair, DetPSOneState.cache, DetPSOneState.signed,
          DetPSOneState.hCount] at this ⊢
      · enc_len [stateEnc, entryEnc, DetPSOneState.cache, DetPSOneState.signed,
          DetPSOneState.hCount]
      · have := hB (n, pk) _ ‹_›
        enc_len [stateEnc, entryEnc, encWordOptPair, DetPSOneState.cache, DetPSOneState.signed,
          DetPSOneState.hCount] at this ⊢)
  have hRunOracle := hRun.isOraclePPTOn (Operation := Unit)
  clear hRun hreplay hsmp hB hBp
  ppt [detPSOneDistinguisherWord]

/-- Cache entry `(yBits, isKnown, xOpt)` stored by `wordDetInvHandler`. -/
abbrev DetInvEntry := List Bool × (Bool × Option (List Bool))

/-- Target word in `DetInvEntry`. -/
abbrev DetInvEntry.yBits (e : DetInvEntry) : List Bool := e.1

/-- Whether `e` holds a known simulated preimage (`true`) or the embedded challenge (`false`). -/
abbrev DetInvEntry.isKnown (e : DetInvEntry) : Bool := e.2.1

/-- Simulated preimage slot in `DetInvEntry`. -/
abbrev DetInvEntry.xOpt (e : DetInvEntry) : Option (List Bool) := e.2.2

/-- State `(cache, hCount)` maintained by `wordDetInvHandler`. -/
abbrev DetInvState := List (List Bool × DetInvEntry) × ℕ

/-- Memoized random-oracle table from `DetInvState`. -/
abbrev DetInvState.cache (s : DetInvState) : List (List Bool × DetInvEntry) := s.1

/-- Fresh direct hash query counter from `DetInvState`. -/
abbrev DetInvState.hCount (s : DetInvState) : ℕ := s.2

/-- State handler for the word-level deterministic `INV` inverter `detInverterWord`. -/
@[expose] noncomputable def wordDetInvHandler (sys : WordTrapdoorPreimageSystem)
    (caller : DetTargetCaller) (req : Bool × List Bool) (st : DetInvState) :
    ProbComp (List Bool × DetInvState) :=
  let yOpt := st.cache.lookup req.2
  if req.1 then
    if yOpt.isSome then
      return ((yOpt.getD ([], (false, none))).yBits, st)
    else
      if st.hCount = caller.jVal then
        return (caller.yStarWord,
          ((req.2, (caller.yStarWord, (false, none))) :: st.cache, st.hCount + 1))
      else do
        let yx ← sys.wordSampleSimPair caller.n caller.pk
        return (yx.1, ((req.2, (yx.1, (true, yx.2))) :: st.cache, st.hCount + 1))
  else
    if yOpt.isSome then
      return (encSilentOption encBits (yOpt.getD ([], (false, none))).xOpt, st)
    else do
      let yx ← sys.wordSampleSimPair caller.n caller.pk
      return (encSilentOption encBits yx.2, ((req.2, (yx.1, (true, yx.2))) :: st.cache, st.hCount))

/-- Word-level deterministic `INV` reduction corresponding to `UOV.HashAndSign.detInverter` for a
saved-coin word forger `machine` using exact dyadic target-query guessing (`sampleDyadicIndex`).
-/
@[expose] noncomputable def detInverterWord (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPreimageInverter :=
  fun n (pk, yStarWord) => do
    let jVal ← ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD n)
    let coins ← BitString.sampleList (savedCoinBudget c d keyC keyD n)
    let ((_, sigStarWord), _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetInvHandler sys ((n, pk), (yStarWord, jVal)) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], 0)
    return decodePreimageWord sigStarWord

@[program_certificate]
theorem isPPT_detInverterWord (sys : WordTrapdoorPreimageSystem)
    (keyC keyD c d k : ℕ) (Control : Type) [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Bool) :
    IsPPTOn encTrapdoorInput (encSilentOption encBits)
      (fun p => detInverterWord sys keyC keyD c d k Control machine p.1 p.2) := by
  have hreplay := ROMSignature.isOraclePPTOn_savedWordReplay machine c d keyC keyD
  have hsmp := sys.isPPTOn_wordSampleSimPair
  have htLen := sys.targetLen_poly
  have hbudget : ComputableInPolyTime (savedCoinBudget c d keyC keyD) encUnary encUnary := by
    unfold savedCoinBudget; fun_prop
  obtain ⟨B, _, hBp, hB⟩ := isPPTOn_exists_mono_poly_length sys.isPPTOn_wordSampleSimPair
  let entryEnc : DetInvEntry ↪ List Bool :=
    encProd encBits (encProd encBool (encSilentOption encBits))
  let stateEnc : DetInvState ↪ List Bool :=
    encProd (encList (encProd encBits entryEnc)) encUnary
  let callerEnc : DetTargetCaller × List Bool ↪ List Bool :=
    encProd (encProd (encProd encUnary encBits) (encProd encBits encUnary)) encBits
  have hRun := hreplay.run_interpret_preprocess_of_bounded_growth
    (input := callerEnc) (operationEncoding := encBool) (stateEncoding := stateEnc)
    (handler := fun a req st => wordDetInvHandler sys a.1 req st)
    (prepare := fun a => (a.1.1.1, a.1.1.2, a.2)) (initial := fun _ => ([], 0))
    (growth := fun a w =>
      16 * w.length + 16 * a.1.2.1.length + 16 * B (encProd encUnary encBits a.1.1).length + 64)
    (by fun_prop) (by ppt [wordDetInvHandler]) (by fun_prop)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    (fun ⟨⟨⟨n, pk⟩, yStarWord, jVal⟩, coins⟩ req ⟨cache, hCount⟩ _ res hres => by
      refine ⟨trivial, ?_⟩
      supp_cases hres [wordDetInvHandler, apply_ite ProbComp.eval]
      · exact Nat.le_add_right _ _
      · enc_len [stateEnc, entryEnc, DetTargetCaller.yStarWord, DetInvState.cache,
          DetInvState.hCount]
      · have := hB (n, pk) _ ‹_›
        enc_len [stateEnc, entryEnc, encWordOptPair, DetInvState.cache, DetInvState.hCount]
          at this ⊢
      · exact Nat.le_add_right _ _
      · have := hB (n, pk) _ ‹_›
        enc_len [stateEnc, entryEnc, encWordOptPair, DetInvState.cache, DetInvState.hCount]
          at this ⊢)
  ppt [detInverterWord]

end Cslib.Crypto.UOV.HashAndSign
