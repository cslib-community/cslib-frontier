/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.DetPrograms
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Salted ROM hash-and-sign word reductions and uniform PPT certificates

Defines `saltedPSDistinguisherWord` and `saltedInverterWord` together with their
uniform strict `IsOraclePPT` / `IsPPTOn` efficiency certificates.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM
open scoped ENNReal NNReal

attribute [local fun_prop] computableInPolyTime_wordCheck_comp

/-! ### Section 2A: Salted ROM EUF-CMA word reductions and certificates -/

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

/-- Stateful bad-query simulator translating raw word-level salted `ForgerSpec` queries to typed
salted `ForgerSpec` queries over unbounded word preimages `List Bool` while locally sampling
malformed random-oracle queries. -/
@[expose] noncomputable def wordSaltedBadHandler (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n : ℕ) :
    (q : Bool × List Bool) →
      StateT (List (List Bool × BitString (sys.targetLen n)))
        (ProbOracleComp
          (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
            (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n))))
        (List Bool)
  | (false, m), badCache => do
    let rx ← ProbOracleComp.query
      (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)))
      (Sum.inl m)
    pure (encProd encBits (encSilentOption encBits) (encBitString (saltLen n) rx.1, rx.2), badCache)
  | (true, w), badCache =>
    match parseSaltedQuery? (saltLen n) w with
    | some mr => do
      let y ← ProbOracleComp.query
        (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)))
        (Sum.inr mr)
      pure (encBitString (sys.targetLen n) y, badCache)
    | none =>
      match badCache.lookup w with
      | some y => pure (encBitString (sys.targetLen n) y, badCache)
      | none => do
        let y ← ProbOracleComp.sample
          (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
            (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)))
          (ProbComp.uniform (BitString (sys.targetLen n)))
        pure (encBitString (sys.targetLen n) y, (w, y) :: badCache)

/-- Typed salted `ForgerSpec` replay of a saved-coin word forger `machine` over unbounded word
preimages `List Bool`, routing well-formed hash queries externally and simulating malformed hash
queries locally via `wordSaltedBadHandler`. -/
@[expose] noncomputable def wordSaltedTypedReplayForger (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (n : ℕ) :
    List Bool → ProbOracleComp
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)))
      (List Bool × (BitString (saltLen n) × Option (List Bool))) :=
  fun pk => do
    let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD n))
    let ((msg, sig), _) ← (OracleComp.interpret (wordSaltedBadHandler sys saltLen n)
      (ROMSignature.savedWordReplay machine
        (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
        c d keyC keyD (n, pk, coins))).run []
    return (msg, decodeSaltedSig (saltLen n) sig)

/-- Reassociate `ProbOracleComp.runWith` across a stateful adapter `adapt` followed by a pure output
map `f`. -/
theorem runWith_run_interpret_post_map
    {Q₁ Q₂ State B α β : Type} {S₁ : Q₁ → Type} {S₂ : Q₂ → Type}
    (mid : (q : Q₂) → StateT State PMF (S₂ q))
    (adapt : (q : Q₁) → StateT B (ProbOracleComp S₂) (S₁ q))
    (prog : OracleComp S₁ α) (f : α → β) (s0 : State) (b0 : B) :
    ProbOracleComp.runWith mid
        ((OracleComp.interpret adapt prog).run b0 >>= fun res => pure (f res.1)) s0 =
      (OracleComp.runWith
        (fun q st => (ProbOracleComp.runWith mid ((adapt q).run st.2) st.1).map
          fun ((a, b), c) => (a, c, b))
        prog (s0, b0)).map fun (res, st, _) => (f res, st) := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.run_interpret_run_interpret]
  have hswap := OracleComp.run_interpret_map_state
    (fun q (st : B × State) =>
      (ProbOracleComp.runWith mid ((adapt q).run st.1) st.2).map fun ((a, b), c) => (a, b, c))
    (fun q (st : State × B) =>
      (ProbOracleComp.runWith mid ((adapt q).run st.2) st.1).map fun ((a, b), c) => (a, c, b))
    Prod.swap (fun q ⟨b, st⟩ => by simp [Prod.swap, PMF.map_comp, Function.comp_def]) prog (b0, s0)
  dsimp only [Prod.swap] at hswap
  simp only [← ProbOracleComp.runWith_eq_run_interpret, PMF.monad_map_eq_map,
    ProbOracleComp.runWith_pure, OracleComp.runWith_eq_run_interpret]
  rw [← hswap, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

/-- Raw word request `req` routed through `wordSaltedBadHandler` into a typed salted oracle
`mid`. -/
noncomputable def wordSaltedAdaptStep (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n : ℕ)
    {State : Type}
    (mid : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) → StateT State PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q))
    (req : Bool × List Bool) :
    StateT (State × List (List Bool × BitString (sys.targetLen n))) PMF (List Bool) :=
  fun st =>
    (ProbOracleComp.runWith mid ((wordSaltedBadHandler sys saltLen n req).run st.2) st.1).map
      fun ((a, b), c) => (a, c, b)

/-- Reduction of `wordSaltedAdaptStep` on a signing query `(false, m)`. -/
theorem wordSaltedAdaptStep_false (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n : ℕ)
    {State : Type}
    (mid : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) → StateT State PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q))
    (m : List Bool) (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    wordSaltedAdaptStep sys saltLen n mid (false, m) (st, badCache) =
      (mid (.inl m) st).map fun (rx, st') =>
        (encProd encBits (encSilentOption encBits) (encBitString (saltLen n) rx.1, rx.2),
          (st', badCache)) := by
  dsimp only [wordSaltedAdaptStep, wordSaltedBadHandler, StateT.run]
  simp only [runWith_norm, pmf_norm, ← PMF.bind_pure_comp]

/-- Reduction of `wordSaltedAdaptStep` on a well-formed salted hash query `(true, w)`. -/
theorem wordSaltedAdaptStep_true_some (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n : ℕ)
    {State : Type}
    (mid : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) → StateT State PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q))
    {w : List Bool} {mr : List Bool × BitString (saltLen n)}
    (hq : parseSaltedQuery? (saltLen n) w = some mr)
    (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    wordSaltedAdaptStep sys saltLen n mid (true, w) (st, badCache) =
      (mid (.inr mr) st).map fun (y, st') =>
        (encBitString (sys.targetLen n) y, (st', badCache)) := by
  dsimp only [wordSaltedAdaptStep, wordSaltedBadHandler, StateT.run]
  simp only [hq, runWith_norm, pmf_norm, ← PMF.bind_pure_comp]

/-- Reduction of `wordSaltedAdaptStep` on a malformed salted hash query `(true, w)`. -/
theorem wordSaltedAdaptStep_true_none (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n : ℕ)
    {State : Type}
    (mid : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) → StateT State PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q))
    {w : List Bool} (hq : parseSaltedQuery? (saltLen n) w = none)
    (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    wordSaltedAdaptStep sys saltLen n mid (true, w) (st, badCache) =
      match badCache.lookup w with
      | some y => PMF.pure (encBitString (sys.targetLen n) y, (st, badCache))
      | none => (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
          (encBitString (sys.targetLen n) y, (st, (w, y) :: badCache)) := by
  dsimp only [wordSaltedAdaptStep, wordSaltedBadHandler, StateT.run]
  simp only [hq]
  cases badCache.lookup w with
  | some y => simp [runWith_norm, pmf_norm]
  | none => simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform, ← PMF.bind_pure_comp]

/-- Running `wordSaltedTypedReplayForger` against a typed salted stateful oracle `mid` peels the
saved-coin tape and runs the raw-call word replay against `wordSaltedAdaptStep`. -/
theorem runWith_wordSaltedTypedReplayForger (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (n : ℕ) (pk : List Bool)
    {State : Type}
    (mid : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) → StateT State PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q))
    (s : State) :
    ProbOracleComp.runWith mid
      (wordSaltedTypedReplayForger sys saltLen keyC keyD c d k Control machine n pk) s =
      (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).bind fun coins =>
        (OracleComp.runWith (wordSaltedAdaptStep sys saltLen n mid)
          (ROMSignature.savedWordReplay machine
            (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
            c d keyC keyD (n, pk, coins)) (s, [])).map
          fun (res, st, _) => ((res.1, decodeSaltedSig (saltLen n) res.2), st) := by
  dsimp only [wordSaltedTypedReplayForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  dsimp only [wordSaltedAdaptStep, Function.comp_def]
  exact runWith_run_interpret_post_map mid (wordSaltedBadHandler sys saltLen n)
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins))
    (fun res => (res.1, decodeSaltedSig (saltLen n) res.2)) s []

/-- Partition a word-keyed RO cache into well-formed `(m, r)` entries and malformed entries,
mapping each stored value by `g`. -/
noncomputable def splitSaltedCacheWith (sLen : ℕ) {V V' : Type} (g : V → V')
    (cW : List (List Bool × V)) :
    List ((List Bool × BitString sLen) × V') × List (List Bool × V') :=
  (filterGoodCache (parseSaltedQuery? sLen) g cW,
   filterBadCache (parseSaltedQuery? sLen) g cW)

private noncomputable def saltedQueryEnc (sLen : ℕ) : List Bool × BitString sLen ↪ List Bool where
  toFun mr := encProd encBits encBits (mr.1, encBitString sLen mr.2)
  inj' a b h := by
    rw [(encProd encBits encBits).injective.eq_iff, Prod.mk.injEq,
      (encBitString sLen).injective.eq_iff] at h
    exact Prod.ext h.1 h.2

private theorem parseSaltedQuery?_iff_saltedQueryEnc (sLen : ℕ) (w : List Bool)
    (mr : List Bool × BitString sLen) :
    parseSaltedQuery? sLen w = some mr ↔ w = saltedQueryEnc sLen mr :=
  parseSaltedQuery?_eq_some_iff sLen w mr.1 mr.2

/-- Splitting an empty word-keyed RO cache produces empty good and malformed caches. -/
theorem splitSaltedCacheWith_nil (sLen : ℕ) {V V' : Type} (g : V → V') :
    splitSaltedCacheWith sLen g [] = ([], []) := by
  rfl

/-- Consing a well-formed salted query onto `splitSaltedCacheWith` prepends to the good cache. -/
theorem splitSaltedCacheWith_cons_some (sLen : ℕ) {V V' : Type} (g : V → V')
    {w : List Bool} {mr : List Bool × BitString sLen} (hmr : parseSaltedQuery? sLen w = some mr)
    (y : V) (cW : List (List Bool × V)) :
    splitSaltedCacheWith sLen g ((w, y) :: cW) =
      ((mr, g y) :: (splitSaltedCacheWith sLen g cW).1, (splitSaltedCacheWith sLen g cW).2) := by
  simp [splitSaltedCacheWith, filterGoodCache, filterBadCache, hmr]

/-- Consing a malformed query onto `splitSaltedCacheWith` prepends to the bad cache. -/
theorem splitSaltedCacheWith_cons_none (sLen : ℕ) {V V' : Type} (g : V → V')
    {w : List Bool} (hw : parseSaltedQuery? sLen w = none)
    (y : V) (cW : List (List Bool × V)) :
    splitSaltedCacheWith sLen g ((w, y) :: cW) =
      ((splitSaltedCacheWith sLen g cW).1, (w, g y) :: (splitSaltedCacheWith sLen g cW).2) := by
  simp [splitSaltedCacheWith, filterGoodCache, filterBadCache, hw]

/-- Looking up a well-formed `(m, r)` key in `(splitSaltedCacheWith sLen g cW).1`. -/
theorem lookup_splitSaltedCacheWith_good (sLen : ℕ) {V V' : Type} (g : V → V')
    (cW : List (List Bool × V)) (m : List Bool) (r : BitString sLen) :
    (splitSaltedCacheWith sLen g cW).1.lookup (m, r) =
      (cW.lookup (encProd encBits encBits (m, encBitString sLen r))).map g := by
  rw [splitSaltedCacheWith,
    ← List.lookup_beq_congr (@instBEqOfDecidableEq _ instDecidableEqProd) instBEqProd]
  exact lookup_filterGoodCache (parseSaltedQuery? sLen) (saltedQueryEnc sLen)
    (parseSaltedQuery?_iff_saltedQueryEnc sLen) g cW (m, r)

/-- Looking up a malformed word `w` in `(splitSaltedCacheWith sLen g cW).2`. -/
theorem lookup_splitSaltedCacheWith_bad (sLen : ℕ) {V V' : Type} (g : V → V')
    (cW : List (List Bool × V)) {w : List Bool} (hw : parseSaltedQuery? sLen w = none) :
    (splitSaltedCacheWith sLen g cW).2.lookup w = (cW.lookup w).map g :=
  lookup_filterBadCache (parseSaltedQuery? sLen) g cW hw

private theorem map_encBitString_ofList_lookup {k : List Bool} {tLen : ℕ}
    {cW : List (List Bool × List Bool)} (hlen : ∀ e ∈ cW, e.2.length = tLen) :
    ((cW.lookup k).map (BitString.ofList tLen)).map (encBitString tLen) = cW.lookup k := by
  induction cW with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', y⟩
    have hy : y.length = tLen := hlen (k', y) (List.mem_cons_self ..)
    have htl := ih fun e he => hlen e (List.mem_cons_of_mem _ he)
    dsimp only [List.lookup]
    cases (k == k')
    · exact htl
    · simp [encBitString_apply, BitString.ofFn_ofList hy]

private def SaltedBitCacheLenInv (tLen : ℕ) (cacheW : List (List Bool × List Bool)) : Prop :=
  ∀ e ∈ cacheW, e.2.length = tLen

private theorem lookup_splitSaltedBitCache_good (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool)) (hlen : SaltedBitCacheLenInv tLen cW)
    (m : List Bool) (r : BitString sLen) :
    ((splitSaltedCacheWith sLen (BitString.ofList tLen) cW).1.lookup (m, r)).map
        (encBitString tLen) =
      cW.lookup (encProd encBits encBits (m, encBitString sLen r)) := by
  rw [lookup_splitSaltedCacheWith_good]
  exact map_encBitString_ofList_lookup hlen

private theorem lookup_splitSaltedBitCache_of_parse (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool)) (hlen : SaltedBitCacheLenInv tLen cW)
    {w : List Bool} {mr : List Bool × BitString sLen}
    (hq : parseSaltedQuery? sLen w = some mr) :
    ((splitSaltedCacheWith sLen (BitString.ofList tLen) cW).1.lookup mr).map
        (encBitString tLen) =
      cW.lookup w := by
  rw [(parseSaltedQuery?_eq_some_iff sLen w mr.1 mr.2).mp hq]
  exact lookup_splitSaltedBitCache_good sLen tLen cW hlen mr.1 mr.2

private theorem lookup_splitSaltedBitCache_bad (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool)) (hlen : SaltedBitCacheLenInv tLen cW)
    {w : List Bool} (hw : parseSaltedQuery? sLen w = none) :
    ((splitSaltedCacheWith sLen (BitString.ofList tLen) cW).2.lookup w).map
        (encBitString tLen) =
      cW.lookup w := by
  rw [lookup_splitSaltedCacheWith_bad _ _ _ hw]
  exact map_encBitString_ofList_lookup hlen

/-- State handler for the word-level salted `PS` distinguisher `saltedPSDistinguisherWord`. -/
@[expose] noncomputable def wordSaltedPSHandler (targetLen saltLen psBound : ℕ → ℕ)
    (caller : ℕ × List Bool) (req : Bool × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool)) :
    FunctionOracleComp Unit (List Bool × (List (List Bool × List Bool) × List (List Bool))) :=
  if req.1 then
    let yOpt := st.1.lookup req.2
    if yOpt.isSome then return (yOpt.getD [], st)
    else do
      let yBits ← ProbOracleComp.sample (BitString.sampleList (targetLen caller.1))
      return (yBits, ((req.2, yBits) :: st.1, st.2))
  else do
    let rBits ← ProbOracleComp.sample (BitString.sampleList (saltLen caller.1))
    let yxWord ← List.take (psBound caller.1) <$> ProbOracleComp.query ((), [])
    let yBits := BitString.listRow (targetLen caller.1) 0 (undelimit yxWord)
    let xOpt := decodePreimageWord (dropDelimited yxWord)
    return (encProd encBits (encSilentOption encBits) (rBits, xOpt),
      ((encProd encBits encBits (req.2, rBits), yBits) :: st.1, req.2 :: st.2))

/-- Word-level salted `PS` distinguisher wrapping `UOV.HashAndSign.saltedPSDistinguisher` for a
saved-coin word forger `machine`. -/
@[expose] noncomputable def saltedPSDistinguisherWord (sys : WordTrapdoorPreimageSystem)
    (saltLen psBound : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPSDistinguisher :=
  fun n pk =>
    ProbOracleComp.simulate
      (fun _ =>
        (fun w => decodeWordPSReply (sys.targetLen n) (w.take (psBound n))) <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), []))
      (saltedPSDistinguisher (sys.toTyped n) (BitString (saltLen n))
        (wordSaltedTypedReplayForger sys saltLen keyC keyD c d k Control machine n) pk)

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

/-- Word-level salted `INV` reduction wrapping `UOV.HashAndSign.saltedInverter` for a saved-coin
word forger `machine` using exact dyadic target-query guessing (`sampleDyadicIndex`). -/
@[expose] noncomputable def saltedInverterWord (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : WordPreimageInverter :=
  fun n (pk, yStarWord) =>
    saltedInverter (sys.toTyped n) (BitString (saltLen n))
      (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
      (wordSaltedTypedReplayForger sys saltLen keyC keyD c d k Control machine n)
      pk (BitString.ofList (sys.targetLen n) yStarWord)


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
      supp_cases hres [wordSaltedPSHandler, OracleComp.support, hss,
        ProbOracleComp.supportWith_query, BitString.eval_sampleList,
        BitString.mem_support_uniformList_iff]
      · exact Nat.le_add_right _ _
      · enc_len [stateEnc]
      · enc_len [stateEnc, BitString.length_listRow])
  have _ := hRun.preprocess (prepare := fun ((n, pk), coins) => (⟨n, pk, coins⟩ : SaltedPSCaller))
    (by realize_ppt)
  have hImpl : IsOraclePPTOn (encProd encUnary encBits) encBool
      (fun p => do
        let coins ← ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c d keyC keyD p.1))
        let res : SaltedPSReplayOut ←
          (OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (fun req st => wordSaltedPSHandler sys.targetLen saltLen psBound p req st))
            (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
              c d keyC keyD (p.1, p.2, coins))).run ([], [])
        let parsed := parseSaltedSigWord (saltLen p.1) (SaltedPSReplayOut.sig res)
        let yOpt :=
          (SaltedPSReplayOut.cache res).lookup
            (encProd encBits encBits (SaltedPSReplayOut.msg res, parsed.1))
        let yStarBits ←
          if yOpt.isSome then pure (yOpt.getD [])
          else ProbOracleComp.sample (BitString.sampleList (sys.targetLen p.1))
        return (sys.wordCheck p.1 p.2 yStarBits parsed.2 &&
          !(SaltedPSReplayOut.signed res).contains (SaltedPSReplayOut.msg res))) := by
    realize_ppt
  refine hImpl.congr fun ⟨n, pk⟩ State oracle s => ?_
  have hbeqP (l : List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) (k) :=
    List.lookup_beq_congr (@instBEqOfDecidableEq _ instDecidableEqProd) instBEqProd k l
  have hbeqMem (l : List (List Bool)) (w : List Bool) :=
    List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance l w
  dsimp only [saltedPSDistinguisherWord, saltedPSDistinguisher]
  rw [ProbOracleComp.runWith_simulate]
  simp only [runWith_norm, ProbOracleComp.runWith_run_interpret,
    runWith_wordSaltedTypedReplayForger, ROMSignature.runWith_savedWordReplay, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  let psOracle : Unit → StateT State PMF (BitString (sys.targetLen n) × Option (List Bool)) :=
    fun _ s₁ =>
      ProbOracleComp.runWith oracle ((fun w =>
        decodeWordPSReply (sys.targetLen n) (List.take (psBound n) w)) <$>
        ProbOracleComp.query ((), [])) s₁
  let midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT ((List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
        List (List Bool)) × State) PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q) :=
    fun q st =>
      (ProbOracleComp.runWith psOracle
        ((saltedPSHandler (M := List Bool) (Salt := BitString (saltLen n))
          (Target := BitString (sys.targetLen n)) (Preimage := List Bool) q).run st.1) st.2).map
        fun p => (p.1.1, p.1.2, p.2)
  let stepL : Bool × List Bool →
      StateT ((List (List Bool × List Bool) × List (List Bool)) × State) PMF (List Bool) :=
    fun q st =>
      (ProbOracleComp.runWith oracle
        (wordSaltedPSHandler sys.targetLen saltLen psBound (n, pk) q st.1) st.2).map
        fun p => (p.1.1, p.1.2, p.2)
  let repPS : (List (List Bool × List Bool) × List (List Bool)) × State →
      ((List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
        List (List Bool)) × State) × List (List Bool × BitString (sys.targetLen n)) :=
    fun ((cacheW, signedW), ext) =>
      let sp := splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW
      (((sp.1, signedW), ext), sp.2)
  have hinvL : ∀ q st, SaltedBitCacheLenInv (sys.targetLen n) st.1.1 →
      ∀ a st', (a, st') ∈ (stepL q st).support →
        SaltedBitCacheLenInv (sys.targetLen n) st'.1.1 := by
    rintro ⟨b, w⟩ ⟨⟨cacheW, signedW⟩, ext⟩ hinv a ⟨⟨cacheW', signedW'⟩, ext'⟩ ha
    cases b with
    | true =>
      cases hlu : cacheW.lookup w
      · supp_cases ha [stepL, wordSaltedPSHandler, hlu, Option.isSome_none, Bool.false_eq_true,
          runWith_norm, BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
        exact List.forall_mem_cons.mpr ⟨‹_›, hinv⟩
      · supp_cases ha [stepL, wordSaltedPSHandler, hlu, Option.isSome_some, runWith_norm]
        exact hinv
    | false =>
      supp_cases ha [stepL, wordSaltedPSHandler, Bool.false_eq_true, runWith_norm]
      exact List.forall_mem_cons.mpr ⟨BitString.length_listRow _ _ _, hinv⟩
  have hstep : ∀ q st, SaltedBitCacheLenInv (sys.targetLen n) st.1.1 →
      (stepL q st).map (fun (a, st') => (a, repPS st')) =
        wordSaltedAdaptStep sys saltLen n midR q (repPS st) := by
    rintro ⟨b, w⟩ ⟨⟨cacheW, signedW⟩, ext⟩ hinv
    cases b with
    | false =>
      rw [wordSaltedAdaptStep_false]
      dsimp only [stepL, wordSaltedPSHandler, midR, saltedPSHandler, psOracle, StateT.run]
      simp only [Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm, ProbComp.eval_uniform,
        BitString.eval_sampleList, BitString.uniformList]
      refine PMF.bind_congr_on_support _ _ _ fun r _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨yxWord, ext'⟩ _ => ?_
      dsimp only [repPS, Function.comp_def, decodeWordPSReply]
      rw [← encBitString_apply,
        splitSaltedCacheWith_cons_some _ _ (parseSaltedQuery?_encProd (saltLen n) w r)]
      simp only [encBitString_apply, BitString.listRow_zero, BitString.ofList_ofFn]
    | true =>
      dsimp only [repPS]
      set sp := splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW
      cases hq : parseSaltedQuery? (saltLen n) w with
      | some mr =>
        have hlu := lookup_splitSaltedBitCache_of_parse (saltLen n) (sys.targetLen n) cacheW hinv hq
        rw [wordSaltedAdaptStep_true_some sys saltLen n midR hq]
        cases hlook : sp.1.lookup mr with
        | some y =>
          have hlookW : cacheW.lookup w = some (encBitString (sys.targetLen n) y) := by
            rw [← hlu, hlook, Option.map_some]
          simp [stepL, wordSaltedPSHandler, midR, saltedPSHandler, StateT.run, hbeqP, hlook,
            hlookW, sp, runWith_norm, pmf_norm]
        | none =>
          have hlookW : cacheW.lookup w = none := by rw [← hlu, hlook, Option.map_none]
          dsimp only [stepL, wordSaltedPSHandler, midR, saltedPSHandler, StateT.run]
          simp only [↓reduceIte, hlookW, hbeqP, hlook, Option.isSome_none, Bool.false_eq_true,
            runWith_norm, pmf_norm, ProbComp.eval_uniform, BitString.eval_sampleList,
            BitString.uniformList]
          refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
          simp only [sp, splitSaltedCacheWith_cons_some _ _ hq, BitString.ofList_ofFn,
            encBitString_apply]
      | none =>
        have hlu := lookup_splitSaltedBitCache_bad (saltLen n) (sys.targetLen n) cacheW hinv hq
        rw [wordSaltedAdaptStep_true_none sys saltLen n midR hq]
        cases hlook : sp.2.lookup w with
        | some y =>
          have hlookW : cacheW.lookup w = some (encBitString (sys.targetLen n) y) := by
            rw [← hlu, hlook, Option.map_some]
          simp [stepL, wordSaltedPSHandler, hlookW, sp, runWith_norm, pmf_norm]
        | none =>
          have hlookW : cacheW.lookup w = none := by rw [← hlu, hlook, Option.map_none]
          dsimp only [stepL, wordSaltedPSHandler]
          simp only [↓reduceIte, hlookW, Option.isSome_none, Bool.false_eq_true, runWith_norm,
            pmf_norm, BitString.eval_sampleList, BitString.uniformList]
          refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
          simp only [sp, splitSaltedCacheWith_cons_none _ _ hq, BitString.ofList_ofFn,
            encBitString_apply, Function.comp_def]
  have hrun := OracleComp.run_interpret_map_state_of_invariant stepL
    (wordSaltedAdaptStep sys saltLen n midR) repPS
    (fun st => SaltedBitCacheLenInv (sys.targetLen n) st.1.1) hinvL hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) (([], []), s) (by simp [SaltedBitCacheLenInv])
  have hrep0 : repPS (([], []), s) = ((([], []), s), []) := rfl
  simp only [← OracleComp.runWith_eq_run_interpret, hrep0] at hrun
  change (OracleComp.runWith stepL _ (([], []), s)).bind _ =
    (OracleComp.runWith (wordSaltedAdaptStep sys saltLen n midR) _ ((([], []), s), [])).bind _
  rw [← hrun, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, ⟨cacheW, signedW⟩, ext⟩ hsup => ?_
  have hinv' := OracleComp.run_interpret_invariant stepL
    (fun st => SaltedBitCacheLenInv (sys.targetLen n) st.1.1) hinvL _ (([], []), s)
    (by simp [SaltedBitCacheLenInv]) res ((cacheW, signedW), ext)
    (by rwa [← OracleComp.runWith_eq_run_interpret])
  have hr_enc : encBitString (saltLen n) (decodeSaltedSig (saltLen n) res.2).1 =
      (parseSaltedSigWord (saltLen n) res.2).1 := by
    rw [decodeSaltedSig_eq_parse, encBitString_apply, BitString.ofFn_ofList (by grind)]
  have hlu := lookup_splitSaltedBitCache_good (saltLen n) (sys.targetLen n) cacheW hinv'
    res.1 (decodeSaltedSig (saltLen n) res.2).1
  rw [hr_enc] at hlu
  dsimp only [Function.comp_def, repPS, SaltedPSReplayOut.msg, SaltedPSReplayOut.sig,
    SaltedPSReplayOut.cache, SaltedPSReplayOut.signed]
  cases hlook :
      (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1.lookup
        (res.1, (decodeSaltedSig (saltLen n) res.2).1) with
  | some y =>
    have hlookW : cacheW.lookup (encProd encBits encBits
        (res.1, (parseSaltedSigWord (saltLen n) res.2).1)) =
        some (encBitString (sys.targetLen n) y) := by rw [← hlu, hlook, Option.map_some]
    simp only [hbeqP, hbeqMem, hlook, hlookW]
    simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, runWith_norm, pmf_norm,
      sys.toTyped_check_eq, decodeSaltedSig]
  | none =>
    have hlookW : cacheW.lookup (encProd encBits encBits
        (res.1, (parseSaltedSigWord (saltLen n) res.2).1)) = none := by
      rw [← hlu, hlook, Option.map_none]
    simp only [hbeqP, hbeqMem, hlook, hlookW]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm,
      ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [sys.toTyped_check_eq, decodeSaltedSig, encBitString_apply]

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
  have hImpl : IsPPTOn encTrapdoorInput (encSilentOption encBits)
      (fun p => do
        let yStarBits := BitString.listRow (sys.targetLen p.1) 0 p.2.2
        let jVal ← ProbComp.sampleDyadicIndex (savedCoinBudget c d keyC keyD p.1)
        let coins ← BitString.sampleList (savedCoinBudget c d keyC keyD p.1)
        let ((_, sigStarWord), _) ←
          (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (fun req st => wordSaltedInvHandler sys saltLen
                ((p.1, p.2.1), yStarBits, jVal) req st))
            (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
              c d keyC keyD (p.1, p.2.1, coins))).run ([], 0)
        return (parseSaltedSigWord (saltLen p.1) sigStarWord).2) := by
    realize_ppt
  refine hImpl.congr fun ⟨n, pk, yStarWord⟩ => ?_
  have hbeqP (l : List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) (k) :=
    List.lookup_beq_congr (@instBEqOfDecidableEq _ instDecidableEqProd) instBEqProd k l
  dsimp only [saltedInverterWord, saltedInverter]
  simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, eval_sampleDyadicIndex_eq_map_val,
    ProbOracleComp.eval_runState, runWith_wordSaltedTypedReplayForger, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ =>
    PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay]
  let yStar := BitString.ofList (sys.targetLen n) yStarWord
  have hyStarBits : BitString.listRow (sys.targetLen n) 0 yStarWord =
      encBitString (sys.targetLen n) yStar := by
    simp only [yStar, encBitString_apply, BitString.listRow_zero]
  let stepL : (q : Bool × List Bool) → StateT (List (List Bool × List Bool) × ℕ) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordSaltedInvHandler sys saltLen
          ((n, pk), BitString.listRow (sys.targetLen n) 0 yStarWord, jStar.val) q st)
  let midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ) PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q) :=
    fun q st =>
      ProbComp.eval (saltedInvHandler (M := List Bool) (Salt := BitString (saltLen n))
        (sys.toTyped n) pk jStar.val yStar q st)
  let repInv : List (List Bool × List Bool) × ℕ →
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ) ×
        List (List Bool × BitString (sys.targetLen n)) :=
    fun (cacheW, hCount) =>
      let sp := splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW
      ((sp.1, hCount), sp.2)
  have hsmp := eval_toTyped_sampleSimPair sys n pk
  have hinvL : ∀ q st, SaltedBitCacheLenInv (sys.targetLen n) st.1 →
      ∀ a st', (a, st') ∈ (stepL q st).support →
        SaltedBitCacheLenInv (sys.targetLen n) st'.1 := by
    rintro ⟨b, w⟩ ⟨cacheW, hCount⟩ hinv a ⟨cacheW', hCount'⟩ ha
    cases b with
    | false =>
      supp_cases ha [stepL, wordSaltedInvHandler, WordTrapdoorPreimageSystem.wordSampleSimPair,
        Bool.false_eq_true]
      exact List.forall_mem_cons.mpr ⟨by grind, hinv⟩
    | true =>
      cases hlu : cacheW.lookup w
      · simp only [stepL, wordSaltedInvHandler, hlu, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at ha
        split_ifs at ha
        · supp_cases ha
          exact List.forall_mem_cons.mpr ⟨BitString.length_listRow _ _ _, hinv⟩
        all_goals
          supp_cases ha
          exact List.forall_mem_cons.mpr
            ⟨BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ ‹_›), hinv⟩
      · supp_cases ha [stepL, wordSaltedInvHandler, hlu, Option.isSome_some]
        exact hinv
  have hstep : ∀ q st, SaltedBitCacheLenInv (sys.targetLen n) st.1 →
      (stepL q st).map (fun (a, st') => (a, repInv st')) =
        wordSaltedAdaptStep sys saltLen n midR q (repInv st) := by
    rintro ⟨b, w⟩ ⟨cacheW, hCount⟩ hinv
    cases b with
    | false =>
      rw [wordSaltedAdaptStep_false]
      dsimp only [stepL, wordSaltedInvHandler, midR, saltedInvHandler]
      simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, ← hsmp, ProbComp.eval_uniform,
        BitString.eval_sampleList, BitString.uniformList]
      refine PMF.bind_congr_on_support _ _ _ fun r _ =>
        PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
      dsimp only [repInv]
      rw [← encBitString_apply,
        splitSaltedCacheWith_cons_some _ _ (parseSaltedQuery?_encProd (saltLen n) w r)]
      simp only [encBitString_apply, BitString.ofList_ofFn]
    | true =>
      dsimp only [repInv]
      set sp := splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW
      cases hq : parseSaltedQuery? (saltLen n) w with
      | some mr =>
        have hlu := lookup_splitSaltedBitCache_of_parse (saltLen n) (sys.targetLen n) cacheW hinv hq
        rw [wordSaltedAdaptStep_true_some sys saltLen n midR hq]
        cases hlook : sp.1.lookup mr with
        | some y =>
          have hlookW : cacheW.lookup w = some (encBitString (sys.targetLen n) y) := by
            rw [← hlu, hlook, Option.map_some]
          simp [stepL, wordSaltedInvHandler, midR, saltedInvHandler, hbeqP, hlook, hlookW, sp]
        | none =>
          have hlookW : cacheW.lookup w = none := by rw [← hlu, hlook, Option.map_none]
          have hv : isValidSaltedQuery (saltLen n) w = true := by grind
          dsimp only [stepL, midR, wordSaltedInvHandler, saltedInvHandler]
          rw [hyStarBits]
          simp only [↓reduceIte, hlookW, hbeqP, hlook, hv, Option.isSome_none, Bool.false_eq_true]
          by_cases hj : hCount = jStar.val
          · simp [hj, sp, splitSaltedCacheWith_cons_some _ _ hq, encBitString_apply, pmf_norm]
          · simp only [hj, ↓reduceIte, pmf_norm, ProbComp.eval_uniform,
              BitString.eval_sampleList, BitString.uniformList]
            refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
            simp only [sp, splitSaltedCacheWith_cons_some _ _ hq, encBitString_apply,
              BitString.ofList_ofFn]
      | none =>
        have hlu := lookup_splitSaltedBitCache_bad (saltLen n) (sys.targetLen n) cacheW hinv hq
        rw [wordSaltedAdaptStep_true_none sys saltLen n midR hq]
        cases hlook : sp.2.lookup w with
        | some y =>
          have hlookW : cacheW.lookup w = some (encBitString (sys.targetLen n) y) := by
            rw [← hlu, hlook, Option.map_some]
          simp [stepL, wordSaltedInvHandler, hlookW, sp]
        | none =>
          have hlookW : cacheW.lookup w = none := by rw [← hlu, hlook, Option.map_none]
          have hv : isValidSaltedQuery (saltLen n) w = false := by grind
          dsimp only [stepL, wordSaltedInvHandler]
          simp only [↓reduceIte, hlookW, hv, Option.isSome_none, Bool.false_eq_true, pmf_norm,
            BitString.eval_sampleList, BitString.uniformList]
          refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
          simp only [sp, splitSaltedCacheWith_cons_none _ _ hq, encBitString_apply,
            BitString.ofList_ofFn, Function.comp_def]
  have hrun := OracleComp.run_interpret_map_state_of_invariant stepL
    (wordSaltedAdaptStep sys saltLen n midR) repInv
    (fun st => SaltedBitCacheLenInv (sys.targetLen n) st.1) hinvL hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) ([], 0) (by simp [SaltedBitCacheLenInv])
  simp only [← OracleComp.runWith_eq_run_interpret, repInv, splitSaltedCacheWith, filterGoodCache,
    filterBadCache, List.filterMap_nil] at hrun
  change (OracleComp.runWith stepL _ ([], 0)).bind _ = _
  rw [← hrun, PMF.bind_map]
  rfl

end Cslib.Crypto.UOV.HashAndSign
