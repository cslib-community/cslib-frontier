/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Asymptotic ROM EUF-CMA security for salted UOV hash-and-sign

Establishes exact `PMF` correspondence between `wordSaltedScheme` games/reductions and
their typed counterparts in `CslibFrontier/Crypto/Protocols/UOV/HashAndSign.lean`,
yielding `wordSaltedScheme_eufCma_of_wordPreimageSimulatable`.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM
open scoped ENNReal NNReal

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
          (BitString (sys.targetLen n)) q)
  | Sum.inl m, badCache => do
    let rx ← ProbOracleComp.query
      (spec := ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (BoundedWord bound))
        (BitString (sys.targetLen n))) (Sum.inl m)
    pure (encProd encBits (encSilentOption encBits)
      (encBitString (saltLen n) rx.1, rx.2.map Subtype.val), badCache)
  | Sum.inr w, badCache =>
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
  have hle : q_H ≤ dyadicSize q_H - 1 := Nat.le_sub_one_of_lt (lt_dyadicSize q_H)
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

private theorem runWith_run_interpret_post_map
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
      (ProbOracleComp.runWith mid ((adapt q).run st.1) st.2).map fun x => (x.1.1, x.1.2, x.2))
    (fun q (st : State × B) =>
      (ProbOracleComp.runWith mid ((adapt q).run st.2) st.1).map fun x => (x.1.1, x.2, x.1.2))
    Prod.swap (fun q ⟨b, st⟩ => by simp only [Prod.swap, PMF.map_comp]; rfl) prog (b0, s0)
  dsimp only [Prod.swap] at hswap
  simp only [← ProbOracleComp.runWith_eq_run_interpret, PMF.monad_map_eq_map,
    ProbOracleComp.runWith_pure, OracleComp.runWith_eq_run_interpret]
  rw [← hswap, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  rfl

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

private noncomputable def splitSaltedCacheWith (sLen : ℕ) {V V' : Type} (g : V → V')
    (cW : List (List Bool × V)) :
    List ((List Bool × BitString sLen) × V') × List (List Bool × V') :=
  (filterGoodCache (parseSaltedQuery? sLen) g cW,
   filterBadCache (parseSaltedQuery? sLen) g cW)

private theorem splitSaltedCacheWith_cons_some (sLen : ℕ) {V V' : Type} (g : V → V')
    {w : List Bool} {mr : List Bool × BitString sLen} (hmr : parseSaltedQuery? sLen w = some mr)
    (y : V) (cW : List (List Bool × V)) :
    splitSaltedCacheWith sLen g ((w, y) :: cW) =
      ((mr, g y) :: (splitSaltedCacheWith sLen g cW).1, (splitSaltedCacheWith sLen g cW).2) := by
  simp [splitSaltedCacheWith, filterGoodCache, filterBadCache, hmr]

private theorem splitSaltedCacheWith_cons_none (sLen : ℕ) {V V' : Type} (g : V → V')
    {w : List Bool} (hw : parseSaltedQuery? sLen w = none)
    (y : V) (cW : List (List Bool × V)) :
    splitSaltedCacheWith sLen g ((w, y) :: cW) =
      ((splitSaltedCacheWith sLen g cW).1, (w, g y) :: (splitSaltedCacheWith sLen g cW).2) := by
  simp [splitSaltedCacheWith, filterGoodCache, filterBadCache, hw]

private theorem lookup_splitSaltedCacheWith_good (sLen : ℕ) {V V' : Type} (g : V → V')
    (cW : List (List Bool × V)) (m : List Bool) (r : BitString sLen) :
    (splitSaltedCacheWith sLen g cW).1.lookup (m, r) =
      (cW.lookup (encProd encBits encBits (m, encBitString sLen r))).map g := by
  rw [splitSaltedCacheWith,
    ← List.lookup_beq_congr (@instBEqOfDecidableEq _ instDecidableEqProd) instBEqProd]
  exact lookup_filterGoodCache (parseSaltedQuery? sLen) (saltedQueryEnc sLen)
    (parseSaltedQuery?_iff_saltedQueryEnc sLen) g cW (m, r)

private theorem lookup_splitSaltedCacheWith_bad (sLen : ℕ) {V V' : Type} (g : V → V')
    (cW : List (List Bool × V)) {w : List Bool} (hw : parseSaltedQuery? sLen w = none) :
    (splitSaltedCacheWith sLen g cW).2.lookup w = (cW.lookup w).map g :=
  lookup_filterBadCache (parseSaltedQuery? sLen) g cW hw

private theorem lookup_splitSaltedBitCache_good (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool)) (hlen : ∀ e ∈ cW, e.2.length = tLen)
    (m : List Bool) (r : BitString sLen) :
    ((splitSaltedCacheWith sLen (BitString.ofList tLen) cW).1.lookup (m, r)).map
        (encBitString tLen) =
      cW.lookup (encProd encBits encBits (m, encBitString sLen r)) := by
  rw [lookup_splitSaltedCacheWith_good]
  exact map_encBitString_ofList_lookup hlen

private theorem lookup_splitSaltedBitCache_of_parse (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool)) (hlen : ∀ e ∈ cW, e.2.length = tLen)
    {w : List Bool} {mr : List Bool × BitString sLen}
    (hq : parseSaltedQuery? sLen w = some mr) :
    ((splitSaltedCacheWith sLen (BitString.ofList tLen) cW).1.lookup mr).map
        (encBitString tLen) =
      cW.lookup w := by
  rw [(parseSaltedQuery?_eq_some_iff sLen w mr.1 mr.2).mp hq]
  exact lookup_splitSaltedBitCache_good sLen tLen cW hlen mr.1 mr.2

private theorem lookup_splitSaltedBitCache_bad (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool)) (hlen : ∀ e ∈ cW, e.2.length = tLen)
    {w : List Bool} (hw : parseSaltedQuery? sLen w = none) :
    ((splitSaltedCacheWith sLen (BitString.ofList tLen) cW).2.lookup w).map
        (encBitString tLen) =
      cW.lookup w := by
  rw [lookup_splitSaltedCacheWith_bad _ _ _ hw]
  exact map_encBitString_ofList_lookup hlen

private theorem run_oracle_splitSaltedCache_good (sLen tLen : ℕ)
    (cW : List (List Bool × BitString tLen)) (m : List Bool) (r : BitString sLen) :
    ((ROMSignature.oracle (BitString tLen)
        (encProd encBits encBits (m, encBitString sLen r))).run cW).map
      (fun (y, cW') => (y, splitSaltedCacheWith sLen id cW')) =
    ((ROMSignature.oracle (BitString tLen) (m, r)).run
      (splitSaltedCacheWith sLen id cW).1).map
      (fun (y, cT') => (y, (cT', (splitSaltedCacheWith sLen id cW).2))) := by
  have hlu := lookup_splitSaltedCacheWith_good sLen id cW m r
  simp only [Option.map_id] at hlu
  have hbeqW := List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
    inferInstance (encProd encBits encBits (m, encBitString sLen r)) cW
  have hbeqP := List.lookup_beq_congr (@instBEqOfDecidableEq _ instDecidableEqProd)
    instBEqProd (m, r) (splitSaltedCacheWith sLen id cW).1
  cases hq : cW.lookup (encProd encBits encBits (m, encBitString sLen r)) with
  | some y =>
    rw [ROMSignature.run_oracle_of_lookup_eq_some (hbeqW.trans hq),
      ROMSignature.run_oracle_of_lookup_eq_some (hbeqP.trans (hlu.trans hq)),
      PMF.pure_map, PMF.pure_map]
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none (hbeqW.trans hq),
      ROMSignature.run_oracle_of_lookup_eq_none (hbeqP.trans (hlu.trans hq))]
    simp only [pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [splitSaltedCacheWith_cons_some sLen id (parseSaltedQuery?_encProd sLen m r), id_eq]

private theorem run_oracle_splitSaltedCache_bad (sLen tLen : ℕ)
    (cW : List (List Bool × BitString tLen)) {w : List Bool}
    (hw : parseSaltedQuery? sLen w = none) :
    ((ROMSignature.oracle (BitString tLen) w).run cW).map
      (fun (y, cW') => (y, splitSaltedCacheWith sLen id cW')) =
    match (splitSaltedCacheWith sLen id cW).2.lookup w with
    | some y => PMF.pure (y, splitSaltedCacheWith sLen id cW)
    | none => (PMF.uniformOfFintype (BitString tLen)).map fun y =>
        (y, ((splitSaltedCacheWith sLen id cW).1,
          (w, y) :: (splitSaltedCacheWith sLen id cW).2)) := by
  have hlu := lookup_splitSaltedCacheWith_bad sLen id cW hw
  simp only [Option.map_id, id_eq] at hlu
  have hbeqW := List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
    inferInstance w cW
  cases hq : cW.lookup w with
  | some y =>
    rw [hlu, hq, ROMSignature.run_oracle_of_lookup_eq_some (hbeqW.trans hq), PMF.pure_map]
  | none =>
    rw [hlu, hq, ROMSignature.run_oracle_of_lookup_eq_none (hbeqW.trans hq)]
    simp only [pmf_norm, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [splitSaltedCacheWith_cons_none sLen id hw, id_eq]

/-- Typed salted `ForgerSpec` oracle with state `State` over bounded preimages. -/
private abbrev SaltedTypedOracle (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n bound : ℕ) (State : Type) :=
  (q : List Bool ⊕ (List Bool × BitString (saltLen n))) → StateT State PMF
    (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
      (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)) q)

/-- Raw word request `req` answered by routing it through `saltedBadHandler` into `midR`. -/
private noncomputable def saltedAdaptStep (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n bound : ℕ) {State : Type} (midR : SaltedTypedOracle sys saltLen n bound State)
    (req : Bool × List Bool) :
    StateT (State × List (List Bool × BitString (sys.targetLen n))) PMF (List Bool) :=
  fun st =>
    (ProbOracleComp.runWith midR
      ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
        (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)).run st.2)
      st.1).map fun ((a, b), c) => (a, c, b)

/-- Every forged salted signature word of the saved-coin replay of `machine`, run against any
stateful oracle on an honest public key and full-length coin tape, decodes to a preimage of length
at most `bound`. -/
private def SaltedForgeBound (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n bound keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : Prop :=
  ∀ (pk coins : List Bool) (State : Type)
    (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
    (res : List Bool × List Bool),
    (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
    coins.length = savedCoinBudget c d keyC keyD n →
    (res, s') ∈ (OracleComp.runWith oracle
      (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
        c d keyC keyD (n, pk, coins)) s).support →
    ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound

/-- Peels the forger coins off the typed salted adapter of `savedCoinForger` and runs the raw-call
replay against `saltedAdaptStep`. -/
private theorem runWith_saltedAdapt_savedCoinForger_eq (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (pk : List Bool) {State : Type}
    (midR : SaltedTypedOracle sys saltLen n bound State) (s : State) :
    ProbOracleComp.runWith midR
      (wordSaltedProbForgerToTyped sys saltLen n bound
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (savedCoinBudget c d keyC keyD n)) pk) s =
      (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).bind fun coins =>
        (OracleComp.runWith (saltedAdaptStep sys saltLen n bound midR)
          (ROMSignature.savedWordReplay machine
            (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
            c d keyC keyD (n, pk, coins)) (s, [])).map
          fun (res, st, _) => (wordSaltedDecodeSig (saltLen n) bound res, st) := by
  unfold wordSaltedProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [Function.comp_apply,
    ROMSignature.savedWordReplay_eq_interpret (query := ROMSignature.wordQuery _),
    OracleComp.interpret_interpret, runWith_run_interpret_post_map]
  rfl

private theorem saltedAdaptStep_false (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n bound : ℕ) {State : Type} (midR : SaltedTypedOracle sys saltLen n bound State)
    (m : List Bool) (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    saltedAdaptStep sys saltLen n bound midR (false, m) (st, badCache) =
      (midR (.inl m) st).map fun (rx, st') =>
        (encProd encBits (encSilentOption encBits)
          (encBitString (saltLen n) rx.1, rx.2.map Subtype.val), (st', badCache)) := by
  simp only [saltedAdaptStep, ROMSignature.wordQuery, OracleComp.interpret_query, saltedBadHandler,
    StateT.run, runWith_norm, pmf_norm, ← PMF.bind_pure_comp]

private theorem saltedAdaptStep_true_some (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n bound : ℕ) {State : Type} (midR : SaltedTypedOracle sys saltLen n bound State)
    {w : List Bool} {mr : List Bool × BitString (saltLen n)}
    (hq : parseSaltedQuery? (saltLen n) w = some mr)
    (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    saltedAdaptStep sys saltLen n bound midR (true, w) (st, badCache) =
      (midR (.inr mr) st).map fun (y, st') =>
        (encBitString (sys.targetLen n) y, (st', badCache)) := by
  simp only [saltedAdaptStep, ROMSignature.wordQuery, OracleComp.interpret_map,
    OracleComp.interpret_query, StateT.run_map]
  dsimp only [StateT.run]
  simp only [saltedBadHandler, hq, runWith_norm, pmf_norm, ← PMF.bind_pure_comp]

private theorem saltedAdaptStep_true_none (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n bound : ℕ) {State : Type} (midR : SaltedTypedOracle sys saltLen n bound State)
    {w : List Bool} (hq : parseSaltedQuery? (saltLen n) w = none)
    (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    saltedAdaptStep sys saltLen n bound midR (true, w) (st, badCache) =
      match badCache.lookup w with
      | some y => PMF.pure (encBitString (sys.targetLen n) y, (st, badCache))
      | none => (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
          (encBitString (sys.targetLen n) y, (st, (w, y) :: badCache)) := by
  simp only [saltedAdaptStep, ROMSignature.wordQuery, OracleComp.interpret_map,
    OracleComp.interpret_query, StateT.run_map]
  dsimp only [StateT.run]
  simp only [saltedBadHandler, hq]
  cases badCache.lookup w with
  | some y => simp only [runWith_norm, pmf_norm]
  | none => simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform, ← PMF.bind_pure_comp]

private theorem saltedBad_wordQuery_true_step
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ) {Aux : Type}
    (midR : SaltedTypedOracle sys saltLen n bound
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × Aux))
    (stepL : List (List Bool × List Bool) × Aux →
      PMF (List Bool × (List (List Bool × List Bool) × Aux)))
    (cacheW : List (List Bool × List Bool)) (aux : Aux) (w : List Bool)
    (hinv : ∀ e ∈ cacheW, e.2.length = sys.targetLen n)
    (hL_some : ∀ y, cacheW.lookup w = some (encBitString (sys.targetLen n) y) →
      stepL (cacheW, aux) = PMF.pure (encBitString (sys.targetLen n) y, (cacheW, aux)))
    (hR_some : ∀ mr y,
      (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1.lookup mr =
        some y →
      midR (.inr mr)
        ((splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1, aux) =
      PMF.pure (y,
        ((splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1, aux)))
    (hBad_none : parseSaltedQuery? (saltLen n) w = none → cacheW.lookup w = none →
      stepL (cacheW, aux) =
        (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
          (encBitString (sys.targetLen n) y,
            ((w, encBitString (sys.targetLen n) y) :: cacheW, aux)))
    (hGood_none : ∀ mr, parseSaltedQuery? (saltLen n) w = some mr →
      cacheW.lookup w = none →
      (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1.lookup mr =
        none →
      (stepL (cacheW, aux)).map (fun (a, s') =>
        (a, (((splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) s'.1).1, s'.2),
             (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) s'.1).2))) =
      (midR (.inr mr)
        ((splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1, aux)).map
        fun (y, st') =>
          (encBitString (sys.targetLen n) y,
            (st',
              (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).2))) :
    let rep : List (List Bool × List Bool) × Aux →
        (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × Aux) ×
          List (List Bool × BitString (sys.targetLen n)) :=
      fun st =>
        (((splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) st.1).1, st.2),
         (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) st.1).2)
    (stepL (cacheW, aux)).map (fun (a, s') => (a, rep s')) =
      saltedAdaptStep sys saltLen n bound midR (true, w) (rep (cacheW, aux)) := by
  intro rep
  cases hq : parseSaltedQuery? (saltLen n) w with
  | some mr =>
    have hlu := lookup_splitSaltedBitCache_of_parse (saltLen n) (sys.targetLen n) cacheW hinv hq
    rw [saltedAdaptStep_true_some sys saltLen n bound midR hq]
    cases hlook :
        (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1.lookup
          mr with
    | some y =>
      rw [hL_some y (by rw [← hlu, hlook, Option.map_some]), hR_some mr y hlook,
        PMF.pure_map, PMF.pure_map]
    | none =>
      exact hGood_none mr hq (by rw [← hlu, hlook, Option.map_none]) hlook
  | none =>
    have hlu := lookup_splitSaltedBitCache_bad (saltLen n) (sys.targetLen n) cacheW hinv hq
    rw [saltedAdaptStep_true_none sys saltLen n bound midR hq]
    dsimp only [rep]
    cases hlook :
        (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).2.lookup
          w with
    | some y =>
      rw [hL_some y (by rw [← hlu, hlook, Option.map_some]), PMF.pure_map]
    | none =>
      rw [hBad_none hq (by rw [← hlu, hlook, Option.map_none]), PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun y _ => ?_
      dsimp only [Function.comp_def]
      rw [splitSaltedCacheWith_cons_none _ _ hq]
      simp [encBitString_apply, BitString.ofList_ofFn]

private theorem eufCmaGame_wordSaltedScheme_eq_worldGame (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ)
    (hboundInv : sysInvBound sys n ≤ bound)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    (hforgeBound : ∀ (keys : List Bool × List Bool) (coins : A.Coins)
      (State : Type)
      (oracle : (q : List Bool ⊕ List Bool) → StateT State PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q))
      (s s' : State) (res : List Bool × List Bool),
      keys ∈ (ProbComp.eval (sys.keyGen n)).support →
      coins ∈ (ProbComp.eval coinSampler).support →
      (res, s') ∈ (OracleComp.runWith oracle (A.forge keys.1 coins) s).support →
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound) :
    ROMSignature.eufCmaGame (wordSaltedScheme sys saltLen n) A =
      ROMSignature.worldGame
        (saltedScheme (toBoundedTyped sys n bound) (BitString (saltLen n)))
        (wordSaltedProbForgerToTyped sys saltLen n bound A coinSampler) eufCmaAccept := by
  rw [eufCmaGame_eq_worldGame_liftForger (wordSaltedScheme sys saltLen n) A coinSampler hcoins]
  unfold ROMSignature.worldGame
  change ((ProbComp.eval (sys.keyGen n)).bind _) = ((ProbComp.eval (sys.keyGen n)).bind _)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  let typedScheme :=
    saltedScheme (M := List Bool) (toBoundedTyped sys n bound) (BitString (saltLen n))
  rw [eval_world_worldRealize_liftForger (wordSaltedScheme sys saltLen n) pk sk A coinSampler,
    eval_world_worldRealize_logged typedScheme pk sk]
  dsimp only [wordSaltedProbForgerToTyped]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let innerL := loggedForgerStep (wordSaltedScheme sys saltLen n) sk
  let badHandler := saltedBadHandler sys saltLen n bound
  let midR : SaltedTypedOracle sys saltLen n bound _ := loggedForgerStep typedScheme sk
  let innerR : (q : List Bool ⊕ List Bool) →
      StateT
        ((List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
          List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) ×
          List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s => (ProbOracleComp.runWith midR ((badHandler q).run s.2) s.1).map fun ((a, b), c) =>
      (a, c, b)
  let repState :
      List (List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n)) →
        (List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
          List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) ×
          List (List Bool × BitString (sys.targetLen n)) :=
    fun (pairsW, cW) =>
      ((pairsW.map (fun (m, sigW) =>
          let d := decodeSaltedSig (saltLen n) sigW
          (m, (d.1, clipPreimageWord bound d.2))),
        (splitSaltedCacheWith (saltLen n) id cW).1),
       (splitSaltedCacheWith (saltLen n) id cW).2)
  have hstep :
      ∀ q s, (innerL q s).map (fun (a, s') => (a, repState s')) = innerR q (repState s) := by
    rintro (m | w) ⟨pairsW, cW⟩
    · dsimp only [innerL, innerR, badHandler, saltedBadHandler, midR, typedScheme, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      dsimp only [loggedForgerStep, ROMSignature.logSigning, StateT.run]
      simp only [ROMSignature.forgerWorldImpl, OracleComp.sumHandler,
        wordSaltedScheme, saltedScheme, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, runWith_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun fT _ => ?_
      have hor := congrArg (PMF.map fun (y, sp) =>
          let sigW := encProd encBits (encSilentOption encBits)
            (encBitString (saltLen n) r, (fT y).map Subtype.val)
          (sigW, (((m, (r, fT y)) :: (repState (pairsW, cW)).1.1, sp.1), sp.2)))
        (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW m r)
      simp only [PMF.map, pmf_norm] at hor
      refine (PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_).trans hor
      simp only [repState, List.map_cons, decodeSaltedSig_encProd,
        clipPreimageWord_map_val_self]
    · have hinrL :
          innerL (Sum.inr w) (pairsW, cW) =
            ((ROMSignature.oracle (BitString (sys.targetLen n)) w).run cW).map
              fun (y, cW') => (y, (pairsW, cW')) := by
        simp only [innerL, loggedForgerStep, ROMSignature.forgerWorldImpl, ROMSignature.logSigning,
          StateT.run, runWith_norm, pmf_norm]
        rfl
      rw [hinrL]
      cases hq : parseSaltedQuery? (saltLen n) w with
      | some mr =>
        have hw := (parseSaltedQuery?_eq_some_iff (saltLen n) w mr.1 mr.2).mp hq
        have hor := congrArg (PMF.map fun (y, sp) =>
            (y, (((repState (pairsW, cW)).1.1, sp.1), sp.2)))
          (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW mr.1 mr.2)
        rw [← hw] at hor
        simpa only [innerR, badHandler, saltedBadHandler, midR, loggedForgerStep,
          ROMSignature.forgerWorldImpl, ROMSignature.logSigning, hq, OracleComp.sumHandler,
          StateT.run, runWith_norm, pmf_norm, ← PMF.bind_pure_comp] using hor
      | none =>
        have hor := congrArg (PMF.map fun (y, sp) =>
            (y, (((repState (pairsW, cW)).1.1, sp.1), sp.2)))
          (run_oracle_splitSaltedCache_bad (saltLen n) (sys.targetLen n) cW hq)
        dsimp only [innerR, badHandler, StateT.run]
        dsimp only [StateT.run] at hor
        simp only [saltedBadHandler, hq, repState]
        cases hlook : (splitSaltedCacheWith (saltLen n) id cW).2.lookup w with
        | none =>
          rw [hlook] at hor
          rw [PMF.map_comp]
          simpa only [PMF.map_comp, runWith_norm, pmf_norm, ProbComp.eval_uniform,
            ← PMF.bind_pure_comp, Function.comp_def, repState] using hor
        | some y =>
          rw [hlook] at hor
          rw [PMF.map_comp]
          simpa only [PMF.map_comp, runWith_norm, pmf_norm, ProbComp.eval_uniform,
            ← PMF.bind_pure_comp, Function.comp_def, repState] using hor
  have hrun := OracleComp.run_interpret_map_state innerL innerR repState hstep
    (A.forge pk coins) ([], [])
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  rw [Function.comp_apply, runWith_run_interpret_post_map (mid := midR) (adapt := badHandler),
    show (([], []), []) = repState ([], []) from rfl, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msig, pairsW, cW⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound ⟨pk, sk⟩ coins _ innerL ([], []) (pairsW, cW) msig hkeys hcoinsSup hsup)
  have hpairs : ((repState (pairsW, cW)).1.1.map Prod.fst) = pairsW.map Prod.fst := by
    simp [repState, List.map_map, Function.comp_def]
  simp only [wordSaltedScheme, typedScheme, saltedScheme, wordSaltedDecodeSig,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, Function.comp_def, repState, hpairs]
  have hor := congrArg (PMF.map fun (y, _) =>
      sys.wordCheck n pk (encBitString (sys.targetLen n) y)
        (decodeSaltedSig (saltLen n) msig.2).2 &&
      !(pairsW.map Prod.fst).contains msig.1)
    (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW msig.1
      (decodeSaltedSig (saltLen n) msig.2).1)
  rw [PMF.map_comp, PMF.map_comp] at hor
  have hmem := List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
    inferInstance
  simpa only [← PMF.bind_pure_comp, Function.comp_def, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, toBoundedTyped_check_eq, hclip, hmem] using hor

private theorem eval_saltedPSDistinguisher_of_oracle
    (sys : WordTrapdoorPreimageSystem) (saltLen psBound : ℕ → ℕ) (n bound : ℕ)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : SaltedForgeBound sys saltLen n bound keyC keyD c d k Control machine)
    (pk : List Bool) (hpk : ∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encProd encBits (encSilentOption encBits)
          (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val))) :
    ProbComp.eval
        ((saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine n pk).run
          (fun _ => O_w)) =
      ProbComp.eval
        ((saltedPSDistinguisher (toBoundedTyped sys n bound) (BitString (saltLen n))
          (wordSaltedProbForgerToTyped sys saltLen n bound
            (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n)
            (BitString.sampleList (savedCoinBudget c d keyC keyD n))) pk).run O_t) := by
  let progW := fun coins =>
    ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)
  have hbeqP (l : List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) (k) :=
    List.lookup_beq_congr (@instBEqOfDecidableEq _ instDecidableEqProd) instBEqProd k l
  have hbeqMem (l : List (List Bool)) (w : List Bool) :=
    List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance l w
  unfold saltedPSDistinguisherWord saltedPSDistinguisher
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret]
  simp_rw [← ProbOracleComp.eval_run_eq_evalWith]
  rw [runWith_saltedAdapt_savedCoinForger_eq, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  let stepL : (q : Bool × List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool)) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        ((wordSaltedPSHandler sys.targetLen saltLen psBound (n, pk) q st).run (fun _ => O_w))
  let midR : SaltedTypedOracle sys saltLen n bound
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
        List (List Bool)) :=
    fun q st =>
      ProbComp.eval (((saltedPSHandler (M := List Bool) (Salt := BitString (saltLen n))
        (Target := BitString (sys.targetLen n)) (Preimage := BoundedWord bound) q).run st).run O_t)
  let stepR := saltedAdaptStep sys saltLen n bound midR
  let InvPS : List (List Bool × List Bool) × List (List Bool) → Prop :=
    fun (cacheW, _) => ∀ e ∈ cacheW, e.2.length = sys.targetLen n
  let repPS : List (List Bool × List Bool) × List (List Bool) →
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
        List (List Bool)) × List (List Bool × BitString (sys.targetLen n)) :=
    fun (cacheW, signedW) =>
      let sp := splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW
      ((sp.1, signedW), sp.2)
  have hinvL :
      ∀ q s, InvPS s → ∀ a s', (a, s') ∈ (stepL q s).support → InvPS s' := by
    intro q ⟨cacheW, signedW⟩ hinv a ⟨cacheW', signedW'⟩ ha
    cases hop : q.1 with
    | true =>
      cases hlu : cacheW.lookup q.2
      · supp_cases ha [stepL, wordSaltedPSHandler, hop, hlu, Option.isSome_none,
          Bool.false_eq_true, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_pure]
        exact List.forall_mem_cons.mpr
          ⟨BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ ‹_›), hinv⟩
      · supp_cases ha [stepL, wordSaltedPSHandler, hop, hlu, Option.isSome_some,
          ProbOracleComp.run_pure]
        exact hinv
    | false =>
      simp only [stepL, wordSaltedPSHandler, hop, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_pure, pmf_norm] at ha
      rw [PMF.mem_support_bind_iff] at ha
      obtain ⟨rBits, _, ha⟩ := ha
      rw [eval_bind_take_decodeWordPSReplyList hO_bound hO_eq (k := fun yx =>
        PMF.pure (encProd encBits (encSilentOption encBits) (rBits, yx.2),
          ((encProd encBits encBits (q.2, rBits), yx.1) :: cacheW, q.2 :: signedW)))] at ha
      supp_cases ha
      exact List.forall_mem_cons.mpr ⟨by simp [encBitString_apply], hinv⟩
  have hstep :
      ∀ q s, InvPS s → (stepL q s).map (fun (a, s') => (a, repPS s')) = stepR q (repPS s) := by
    rintro ⟨b, w⟩ ⟨cacheW, signedW⟩ hinv
    cases b with
    | false =>
      dsimp only [stepR]
      rw [saltedAdaptStep_false]
      simp only [stepL, wordSaltedPSHandler, Bool.false_eq_true, ↓reduceIte, midR, StateT.run,
        saltedPSHandler, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
        ProbComp.eval_pure, ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList,
        pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      simp only [← encBitString_apply]
      rw [eval_bind_take_decodeWordPSReplyList hO_bound hO_eq (k := fun yx =>
        PMF.pure (encProd encBits (encSilentOption encBits) (encBitString (saltLen n) r, yx.2),
          repPS ((encProd encBits encBits (w, encBitString (saltLen n) r), yx.1) :: cacheW,
            w :: signedW)))]
      refine PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
      dsimp only [repPS]
      rw [splitSaltedCacheWith_cons_some _ _ (parseSaltedQuery?_encProd (saltLen n) w r)]
      simp [encBitString_apply, BitString.ofList_ofFn]
    | true =>
      have hStepL_none : cacheW.lookup w = none →
          stepL (true, w) (cacheW, signedW) =
            (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
              (encBitString (sys.targetLen n) y,
                ((w, encBitString (sys.targetLen n) y) :: cacheW, signedW)) := by
        intro hlookW
        simp only [stepL, wordSaltedPSHandler, ↓reduceIte, hlookW, Option.isSome_none,
          Bool.false_eq_true, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
          BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
        rfl
      refine saltedBad_wordQuery_true_step sys saltLen n bound midR (stepL (true, w)) cacheW
        signedW w hinv
        (fun y hlookW => by
          simp only [stepL, wordSaltedPSHandler, ↓reduceIte, hlookW, Option.isSome_some,
            Option.getD_some, ProbOracleComp.run_pure, ProbComp.eval_pure])
        (fun mr y hlook => by
          simp only [midR, StateT.run, saltedPSHandler, hbeqP, hlook,
            ProbOracleComp.run_pure, ProbComp.eval_pure])
        (fun _ hlookW => hStepL_none hlookW)
        (fun mr hq hlookW hlook => by
          rw [hStepL_none hlookW]
          simp only [midR, StateT.run, saltedPSHandler, hbeqP, hlook, ProbOracleComp.run_bind,
            ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
          simp only [Function.comp_def, splitSaltedCacheWith_cons_some _ _ hq, encBitString_apply,
            BitString.ofList_ofFn])
  have hrun := OracleComp.run_interpret_map_state_of_invariant stepL stepR repPS InvPS hinvL hstep
    (progW coins) ([], []) (by simp [InvPS])
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret, ROMSignature.runWith_savedWordReplay]
  simp only [← ProbOracleComp.eval_run_eq_evalWith]
  rw [show (([], []), []) = repPS ([], []) from rfl, ← hrun, PMF.map_comp, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheW, signedW⟩ hsup => ?_
  have hinv' : InvPS (cacheW, signedW) :=
    OracleComp.run_interpret_invariant stepL InvPS hinvL (progW coins) ([], []) (by simp [InvPS])
      res (cacheW, signedW) (by rwa [← OracleComp.runWith_eq_run_interpret])
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ stepL ([], []) (cacheW, signedW) res hpk hcoinsLen hsup)
  dsimp only [decodeSaltedSig] at hclip
  have hr_enc : encBitString (saltLen n) (decodeSaltedSig (saltLen n) res.2).1 =
      (parseSaltedSigWord (saltLen n) res.2).1 := by
    rw [decodeSaltedSig_eq_parse, encBitString_apply,
      BitString.ofFn_ofList (parseSaltedSigWord_length (saltLen n) res.2)]
  have hlu := lookup_splitSaltedBitCache_good (saltLen n) (sys.targetLen n) cacheW hinv'
    res.1 (decodeSaltedSig (saltLen n) res.2).1
  rw [hr_enc] at hlu
  dsimp only [Function.comp_def, repPS, wordSaltedDecodeSig, SaltedPSReplayOut.msg,
    SaltedPSReplayOut.sig, SaltedPSReplayOut.cache, SaltedPSReplayOut.signed]
  cases hlook :
      (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1.lookup
        (res.1, (decodeSaltedSig (saltLen n) res.2).1) with
  | some y =>
    have hlookW : cacheW.lookup (encProd encBits encBits
        (res.1, (parseSaltedSigWord (saltLen n) res.2).1)) =
        some (encBitString (sys.targetLen n) y) := by rw [← hlu, hlook, Option.map_some]
    dsimp only [decodeSaltedSig] at hlook
    simp only [hbeqP, hbeqMem, hlook, hlookW, Option.isSome_some, ↓reduceIte, Option.getD_some,
      ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, toBoundedTyped_check_eq, hclip, decodeSaltedSig]
  | none =>
    have hlookW : cacheW.lookup (encProd encBits encBits
        (res.1, (parseSaltedSigWord (saltLen n) res.2).1)) = none := by
      rw [← hlu, hlook, Option.map_none]
    simp only [hbeqP, hlook, hlookW, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, BitString.eval_sampleList,
      BitString.uniformList, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [Function.comp_def, hbeqMem, toBoundedTyped_check_eq, hclip, decodeSaltedSig,
      ← encBitString_apply]

private theorem eval_wordTargetGame_saltedInverterWord_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : SaltedForgeBound sys saltLen n bound keyC keyD c d k Control machine) :
    ProbComp.eval (wordTargetGame sys
      (saltedInverterWord sys saltLen keyC keyD c d k Control machine) n) =
      ProbComp.eval (Signature.targetExperiment (toBoundedTyped sys n bound).toRawScheme
        (fun _ => ProbComp.uniform (BitString (sys.targetLen n)))
        (saltedInverter (toBoundedTyped sys n bound) (BitString (saltLen n))
          (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
          (wordSaltedProbForgerToTyped sys saltLen n bound
            (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n)
            (BitString.sampleList (savedCoinBudget c d keyC keyD n))))) := by
  unfold saltedInverterWord saltedInverter
  refine eval_wordTargetGame_eq_toBoundedTyped_of_dyadic sys n bound
    (savedCoinBudget c d keyC keyD n) _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    fun pk sk hkeys yStar jStar => ?_
  have hbeqP (l : List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) (k) :=
    List.lookup_beq_congr (@instBEqOfDecidableEq _ instDecidableEqProd) instBEqProd k l
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, ProbOracleComp.eval_runState,
    runWith_saltedAdapt_savedCoinForger_eq]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  let stepL : (q : Bool × List Bool) →
      StateT (List (List Bool × List Bool) × ℕ) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordSaltedInvHandler sys saltLen ((n, pk), encBitString (sys.targetLen n) yStar, jStar.val)
          q st)
  let midR : SaltedTypedOracle sys saltLen n bound
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ) :=
    fun q st =>
      ProbComp.eval (saltedInvHandler (M := List Bool) (Salt := BitString (saltLen n))
        (toBoundedTyped sys n bound) pk jStar.val yStar q st)
  let stepR := saltedAdaptStep sys saltLen n bound midR
  let InvInv : List (List Bool × List Bool) × ℕ → Prop :=
    fun (cacheW, _) => ∀ e ∈ cacheW, e.2.length = sys.targetLen n
  let repInv : List (List Bool × List Bool) × ℕ →
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ) ×
        List (List Bool × BitString (sys.targetLen n)) :=
    fun (cacheW, hCount) =>
      let sp := splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW
      ((sp.1, hCount), sp.2)
  have hinvL :
      ∀ q s, InvInv s → ∀ a s', (a, s') ∈ (stepL q s).support → InvInv s' := by
    intro q ⟨cacheW, hCount⟩ hinv a ⟨cacheW', hCount'⟩ ha
    cases hop : q.1 with
    | false =>
      supp_cases ha [stepL, wordSaltedInvHandler, WordTrapdoorPreimageSystem.wordSampleSimPair,
        hop, Bool.false_eq_true]
      exact List.forall_mem_cons.mpr ⟨sys.eval_length n pk ‹_›, hinv⟩
    | true =>
      cases hlu : cacheW.lookup q.2
      · by_cases hv : isValidSaltedQuery (saltLen n) q.2 = true
        · by_cases hj : hCount = jStar.val
          · supp_cases ha [stepL, wordSaltedInvHandler, hop, hlu, hv, hj, Option.isSome_none,
              Bool.false_eq_true]
            exact List.forall_mem_cons.mpr ⟨by simp [encBitString_apply], hinv⟩
          · supp_cases ha [stepL, wordSaltedInvHandler, hop, hlu, hv, hj, Option.isSome_none,
              Bool.false_eq_true]
            exact List.forall_mem_cons.mpr
              ⟨BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ ‹_›),
                hinv⟩
        · supp_cases ha [stepL, wordSaltedInvHandler, hop, hlu, hv, Option.isSome_none,
            Bool.false_eq_true]
          exact List.forall_mem_cons.mpr
            ⟨BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ ‹_›), hinv⟩
      · supp_cases ha [stepL, wordSaltedInvHandler, hop, hlu, Option.isSome_some]
        exact hinv
  have hstep :
      ∀ q s, InvInv s → (stepL q s).map (fun (a, s') => (a, repInv s')) = stepR q (repInv s) := by
    rintro ⟨b, w⟩ ⟨cacheW, hCount⟩ hinv
    cases b with
    | false =>
      have hsmp := wordSampleSimPair_eq_map sys n bound
        (fun s hs => hboundSample (pk, sk) hkeys s hs)
      dsimp only [stepR]
      rw [saltedAdaptStep_false]
      simp only [stepL, wordSaltedInvHandler, Bool.false_eq_true, ↓reduceIte, midR,
        saltedInvHandler, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        BitString.eval_sampleList, BitString.uniformList, pmf_norm, hsmp]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      simp only [← encBitString_apply]
      refine PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
      dsimp only [repInv]
      rw [splitSaltedCacheWith_cons_some _ _ (parseSaltedQuery?_encProd (saltLen n) w r)]
      simp [encBitString_apply, BitString.ofList_ofFn]
    | true =>
      refine saltedBad_wordQuery_true_step sys saltLen n bound midR (stepL (true, w)) cacheW
        hCount w hinv
        (fun y hlookW => by
          simp only [stepL, wordSaltedInvHandler, ↓reduceIte, hlookW, Option.isSome_some,
            Option.getD_some, ProbComp.eval_pure])
        (fun mr y hlook => by
          simp only [midR, saltedInvHandler, hbeqP, hlook, ProbComp.eval_pure])
        (fun hq hlookW => by
          have hv : isValidSaltedQuery (saltLen n) w = false := by
            rw [← parseSaltedQuery?_isSome_eq, hq, Option.isSome_none]
          simp only [stepL, wordSaltedInvHandler, ↓reduceIte, hlookW, Option.isSome_none,
            Bool.false_eq_true, hv, ProbComp.eval_bind, ProbComp.eval_pure,
            BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
          rfl)
        (fun mr hq hlookW hlook => by
          have hv : isValidSaltedQuery (saltLen n) w = true := by
            rw [← parseSaltedQuery?_isSome_eq, hq, Option.isSome_some]
          by_cases hj : hCount = jStar.val
          · simp only [stepL, wordSaltedInvHandler, midR, saltedInvHandler, hlookW, hlook,
              hv, hj, hbeqP, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              ProbComp.eval_pure, PMF.pure_map]
            rw [splitSaltedCacheWith_cons_some _ _ hq]
            simp [encBitString_apply, BitString.ofList_ofFn]
          · simp only [stepL, wordSaltedInvHandler, midR, saltedInvHandler, hlookW, hlook,
              hv, hj, hbeqP, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
              BitString.eval_sampleList, BitString.uniformList, pmf_norm]
            refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
            rw [splitSaltedCacheWith_cons_some _ _ hq]
            simp [encBitString_apply, BitString.ofList_ofFn])
  have hrun := OracleComp.run_interpret_map_state_of_invariant stepL stepR repInv InvInv hinvL hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) ([], 0) (by simp [InvInv])
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay,
    show (([], 0), []) = repInv ([], 0) from rfl, ← hrun, PMF.map_comp, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, st⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ stepL ([], 0) st res ⟨sk, hkeys⟩ hcoinsLen hsup)
  dsimp only [decodeSaltedSig] at hclip
  simp only [Function.comp_def, wordSaltedDecodeSig, PMF.pure_bind, toBoundedTyped_check_eq, hclip,
    decodeSaltedSig]

/-- Classical ROM EUF-CMA reduction step for `wordSaltedScheme` under `WordPreimageResistant`,
the novel no-retry `WordPreimageSimulatable` assumption, polynomial-time `saltLen`, and
negligible inverse salt space `2^(-saltLen n)` (specialized from `[KosugeXagawa2022]`, Theorem 1,
classical ROM bound on p. 18 without preimage retry). -/
theorem wordSaltedScheme_eufCma_of_wordPreimageSimulatable (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hsaltNeg : Negligible fun n => (2 : ℝ≥0)⁻¹ ^ saltLen n)
    (hInv : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    ROMSignature.EUFCMA (fun n => encBitString (sys.targetLen n))
      (wordSaltedScheme sys saltLen) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨_, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, hreplay, hsaved⟩ :=
    ROMSignature.exists_eufCmaGame_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine hreplay
    (fun n w => (decodeSaltedSig (saltLen n) w).2)
    (fun n w x hx => decodeSaltedSig_snd_length_le (saltLen n) w hx)
  let budget := savedCoinBudget c d keyC keyD
  let invW := saltedInverterWord sys saltLen keyC keyD c d k Control machine
  let psW := saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine
  have hinvNeg := hInv invW (isPPT_saltedInverterWord sys saltLen hsaltLen keyC keyD c d k Control
    machine)
  have hpsNeg := hPS.negligible psW
    (isOraclePPT_saltedPSDistinguisherWord sys saltLen psBound hsaltLen hpsBoundPoly
      keyC keyD c d k Control machine)
  have hboundAll (n : ℕ) :
      Game.succProbability (ROMSignature.wordEufCmaGame (encBitString (sys.targetLen n))
        (wordSaltedScheme sys saltLen n) (program n)) ≤
      ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
        Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) +
      Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
        (ProbComp.eval (wordPsGameSim sys psW n)) +
      ((budget n * (dyadicSize (budget n) - 1) + (budget n).choose 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ saltLen n := by
    obtain ⟨hcb, hgame⟩ :=
      hsaved n (BitString (sys.targetLen n)) (encBitString (sys.targetLen n))
        (wordSaltedScheme sys saltLen n) rfl
    obtain ⟨hboundInv, hboundSample, hforgeOracle, hforgeProb⟩ := hbound_spec n
    rw [hgame, eufCmaGame_wordSaltedScheme_eq_worldGame sys saltLen n (bound n) hboundInv
      (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
      (BitString.sampleList (budget n)) (BitString.eval_sampleList (budget n)).symm hforgeProb]
    have hle := saltedRomWorldEufCma_succProbability_le (toBoundedTyped sys n (bound n))
      (wordSaltedProbForgerToTyped sys saltLen n (bound n)
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (budget n)))
      (wordSaltedProbForgerToTyped_callBounded sys saltLen n (bound n)
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (budget n)) hcb)
    have hinvEq := eval_wordTargetGame_saltedInverterWord_eq sys saltLen n (bound n) hboundSample
      keyC keyD c d k Control machine hforgeOracle
    obtain ⟨hpsRealEq, hpsSimEq⟩ := eval_wordPsGame_eq_of_typed sys _ n (bound n) psBound
      (hpsReal n) (hpsSim n) hboundInv hboundSample _ fun pk sk hkeys =>
        eval_saltedPSDistinguisher_of_oracle sys saltLen psBound n (bound n) keyC keyD c d k
          Control machine hforgeOracle pk ⟨sk, hkeys⟩
    dsimp only [budget, Experiment.succProbability, Experiment.advantage] at hle ⊢
    rw [← hinvEq, ← hpsRealEq, ← hpsSimEq] at hle
    have hcard : (Fintype.card (BitString (saltLen n)) : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ ^ saltLen n := by
      simp [Fintype.card_bool, inv_pow]
    have hdyad_sub :
        ((dyadicSize (budget n) - 1 : ℕ) : ℝ≥0) + 1 = (dyadicSize (budget n) : ℝ≥0) := by
      exact_mod_cast Nat.sub_add_cancel (dyadicSize_pos (budget n))
    simpa only [budget, hcard, hdyad_sub] using hle
  negligible using hboundAll

end Cslib.Crypto.UOV.HashAndSign
