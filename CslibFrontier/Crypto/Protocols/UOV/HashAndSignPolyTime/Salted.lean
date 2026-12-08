/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms
-- Reads internal `Basic.lean` bounded-word, cache-splitting, and inversion-table lemmas.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Reads private `SaltedPrograms.lean` handlers and typed-forger adapters (`saltedBadHandler`,
-- `wordSaltedDecodeSig`, `wordSaltedProbForgerToTyped`,
-- `wordSaltedProbForgerToTyped_callBounded`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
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

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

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
    have htl := ih (fun e he => hlen e (List.mem_cons_of_mem _ he))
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
  rw [splitSaltedCacheWith, ← list_lookup_instBEqOfDecidableEq]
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
  cases hq : cW.lookup (encProd encBits encBits (m, encBitString sLen r)) with
  | some y =>
    rw [ROMSignature.run_oracle_of_lookup_eq_some (by rw [list_lookup_instBEq_eq_dec]; exact hq),
      ROMSignature.run_oracle_of_lookup_eq_some
        (by rw [list_lookup_instBEqOfDecidableEq]; exact hlu.trans hq),
      PMF.pure_map, PMF.pure_map]
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none (by rw [list_lookup_instBEq_eq_dec]; exact hq),
      ROMSignature.run_oracle_of_lookup_eq_none
        (by rw [list_lookup_instBEqOfDecidableEq]; exact hlu.trans hq)]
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
  cases hq : cW.lookup w with
  | some y =>
    rw [hlu, hq,
      ROMSignature.run_oracle_of_lookup_eq_some (by rw [list_lookup_instBEq_eq_dec]; exact hq),
      PMF.pure_map]
  | none =>
    rw [hlu, hq,
      ROMSignature.run_oracle_of_lookup_eq_none (by rw [list_lookup_instBEq_eq_dec]; exact hq)]
    simp only [pmf_norm, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [splitSaltedCacheWith_cons_none sLen id hw, id_eq]

private theorem runWith_saltedBad_wordQuery_false
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)
    {State : Type}
    (midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT State PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q))
    (m : List Bool) (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    (ProbOracleComp.runWith midR
      ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
        (ROMSignature.wordQuery (encBitString (sys.targetLen n)) false m)).run badCache)
      st).map (fun ((a, b), c) => (a, c, b)) =
    (midR (.inl m) st).map fun (rx, st') =>
      (encProd encBits (encSilentOption encBits)
        (encBitString (saltLen n) rx.1, rx.2.map Subtype.val), (st', badCache)) := by
  simp only [ROMSignature.wordQuery, OracleComp.interpret_query, saltedBadHandler, StateT.run,
    runWith_norm, pmf_norm, ← PMF.bind_pure_comp]

private theorem runWith_saltedBad_wordQuery_true_some
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)
    {State : Type}
    (midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT State PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q))
    {w : List Bool} {mr : List Bool × BitString (saltLen n)}
    (hq : parseSaltedQuery? (saltLen n) w = some mr)
    (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    (ProbOracleComp.runWith midR
      ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
        (ROMSignature.wordQuery (encBitString (sys.targetLen n)) true w)).run badCache)
      st).map (fun ((a, b), c) => (a, c, b)) =
    (midR (.inr mr) st).map fun (y, st') =>
      (encBitString (sys.targetLen n) y, (st', badCache)) := by
  simp only [ROMSignature.wordQuery, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map]
  dsimp only [StateT.run]
  simp only [saltedBadHandler, hq, runWith_norm, pmf_norm, ← PMF.bind_pure_comp]

private theorem runWith_saltedBad_wordQuery_true_none
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)
    {State : Type}
    (midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT State PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q))
    {w : List Bool} (hq : parseSaltedQuery? (saltLen n) w = none)
    (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    (ProbOracleComp.runWith midR
      ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
        (ROMSignature.wordQuery (encBitString (sys.targetLen n)) true w)).run badCache)
      st).map (fun ((a, b), c) => (a, c, b)) =
    match badCache.lookup w with
    | some y => PMF.pure (encBitString (sys.targetLen n) y, (st, badCache))
    | none => (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
        (encBitString (sys.targetLen n) y, (st, (w, y) :: badCache)) := by
  simp only [ROMSignature.wordQuery, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map]
  dsimp only [StateT.run]
  simp only [saltedBadHandler, hq]
  cases badCache.lookup w with
  | some y => simp only [runWith_norm, pmf_norm]
  | none =>
    simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform, ← PMF.bind_pure_comp]

private theorem saltedBad_wordQuery_true_step
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ) {Aux : Type}
    (midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × Aux) PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q))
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
      (ProbOracleComp.runWith midR
        ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) true w)).run
            (rep (cacheW, aux)).2)
        (rep (cacheW, aux)).1).map fun ((a, b), c) => (a, c, b) := by
  intro rep
  cases hq : parseSaltedQuery? (saltLen n) w with
  | some mr =>
    have hlu := lookup_splitSaltedBitCache_of_parse (saltLen n) (sys.targetLen n) cacheW hinv hq
    rw [runWith_saltedBad_wordQuery_true_some sys saltLen n bound midR hq]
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
    rw [runWith_saltedBad_wordQuery_true_none sys saltLen n bound midR hq]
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
  simp only [ROMSignature.eval_world_worldRealize, liftForger,
    wordSaltedProbForgerToTyped, ROMSignature.runLoggedForger, eufCmaAccept,
    PMF.monad_bind_eq_bind]
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    PMF.bind_map, PMF.bind_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample,
    PMF.bind_map, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let innerL : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl (wordSaltedScheme sys saltLen n) sk)
        ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let typedScheme :=
    saltedScheme (M := List Bool) (toBoundedTyped sys n bound) (BitString (saltLen n))
  let badHandler := saltedBadHandler sys saltLen n bound
  let midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT
        (List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
          List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl typedScheme sk)
        ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let innerR : (q : List Bool ⊕ List Bool) →
      StateT
        ((List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
          List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) ×
          List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith midR (badHandler q s.2) s.1).map fun ((a, b), c) => (a, c, b)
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
    intro q ⟨pairsW, cW⟩
    cases q with
    | inl m =>
      have hlogL :
          ((ROMSignature.logSigning (M := List Bool) (Query := List Bool) (Sig := List Bool)
              (Digest := BitString (sys.targetLen n)) (Sum.inl m)).run pairsW) = do
            let sig ← ProbOracleComp.query (.inl m)
            return (sig, (m, sig) :: pairsW) := rfl
      have hlogR :
          ((ROMSignature.logSigning (M := List Bool)
              (Query := List Bool × BitString (saltLen n))
              (Sig := BitString (saltLen n) × Option (BoundedWord bound))
              (Digest := BitString (sys.targetLen n)) (Sum.inl m)).run
              (repState (pairsW, cW)).1.1) = do
            let sig ← ProbOracleComp.query (.inl m)
            return (sig, (m, sig) :: (repState (pairsW, cW)).1.1) := rfl
      dsimp only [innerL, innerR, badHandler, saltedBadHandler, midR, typedScheme]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hlogL, hlogR]
      simp only [ROMSignature.forgerWorldImpl, wordSaltedScheme, saltedScheme,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_pure, runWith_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun fT _ => ?_
      dsimp only [Function.comp_def]
      have hor := congrArg (PMF.map fun (y, sp) =>
          let sigW := encProd encBits (encSilentOption encBits)
            (encBitString (saltLen n) r, (fT y).map Subtype.val)
          (sigW, (((m, (r, fT y)) :: (repState (pairsW, cW)).1.1, sp.1), sp.2)))
        (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW m r)
      simp only [pmf_norm] at hor
      refine (PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_).trans hor
      simp only [Function.comp_def, repState, List.map_cons, decodeSaltedSig_encProd,
        clipPreimageWord_map_val_self]
    | inr w =>
      have hinrL :
          innerL (Sum.inr w) (pairsW, cW) =
            ((ROMSignature.oracle (BitString (sys.targetLen n)) w).run cW).map
              fun (y, cW') => (y, (pairsW, cW')) := by
        simp only [innerL, ROMSignature.forgerWorldImpl, ROMSignature.logSigning, StateT.run,
          runWith_norm, pmf_norm]
        rfl
      rw [hinrL]
      cases hq : parseSaltedQuery? (saltLen n) w with
      | some mr =>
        have hw := (parseSaltedQuery?_eq_some_iff (saltLen n) w mr.1 mr.2).mp hq
        have hor := congrArg (PMF.map fun (y, sp) =>
            (y, (((repState (pairsW, cW)).1.1, sp.1), sp.2)))
          (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW mr.1 mr.2)
        rw [← hw] at hor
        simp only [innerR, badHandler, saltedBadHandler, midR, ROMSignature.forgerWorldImpl,
          ROMSignature.logSigning, hq, OracleComp.sumHandler, StateT.run, runWith_norm, pmf_norm,
          ← PMF.bind_pure_comp] at hor ⊢
        exact hor
      | none =>
        have hor := congrArg (PMF.map fun (y, sp) =>
            (y, (((repState (pairsW, cW)).1.1, sp.1), sp.2)))
          (run_oracle_splitSaltedCache_bad (saltLen n) (sys.targetLen n) cW hq)
        simp only [innerR, badHandler, saltedBadHandler, hq, repState]
        cases hlook : (splitSaltedCacheWith (saltLen n) id cW).2.lookup w with
        | some y =>
          rw [hlook] at hor
          rw [PMF.map_comp]
          simpa only [PMF.map_comp, runWith_norm, pmf_norm, Function.comp_def, repState] using hor
        | none =>
          rw [hlook, PMF.map_comp, PMF.map_comp] at hor
          rw [PMF.map_comp]
          simpa only [runWith_norm, pmf_norm, ProbComp.eval_uniform, ← PMF.bind_pure_comp,
            Function.comp_def, repState] using hor
  have hrun := oracleRunWith_map_state_of_invariant innerL innerR repState (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q s _ => hstep q s) (A.forge pk coins) ([], []) trivial
  have hrep0 : repState ([], []) = (([], []), []) := rfl
  have hinnerR : innerR = fun q st =>
      (ProbOracleComp.runWith midR ((badHandler q).run st.2) st.1).map
        fun ((a, b), c) => (a, c, b) := rfl
  rw [hinnerR] at hrun
  rw [oracleRunWith_liftOracleForger,
    runWith_run_interpret_post_map (mid := midR) (adapt := badHandler),
    ← hrep0, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msig, pairsW, cW⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound ⟨pk, sk⟩ coins _ innerL ([], []) (pairsW, cW) msig hkeys hcoinsSup hsup)
  have hpairs :
      ((repState (pairsW, cW)).1.1.map Prod.fst) = pairsW.map Prod.fst := by
    simp [repState, List.map_map, Function.comp_def]
  simp only [wordSaltedScheme, saltedScheme, wordSaltedDecodeSig,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, Function.comp_def, repState, hpairs]
  have hor := congrArg (PMF.map fun (y, _) =>
      sys.wordCheck n pk (encBitString (sys.targetLen n) y)
        (decodeSaltedSig (saltLen n) msig.2).2 &&
      !(pairsW.map Prod.fst).contains msig.1)
    (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW msig.1
      (decodeSaltedSig (saltLen n) msig.2).1)
  rw [PMF.map_comp, PMF.map_comp] at hor
  simpa only [← PMF.bind_pure_comp, Function.comp_def, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, toBoundedTyped_check_eq, hclip, list_contains_instBEq_eq_dec] using hor

private theorem eval_saltedPSDistinguisher_of_oracle
    (sys : WordTrapdoorPreimageSystem) (saltLen psBound : ℕ → ℕ) (n bound : ℕ)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : ∀ (pk coins : List Bool) (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : List Bool × List Bool),
      (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
      coins.length = savedCoinBudget c d keyC keyD n →
      (res, s') ∈ (OracleComp.runWith oracle
        (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
          c d keyC keyD (n, pk, coins)) s).support →
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound)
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
  unfold saltedPSDistinguisherWord saltedPSDistinguisher wordSaltedProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret]
  simp_rw [← ProbOracleComp.eval_run_eq_evalWith]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen : coins.length = savedCoinBudget c d keyC keyD n :=
    support_sampleList_length hcoinsSup
  let stepL : (q : Bool × List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool)) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        ((wordSaltedPSHandler sys.targetLen saltLen psBound (n, pk) q st).run (fun _ => O_w))
  let midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
          List (List Bool))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)) q) :=
    fun q st =>
      ProbComp.eval (((saltedPSHandler (M := List Bool) (Salt := BitString (saltLen n))
        (Target := BitString (sys.targetLen n)) (Preimage := BoundedWord bound) q).run st).run O_t)
  let stepR : (q : Bool × List Bool) →
      StateT ((List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
          List (List Bool)) × List (List Bool × BitString (sys.targetLen n))) PMF (List Bool) :=
    fun req st =>
      (ProbOracleComp.runWith midR
        ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)).run st.2)
        st.1).map fun ((a, b), c) => (a, c, b)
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
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact support_sampleList_length ‹_›
        · exact hinv e he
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
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · simp [encBitString_apply]
      · exact hinv e he
  have hstep :
      ∀ q s, InvPS s → (stepL q s).map (fun (a, s') => (a, repPS s')) = stepR q (repPS s) := by
    intro q ⟨cacheW, signedW⟩ hinv
    cases hop : q.1 with
    | false =>
      dsimp only [stepR]
      rw [hop, runWith_saltedBad_wordQuery_false]
      simp only [stepL, wordSaltedPSHandler, hop, Bool.false_eq_true, ↓reduceIte,
        midR, StateT.run, saltedPSHandler,
        ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm]
      refine bind_sampleList_congr _ _ fun r => ?_
      simp only [← encBitString_apply]
      rw [eval_bind_take_decodeWordPSReplyList hO_bound hO_eq (k := fun yx =>
        PMF.pure (encProd encBits (encSilentOption encBits) (encBitString (saltLen n) r, yx.2),
          repPS ((encProd encBits encBits (q.2, encBitString (saltLen n) r), yx.1) :: cacheW,
            q.2 :: signedW)))]
      refine PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
      dsimp only [repPS]
      rw [splitSaltedCacheWith_cons_some _ _ (parseSaltedQuery?_encProd (saltLen n) q.2 r)]
      simp [encBitString_apply, BitString.ofList_ofFn]
    | true =>
      have hStepL_none : cacheW.lookup q.2 = none →
          stepL q (cacheW, signedW) =
            (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
              (encBitString (sys.targetLen n) y,
                ((q.2, encBitString (sys.targetLen n) y) :: cacheW, signedW)) := by
        intro hlookW
        simp only [stepL, wordSaltedPSHandler, hop, ↓reduceIte, hlookW, Option.isSome_none,
          Bool.false_eq_true, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
          BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
        rfl
      simpa only [stepR, repPS, hop] using
        saltedBad_wordQuery_true_step sys saltLen n bound midR (stepL q) cacheW signedW q.2 hinv
          (fun y hlookW => by
            simp only [stepL, wordSaltedPSHandler, hop, ↓reduceIte, hlookW, Option.isSome_some,
              Option.getD_some, ProbOracleComp.run_pure, ProbComp.eval_pure])
          (fun mr y hlook => by
            simp only [midR, StateT.run, saltedPSHandler, list_lookup_instBEqOfDecidableEq, hlook,
              ProbOracleComp.run_pure, ProbComp.eval_pure])
          (fun _ hlookW => hStepL_none hlookW)
          (fun mr hq hlookW hlook => by
            rw [hStepL_none hlookW]
            simp only [midR, StateT.run, saltedPSHandler, list_lookup_instBEqOfDecidableEq, hlook,
              ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm]
            refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
            simp only [Function.comp_def, splitSaltedCacheWith_cons_some _ _ hq, encBitString_apply,
              BitString.ofList_ofFn])
  have hrun := oracleRunWith_map_state_of_invariant stepL stepR repPS InvPS hinvL hstep
    (progW coins) ([], []) (by simp [InvPS])
  have hrep0 : repPS ([], []) = (([], []), []) := rfl
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret, ROMSignature.runWith_savedWordReplay]
  simp only [← ProbOracleComp.eval_run_eq_evalWith]
  rw [ROMSignature.savedWordReplay_eq_interpret (query := ROMSignature.wordQuery _),
    OracleComp.interpret_interpret, runWith_run_interpret_post_map, ← hrep0, ← hrun,
    PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheW, signedW⟩ hsup => ?_
  have hinv' : InvPS (cacheW, signedW) :=
    oracleRunWith_invariant stepL InvPS hinvL (progW coins) ([], []) (by simp [InvPS])
      res (cacheW, signedW) hsup
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ stepL ([], []) (cacheW, signedW) res hpk hcoinsLen hsup)
  have hr_enc :
      encBitString (saltLen n) (decodeSaltedSig (saltLen n) res.2).1 =
        (parseSaltedSigWord (saltLen n) res.2).1 := by
    rw [decodeSaltedSig_eq_parse, encBitString_apply,
      BitString.ofFn_ofList (parseSaltedSigWord_length (saltLen n) res.2)]
  have hlu := lookup_splitSaltedBitCache_good (saltLen n) (sys.targetLen n) cacheW hinv'
    res.1 (decodeSaltedSig (saltLen n) res.2).1
  rw [hr_enc] at hlu
  dsimp only [repPS, wordSaltedDecodeSig, SaltedPSReplayOut.msg, SaltedPSReplayOut.sig,
    SaltedPSReplayOut.cache, SaltedPSReplayOut.signed]
  cases hlook :
      (splitSaltedCacheWith (saltLen n) (BitString.ofList (sys.targetLen n)) cacheW).1.lookup
        (res.1, (decodeSaltedSig (saltLen n) res.2).1) with
  | some y =>
    have hlookW :
        cacheW.lookup (encProd encBits encBits (res.1, (parseSaltedSigWord (saltLen n) res.2).1)) =
          some (encBitString (sys.targetLen n) y) := by rw [← hlu, hlook, Option.map_some]
    simp only [list_lookup_instBEqOfDecidableEq, list_contains_instBEq_eq_dec, hlook, hlookW,
      Option.isSome_some, ↓reduceIte, Option.getD_some, ProbOracleComp.run_bind,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      toBoundedTyped_check_eq, parseSaltedSigWord_snd_eq_decode, hclip]
  | none =>
    have hlookW :
        cacheW.lookup (encProd encBits encBits (res.1, (parseSaltedSigWord (saltLen n) res.2).1)) =
          none := by rw [← hlu, hlook, Option.map_none]
    simp only [list_lookup_instBEqOfDecidableEq, hlook, hlookW, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    refine bind_sampleList_congr _ _ fun y => ?_
    simp only [list_contains_instBEq_eq_dec, toBoundedTyped_check_eq,
      parseSaltedSigWord_snd_eq_decode, hclip, ← encBitString_apply]

private theorem eval_wordTargetGame_saltedInverterWord_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : ∀ (pk coins : List Bool) (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : List Bool × List Bool),
      (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
      coins.length = savedCoinBudget c d keyC keyD n →
      (res, s') ∈ (OracleComp.runWith oracle
        (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
          c d keyC keyD (n, pk, coins)) s).support →
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound) :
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
  let progW := fun pk coins =>
    ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)
  simp only [wordTargetGame, Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
    saltedInverterWord, saltedInverter, ProbComp.eval_bind, ProbComp.eval_pure]
  change ((ProbComp.eval (sys.keyGen n)).bind _) = ((ProbComp.eval (sys.keyGen n)).bind _)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [ProbComp.eval_uniform, ProbComp.eval_unifFin, PMF.bind_bind]
  refine bind_sampleList_congr _ _ fun yStar => ?_
  simp only [← encBitString_apply]
  rw [bind_sampleDyadicIndex_eq]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  rw [ProbOracleComp.eval_runState]
  unfold wordSaltedProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen : coins.length = savedCoinBudget c d keyC keyD n :=
    support_sampleList_length hcoinsSup
  let stepL : (q : Bool × List Bool) →
      StateT (List (List Bool × List Bool) × ℕ) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordSaltedInvHandler sys saltLen ((n, pk), encBitString (sys.targetLen n) yStar, jStar.val)
          q st)
  let midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ)
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)) q) :=
    fun q st =>
      ProbComp.eval (saltedInvHandler (M := List Bool) (Salt := BitString (saltLen n))
        (toBoundedTyped sys n bound) pk jStar.val yStar q st)
  let stepR : (q : Bool × List Bool) →
      StateT ((List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ) ×
          List (List Bool × BitString (sys.targetLen n))) PMF (List Bool) :=
    fun req st =>
      (ProbOracleComp.runWith midR
        ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)).run st.2)
        st.1).map fun ((a, b), c) => (a, c, b)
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
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact sys.eval_length n pk ‹_›
      · exact hinv e he
    | true =>
      cases hlu : cacheW.lookup q.2
      · by_cases hv : isValidSaltedQuery (saltLen n) q.2 = true
        · by_cases hj : hCount = jStar.val
          · supp_cases ha [stepL, wordSaltedInvHandler, hop, hlu, hv, hj, Option.isSome_none,
              Bool.false_eq_true]
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · simp [encBitString_apply]
            · exact hinv e he
          · supp_cases ha [stepL, wordSaltedInvHandler, hop, hlu, hv, hj, Option.isSome_none,
              Bool.false_eq_true]
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact support_sampleList_length ‹_›
            · exact hinv e he
        · supp_cases ha [stepL, wordSaltedInvHandler, hop, hlu, hv, Option.isSome_none,
            Bool.false_eq_true]
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact support_sampleList_length ‹_›
          · exact hinv e he
      · supp_cases ha [stepL, wordSaltedInvHandler, hop, hlu, Option.isSome_some]
        exact hinv
  have hstep :
      ∀ q s, InvInv s → (stepL q s).map (fun (a, s') => (a, repInv s')) = stepR q (repInv s) := by
    intro q ⟨cacheW, hCount⟩ hinv
    cases hop : q.1 with
    | false =>
      have hsmp := wordSampleSimPair_eq_map sys n bound
        (fun s hs => hboundSample (pk, sk) hkeys s hs)
      simp only [stepL, stepR, wordSaltedInvHandler, hop, Bool.false_eq_true, ↓reduceIte,
        runWith_saltedBad_wordQuery_false, midR, saltedInvHandler, ProbComp.eval_bind,
        ProbComp.eval_pure, ProbComp.eval_uniform, pmf_norm, hsmp]
      refine bind_sampleList_congr _ _ fun r => ?_
      simp only [← encBitString_apply]
      refine PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
      dsimp only [repInv]
      rw [splitSaltedCacheWith_cons_some _ _ (parseSaltedQuery?_encProd (saltLen n) q.2 r)]
      simp [encBitString_apply, BitString.ofList_ofFn]
    | true =>
      simpa only [stepR, repInv, hop] using
        saltedBad_wordQuery_true_step sys saltLen n bound midR (stepL q) cacheW hCount q.2 hinv
          (fun y hlookW => by
            simp only [stepL, wordSaltedInvHandler, hop, ↓reduceIte, hlookW, Option.isSome_some,
              Option.getD_some, ProbComp.eval_pure])
          (fun mr y hlook => by
            simp only [midR, saltedInvHandler, list_lookup_instBEqOfDecidableEq, hlook,
              ProbComp.eval_pure])
          (fun hq hlookW => by
            have hv : isValidSaltedQuery (saltLen n) q.2 = false := by
              rw [← parseSaltedQuery?_isSome_eq, hq, Option.isSome_none]
            simp only [stepL, wordSaltedInvHandler, hop, ↓reduceIte, hlookW, Option.isSome_none,
              Bool.false_eq_true, hv, ProbComp.eval_bind, ProbComp.eval_pure,
              BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
            rfl)
          (fun mr hq hlookW hlook => by
            have hv : isValidSaltedQuery (saltLen n) q.2 = true := by
              rw [← parseSaltedQuery?_isSome_eq, hq, Option.isSome_some]
            by_cases hj : hCount = jStar.val
            · simp only [stepL, wordSaltedInvHandler, midR, saltedInvHandler, hop, hlookW, hlook,
                hv, hj, list_lookup_instBEqOfDecidableEq, Option.isSome_none, Bool.false_eq_true,
                ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
              rw [splitSaltedCacheWith_cons_some _ _ hq]
              simp [encBitString_apply, BitString.ofList_ofFn]
            · simp only [stepL, wordSaltedInvHandler, midR, saltedInvHandler, hop, hlookW, hlook,
                hv, hj, list_lookup_instBEqOfDecidableEq, Option.isSome_none, Bool.false_eq_true,
                ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
                BitString.eval_sampleList, BitString.uniformList, pmf_norm]
              refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
              rw [splitSaltedCacheWith_cons_some _ _ hq]
              simp [encBitString_apply, BitString.ofList_ofFn])
  have hrun := oracleRunWith_map_state_of_invariant stepL stepR repInv InvInv hinvL hstep
    (progW pk coins) ([], 0) (by simp [InvInv])
  have hrep0 : repInv ([], 0) = (([], 0), []) := rfl
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay,
    ROMSignature.savedWordReplay_eq_interpret (query := ROMSignature.wordQuery _),
    OracleComp.interpret_interpret, runWith_run_interpret_post_map, ← hrep0, ← hrun,
    PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, st⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ stepL ([], 0) st res ⟨sk, hkeys⟩ hcoinsLen hsup)
  simp only [wordSaltedDecodeSig, PMF.pure_bind, toBoundedTyped_check_eq,
    parseSaltedSigWord_snd_eq_decode, hclip]

private theorem eval_wordPsGame_saltedPSDistinguisherWord_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen psBound : ℕ → ℕ) (n bound : ℕ)
    (hpsReal : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ p ∈ (ProbComp.eval (sys.wordSampleRealPair n keys.2)).support,
        (encProd encBits (encSilentOption encBits) p).length ≤ psBound n)
    (hpsSim : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ p ∈ (ProbComp.eval (sys.wordSampleSimPair n keys.1)).support,
        (encProd encBits (encSilentOption encBits) p).length ≤ psBound n)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeOracle : ∀ (pk coins : List Bool) (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : List Bool × List Bool),
      (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
      coins.length = savedCoinBudget c d keyC keyD n →
      (res, s') ∈ (OracleComp.runWith oracle
        (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
          c d keyC keyD (n, pk, coins)) s).support →
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound) :
    ∀ b : Bool,
      (if b then ProbComp.eval (wordPsGameSim sys
          (saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine) n)
        else ProbComp.eval (wordPsGameReal sys
          (saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine) n)) =
      (if b then ProbComp.eval (psExperimentSim (toBoundedTyped sys n bound)
          (saltedPSDistinguisher (toBoundedTyped sys n bound) (BitString (saltLen n))
            (wordSaltedProbForgerToTyped sys saltLen n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))
        else ProbComp.eval (psExperimentReal (toBoundedTyped sys n bound)
          (saltedPSDistinguisher (toBoundedTyped sys n bound) (BitString (saltLen n))
            (wordSaltedProbForgerToTyped sys saltLen n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))) :=
  eval_wordPsGame_eq_of_typed sys _ n bound psBound hpsReal hpsSim hboundInv hboundSample _
    fun pk sk hkeys => eval_saltedPSDistinguisher_of_oracle sys saltLen psBound n bound
      keyC keyD c d k Control machine hforgeOracle pk ⟨sk, hkeys⟩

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
  obtain ⟨keyBound, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, hreplay, hsaved⟩ :=
    ROMSignature.exists_eufCmaGame_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine hreplay
    (fun n w => (decodeSaltedSig (saltLen n) w).2)
    (fun n w x hx => decodeSaltedSig_snd_length_le (saltLen n) w hx)
  let budget : ℕ → ℕ := savedCoinBudget c d keyC keyD
  let invW : WordPreimageInverter :=
    saltedInverterWord sys saltLen keyC keyD c d k Control machine
  let psW : WordPSDistinguisher :=
    saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine
  have hinvW_ppt : invW.IsPPT :=
    isPPT_saltedInverterWord sys saltLen hsaltLen keyC keyD c d k Control machine
  have hpsW_ppt : IsOraclePPT encBool psW :=
    isOraclePPT_saltedPSDistinguisherWord sys saltLen psBound hsaltLen hpsBoundPoly
      keyC keyD c d k Control machine
  have hinvNeg :
      Negligible fun n => Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) :=
    hInv invW hinvW_ppt
  have hpsNeg : Negligible fun n =>
      Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
        (ProbComp.eval (wordPsGameSim sys psW n)) :=
    hPS.negligible psW hpsW_ppt
  have hbudgetPoly : ComputableInPolyTime budget encUnary encUnary := by
    unfold budget savedCoinBudget
    fun_prop
  have hdyadPoly : ComputableInPolyTime (fun n => dyadicSize (budget n)) encUnary encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp hbudgetPoly
  have hslackPoly :
      ComputableInPolyTime
        (fun n => budget n * (dyadicSize (budget n) - 1) + budget n * budget n)
        encUnary encUnary := by
    fun_prop
  have htermInv :
      Negligible fun n =>
        ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
          Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) := by
    negligible using fun n =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_refl _)) bot_le
  have htermSalt :
      Negligible fun n =>
        ((budget n * (dyadicSize (budget n) - 1) + (budget n).choose 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ saltLen n := by
    have hchoose : ∀ m : ℕ, m.choose 2 ≤ m * m := fun m => by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
    negligible using fun n =>
      mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.add_le_add_left (hchoose (budget n)) _)) bot_le
  have hboundAll :
      ∀ n,
        Game.succProbability (ROMSignature.wordEufCmaGame (encBitString (sys.targetLen n))
          (wordSaltedScheme sys saltLen n) (program n)) ≤
        ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
          Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) +
        Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
          (ProbComp.eval (wordPsGameSim sys psW n)) +
        ((budget n * (dyadicSize (budget n) - 1) + (budget n).choose 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ saltLen n := by
    intro n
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
    have hpsEq := eval_wordPsGame_saltedPSDistinguisherWord_eq sys saltLen psBound n (bound n)
      (hpsReal n) (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine
      hforgeOracle
    have hpsRealEq := hpsEq false
    have hpsSimEq := hpsEq true
    simp only [Bool.false_eq_true, ↓reduceIte] at hpsRealEq hpsSimEq
    dsimp only [budget]
    dsimp only [Experiment.succProbability, Experiment.advantage] at hle
    rw [← hinvEq, ← hpsRealEq, ← hpsSimEq] at hle
    have hcard : (Fintype.card (BitString (saltLen n)) : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ ^ saltLen n := by
      simp [Fintype.card_bool, inv_pow]
    have hdyad_sub :
        ((dyadicSize (budget n) - 1 : ℕ) : ℝ≥0) + 1 = (dyadicSize (budget n) : ℝ≥0) := by
      exact_mod_cast Nat.sub_add_cancel (dyadicSize_pos (budget n))
    simpa only [budget, hcard, hdyad_sub] using hle
  negligible using hboundAll

end Cslib.Crypto.UOV.HashAndSign
