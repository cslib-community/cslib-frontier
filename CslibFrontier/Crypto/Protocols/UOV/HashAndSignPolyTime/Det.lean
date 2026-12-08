/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.DetPrograms
-- Reads internal `Basic.lean` bounded-word, inversion-table, and oracle-simulation helpers.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Reads private `DetPrograms.lean` handlers and typed-forger adapters (`detAdaptHandler`,
-- `wordDetDecodeSig`, `wordDetProbForgerToTyped`, `wordDetProbForgerToTyped_callBounded`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.DetPrograms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Asymptotic ROM EUF-CMA security for deterministic unsalted UOV hash-and-sign

Establishes exact `PMF` correspondence between `wordDetScheme` games/reductions and
their typed counterparts in `CslibFrontier/Crypto/Protocols/UOV/HashAndSign.lean`,
yielding `wordDetScheme_eufCma_of_wordPreimageSimulatable`. This promotes the finite
typed classical no-retry ROM reduction to the strict PPT word instance `wordDetScheme`
under novel `WordPreimageSimulatable` (`PS`) and `WordPreimageResistant` (cf.
`[KosugeXagawa2022]`, Figs. 3–4, Defs. 4 & 7, Thm. 1), while the typed query-bounded
theorems and idealized inversion-table `detScheme` in `HashAndSign.lean` retain their
original scope.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

/-- Typed `ForgerSpec` oracle with state `State` over bounded preimages. -/
private abbrev DetTypedOracle (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) (State : Type) :=
  (q : List Bool ⊕ List Bool) → StateT State PMF
    (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
      (BitString (sys.targetLen n)) q)

/-- Raw word request `req` answered by routing it through `detAdaptHandler` into `midR`. -/
private noncomputable def detAdaptStep (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    {State : Type} (midR : DetTypedOracle sys n bound State) (req : Bool × List Bool) :
    StateT State PMF (List Bool) :=
  ProbOracleComp.runWith midR
    (OracleComp.interpret (detAdaptHandler sys n bound)
      (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2))

private theorem detAdaptStep_of_true (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    {State : Type} (midR : DetTypedOracle sys n bound State) {req : Bool × List Bool}
    (hreq : req.1 = true) (st : State) :
    detAdaptStep sys n bound midR req st =
      (midR (.inr req.2) st).map fun (y, st') => (encBitString (sys.targetLen n) y, st') := by
  obtain ⟨_, w⟩ := req
  subst hreq
  simp only [detAdaptStep, ROMSignature.wordQuery, detAdaptHandler, OracleComp.interpret_map,
    OracleComp.interpret_query, runWith_norm]
  rfl

private theorem detAdaptStep_of_false (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    {State : Type} (midR : DetTypedOracle sys n bound State) {req : Bool × List Bool}
    (hreq : req.1 = false) (st : State) :
    detAdaptStep sys n bound midR req st =
      (midR (.inl req.2) st).map fun (x, st') =>
        (encSilentOption encBits (x.map Subtype.val), st') := by
  obtain ⟨_, m⟩ := req
  subst hreq
  simp only [detAdaptStep, ROMSignature.wordQuery, detAdaptHandler, OracleComp.interpret_query,
    runWith_norm, ← PMF.bind_pure_comp]
  rfl

/-- Every forged signature word of the saved-coin replay of `machine`, run against any stateful
oracle on an honest public key and a full-length coin tape, decodes to a preimage of length at most
`bound`. -/
private def DetForgeBound (sys : WordTrapdoorPreimageSystem) (n bound keyC keyD c d k : ℕ)
    (Control : Type) (machine : Turing.MultiTapePTM k Bool Control Bool) : Prop :=
  ∀ (pk coins : List Bool) (State : Type)
    (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
    (res : List Bool × List Bool),
    (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
    coins.length = savedCoinBudget c d keyC keyD n →
    (res, s') ∈ (OracleComp.runWith oracle
      (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
        c d keyC keyD (n, pk, coins)) s).support →
    ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound

/-- Peels the forger coins off the typed adapter of `savedCoinForger` and runs the raw-call replay
against `detAdaptStep`. -/
private theorem runWith_detAdapt_savedCoinForger_eq (sys : WordTrapdoorPreimageSystem)
    (n bound keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) (pk : List Bool) {State : Type}
    (midR : DetTypedOracle sys n bound State) (s : State) :
    ProbOracleComp.runWith midR
      (wordDetProbForgerToTyped sys n bound
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (savedCoinBudget c d keyC keyD n)) pk) s =
      (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).bind fun coins =>
        (OracleComp.runWith (detAdaptStep sys n bound midR)
          (ROMSignature.savedWordReplay machine
            (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
            c d keyC keyD (n, pk, coins)) s).map
          fun (res, st) => (wordDetDecodeSig bound res, st) := by
  unfold wordDetProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
  congr 1
  funext coins
  rw [Function.comp_apply, ProbOracleComp.runWith_bind,
    ROMSignature.savedWordReplay_eq_interpret (query := ROMSignature.wordQuery _),
    OracleComp.interpret_interpret, ProbOracleComp.runWith_interpret]
  simp only [ProbOracleComp.runWith_pure]
  rfl

private theorem eufCmaGame_wordDetScheme_eq_worldGame (sys : WordTrapdoorPreimageSystem)
    (n bound : ℕ) (hboundInv : sysInvBound sys n ≤ bound)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound) :
    ROMSignature.eufCmaGame (wordDetScheme sys n) A =
      ROMSignature.worldGame
        (detScheme (toBoundedTyped sys n bound))
        (wordDetProbForgerToTyped sys n bound A coinSampler) eufCmaAccept := by
  rw [eufCmaGame_eq_worldGame_liftForger (wordDetScheme sys n) A coinSampler hcoins]
  unfold ROMSignature.worldGame
  have hkg :
      (wordDetScheme sys n).keyGen =
        (ProbComp.eval (sys.keyGen n)).bind fun keys =>
          (wordInvTable sys n keys.2).map fun inv =>
            (keys.1, (keys.2, fun w => inv (BitString.ofList (sys.targetLen n) w))) := rfl
  have hkgT :
      (detScheme (M := List Bool) (toBoundedTyped sys n bound)).keyGen =
        (ProbComp.eval (toBoundedTyped sys n bound).keyGen).bind fun keys =>
          (PMF.pi fun y => ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)).bind
            fun invTable => PMF.pure (keys.1, keys.2, invTable) := rfl
  simp only [hkg, hkgT, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun tblT _ => ?_
  simp only [ROMSignature.eval_world_worldRealize, liftForger, wordDetProbForgerToTyped,
    ROMSignature.runLoggedForger, eufCmaAccept, PMF.monad_bind_eq_bind]
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    PMF.bind_map, PMF.bind_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample,
    PMF.bind_map, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let skW : WordDetSK :=
    (sk, fun w => (tblT (BitString.ofList (sys.targetLen n) w)).map Subtype.val)
  let typedScheme := detScheme (M := List Bool) (toBoundedTyped sys n bound)
  let innerL : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl (wordDetScheme sys n) skW)
        ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let midR : DetTypedOracle sys n bound (List (List Bool × Option (BoundedWord bound)) ×
      List (List Bool × BitString (sys.targetLen n))) :=
    fun q s =>
      (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl typedScheme (sk, tblT))
        ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let innerR : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × Option (BoundedWord bound)) ×
          List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s => ProbOracleComp.runWith midR (detAdaptHandler sys n bound q) s
  let repState :
      List (List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n)) →
        List (List Bool × Option (BoundedWord bound)) ×
          List (List Bool × BitString (sys.targetLen n)) :=
    fun (pairsW, cW) =>
      (pairsW.map fun (m, sigW) => (m, clipPreimageWord bound (decodePreimageWord sigW)), cW)
  have hstep :
      ∀ q s, (innerL q s).map (fun (a, s') => (a, repState s')) = innerR q (repState s) := by
    intro q ⟨pairsW, cW⟩
    cases q with
    | inl m =>
      dsimp only [innerL, innerR, detAdaptHandler, midR, typedScheme, ROMSignature.logSigning,
        StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      simp only [ROMSignature.forgerWorldImpl, OracleComp.sumHandler, wordDetScheme, detScheme, skW,
        OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
        StateT.run_bind, StateT.run_pure, runWith_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
      simp only [repState, List.map_cons, encBitString_apply, BitString.ofList_ofFn,
        decodePreimageWord_encOption, clipPreimageWord_map_val_self]
    | inr w =>
      simp only [innerL, innerR, detAdaptHandler, midR, ROMSignature.forgerWorldImpl,
        ROMSignature.logSigning, StateT.run, runWith_norm, pmf_norm]
      rfl
  have hrun := OracleComp.run_interpret_map_state innerL innerR repState hstep
    (A.forge pk coins) ([], [])
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  have hrep0 : repState ([], []) = ([], []) := rfl
  rw [oracleRunWith_liftOracleForger, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_interpret, ← hrep0, ← hrun, PMF.bind_map, PMF.bind_bind]
  simp only [ProbOracleComp.runWith_pure, Function.comp_def, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msig, pairsW, cW⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound (pk, sk) coins _ innerL ([], []) (pairsW, cW) msig hkeys hcoinsSup hsup)
  have hmap_fst :
      (pairsW.map fun x => (x.1, clipPreimageWord bound (decodePreimageWord x.2))).map Prod.fst =
        pairsW.map Prod.fst := by
    simp [List.map_map, Function.comp_def]
  simp only [wordDetScheme, detScheme, wordDetDecodeSig, repState,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
  simp only [toBoundedTyped_check_eq, hclip, hmap_fst, list_contains_instBEq_eq_dec]

private theorem eval_detPSDistinguisher_of_oracle
    (sys : WordTrapdoorPreimageSystem) (psBound : ℕ → ℕ) (n bound : ℕ)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : DetForgeBound sys n bound keyC keyD c d k Control machine)
    (pk : List Bool) (hpk : ∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encProd encBits (encSilentOption encBits)
          (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val))) :
    ProbComp.eval
        ((detPSDistinguisherWord sys psBound keyC keyD c d k Control machine n pk).run
          (fun _ => O_w)) =
      ProbComp.eval
        ((detPSDistinguisher (toBoundedTyped sys n bound)
          (wordDetProbForgerToTyped sys n bound
            (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n)
            (BitString.sampleList (savedCoinBudget c d keyC keyD n))) pk).run O_t) := by
  let midR : DetTypedOracle sys n bound
      (List (List Bool × (BitString (sys.targetLen n) × Option (BoundedWord bound))) ×
        List (List Bool)) :=
    fun q st =>
      ProbComp.eval (((detPSHandler (M := List Bool) (Target := BitString (sys.targetLen n))
        (Preimage := BoundedWord bound) q).run st).run O_t)
  let stepL : (q : Bool × List Bool) →
      StateT (List (List Bool × DetPSCacheEntry) × List (List Bool)) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval ((wordDetPSHandler sys.targetLen psBound (n, pk) q st).run (fun _ => O_w))
  let repEntry : BitString (sys.targetLen n) × Option (BoundedWord bound) → DetPSCacheEntry :=
    fun yx => (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)
  let repPS :
      List (List Bool × (BitString (sys.targetLen n) × Option (BoundedWord bound))) ×
        List (List Bool) → List (List Bool × DetPSCacheEntry) × List (List Bool) :=
    fun (cacheT, signed) => (cacheT.map fun e => (e.1, repEntry e.2), signed)
  have hstep : ∀ q st, (detAdaptStep sys n bound midR q st).map
      (fun (a, st') => (a, repPS st')) = stepL q (repPS st) := by
    intro ⟨b, w⟩ ⟨cacheT, signed⟩
    have hluW := List.lookup_map_snd cacheT repEntry w
    cases hlook : cacheT.lookup w with
    | some entry =>
      cases b <;>
        simp only [detAdaptStep_of_true, detAdaptStep_of_false, midR, stepL, StateT.run,
          detPSHandler, wordDetPSHandler, repPS, list_lookup_instBEq_eq_dec, hluW, hlook,
          Option.map_some, Option.isSome_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_map, repEntry]
    | none =>
      cases b <;>
        simp only [detAdaptStep_of_true, detAdaptStep_of_false, midR, stepL, StateT.run,
          detPSHandler, wordDetPSHandler, repPS, list_lookup_instBEq_eq_dec, hluW, hlook,
          Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
          pmf_norm]
      · rw [eval_bind_take_decodeWordPSReplyList hO_bound hO_eq (k := fun yx =>
          PMF.pure (encSilentOption encBits yx.2,
            (w, yx) :: cacheT.map fun x => (x.1, repEntry x.2), w :: signed))]
        rfl
      · rw [eval_bind_take_decodeWordPSReplyList hO_bound hO_eq (k := fun yx =>
          PMF.pure (yx.1, (w, yx) :: cacheT.map fun x => (x.1, repEntry x.2), signed))]
        rfl
  unfold detPSDistinguisherWord detPSDistinguisher
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret]
  simp_rw [← ProbOracleComp.eval_run_eq_evalWith]
  rw [runWith_detAdapt_savedCoinForger_eq, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hrun := OracleComp.run_interpret_map_state (detAdaptStep sys n bound midR) stepL repPS hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) ([], [])
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  have hrep0 : repPS ([], []) = ([], []) := rfl
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret, ROMSignature.runWith_savedWordReplay]
  simp only [← ProbOracleComp.eval_run_eq_evalWith, StateT.run]
  rw [← hrep0, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheT, signed⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], []) (cacheT, signed) res hpk
      (support_sampleList_length hcoinsSup) hsup)
  have hluW := List.lookup_map_snd cacheT repEntry res.1
  dsimp only [Function.comp_apply, repPS, wordDetDecodeSig, DetPSReplayOut.msg,
    DetPSReplayOut.sig, DetPSReplayOut.cache, DetPSReplayOut.signed] at hluW ⊢
  cases hlook : cacheT.lookup res.1 with
  | some entry =>
    simp only [list_lookup_instBEq_eq_dec, hluW, hlook, Option.map_some, Option.isSome_some,
      ↓reduceIte, Option.getD_some, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, toBoundedTyped_check_eq, hclip,
      list_contains_instBEq_eq_dec, repEntry]
  | none =>
    simp only [list_lookup_instBEq_eq_dec, hluW, hlook, Option.map_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    refine bind_sampleList_congr _ _ fun y => ?_
    simp only [list_contains_instBEq_eq_dec, toBoundedTyped_check_eq, hclip, ← encBitString_apply]

private theorem eval_detPSOneDistinguisher_of_oracle
    (sys : WordTrapdoorPreimageSystem) (psBound : ℕ → ℕ) (n bound : ℕ)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : DetForgeBound sys n bound keyC keyD c d k Control machine)
    (pk : List Bool) (sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encProd encBits (encSilentOption encBits)
          (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val))) :
    ProbComp.eval
        ((detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine n pk).run
          (fun _ => O_w)) =
      ProbComp.eval
        ((detPSOneDistinguisher (toBoundedTyped sys n bound)
          (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
          (wordDetProbForgerToTyped sys n bound
            (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n)
            (BitString.sampleList (savedCoinBudget c d keyC keyD n))) pk).run O_t) := by
  let budget := savedCoinBudget c d keyC keyD n
  let q_H := dyadicSize budget - 1
  have hbudget_lt : budget < q_H + 1 := by
    have := Nat.sub_add_cancel (dyadicSize_pos budget)
    have := lt_dyadicSize budget
    omega
  let progW := fun coins =>
    ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)
  unfold detPSOneDistinguisherWord detPSOneDistinguisher
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_bind,
    ProbComp.eval_map, hO_eq, PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun yxStar hyxStar => ?_
  have hyxW_len := hO_bound _ (by rw [hO_eq, PMF.mem_support_map_iff]; exact ⟨yxStar, hyxStar, rfl⟩)
  have hyStarBits_eq :
      (decodeWordPSReplyList (sys.targetLen n)
        (List.take (psBound n) (encProd encBits (encSilentOption encBits)
          (encBitString (sys.targetLen n) yxStar.1, yxStar.2.map Subtype.val)))).1 =
        encBitString (sys.targetLen n) yxStar.1 := by
    rw [List.take_of_length_le hyxW_len,
      decodeWordPSReplyList_encProd _ (by simp [encBitString_apply])]
  rw [hyStarBits_eq]
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_bind]
  change (ProbComp.eval (ProbComp.sampleDyadicIndex budget)).bind _ =
    (ProbComp.eval (ProbComp.uniform (Fin (q_H + 1)))).bind _
  rw [bind_sampleDyadicIndex_eq, ProbComp.eval_uniform]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_bind, ProbOracleComp.eval_runState,
    runWith_detAdapt_savedCoinForger_eq, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  have hcost_progW :
      OracleComp.IsCostBounded (fun q : Bool × List Bool => if q.1 then 1 else 0)
        (progW coins) budget :=
    (ROMSignature.isQueryBounded_savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      (fun _ _ => OracleComp.IsCostBounded.query _) c d keyC keyD n pk coins).of_le
      fun q => by cases q.1 <;> simp
  let stepL : (q : Bool × List Bool) → StateT DetPSOneState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval (wordDetPSOneSimHandler sys
        ((n, pk), (encBitString (sys.targetLen n) yxStar.1, jStar.val)) q st)
  let TypedCacheEntry :=
    BitString (sys.targetLen n) × Option (Option (BoundedWord bound)) × Option ℕ
  let TypedState := List (List Bool × TypedCacheEntry) × List (List Bool) × ℕ
  let midR : DetTypedOracle sys n bound TypedState :=
    fun q st =>
      ProbComp.eval (detPSOneSimHandler (toBoundedTyped sys n bound) pk jStar.val yxStar.1 q st)
  let repEntry : TypedCacheEntry → DetPSOneEntry :=
    fun (y, optX, idxOpt) =>
      let mJ := idxOpt.map fun idx => decide (Fin.ofNat (q_H + 1) idx = jStar)
      (encBitString (sys.targetLen n) y,
        match optX with | none => (false, (none, mJ)) | some x => (true, (x.map Subtype.val, mJ)))
  let repR : TypedState → DetPSOneState :=
    fun (cacheT, signedT, hCount) =>
      (cacheT.map fun (m, v) => (m, repEntry v), (signedT, hCount))
  let InvR : ℕ → TypedState → Prop := fun rem st => st.2.2 + rem ≤ budget
  have hpreserve :
      ∀ rem q st, InvR rem st → (if q.1 then 1 else 0) ≤ rem →
        ∀ a st', (a, st') ∈ (detAdaptStep sys n bound midR q st).support →
          InvR (rem - (if q.1 then 1 else 0)) st' := by
    intro rem ⟨b, w⟩ ⟨cacheT, signedT, hCount⟩ hinv hle a ⟨cacheT', signedT', hCount'⟩ ha
    dsimp only [InvR] at hinv ⊢
    cases b <;>
      simp only [detAdaptStep_of_true, detAdaptStep_of_false, midR, detPSOneSimHandler,
        ↓reduceIte, Bool.false_eq_true, Nat.sub_zero] at ha hle ⊢ <;>
      cases hlu : cacheT.lookup w with
      | some entry =>
        rcases entry with ⟨y, optX, idxOpt⟩
        cases optX <;> (supp_cases ha [list_lookup_instBEq_eq_dec, hlu]; omega)
      | none =>
        by_cases hj : hCount = jStar.val <;>
          (supp_cases ha [list_lookup_instBEq_eq_dec, hlu, hj]; omega)
  have hstep :
      ∀ rem q st, InvR rem st → (if q.1 then 1 else 0) ≤ rem →
        (detAdaptStep sys n bound midR q st).map (fun (a, st') => (a, repR st')) =
          stepL q (repR st) := by
    intro rem ⟨b, w⟩ ⟨cacheT, signedT, hCount⟩ hinv hle
    have hluW :
        (repR (cacheT, signedT, hCount)).cache.lookup w = (cacheT.lookup w).map repEntry :=
      by simpa [repR, DetPSOneState.cache] using List.lookup_map_snd cacheT repEntry w
    have hsmp := wordSampleSimPair_eq_map sys n bound
      (fun s hs => hboundSample (pk, sk) hkeys s hs)
    cases hlook : cacheT.lookup w with
    | some entry =>
      rcases entry with ⟨y, optX, idxOpt⟩
      rw [hlook, Option.map_some] at hluW
      cases b <;> cases optX <;>
        simp only [stepL, detAdaptStep_of_false, detAdaptStep_of_true, midR, detPSOneSimHandler,
          wordDetPSOneSimHandler, list_lookup_instBEq_eq_dec, hlook, hluW, Option.isSome_some,
          Option.getD_some, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
          repR, repEntry, DetPSOneState.signed, DetPSOneState.hCount, DetPSOneEntry.xOpt,
          DetPSOneEntry.yBits, Option.map_none]
    | none =>
      rw [hlook, Option.map_none] at hluW
      cases b
      · simp only [stepL, detAdaptStep_of_false, midR, detPSOneSimHandler, wordDetPSOneSimHandler,
          list_lookup_instBEq_eq_dec, hlook, hluW, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hsmp, DetPSOneState.signed,
          DetPSOneState.hCount, DetTargetCaller.n, DetTargetCaller.pk]
        rfl
      · simp only [↓reduceIte] at hle
        have hCount_lt : hCount < q_H + 1 := by dsimp only [InvR] at hinv; omega
        dsimp only [stepL, midR]
        rw [detAdaptStep_of_true _ _ _ _ rfl]
        dsimp only [detPSOneSimHandler, wordDetPSOneSimHandler, DetPSOneState.signed,
          DetPSOneState.hCount, DetTargetCaller.yStarWord, DetTargetCaller.n, DetTargetCaller.pk,
          DetTargetCaller.jVal]
        rw [list_lookup_instBEq_eq_dec, hlook, hluW]
        dsimp only [repR, DetPSOneState.cache]
        by_cases hj : hCount = jStar.val
        · simp only [hj, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_map]
          congr 1
          simp only [repEntry, List.map_cons, Option.map_some, Fin.ofNat_val_eq_self, decide_true]
        · simp only [hj, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hsmp]
          refine PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
          simp only [repEntry, List.map_cons, Option.map_some, Fin.ext_iff, Fin.val_ofNat,
            Nat.mod_eq_of_lt hCount_lt, hj, decide_false]
  have hrun := oracleRunWith_map_state_of_costBounded
    (fun q : Bool × List Bool => if q.1 then 1 else 0) (detAdaptStep sys n bound midR) stepL repR
    InvR hpreserve hstep (progW coins) budget ([], [], 0) hcost_progW (by simp [InvR])
  have hrep0 : repR ([], [], 0) = ([], ([], 0)) := rfl
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay,
    ← hrep0, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheT, signedT, hCount⟩ hsup => ?_
  have hCount_lt : hCount < q_H + 1 := by
    have hinv0 := oracleRunWith_invariant_of_costBounded
      (fun q : Bool × List Bool => if q.1 then 1 else 0) (detAdaptStep sys n bound midR) InvR
      (fun _ _ _ hr hi => by dsimp only [InvR] at hi ⊢; omega) hpreserve
      (progW coins) budget ([], [], 0) hcost_progW (by simp [InvR])
      res (cacheT, signedT, hCount) hsup
    dsimp only [InvR] at hinv0; omega
  have hbeq : (hCount == jStar.val) =
      decide (Fin.ofNat (dyadicSize (savedCoinBudget c d keyC keyD n) - 1 + 1) hCount = jStar) := by
    have hlt : hCount < dyadicSize (savedCoinBudget c d keyC keyD n) - 1 + 1 := hCount_lt
    by_cases h : hCount = jStar.val <;> simp [h, Fin.ext_iff, Nat.mod_eq_of_lt hlt]
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], [], 0) (cacheT, signedT, hCount) res
      ⟨sk, hkeys⟩ (support_sampleList_length hcoinsSup) hsup)
  have hlu :
      (repR (cacheT, signedT, hCount)).cache.lookup res.1 =
        (cacheT.lookup res.1).map repEntry :=
    by simpa [repR, DetPSOneState.cache] using List.lookup_map_snd cacheT repEntry res.1
  dsimp only [Function.comp_apply, repR, wordDetDecodeSig, DetPSOneReplayOut.msg,
    DetPSOneReplayOut.sig, DetPSOneReplayOut.state, DetPSOneState.cache, DetPSOneState.signed,
    DetPSOneState.hCount] at hlu ⊢
  cases hlook : cacheT.lookup res.1 with
  | some entry =>
    rcases entry with ⟨y, optX, idxOpt⟩
    rw [hlook, Option.map_some] at hlu
    simp only [list_lookup_instBEq_eq_dec, hlook, hlu, Option.isSome_some, ↓reduceIte,
      Option.getD_some, ProbOracleComp.run_pure, ProbComp.eval_pure, list_contains_instBEq_eq_dec,
      toBoundedTyped_check_eq, hclip, repEntry, DetPSOneEntry.yBits, DetPSOneEntry.matchedJ]
    cases optX <;> cases idxOpt <;>
      simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, hbeq] <;> rfl
  | none =>
    rw [hlook, Option.map_none] at hlu
    simp only [list_lookup_instBEq_eq_dec, hlook, hlu, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    refine bind_sampleList_congr _ _ fun y => ?_
    simp only [list_contains_instBEq_eq_dec, toBoundedTyped_check_eq, hclip,
      ← encBitString_apply, hbeq]

private theorem eval_wordTargetGame_detInverterWord_eq
    (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : DetForgeBound sys n bound keyC keyD c d k Control machine) :
    ProbComp.eval (wordTargetGame sys
      (detInverterWord sys keyC keyD c d k Control machine) n) =
      ProbComp.eval (Signature.targetExperiment (toBoundedTyped sys n bound).toRawScheme
        (fun _ => ProbComp.uniform (BitString (sys.targetLen n)))
        (detInverter (toBoundedTyped sys n bound)
          (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
          (wordDetProbForgerToTyped sys n bound
            (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n)
            (BitString.sampleList (savedCoinBudget c d keyC keyD n))))) := by
  simp only [wordTargetGame, Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
    detInverterWord, detInverter, ProbComp.eval_bind, ProbComp.eval_pure]
  change ((ProbComp.eval (sys.keyGen n)).bind _) = ((ProbComp.eval (sys.keyGen n)).bind _)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [ProbComp.eval_uniform, ProbComp.eval_unifFin, PMF.bind_bind]
  refine bind_sampleList_congr _ _ fun yStar => ?_
  simp only [← encBitString_apply]
  rw [bind_sampleDyadicIndex_eq]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  rw [ProbOracleComp.eval_runState, runWith_detAdapt_savedCoinForger_eq, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let stepL : (q : Bool × List Bool) → StateT DetInvState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordDetInvHandler sys ((n, pk), (encBitString (sys.targetLen n) yStar, jStar.val)) q st)
  let TypedCacheEntry := BitString (sys.targetLen n) × Option (Option (BoundedWord bound))
  let midR : DetTypedOracle sys n bound (List (List Bool × TypedCacheEntry) × ℕ) :=
    fun q st =>
      ProbComp.eval (detInvHandler (M := List Bool) (toBoundedTyped sys n bound) pk jStar.val
        yStar q st)
  let repEntry : TypedCacheEntry → DetInvEntry :=
    fun (y, optX) =>
      (encBitString (sys.targetLen n) y,
        match optX with
        | none => (false, none)
        | some x => (true, x.map Subtype.val))
  let repInv : List (List Bool × TypedCacheEntry) × ℕ → DetInvState :=
    fun (cacheT, hCount) => (cacheT.map fun (m, v) => (m, repEntry v), hCount)
  have hstep : ∀ q st, (detAdaptStep sys n bound midR q st).map
      (fun (a, st') => (a, repInv st')) = stepL q (repInv st) := by
    intro ⟨b, w⟩ ⟨cacheT, hCount⟩
    have hluW : (repInv (cacheT, hCount)).cache.lookup w = (cacheT.lookup w).map repEntry := by
      simpa [repInv, DetInvState.cache] using List.lookup_map_snd cacheT repEntry w
    have hsmp := wordSampleSimPair_eq_map sys n bound
      (fun s hs => hboundSample (pk, sk) hkeys s hs)
    cases hlook : cacheT.lookup w with
    | some entry =>
      rcases entry with ⟨y, optX⟩
      rw [hlook, Option.map_some] at hluW
      cases b <;> cases optX <;>
        simp only [stepL, detAdaptStep_of_false, detAdaptStep_of_true, midR, detInvHandler,
          wordDetInvHandler, list_lookup_instBEq_eq_dec, hlook, hluW, Option.isSome_some,
          Option.getD_some, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
          repInv, repEntry, DetInvEntry.xOpt, DetInvEntry.yBits, Option.map_none]
    | none =>
      rw [hlook, Option.map_none] at hluW
      cases b
      · simp only [stepL, detAdaptStep_of_false, midR, detInvHandler, wordDetInvHandler,
          list_lookup_instBEq_eq_dec, hlook, hluW, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hsmp, DetInvState.cache,
          DetInvState.hCount, DetTargetCaller.n, DetTargetCaller.pk]
        rfl
      · dsimp only [stepL, midR]
        rw [detAdaptStep_of_true _ _ _ _ rfl]
        dsimp only [detInvHandler, wordDetInvHandler, DetInvState.hCount,
          DetTargetCaller.yStarWord, DetTargetCaller.n, DetTargetCaller.pk, DetTargetCaller.jVal]
        rw [list_lookup_instBEq_eq_dec, hlook, hluW]
        dsimp only [repInv, DetInvState.cache]
        by_cases hj : hCount = jStar.val
        · simp only [hj, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_pure, PMF.pure_map]
          rfl
        · simp only [hj, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hsmp]
          rfl
  have hrun := OracleComp.run_interpret_map_state (detAdaptStep sys n bound midR) stepL repInv hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) ([], 0)
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  have hrep0 : repInv ([], 0) = ([], 0) := rfl
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay,
    ← hrep0, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, st⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], 0) st res ⟨sk, hkeys⟩ (support_sampleList_length hcoinsSup) hsup)
  simp only [Function.comp_apply, wordDetDecodeSig, toBoundedTyped_check_eq, PMF.pure_bind, hclip]

private theorem eval_wordPsGame_detPSDistinguisherWord_eq
    (sys : WordTrapdoorPreimageSystem) (psBound : ℕ → ℕ) (n bound : ℕ)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound) :
    ∀ b : Bool,
      (if b then ProbComp.eval (wordPsGameSim sys
          (detPSDistinguisherWord sys psBound keyC keyD c d k Control machine) n)
        else ProbComp.eval (wordPsGameReal sys
          (detPSDistinguisherWord sys psBound keyC keyD c d k Control machine) n)) =
      (if b then ProbComp.eval (psExperimentSim (toBoundedTyped sys n bound)
          (detPSDistinguisher (toBoundedTyped sys n bound)
            (wordDetProbForgerToTyped sys n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))
        else ProbComp.eval (psExperimentReal (toBoundedTyped sys n bound)
          (detPSDistinguisher (toBoundedTyped sys n bound)
            (wordDetProbForgerToTyped sys n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))) :=
  eval_wordPsGame_eq_of_typed sys _ n bound psBound hpsReal hpsSim hboundInv hboundSample _
    fun pk sk hkeys => eval_detPSDistinguisher_of_oracle sys psBound n bound keyC keyD c d k
      Control machine hforgeOracle pk ⟨sk, hkeys⟩

private theorem eval_wordPsGame_detPSOneDistinguisherWord_eq
    (sys : WordTrapdoorPreimageSystem) (psBound : ℕ → ℕ) (n bound : ℕ)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound) :
    ∀ b : Bool,
      (if b then ProbComp.eval (wordPsGameSim sys
          (detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine) n)
        else ProbComp.eval (wordPsGameReal sys
          (detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine) n)) =
      (if b then ProbComp.eval (psExperimentSim (toBoundedTyped sys n bound)
          (detPSOneDistinguisher (toBoundedTyped sys n bound)
            (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
            (wordDetProbForgerToTyped sys n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))
        else ProbComp.eval (psExperimentReal (toBoundedTyped sys n bound)
          (detPSOneDistinguisher (toBoundedTyped sys n bound)
            (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
            (wordDetProbForgerToTyped sys n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))) :=
  eval_wordPsGame_eq_of_typed sys _ n bound psBound hpsReal hpsSim hboundInv hboundSample _
    fun pk sk hkeys => eval_detPSOneDistinguisher_of_oracle sys psBound n bound hboundSample
      keyC keyD c d k Control machine hforgeOracle pk sk hkeys

/-- Classical ROM EUF-CMA reduction step for `wordDetScheme` under `WordPreimageResistant` and
the novel no-retry `WordPreimageSimulatable` assumption (original to this library, adapting the
`(q_H + 1)` programming argument after `[KosugeXagawa2022]` Theorem 1 with no retry and a random
inversion table instead of a PRF; uniform classical oracle-PPT forgers). -/
theorem wordDetScheme_eufCma_of_wordPreimageSimulatable (sys : WordTrapdoorPreimageSystem)
    (hInv : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    ROMSignature.EUFCMA (fun n => encBitString (sys.targetLen n)) (wordDetScheme sys) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨keyBound, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, hreplay, hsaved⟩ :=
    ROMSignature.exists_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine hreplay
    (fun _ => decodePreimageWord) (fun _ w x hx => decodePreimageWord_length_le w hx)
  let budget : ℕ → ℕ := savedCoinBudget c d keyC keyD
  let invW : WordPreimageInverter :=
    detInverterWord sys keyC keyD c d k Control machine
  let psW : WordPSDistinguisher :=
    detPSDistinguisherWord sys psBound keyC keyD c d k Control machine
  let psOneW : WordPSDistinguisher :=
    detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine
  have hinvW_ppt : invW.IsPPT :=
    isPPT_detInverterWord sys keyC keyD c d k Control machine
  have hpsW_ppt : IsOraclePPT encBool psW :=
    isOraclePPT_detPSDistinguisherWord sys psBound hpsBoundPoly keyC keyD c d k Control machine
  have hpsOneW_ppt : IsOraclePPT encBool psOneW :=
    isOraclePPT_detPSOneDistinguisherWord sys psBound hpsBoundPoly keyC keyD c d k Control machine
  have hinvNeg :
      Negligible fun n => Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) :=
    hInv invW hinvW_ppt
  have hpsNeg : Negligible fun n =>
      Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
        (ProbComp.eval (wordPsGameSim sys psW n)) :=
    hPS.negligible psW hpsW_ppt
  have hpsOneNeg : Negligible fun n =>
      Game.advantage (ProbComp.eval (wordPsGameReal sys psOneW n))
        (ProbComp.eval (wordPsGameSim sys psOneW n)) :=
    hPS.negligible psOneW hpsOneW_ppt
  have htargNeg : Negligible fun n => (2 : ℝ≥0)⁻¹ ^ sys.targetLen n :=
    negligible_inv_two_pow_targetLen_of_wordPreimageResistant sys hInv
  have hbudgetPoly : ComputableInPolyTime budget encUnary encUnary := by
    unfold budget savedCoinBudget
    fun_prop
  have hdyadPoly : ComputableInPolyTime (fun n => dyadicSize (budget n)) encUnary encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp hbudgetPoly
  have hbirthPoly :
      ComputableInPolyTime (fun n => (budget n + dyadicSize (budget n)) *
        (budget n + dyadicSize (budget n))) encUnary encUnary := by
    fun_prop
  have htermMul :
      Negligible fun n =>
        ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
          (Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) +
          Game.advantage (ProbComp.eval (wordPsGameReal sys psOneW n))
            (ProbComp.eval (wordPsGameSim sys psOneW n))) := by
    negligible using fun n =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_refl _)) bot_le
  have htermBirth :
      Negligible fun n =>
        (((budget n + (dyadicSize (budget n) - 1)).choose 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
    have hchoose : ∀ n, (budget n + (dyadicSize (budget n) - 1)).choose 2 ≤
        (budget n + dyadicSize (budget n)) * (budget n + dyadicSize (budget n)) := fun n => by
      have hm : budget n + (dyadicSize (budget n) - 1) ≤ budget n + dyadicSize (budget n) :=
        Nat.add_le_add_left (Nat.sub_le _ _) _
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans
        (Nat.mul_le_mul hm ((Nat.sub_le _ _).trans hm))
    negligible using fun n =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hchoose n)) bot_le
  have hboundAll :
      ∀ n,
        Game.succProbability (ROMSignature.wordEufCmaGame (encBitString (sys.targetLen n))
          (wordDetScheme sys n) (program n)) ≤
        ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
          (Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) +
          Game.advantage (ProbComp.eval (wordPsGameReal sys psOneW n))
            (ProbComp.eval (wordPsGameSim sys psOneW n))) +
        Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
          (ProbComp.eval (wordPsGameSim sys psW n)) +
        (((budget n + (dyadicSize (budget n) - 1)).choose 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
    intro n
    let encT := encBitString (sys.targetLen n)
    let forger := ROMSignature.savedCoinForger machine encT c d keyC keyD n
    have hcb := ROMSignature.callBounded_savedCoinForger machine encT c d keyC keyD n
    have hgame :
        ROMSignature.wordEufCmaGame encT (wordDetScheme sys n) (program n) =
          ROMSignature.eufCmaGame (wordDetScheme sys n) forger := by
      rw [ROMSignature.eufCmaGame_eq_worldGame]
      unfold ROMSignature.wordEufCmaGame ROMSignature.worldGame
      have hkg :
          (wordDetScheme sys n).keyGen =
            (ProbComp.eval (sys.keyGen n)).bind fun keys =>
              (wordInvTable sys n keys.2).map fun inv =>
                (keys.1, (keys.2, fun w => inv (BitString.ofList (sys.targetLen n) w))) := rfl
      simp only [hkg, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
      refine PMF.bind_congr_on_support _ _ _ fun invTable _ => ?_
      simpa only [PMF.monad_bind_eq_bind, list_contains_instBEq_eq_dec, Function.comp_def] using
        ROMSignature.eval_worldRealize_eq_bind (wordDetScheme sys n) keys.1
          (keys.2, fun w => invTable (BitString.ofList (sys.targetLen n) w)) _ _ _
          (hsaved n keys hkeys (BitString (sys.targetLen n)) encT)
          (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)
    obtain ⟨hboundInv, hboundSample, hforgeOracle, hforgeProb⟩ := hbound_spec n
    rw [hgame, eufCmaGame_wordDetScheme_eq_worldGame sys n (bound n) hboundInv
      forger (BitString.sampleList (budget n)) (BitString.eval_sampleList (budget n)).symm
      hforgeProb]
    have hle := detRomWorldEufCma_succProbability_le (toBoundedTyped sys n (bound n))
      (wordDetProbForgerToTyped sys n (bound n) forger (BitString.sampleList (budget n)))
      (wordDetProbForgerToTyped_callBounded sys n (bound n) forger
        (BitString.sampleList (budget n)) hcb)
    have hinvEq := eval_wordTargetGame_detInverterWord_eq sys n (bound n) hboundSample
      keyC keyD c d k Control machine hforgeOracle
    have hpsEq := eval_wordPsGame_detPSDistinguisherWord_eq sys psBound n (bound n) (hpsReal n)
      (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine hforgeOracle
    have hpsOneEq := eval_wordPsGame_detPSOneDistinguisherWord_eq sys psBound n (bound n)
      (hpsReal n) (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine hforgeOracle
    have hpsRealEq := hpsEq false
    have hpsSimEq := hpsEq true
    have hpsOneRealEq := hpsOneEq false
    have hpsOneSimEq := hpsOneEq true
    simp only [Bool.false_eq_true, ↓reduceIte] at hpsRealEq hpsSimEq hpsOneRealEq hpsOneSimEq
    dsimp only [budget]
    dsimp only [Experiment.succProbability, Experiment.advantage] at hle
    rw [← hinvEq, ← hpsRealEq, ← hpsSimEq, ← hpsOneRealEq, ← hpsOneSimEq] at hle
    have hcard : (Fintype.card (BitString (sys.targetLen n)) : ℝ≥0)⁻¹ =
        (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
      simp [Fintype.card_bool, inv_pow]
    have hdyad_sub :
        ((dyadicSize (budget n) - 1 : ℕ) : ℝ≥0) + 1 = (dyadicSize (budget n) : ℝ≥0) := by
      exact_mod_cast Nat.sub_add_cancel (dyadicSize_pos (budget n))
    simpa only [budget, hcard, hdyad_sub] using hle
  negligible using hboundAll

end Cslib.Crypto.UOV.HashAndSign
