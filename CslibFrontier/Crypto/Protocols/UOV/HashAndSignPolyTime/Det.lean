/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.DetPrograms
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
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

open Probability OracleComp Protocols Turing.MultiTapeTM
open scoped ENNReal NNReal

private theorem lookup_word_beq {β : Type} (l : List (List Bool × β)) (w : List Bool) :
    @List.lookup _ β (@instBEqOfDecidableEq (List Bool) inferInstance) w l = l.lookup w :=
  List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance w l

private theorem contains_word_beq (l : List (List Bool)) (w : List Bool) :
    @List.contains _ (@instBEqOfDecidableEq (List Bool) inferInstance) l w = l.contains w :=
  List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance l w

/-- Typed-domain query adapter mapping deterministic word `ForgerSpec` queries to typed
`ForgerSpec` queries. -/
private noncomputable def detAdaptHandler (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) :
    (q : List Bool ⊕ List Bool) →
      ProbOracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n)))
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q)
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
  have hle : q_H ≤ dyadicSize q_H - 1 := Nat.le_sub_one_of_lt (lt_dyadicSize q_H)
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

/-- Combined cost-bounded state simulation and final-state invariant for `OracleComp.runWith`. -/
private theorem oracleRunWith_map_state_and_invariant_of_costBounded
    {Query : Type} {spec : OracleSpec Query} {α S₁ S₂ : Type}
    (cost : Query → ℕ)
    (stepL : (q : Query) → StateT S₁ PMF (spec q))
    (stepR : (q : Query) → StateT S₂ PMF (spec q))
    (rep : S₁ → S₂)
    (Inv : ℕ → S₁ → Prop)
    (hmono : ∀ r₁ r₂ s, r₁ ≤ r₂ → Inv r₂ s → Inv r₁ s)
    (hpreserve : ∀ rem q s, Inv rem s → cost q ≤ rem →
      ∀ a s', (a, s') ∈ (stepL q s).support → Inv (rem - cost q) s')
    (hstep : ∀ rem q s, Inv rem s → cost q ≤ rem →
      (stepL q s).map (fun (a, s') => (a, rep s')) = stepR q (rep s)) :
    ∀ (program : OracleComp spec α) (rem : ℕ) (s : S₁),
      OracleComp.IsCostBounded cost program rem → Inv rem s →
        (OracleComp.runWith stepL program s).map (fun (a, s') => (a, rep s')) =
          OracleComp.runWith stepR program (rep s) ∧
        ∀ res s', (res, s') ∈ (OracleComp.runWith stepL program s).support → Inv 0 s' := by
  intro program
  induction program with
  | pure a =>
    intro rem s _ hinv
    refine ⟨by simp [OracleComp.runWith_pure, PMF.pure_map], fun res s' hsup => ?_⟩
    change (res, s') ∈ (PMF.pure (a, s)).support at hsup
    supp_cases hsup with ⟨rfl, rfl⟩
    exact hmono 0 rem s' (Nat.zero_le rem) hinv
  | liftBind q k ih =>
    intro rem s hcost hinv
    rcases OracleComp.IsCostBounded.liftBind_iff.mp hcost with ⟨hq, hk⟩
    have hbind : ∀ {S : Type} (step : (q : Query) → StateT S PMF (spec q)) (st : S),
        OracleComp.runWith step (PFunctor.FreeM.liftBind q k) st =
          (step q st).bind fun res => OracleComp.runWith step (k res.1) res.2 := fun _ _ => rfl
    refine ⟨?_, ?_⟩
    · rw [hbind, hbind, ← hstep rem q s hinv hq, PMF.bind_map, PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ ha =>
        (ih a (rem - cost q) s' (hk a) (hpreserve rem q s hinv hq a s' ha)).1
    · intro res s' hsup
      supp_cases hsup [hbind] with ⟨⟨a, s₁⟩, ha, hsup'⟩
      exact (ih a (rem - cost q) s₁ (hk a) (hpreserve rem q s hinv hq a s₁ ha)).2 res s' hsup'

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
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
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
  refine PMF.bind_congr_on_support _ _ _ fun tblT _ => ?_
  let skW : WordDetSK :=
    (sk, fun w => (tblT (BitString.ofList (sys.targetLen n) w)).map Subtype.val)
  let typedScheme := detScheme (M := List Bool) (toBoundedTyped sys n bound)
  dsimp only [Function.comp_def]
  rw [eval_world_worldRealize_liftForger (wordDetScheme sys n) pk skW A coinSampler,
    eval_world_worldRealize_logged typedScheme pk (sk, tblT)]
  dsimp only [wordDetProbForgerToTyped]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let innerL := loggedForgerStep (wordDetScheme sys n) skW
  let midR : DetTypedOracle sys n bound _ := loggedForgerStep typedScheme (sk, tblT)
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
    rintro (m | w) ⟨pairsW, cW⟩
    · dsimp only [innerL, innerR, detAdaptHandler, midR, typedScheme, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      dsimp only [loggedForgerStep, ROMSignature.logSigning, StateT.run]
      simp only [ROMSignature.forgerWorldImpl, OracleComp.sumHandler,
        wordDetScheme, detScheme, skW, OracleComp.interpret_bind, OracleComp.interpret_query,
        OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, runWith_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
      simp only [repState, List.map_cons, encBitString_apply, BitString.ofList_ofFn,
        decodePreimageWord_encOption, clipPreimageWord_map_val_self]
    · simp only [innerL, innerR, detAdaptHandler, midR, loggedForgerStep,
        ROMSignature.forgerWorldImpl, ROMSignature.logSigning, StateT.run, runWith_norm, pmf_norm]
      rfl
  have hrun := OracleComp.run_interpret_map_state innerL innerR repState hstep
    (A.forge pk coins) ([], [])
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  rw [Function.comp_apply, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_interpret,
    show ([], []) = repState ([], []) from rfl, ← hrun, PMF.bind_map, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msig, pairsW, cW⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound (pk, sk) coins _ innerL ([], []) (pairsW, cW) msig hkeys hcoinsSup hsup)
  have hmap_fst :
      (pairsW.map fun x => (x.1, clipPreimageWord bound (decodePreimageWord x.2))).map Prod.fst =
        pairsW.map Prod.fst := by
    simp [List.map_map, Function.comp_def]
  simp only [ProbOracleComp.runWith_pure, Function.comp_def, PMF.pure_bind, wordDetScheme,
    typedScheme, detScheme, wordDetDecodeSig, repState, OracleComp.interpret_bind,
    OracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
    pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
  simp only [toBoundedTyped_check_eq, hclip, hmap_fst, contains_word_beq]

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
          detPSHandler, wordDetPSHandler, repPS, lookup_word_beq, hluW, hlook,
          Option.map_some, Option.isSome_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_map, repEntry]
    | none =>
      cases b <;>
        simp only [detAdaptStep_of_true, detAdaptStep_of_false, midR, stepL, StateT.run,
          detPSHandler, wordDetPSHandler, repPS, lookup_word_beq, hluW, hlook,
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
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret, ROMSignature.runWith_savedWordReplay]
  simp only [← ProbOracleComp.eval_run_eq_evalWith, StateT.run]
  rw [show ([], []) = repPS ([], []) from rfl, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheT, signed⟩ hsup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], []) (cacheT, signed) res hpk hcoinsLen hsup)
  have hluW := List.lookup_map_snd cacheT repEntry res.1
  dsimp only [Function.comp_apply, repPS, wordDetDecodeSig, DetPSReplayOut.msg,
    DetPSReplayOut.sig, DetPSReplayOut.cache, DetPSReplayOut.signed] at hluW ⊢
  cases hlook : cacheT.lookup res.1 with
  | some entry =>
    simp only [lookup_word_beq, hluW, hlook, Option.map_some, Option.isSome_some,
      ↓reduceIte, Option.getD_some, ProbOracleComp.run_bind, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, toBoundedTyped_check_eq, hclip,
      contains_word_beq, repEntry]
  | none =>
    simp only [lookup_word_beq, hluW, hlook, Option.map_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [Function.comp_def, contains_word_beq, toBoundedTyped_check_eq, hclip,
      ← encBitString_apply]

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
  have hqH_eq : dyadicSize budget = q_H + 1 := (Nat.sub_add_cancel (dyadicSize_pos budget)).symm
  have hbudget_lt : budget < q_H + 1 := hqH_eq ▸ lt_dyadicSize budget
  let progW := fun coins =>
    ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)
  have hdyad : ProbComp.eval (ProbComp.sampleDyadicIndex budget) =
      (PMF.uniformOfFintype (Fin (q_H + 1))).map Fin.val := by
    rw [ProbComp.eval_sampleDyadicIndex]
    have : NeZero (dyadicSize budget) := ⟨Nat.ne_of_gt (dyadicSize_pos budget)⟩
    have : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
        (PMF.uniformOfFintype (Fin a)).map Fin.val =
          (PMF.uniformOfFintype (Fin b)).map Fin.val := by rintro a b _ _ rfl; rfl
    exact this hqH_eq
  unfold detPSOneDistinguisherWord detPSOneDistinguisher
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_bind,
    ProbComp.eval_map, hO_eq, PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun yxStar hyxStar => ?_
  have hyxW_len := hO_bound _ (by rw [hO_eq, PMF.mem_support_map_iff]; exact ⟨yxStar, hyxStar, rfl⟩)
  rw [List.take_of_length_le hyxW_len,
    decodeWordPSReplyList_encProd _ (by simp [encBitString_apply]),
    ProbOracleComp.run_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
  change (ProbComp.eval (ProbComp.sampleDyadicIndex budget)).bind _ = _
  rw [hdyad, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  dsimp only [Function.comp_def]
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
        ⟨n, pk, encBitString (sys.targetLen n) yxStar.1, jStar.val⟩ q st)
  let TypedCacheEntry :=
    BitString (sys.targetLen n) × Option (Option (BoundedWord bound)) × Option ℕ
  let TypedState := List (List Bool × TypedCacheEntry) × List (List Bool) × ℕ
  let midR : DetTypedOracle sys n bound TypedState :=
    fun q st =>
      ProbComp.eval (detPSOneSimHandler (toBoundedTyped sys n bound) pk jStar.val yxStar.1 q st)
  let repEntry : TypedCacheEntry → DetPSOneEntry
    | (y, none, idxOpt) =>
      ⟨encBitString (sys.targetLen n) y, false, none,
        idxOpt.map fun idx => decide (Fin.ofNat (q_H + 1) idx = jStar)⟩
    | (y, some x, idxOpt) =>
      ⟨encBitString (sys.targetLen n) y, true, x.map Subtype.val,
        idxOpt.map fun idx => decide (Fin.ofNat (q_H + 1) idx = jStar)⟩
  let repR : TypedState → DetPSOneState :=
    fun (cacheT, signedT, hCount) =>
      ⟨cacheT.map fun (m, v) => (m, repEntry v), signedT, hCount⟩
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
        cases optX <;> (supp_cases ha [lookup_word_beq, hlu]; omega)
      | none =>
        by_cases hj : hCount = jStar.val <;> (supp_cases ha [lookup_word_beq, hlu, hj]; omega)
  have hstep :
      ∀ rem q st, InvR rem st → (if q.1 then 1 else 0) ≤ rem →
        (detAdaptStep sys n bound midR q st).map (fun (a, st') => (a, repR st')) =
          stepL q (repR st) := by
    intro rem ⟨b, w⟩ ⟨cacheT, signedT, hCount⟩ hinv hle
    have hluW : (repR (cacheT, signedT, hCount)).cache.lookup w = (cacheT.lookup w).map repEntry :=
      by simpa [repR] using List.lookup_map_snd cacheT repEntry w
    have hsmp := wordSampleSimPair_eq_map sys n bound (fun s hs => hboundSample (pk, sk) hkeys s hs)
    cases hlook : cacheT.lookup w with
    | some entry =>
      rcases entry with ⟨y, optX, idxOpt⟩
      rw [hlook, Option.map_some] at hluW
      cases b <;> cases optX <;>
        simp only [stepL, detAdaptStep_of_false, detAdaptStep_of_true, midR, detPSOneSimHandler,
          wordDetPSOneSimHandler, lookup_word_beq, hlook, hluW, Option.isSome_some,
          Option.getD_some, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
          repR, repEntry, Option.map_none]
    | none =>
      rw [hlook, Option.map_none] at hluW
      cases b
      · simp only [stepL, detAdaptStep_of_false, midR, detPSOneSimHandler, wordDetPSOneSimHandler,
          lookup_word_beq, hlook, hluW, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hsmp]
        rfl
      · simp only [↓reduceIte] at hle
        have hCount_lt : hCount < q_H + 1 := by dsimp only [InvR] at hinv; omega
        by_cases hj : hCount = jStar.val <;>
          simp only [stepL, detAdaptStep_of_true, midR, detPSOneSimHandler, wordDetPSOneSimHandler,
            lookup_word_beq, hlook, hluW, hj, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hsmp, repR]
        · simp only [repEntry, List.map_cons, Option.map_some, Fin.ofNat_val_eq_self, decide_true]
        · refine PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
          simp only [repEntry, List.map_cons, Option.map_some, Fin.ext_iff, Fin.val_ofNat,
            Nat.mod_eq_of_lt hCount_lt, hj, decide_false]
  obtain ⟨hrun, hinv0⟩ := oracleRunWith_map_state_and_invariant_of_costBounded
    (fun q : Bool × List Bool => if q.1 then 1 else 0) (detAdaptStep sys n bound midR) stepL repR
    InvR (fun _ _ _ hr hi => by dsimp only [InvR] at hi ⊢; omega) hpreserve hstep
    (progW coins) budget ([], [], 0) hcost_progW (by simp [InvR])
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay,
    show (⟨[], [], 0⟩ : DetPSOneState) = repR ([], [], 0) from rfl, ← hrun,
    PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheT, signedT, hCount⟩ hsup => ?_
  have hCount_lt : hCount < q_H + 1 := by
    have := hinv0 res (cacheT, signedT, hCount) hsup
    dsimp only [InvR] at this; omega
  have hbeq : (hCount == jStar.val) =
      decide (Fin.ofNat (q_H + 1) hCount = jStar) := by
    by_cases h : hCount = jStar.val <;> simp [h, Fin.ext_iff, Nat.mod_eq_of_lt hCount_lt]
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], [], 0) (cacheT, signedT, hCount) res ⟨sk, hkeys⟩ hcoinsLen hsup)
  have hlu : (repR (cacheT, signedT, hCount)).cache.lookup res.1 =
      (cacheT.lookup res.1).map repEntry :=
    by simpa [repR] using List.lookup_map_snd cacheT repEntry res.1
  dsimp only [Function.comp_apply, repR, wordDetDecodeSig, DetPSOneReplayOut.msg,
    DetPSOneReplayOut.sig, DetPSOneReplayOut.state] at hlu ⊢
  cases hlook : cacheT.lookup res.1 with
  | some entry =>
    rcases entry with ⟨y, optX, idxOpt⟩
    rw [hlook, Option.map_some] at hlu
    simp only [lookup_word_beq, hlook, hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
      ProbOracleComp.run_pure, ProbComp.eval_pure, contains_word_beq, toBoundedTyped_check_eq,
      hclip, repEntry]
    cases optX <;> cases idxOpt <;>
      simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, hbeq] <;> rfl
  | none =>
    rw [hlook, Option.map_none] at hlu
    simp only [lookup_word_beq, hlook, hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, BitString.eval_sampleList,
      BitString.uniformList, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [Function.comp_def, contains_word_beq, toBoundedTyped_check_eq, hclip,
      ← encBitString_apply, hbeq]
    rfl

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
  refine eval_wordTargetGame_eq_toBoundedTyped_of_dyadic sys n bound
    (savedCoinBudget c d keyC keyD n) _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    fun pk sk hkeys yStar jStar => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, ProbOracleComp.eval_runState,
    runWith_detAdapt_savedCoinForger_eq]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let stepL : (q : Bool × List Bool) → StateT DetInvState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordDetInvHandler sys ⟨n, pk, encBitString (sys.targetLen n) yStar, jStar.val⟩ q st)
  let TypedCacheEntry := BitString (sys.targetLen n) × Option (Option (BoundedWord bound))
  let midR : DetTypedOracle sys n bound (List (List Bool × TypedCacheEntry) × ℕ) :=
    fun q st =>
      ProbComp.eval (detInvHandler (M := List Bool) (toBoundedTyped sys n bound) pk jStar.val
        yStar q st)
  let repEntry : TypedCacheEntry → DetInvEntry
    | (y, none) => ⟨encBitString (sys.targetLen n) y, false, none⟩
    | (y, some x) => ⟨encBitString (sys.targetLen n) y, true, x.map Subtype.val⟩
  let repInv : List (List Bool × TypedCacheEntry) × ℕ → DetInvState :=
    fun (cacheT, hCount) => ⟨cacheT.map fun (m, v) => (m, repEntry v), hCount⟩
  have hstep : ∀ q st, (detAdaptStep sys n bound midR q st).map
      (fun (a, st') => (a, repInv st')) = stepL q (repInv st) := by
    intro ⟨b, w⟩ ⟨cacheT, hCount⟩
    have hluW : (repInv (cacheT, hCount)).cache.lookup w = (cacheT.lookup w).map repEntry := by
      simpa [repInv] using List.lookup_map_snd cacheT repEntry w
    have hsmp := wordSampleSimPair_eq_map sys n bound (fun s hs => hboundSample (pk, sk) hkeys s hs)
    cases hlook : cacheT.lookup w with
    | some entry =>
      rcases entry with ⟨y, optX⟩
      rw [hlook, Option.map_some] at hluW
      cases b <;> cases optX <;>
        simp only [stepL, detAdaptStep_of_false, detAdaptStep_of_true, midR, detInvHandler,
          wordDetInvHandler, lookup_word_beq, hlook, hluW, Option.isSome_some, Option.getD_some,
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, repInv, repEntry,
          Option.map_none]
    | none =>
      rw [hlook, Option.map_none] at hluW
      cases b
      · simp only [stepL, detAdaptStep_of_false, midR, detInvHandler, wordDetInvHandler,
          lookup_word_beq, hlook, hluW, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hsmp]
        rfl
      · by_cases hj : hCount = jStar.val <;>
          simp only [stepL, detAdaptStep_of_true, midR, detInvHandler, wordDetInvHandler,
            lookup_word_beq, hlook, hluW, hj, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, hsmp, repInv] <;>
          rfl
  have hrun := OracleComp.run_interpret_map_state (detAdaptStep sys n bound midR) stepL repInv hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) ([], 0)
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay,
    show (⟨[], 0⟩ : DetInvState) = repInv ([], 0) from rfl, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, st⟩ hsup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], 0) st res ⟨sk, hkeys⟩ hcoinsLen hsup)
  simp only [Function.comp_apply, wordDetDecodeSig, toBoundedTyped_check_eq, PMF.pure_bind, hclip]

/-- Classical ROM EUF-CMA reduction step for `wordDetScheme` under `WordPreimageResistant` and
the novel no-retry `WordPreimageSimulatable` assumption (original to this library, adapting the
`(q_H + 1)` programming argument after `[KosugeXagawa2022]` Theorem 1 with no retry and a random
inversion table instead of a PRF; uniform classical oracle-PPT forgers). -/
theorem wordDetScheme_eufCma_of_wordPreimageSimulatable (sys : WordTrapdoorPreimageSystem)
    (hInv : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    ROMSignature.EUFCMA (fun n => encBitString (sys.targetLen n)) (wordDetScheme sys) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨_, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, hreplay, hsaved⟩ :=
    ROMSignature.exists_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine hreplay
    (fun _ => decodePreimageWord) (fun _ w x hx => decodePreimageWord_length_le w hx)
  let budget := savedCoinBudget c d keyC keyD
  let invW := detInverterWord sys keyC keyD c d k Control machine
  let psW := detPSDistinguisherWord sys psBound keyC keyD c d k Control machine
  let psOneW := detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine
  have hinvNeg := hInv invW (isPPT_detInverterWord sys keyC keyD c d k Control machine)
  have hpsNeg := hPS.negligible psW
    (isOraclePPT_detPSDistinguisherWord sys psBound hpsBoundPoly keyC keyD c d k Control machine)
  have hpsOneNeg := hPS.negligible psOneW
    (isOraclePPT_detPSOneDistinguisherWord sys psBound hpsBoundPoly keyC keyD c d k Control machine)
  have htargNeg := negligible_inv_two_pow_targetLen_of_wordPreimageResistant sys hInv
  have hboundAll (n : ℕ) :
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
      refine PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
        PMF.bind_congr_on_support _ _ _ fun invTable _ => ?_
      have hmem := List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
        inferInstance
      simpa only [PMF.monad_bind_eq_bind, hmem, Function.comp_def] using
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
    obtain ⟨hpsRealEq, hpsSimEq⟩ := eval_wordPsGame_eq_of_typed sys _ n (bound n) psBound
      (hpsReal n) (hpsSim n) hboundInv hboundSample _ fun pk sk hkeys =>
        eval_detPSDistinguisher_of_oracle sys psBound n (bound n) keyC keyD c d k Control machine
          hforgeOracle pk ⟨sk, hkeys⟩
    obtain ⟨hpsOneRealEq, hpsOneSimEq⟩ := eval_wordPsGame_eq_of_typed sys _ n (bound n) psBound
      (hpsReal n) (hpsSim n) hboundInv hboundSample _ fun pk sk hkeys =>
        eval_detPSOneDistinguisher_of_oracle sys psBound n (bound n) hboundSample keyC keyD c d k
          Control machine hforgeOracle pk sk hkeys
    dsimp only [budget, Experiment.succProbability, Experiment.advantage] at hle ⊢
    rw [← hinvEq, ← hpsRealEq, ← hpsSimEq, ← hpsOneRealEq, ← hpsOneSimEq] at hle
    have hcard : (Fintype.card (BitString (sys.targetLen n)) : ℝ≥0)⁻¹ =
        (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by simp [Fintype.card_bool, inv_pow]
    have hdyad_sub :
        ((dyadicSize (budget n) - 1 : ℕ) : ℝ≥0) + 1 = (dyadicSize (budget n) : ℝ≥0) := by
      exact_mod_cast Nat.sub_add_cancel (dyadicSize_pos (budget n))
    simpa only [budget, hcard, hdyad_sub] using hle
  negligible using hboundAll

end Cslib.Crypto.UOV.HashAndSign
