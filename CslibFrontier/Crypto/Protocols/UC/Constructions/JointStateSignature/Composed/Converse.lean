/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCallProfile
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerComparison
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.ForgerCertificate
public import CslibFrontier.Crypto.Protocols.UC.PPT.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Session-tagged EUF-CMA converse for `jucSigPlainProtocol`

Session-tagged EUF-CMA necessity for the plain-model composed joint-state signature protocol
`jucSigPlainProtocol m S = UC.compose (jucSigHybrid m) (sigProtocol S)` against
`fsig.multiSession (Fin m)`.

## Main results

* `Cslib.Crypto.Protocols.UC.tagForger`, `Cslib.Crypto.Protocols.UC.isOraclePPT_tagForger`:
  session-`j` wrapper lifting any single-session `Forger` to tagged words `tagSession j msg`.
* `Cslib.Crypto.Protocols.UC.jucPlainForgerSignHandler`,
  `Cslib.Crypto.Protocols.UC.jucPlainForgerEnv`,
  `Cslib.Crypto.Protocols.UC.jucPlainForgerEnv_isQueryBounded`: explicit session-`j` forging
  environment making at most `4 * q + 9` UC queries for any `q`-call forger.
* `Cslib.Crypto.Protocols.UC.eval_exec_jucSigPlain_jucPlainForgerEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_multiSig_jucPlainForgerEnv`,
  `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_jucPlainForgerEnv`: exact `S.eufCmaGame`
  success probability on `tagForger j forger` versus `0` (`PMF.pure false`) for **every**
  (even computationally unbounded) simulator `sim` on `fsig.multiSession (Fin m)`.
* `Cslib.Crypto.Protocols.UC.isPPT_jucPlainForgerEnv`,
  `Cslib.Crypto.Protocols.UC.jucPlainForgerEnv_protocolCap`,
  `Cslib.Crypto.Protocols.UC.eufCmaOnTagged_of_jucSigPlain_emulatesOn`: computational necessity —
  plain-model emulation on `jucSigPlainSource m S (jucSigPlainNetPort m)` forces `S` to be
  EUF-CMA on session-tagged messages `tagSession j msg` for every `j : Fin m`.
* `Cslib.Crypto.Protocols.UC.fixedPairForger`,
  `Cslib.Crypto.Protocols.UC.isOraclePPT_fixedPairForger`: canonical `0`-query constant forger.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Transform any single-session `Forger` into a forger targeting session-`j` tagged messages:
every signing oracle query `((), msg)` becomes `((), tagSession j msg)`, and the final output
`(msg, sig)` becomes `(tagSession j msg, sig)`. -/
@[expose] def tagForger {m : ℕ} (j : Fin m) (forger : Forger) : Forger :=
  fun κ pk => do
    let out ← ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), tagSession j req.2))
      (forger κ pk)
    return (tagSession j out.1, out.2)

private theorem computable_tagSession {m : ℕ} (j : Fin m) :
    ComputableInPolyTime (tagSession j) encBits encBits := by
  change ComputableInPolyTime (fun msg => List.replicate j.val true ++ false :: msg)
    encBits encBits
  have _ := ComputableInPolyTime.const (encIn := encBits) (encOut := encBits)
    (List.replicate j.val true)
  realize_ppt

/-- `tagForger j forger` preserves `IsOraclePPT`. -/
theorem isOraclePPT_tagForger {m : ℕ} (j : Fin m) {forger : Forger}
    (hf : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPT (encProd encBits encBits) (tagForger j forger) := by
  have _ := computable_tagSession j
  have hguard := hf.on.simulate_guardedQueries (operationEncoding := encUnit)
    (valid := fun _ => true) (encode := fun p => ((), tagSession j p.2.2))
    (ComputableInPolyTime.const true) (by realize_ppt)
  have hmap := hguard.map (output := encProd encBits encBits)
    (f := fun out => (tagSession j out.1, out.2)) (by realize_ppt)
  refine hmap.of_eq fun p => ?_
  simp [tagForger]

/-- Signing-oracle handler translating `((), msg)` into a `4`-query session-`j` signing trace
against `jucSigPlainProtocol m S`. -/
@[expose] def jucPlainForgerSignHandler (m : ℕ) (j : Fin m) :
    Unit × List Bool →
      StateT (List (List Bool))
        (ProbOracleComp (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
          (JucPlainRoutedQ m) JucPlainRoutedR)) (List Bool) :=
  fun req log => do
    let _ ← queryParty 0 ⟨j, .sign req.2⟩
    let _ ← queryAdv (.inr (.inl (.submit 0 j)))
    let _ ← queryAdv (.inr (.inr (.inr .tickSign)))
    let sigReply ← queryParty 0 ⟨j, .pollSign⟩
    let sig := match sigReply with | some (.signature s) => s | _ => []
    return (sig, req.2 :: log)

/-- Forging environment for `jucSigPlainProtocol m S` targeting session `j : Fin m`: runs
session-`j` key generation (`5` UC queries), runs `forger` answering signing queries via session
`j` (`4` UC queries per query), and checks whether `forger` outputs a fresh forgery on session `j`
(`4` UC queries). Total UC calls are at most `4 * q + 9` for any `q`-call forger. -/
@[expose] def jucPlainForgerEnv (m : ℕ) (j : Fin m) (forger : Forger) :
    Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR := fun κ _ => do
  let _ ← queryParty 0 ⟨j, .keyGen⟩
  let _ ← queryAdv (.inr (.inl (.key j)))
  let _ ← queryAdv (.inr (.inr (.inr .tickKeyGen)))
  let _ ← queryAdv (.inr (.inl (.key j)))
  let keyReply ← queryParty 0 ⟨j, .pollKey⟩
  match keyReply with
  | some (.key pk) =>
    let ((msg, sig), log) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (jucPlainForgerSignHandler m j))
      (forger κ pk)).run []
    if log.contains msg then return false
    else
      let _ ← queryParty 1 ⟨j, .verify pk msg sig⟩
      let _ ← queryAdv (.inr (.inl (.submit 1 j)))
      let _ ← queryAdv (.inr (.inr (.inr .tickVerify)))
      let verReply ← queryParty 1 ⟨j, .pollVerify⟩
      return match verReply with | some (.verified ok) => ok | _ => false
  | _ => return false

/-- `4 * q + 9` UC query upper bound for `jucPlainForgerEnv m j forger`: key generation uses `5`
queries, each signing query uses `4` queries, and final verification uses `4` queries. -/
theorem jucPlainForgerEnv_isQueryBounded (m : ℕ) (j : Fin m) (forger : Forger) (κ q : ℕ)
    (hf : ∀ pk, (forger κ pk).IsQueryBounded q) (z : List Bool) :
    (jucPlainForgerEnv m j forger κ z).IsQueryBounded (4 * q + 9) := by
  dsimp only [jucPlainForgerEnv]
  refine ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
    ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
      ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
        ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
          ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun keyReply => ?_
  cases keyReply with
  | none => exact OracleComp.IsCostBounded.pure _ _
  | some kout =>
    cases kout with
    | signature _ | verified _ => exact OracleComp.IsCostBounded.pure _ _
    | key pk =>
      have hmul : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 4))
          (forger κ pk) (4 * q) := by
        rw [Nat.mul_comm]
        exact (hf pk).mul_of_le (cost' := Sum.elim (fun _ => 0) (fun _ => 4)) fun x => by
          cases x <;> simp
      have hhandler : ∀ req log, (jucPlainForgerSignHandler m j req log).IsQueryBounded 4 :=
        fun _ _ =>
          ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
            ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
                ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
                  OracleComp.IsCostBounded.pure _ 0
      have hloop : ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (jucPlainForgerSignHandler m j)) (forger κ pk)).run []).IsQueryBounded (4 * q) :=
        ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 4) (cost' := fun _ => 1)
          hhandler hmul []
      refine hloop.bind (m := 4) fun out => ?_
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · exact ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
          ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
            ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
                OracleComp.IsCostBounded.pure _ 0

section ConverseStepHelpers

private abbrev SigChildSpec : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ → Type :=
  protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)

private theorem sigStep_party {κ : ℕ} (S : WordSignatureScheme) (sl : SigSlots)
    (pk sk : List Bool) (reg : Bool) (i : Fin 2) (inp : SigInput) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inl (i, inp))).run (sl, (pk, sk), reg) =
      let r := sl.onInput (if reg then some pk else none) i inp
      pure (r.1, (r.2, (pk, sk), reg)) := by
  simp [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
    sigHybrid, sigResource, Machine.comp, Machine.runFrom_query, Equiv.prodAssoc, StateT.run]; rfl

private theorem sigStep_tickKeyGen {κ : ℕ} (S : WordSignatureScheme) (pk sk : List Bool) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inr (.inr .tickKeyGen))).run
        ({ keyGenPending := true }, (pk, sk), false) =
      pure (.inr (), ({}, (pk, sk), true)) := by
  simp [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, Equiv.prodAssoc,
    StateT.run]; rfl

private theorem sigStep_tickVerify {κ : ℕ} (S : WordSignatureScheme)
    (pk sk pk' m' s' : List Bool) (so : Option (List Bool) := none) (reg : Bool := true) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inr (.inr .tickVerify))).run
        ({ sigOut := so, pendingVerify := some (pk', m', s') }, (pk, sk), reg) =
      pure (.inr (),
        ({ sigOut := so, verifyOut := some (S.verify pk' m' s') }, (pk, sk), reg)) := by
  simp [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, Equiv.prodAssoc,
    StateT.run]; rfl

private theorem sigStep_tickSign {κ : ℕ} (S : WordSignatureScheme) (pk sk msg : List Bool) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inr (.inr .tickSign))).run
        ({ pendingSign := some msg }, (pk, sk), true) =
      ProbOracleComp.sample (S.sign sk msg) >>= fun sig =>
        pure (.inr (), ({ sigOut := some sig }, (pk, sk), true)) := by
  simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run_map]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, Equiv.prodAssoc,
    StateT.run, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; rfl

private theorem jucHybrid_handle_party {m κ : ℕ} (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) (s : JucState m) :
    ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle
        ((.inl (i, req)) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpec) (.inl (i, sigPoll i)) >>= fun r =>
        pure (s.onParty r i req) := by
  simp [routeCorrupt, hybridWrap, jucSigHybrid, liftParty, StateT.run]

private theorem jucHybrid_handle_key {m κ : ℕ} (j : Fin m) (s : JucState m) :
    ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle
        ((.inr (.inr (.inl (.key j)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpec) (.inl (0, sigPoll 0)) >>= fun r =>
        if (((s.side 0).collect r).slots j).keyGenPending then
          ProbOracleComp.query (.inl (0, .keyGen)) >>= fun _ =>
          ProbOracleComp.query (.inl (0, .pollKey)) >>= fun k =>
          pure ((.inr (.inl ()) : JucPlainRoutedR), s.fetchKey r j (sigKeyOf k))
        else
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := Function.update s.side 0 ((s.side 0).collect r) }) := by
  simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, liftParty, StateT.run_map]
  simp only [StateT.run, map_eq_bind_pure_comp, queryParty, OracleComp.interpret_bind, bind_assoc]
  refine bind_congr fun r => ?_
  split_ifs <;> simp [OracleComp.interpret_bind, OracleComp.interpret_pure]

private theorem jucHybrid_handle_submit {m κ : ℕ} (i : Fin 2) (j : Fin m) (s : JucState m) :
    ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle
        ((.inr (.inr (.inl (.submit i j)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpec) (.inl (i, sigPoll i)) >>= fun r =>
        match ((s.side i).collect r).next i j with
        | some x =>
          ProbOracleComp.query (.inl (i, x)) >>= fun _ =>
          let sd' := { (s.side i).collect r with active := some j }
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := Function.update s.side i sd' })
        | none =>
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := Function.update s.side i ((s.side i).collect r) }) := by
  simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, liftParty, StateT.run_map]
  simp only [StateT.run, map_eq_bind_pure_comp, queryParty, OracleComp.interpret_bind, bind_assoc]
  refine bind_congr fun r => ?_
  rcases h : ((s.side i).collect r).next i j with _ | x <;>
    simp [OracleComp.interpret_pure]

private theorem jucHybrid_handle_tick {m κ : ℕ} (tk : SigNetQ) (s : JucState m) :
    ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle
        ((.inr (.inr (.inr (.inr tk)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpec) (.inr (.inr tk)) >>= fun r =>
        pure ((.inr (.inr r) : JucPlainRoutedR), s) := by
  simp [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, queryAdv,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind]

end ConverseStepHelpers

section ConverseReal

private abbrev PlainRealState (m : ℕ) : Type :=
  JucState m × SigSlots × (List Bool × List Bool) × Bool

private noncomputable def plainRealStep (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)
    (st : PlainRealState m) :
    PMF (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR q × PlainRealState m) :=
  Machine.closeEval
    (((corruptRouter ∅ (jucSigPlainProtocol m S κ ∅)).handle q).run st)

private def jucCleanKey (m : ℕ) (j : Fin m) (pk : List Bool) : JucState m :=
  { keys := Function.update (fun _ => none) j (some pk) }

private def jucCleanSig (m : ℕ) (j : Fin m) (pk : List Bool)
    (so : Option (List Bool)) : JucState m :=
  { side := Function.update (fun _ => {}) 0
      { slots := Function.update (fun _ => {}) j { sigOut := so } }
    keys := Function.update (fun _ => none) j (some pk) }

private theorem jucCleanSig_none (m : ℕ) (j : Fin m) (pk : List Bool) :
    jucCleanSig m j pk none = jucCleanKey m j pk := by
  simp [jucCleanSig, jucCleanKey, Function.update_eq_self]

private theorem plainRealStep_unfold (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)
    (js : JucState m) (cs : SigSlots × (List Bool × List Bool) × Bool) :
    plainRealStep m S κ q (js, cs) =
      (Machine.closeEval
        ((corruptRouter ∅ (sigProtocol S κ ∅)).runFrom
          (((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle q).run js) cs)).map
        (Equiv.prodAssoc _ _ _) := by
  have hfun : ∀ {α β γ : Type} (f : α → β),
      (fun p : α × γ => (f p.1, p.2)) = Prod.map f id := fun _ => rfl
  have finish : ∀ {NQ NR S₁ : Type} (f : NQ → NR)
      (p : ProbOracleComp (protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit)) (NQ × S₁)),
      Machine.closeEval (Prod.map f id <$> (Equiv.prodAssoc _ _ _ <$>
        (corruptRouter ∅ (sigProtocol S κ ∅)).runFrom p cs)) =
      PMF.map (Equiv.prodAssoc _ _ _) (Machine.closeEval
        ((corruptRouter ∅ (sigProtocol S κ ∅)).runFrom (Prod.map f id <$> p) cs)) := by
    intro NQ NR S₁ f p
    erw [Machine.runFrom_map, Machine.closeEval_map, Machine.closeEval_map,
      Machine.closeEval_map]
    simp only [PMF.map_comp]; rfl
  rcases q with ⟨i, req⟩ | qn
  · simp only [plainRealStep, corruptRouter, jucSigPlainProtocol, compose, Finset.notMem_empty,
      ↓reduceIte, Machine.comp, routeCorrupt]
    dsimp only [StateT.run]; erw [Machine.closeEval_map]; rfl
  · cases qn with
    | inl p =>
      simp only [plainRealStep, corruptRouter, routeNet, jucSigPlainProtocol, compose,
        Finset.notMem_empty, ↓reduceIte, Machine.comp, routeCorrupt]
      erw [StateT.run_pure, StateT.run_pure, Machine.runFrom_pure, Machine.closeEval_pure,
        PMF.pure_map]; rfl
    | inr qs =>
      rcases qs with j | (ij | tk) <;>
        (simp only [plainRealStep, corruptRouter, routeNet, jucSigPlainProtocol, compose,
           Machine.comp, routeCorrupt]
         erw [StateT.run_map, StateT.run_map, hfun Sum.inr]
         dsimp only [StateT.run]; exact finish Sum.inr _)

private theorem plainRealStep_party {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) (js : JucState m)
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    plainRealStep m S κ (.inl (i, req)) (js, sl, keys, reg) =
      let r0 := sl.onInput (if reg then some keys.1 else none) i (sigPoll i)
      let p1 := js.onParty r0.1 i req
      PMF.pure (p1.1, (p1.2, r0.2, keys, reg)) := by
  erw [plainRealStep_unfold, jucHybrid_handle_party, Machine.runFrom_bind, Machine.runFrom_query,
    sigStep_party, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem plainRealStep_keyNet {m : ℕ} (j : Fin m) (S : WordSignatureScheme) (κ : ℕ)
    (js : JucState m) (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    plainRealStep m S κ (.inr (.inr (.inl (.key j)))) (js, sl, keys, reg) =
      let r0 := sl.onInput (if reg then some keys.1 else none) 0 (sigPoll 0)
      if ((js.side 0).collect r0.1).slots j |>.keyGenPending then
        let r1 := r0.2.onInput (if reg then some keys.1 else none) 0 .keyGen
        let r2 := r1.2.onInput (if reg then some keys.1 else none) 0 .pollKey
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          (js.fetchKey r0.1 j (sigKeyOf r2.1), r2.2, keys, reg))
      else
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side 0 ((js.side 0).collect r0.1) },
            r0.2, keys, reg)) := by
  erw [plainRealStep_unfold, jucHybrid_handle_key, Machine.runFrom_bind, Machine.runFrom_query,
    sigStep_party, pure_bind]
  by_cases hkg : (((js.side 0).collect (sl.onInput (if reg then some keys.1 else none)
      0 (sigPoll 0)).1).slots j).keyGenPending = true
  · simp only [hkg, ↓reduceIte]
    erw [Machine.runFrom_bind, Machine.runFrom_query, sigStep_party, pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query, sigStep_party, pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  · simp only [hkg, Bool.false_eq_true, ↓reduceIte]
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem plainRealStep_submitNet {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (i : Fin 2) (j : Fin m) (js : JucState m) (sl : SigSlots)
    (keys : List Bool × List Bool) (reg : Bool) :
    plainRealStep m S κ (.inr (.inr (.inl (.submit i j)))) (js, sl, keys, reg) =
      let r0 := sl.onInput (if reg then some keys.1 else none) i (sigPoll i)
      match ((js.side i).collect r0.1).next i j with
      | some x =>
        let r1 := r0.2.onInput (if reg then some keys.1 else none) i x
        let sd' := { (js.side i).collect r0.1 with active := some j }
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side i sd' }, r1.2, keys, reg))
      | none =>
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side i ((js.side i).collect r0.1) },
            r0.2, keys, reg)) := by
  erw [plainRealStep_unfold, jucHybrid_handle_submit, Machine.runFrom_bind, Machine.runFrom_query,
    sigStep_party, pure_bind]
  dsimp only
  rcases h : ((js.side i).collect
    (sl.onInput (if reg then some keys.1 else none) i (sigPoll i)).1).next i j with _ | x
  · erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl
  · erw [Machine.runFrom_bind, Machine.runFrom_query, sigStep_party, pure_bind,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem plainRealStep_tickKeyGen {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (js : JucState m) (keys : List Bool × List Bool) :
    plainRealStep m S κ (.inr (.inr (.inr (.inr .tickKeyGen))))
        (js, { keyGenPending := true }, keys, false) =
      PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR), (js, {}, keys, true)) := by
  erw [plainRealStep_unfold, jucHybrid_handle_tick, Machine.runFrom_bind, Machine.runFrom_query,
    sigStep_tickKeyGen, pure_bind, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem plainRealStep_tickSign {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (js : JucState m) (msg : List Bool) (keys : List Bool × List Bool) :
    plainRealStep m S κ (.inr (.inr (.inr (.inr .tickSign))))
        (js, { pendingSign := some msg }, keys, true) =
      (S.sign keys.2 msg).eval.map fun sig =>
        ((.inr (.inr (.inr ())) : JucPlainRoutedR), (js, { sigOut := some sig }, keys, true)) := by
  erw [plainRealStep_unfold, jucHybrid_handle_tick, Machine.runFrom_bind, Machine.runFrom_query,
    sigStep_tickSign S keys.1 keys.2 msg, Machine.closeEval_bind, Machine.closeEval_bind,
    Machine.closeEval_sample, PMF.map_bind, PMF.bind_bind]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun sig => ?_)
  erw [Machine.closeEval_pure, PMF.pure_bind, Machine.runFrom_pure, Machine.closeEval_pure,
    PMF.pure_map]; rfl

private theorem plainRealStep_tickVerify {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (js : JucState m) (pk' msg sig : List Bool) (keys : List Bool × List Bool) (reg : Bool)
    (so : Option (List Bool) := none) :
    plainRealStep m S κ (.inr (.inr (.inr (.inr .tickVerify))))
        (js, { sigOut := so, pendingVerify := some (pk', msg, sig) }, keys, reg) =
      PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR),
        (js, { sigOut := so, verifyOut := some (S.verify pk' msg sig) }, keys, reg)) := by
  erw [plainRealStep_unfold, jucHybrid_handle_tick, Machine.runFrom_bind, Machine.runFrom_query,
    sigStep_tickVerify S keys.1 keys.2 pk' msg sig so reg, pure_bind, Machine.runFrom_pure,
    Machine.closeEval_pure, PMF.pure_map]; rfl

private theorem plainRealStep_keyPhase {m : ℕ} (j : Fin m) (S : WordSignatureScheme) (κ : ℕ)
    (pk sk : List Bool) :
    (plainRealStep m S κ (.inl (0, ⟨j, .keyGen⟩)) ({}, {}, (pk, sk), false)).bind
      (fun p1 => (plainRealStep m S κ (.inr (.inr (.inl (.key j)))) p1.2).bind
      (fun p2 => (plainRealStep m S κ (.inr (.inr (.inr (.inr .tickKeyGen)))) p2.2).bind
      (fun p3 => (plainRealStep m S κ (.inr (.inr (.inl (.key j)))) p3.2).bind
      (fun p4 => plainRealStep m S κ (.inl (0, ⟨j, .pollKey⟩)) p4.2)))) =
      PMF.pure (some (.key pk), (jucCleanKey m j pk, {}, (pk, sk), true)) := by
  let j1 := (({} : JucState m).onParty none 0 ⟨j, .keyGen⟩).2
  have hj1 : ((j1.side 0).slots j).keyGenPending = true := by
    simp [j1, JucState.onParty, JucSide.collect, SigSlots.onInput, SigSlots.onSigner]
  let j2 := j1.fetchKey none j none
  have hj2 : ((j2.side 0).slots j).keyGenPending = true := by
    simpa [j2, JucState.fetchKey, JucSide.collect] using hj1
  have hclean : j2.fetchKey none j (some pk) = jucCleanKey m j pk := by
    dsimp only [j2, j1, JucState.fetchKey, JucState.onParty, JucSide.collect, SigSlots.onInput,
      SigSlots.onSigner, jucCleanKey]
    simp [Function.update_idem, Function.update_eq_self]
  dsimp only [j1, j2] at hj1 hj2 hclean
  rw [plainRealStep_party]; simp only [PMF.pure_bind]
  rw [plainRealStep_keyNet]
  simp only [sigPoll, Option.map, SigSlots.onInput, SigSlots.onSigner, JucSide.collect, hj1,
    ↓reduceIte, Bool.not_false, Option.isNone_none, Bool.true_and, Bool.false_eq_true,
    PMF.pure_bind]
  rw [plainRealStep_tickKeyGen, PMF.pure_bind]
  rw [plainRealStep_keyNet]
  simp only [sigPoll, Option.map, SigSlots.onInput, SigSlots.onSigner, JucSide.collect, hj2,
    ↓reduceIte, sigKeyOf, hclean, PMF.pure_bind]
  rw [plainRealStep_party]; simp [jucCleanKey, JucState.onParty, JucSide.collect,
    SigSlots.onInput, SigSlots.onSigner, sigPoll]

private theorem plainRealStep_signPhase {m : ℕ} (j : Fin m) (S : WordSignatureScheme) (κ : ℕ)
    (pk sk msg : List Bool) (so : Option (List Bool)) :
    (plainRealStep m S κ (.inl (0, ⟨j, .sign msg⟩))
        (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)).bind
      (fun p1 => (plainRealStep m S κ (.inr (.inr (.inl (.submit 0 j)))) p1.2).bind
      (fun p2 => (plainRealStep m S κ (.inr (.inr (.inr (.inr .tickSign)))) p2.2).bind
      (fun p3 => plainRealStep m S κ (.inl (0, ⟨j, .pollSign⟩)) p3.2))) =
      (S.sign sk (tagSession j msg)).eval.map fun sig =>
        (some (SigOutput.signature sig),
          (jucCleanSig m j pk (some sig), { sigOut := some sig }, (pk, sk), true)) := by
  let js0 := jucCleanSig m j pk so
  let js1 := (js0.onParty (so.map SigOutput.signature) 0 ⟨j, .sign msg⟩).2
  have hc1 : (js1.side 0).collect (so.map SigOutput.signature) = js1.side 0 := by
    cases so <;> simp [js1, js0, jucCleanSig, JucState.onParty, JucSide.collect]
  have hnext : (js1.side 0).next 0 j = some (.sign (tagSession j msg)) := by
    cases so <;> simp [js1, js0, jucCleanSig, JucSide.next, JucState.onParty, JucSide.collect,
      SigSlots.onInput, SigSlots.onSigner, SigSlots.unanswered, tagInput]
  let js2 : JucState m :=
    { js1 with side := Function.update js1.side 0 { js1.side 0 with active := some j } }
  have hclean : ∀ sig : List Bool,
      (js2.onParty (some (SigOutput.signature sig)) 0 ⟨j, .pollSign⟩).2 =
        jucCleanSig m j pk (some sig) := fun sig => by
    dsimp only [js2, js1, js0, jucCleanSig, JucState.onParty, JucSide.collect,
      SigSlots.onInput, SigSlots.onSigner, SigSlots.deliver]
    cases so <;> simp [↓reduceIte, Function.update_self, Function.update_idem]
  dsimp only [js0, js1, js2] at hc1 hnext hclean
  rw [plainRealStep_party]; simp only [sigPoll, ↓reduceIte, SigSlots.onInput, SigSlots.onSigner,
    PMF.pure_bind]
  rw [plainRealStep_submitNet]
  simp only [sigPoll, ↓reduceIte, SigSlots.onInput, SigSlots.onSigner, hc1, hnext,
    Option.isSome_some, Option.isNone_none, Bool.true_and, PMF.pure_bind]
  rw [plainRealStep_tickSign, PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun sig => ?_)
  dsimp only [Function.comp_def]
  rw [plainRealStep_party]; simp only [sigPoll, ↓reduceIte, SigSlots.onInput, SigSlots.onSigner]
  erw [hclean sig]
  cases so <;> simp [jucCleanSig, JucState.onParty, JucSide.collect, SigSlots.onInput,
    SigSlots.onSigner, SigSlots.deliver, Function.update_self, Option.map]

private theorem plainRealStep_verifyPhase {m : ℕ} (j : Fin m) (S : WordSignatureScheme) (κ : ℕ)
    (pk sk msg sig : List Bool) (so : Option (List Bool)) :
    ((plainRealStep m S κ (.inl (1, ⟨j, .verify pk msg sig⟩))
        (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)).bind fun p1 =>
      (plainRealStep m S κ (.inr (.inr (.inl (.submit 1 j)))) p1.2).bind fun p2 =>
      (plainRealStep m S κ (.inr (.inr (.inr (.inr .tickVerify)))) p2.2).bind fun p3 =>
      plainRealStep m S κ (.inl (1, ⟨j, .pollVerify⟩)) p3.2).map
        (fun x => match x.1 with | some (.verified ok) => ok | _ => false) =
      PMF.pure (S.verify pk (tagSession j msg) sig) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hnext : (((jucCleanSig m j pk so).onParty none 1 ⟨j, .verify pk msg sig⟩).2.side 1).next
      1 j = some (.verify pk (tagSession j msg) sig) := by
    simp [jucCleanSig, JucSide.next, JucState.onParty, JucSide.collect, SigSlots.onInput,
      SigSlots.onVerifier, SigSlots.unanswered, tagInput]
  let js1 := ((jucCleanSig m j pk so).onParty none 1 ⟨j, .verify pk msg sig⟩).2
  rw [plainRealStep_party]; simp only [PMF.pure_bind]
  rw [plainRealStep_submitNet]
  simp only [sigPoll, hne, ↓reduceIte, Option.map, SigSlots.onInput, SigSlots.onVerifier,
    JucSide.collect, hnext, Option.isNone_none, PMF.pure_bind]
  rw [plainRealStep_tickVerify S κ _ pk (tagSession j msg) sig (pk, sk) true so, PMF.pure_bind]
  rw [plainRealStep_party]
  simp [jucCleanSig, JucState.onParty, JucSide.collect, SigSlots.onInput, SigSlots.onVerifier,
    SigSlots.deliver, sigPoll, PMF.pure_map]

private theorem runWith_tagForger_eq {m : ℕ} (j : Fin m) (S : WordSignatureScheme)
    (sk : List Bool) {α : Type} (prog : FunctionOracleComp Unit α) (l : List (List Bool)) :
    ProbOracleComp.runWith (fun q st => (S.signingOracle sk q st).eval)
        (ProbOracleComp.simulate
          (fun req : Unit × List Bool =>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), tagSession j req.2))
          prog) l =
      ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (S.signingOracle sk ((), tagSession j q.2) st).eval)
        prog l := by
  induction prog generalizing l with
  | pure a =>
    have hp1 : PFunctor.FreeM.pure a = (pure a : FunctionOracleComp Unit α) := rfl
    rw [hp1, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_pure]
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      have hq : PFunctor.FreeM.liftBind (Sum.inl k) cont =
          ProbOracleComp.sample (ProbComp.unifFin k) >>= cont := rfl
      rw [hq, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
      exact congrArg (PMF.bind _) (funext fun a => ih a l)
    | inr req =>
      have hq : PFunctor.FreeM.liftBind (Sum.inr req) cont =
          ProbOracleComp.query req >>= cont := rfl
      have hs : (S.signingOracle sk ((), tagSession j req.2) l).eval =
          (S.sign sk (tagSession j req.2)).eval.map fun sig =>
            (sig, tagSession j req.2 :: l) := by
        simp only [WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
          SignatureScheme.signingOracleOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
        rfl
      rw [hq, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hs, PMF.bind_map, PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun sig => ih sig (tagSession j req.2 :: l))

private theorem runWith_jucPlainForgerSignHandler (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ : ℕ) (pk sk : List Bool) (req : Unit × List Bool)
    (log : List (List Bool)) (so : Option (List Bool)) :
    ProbOracleComp.runWith (plainRealStep m S κ) (jucPlainForgerSignHandler m j req log)
        (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true) =
      (S.sign sk (tagSession j req.2)).eval.map fun sig =>
        ((sig, req.2 :: log), jucCleanSig m j pk (some sig), { sigOut := some sig },
          (pk, sk), true) := by
  have hsp := congrArg (fun d : PMF (Option SigOutput × PlainRealState m) =>
    d.bind fun x => PMF.pure ((match x.1 with | some (.signature s) => s | _ => [],
      req.2 :: log), x.2)) (plainRealStep_signPhase j S κ pk sk req.2 so)
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def] at hsp
  simp only [jucPlainForgerSignHandler, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  erw [hsp]; rfl

private theorem signLoop_interp_eq (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (forger : Forger) (κ : ℕ) (pk sk : List Bool) :
    let stClean : Option (List Bool) → PlainRealState m := fun so =>
      (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)
    let realOracle : Unit × List Bool → StateT (List (List Bool) × PlainRealState m) PMF
        (List Bool) := fun req st =>
      (ProbOracleComp.runWith (plainRealStep m S κ)
        (jucPlainForgerSignHandler m j req st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2))
    (ProbOracleComp.runWith realOracle (forger κ pk) ([], stClean none)).map
        (fun x => (x.1, x.2.1.map (tagSession j))) =
      ProbOracleComp.runWith
        (fun (q : Unit × List Bool) l => (S.signingOracle sk ((), tagSession j q.2) l).eval)
        (forger κ pk) [] := by
  intro stClean realOracle
  let inv : List (List Bool) × PlainRealState m → Prop := fun st => ∃ so, st.2 = stClean so
  have hpres : ∀ req st, inv st → ∀ a st', (a, st') ∈ (realOracle req st).support → inv st' := by
    rintro req ⟨log, _⟩ ⟨so, rfl⟩ a st' hmem
    supp_cases hmem [realOracle, stClean, runWith_jucPlainForgerSignHandler, PMF.map_comp] with
      ⟨sig, -, -, rfl⟩
    exact ⟨some sig, rfl⟩
  have hstep : ∀ req st, inv st →
      (realOracle req st).map (fun (a, st') => (a, st'.1.map (tagSession j))) =
        (S.signingOracle sk ((), tagSession j req.2) (st.1.map (tagSession j))).eval := by
    rintro req ⟨log, _⟩ ⟨so, rfl⟩
    simp only [realOracle, stClean, runWith_jucPlainForgerSignHandler,
      WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_comp, Function.comp_def, List.map_cons]
    rw [← PMF.bind_pure_comp]; rfl
  exact ProbOracleComp.runWith_map_state_of_invariant realOracle
    (fun (q : Unit × List Bool) (l : List (List Bool)) =>
      (S.signingOracle sk ((), tagSession j q.2) l).eval)
    (fun st => st.1.map (tagSession j)) inv hpres hstep (forger κ pk) ([], stClean none)
    ⟨none, rfl⟩

private theorem eval_exec_jucSigPlain_signLoop (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (forger : Forger) (κ : ℕ) (pk sk : List Bool) :
    let stClean : Option (List Bool) → PlainRealState m := fun so =>
      (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)
    (ProbOracleComp.runWith (plainRealStep m S κ)
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (jucPlainForgerSignHandler m j))
        (forger κ pk)).run []) (stClean none)).bind (fun out =>
      (if out.1.2.contains out.1.1.1 then PMF.pure (false, out.2)
       else ProbOracleComp.runWith (plainRealStep m S κ) (do
         let _ ← queryParty 1 ⟨j, .verify pk out.1.1.1 out.1.1.2⟩
         let _ ← queryAdv (.inr (.inl (.submit 1 j)))
         let _ ← queryAdv (.inr (.inr (.inr .tickVerify)))
         let verReply ← queryParty 1 ⟨j, .pollVerify⟩
         return match verReply with | some (.verified ok) => ok | _ => false) out.2).map
        Prod.fst) =
      (ProbOracleComp.runWith
          (fun (q : Unit × List Bool) l => (S.signingOracle sk ((), tagSession j q.2) l).eval)
          (forger κ pk) []).bind fun out =>
        PMF.pure (!out.2.contains (tagSession j out.1.1) &&
          S.verify pk (tagSession j out.1.1) out.1.2) := by
  intro stClean
  let realOracle : Unit × List Bool → StateT (List (List Bool) × PlainRealState m) PMF
      (List Bool) := fun req st =>
    (ProbOracleComp.runWith (plainRealStep m S κ)
      (jucPlainForgerSignHandler m j req st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2))
  let inv : List (List Bool) × PlainRealState m → Prop := fun st => ∃ so, st.2 = stClean so
  have hpres : ∀ req st, inv st → ∀ a st', (a, st') ∈ (realOracle req st).support → inv st' := by
    rintro req ⟨log, _⟩ ⟨so, rfl⟩ a st' hmem
    supp_cases hmem [realOracle, stClean, runWith_jucPlainForgerSignHandler, PMF.map_comp] with
      ⟨sig, -, -, rfl⟩
    exact ⟨some sig, rfl⟩
  have hinterp := signLoop_interp_eq m j S forger κ pk sk
  rw [ProbOracleComp.runWith_run_interpret, ← hinterp, PMF.bind_map, PMF.bind_map]
  dsimp only [realOracle]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  rcases x with ⟨⟨msg, sig⟩, log, st⟩
  dsimp only [Function.comp_def]
  obtain ⟨so, rfl⟩ := ProbOracleComp.runWith_invariant realOracle inv hpres (forger κ pk)
    ([], stClean none) ⟨none, rfl⟩ (msg, sig) (log, st) hx
  have htagCont : (log.map (tagSession j)).contains (tagSession j msg) = log.contains msg := by
    by_cases hm : msg ∈ log
    · rw [List.contains_iff_mem.mpr (List.mem_map.mpr ⟨msg, hm, rfl⟩),
        List.contains_iff_mem.mpr hm]
    · rw [Bool.eq_false_iff.mpr fun h => hm (List.contains_iff_mem.mp h)]
      rw [Bool.eq_false_iff]; intro h
      obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
      exact hm ((tagSession_injective he).2 ▸ ha)
  rw [htagCont]; cases hmem : log.contains msg
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    dsimp only [stClean]
    rw [← plainRealStep_verifyPhase j S κ pk sk msg sig so, PMF.map_bind]
    simp only [PMF.map_bind, PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun p1 => congrArg (PMF.bind _) (funext fun p2 =>
      congrArg (PMF.bind _) (funext fun p3 => ?_)))
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun p4 => by
      rcases p4 with ⟨r, _⟩; cases r with | none => rfl | some v => cases v <;> rfl)
  · simp

end ConverseReal

/-- In the real execution of `jucSigPlainProtocol m S` with `dummyAdversary` and `C = ∅`,
`jucPlainForgerEnv m j forger` reproduces the exact output distribution of
`S.eufCmaGame (tagForger j forger) κ`. -/
theorem eval_exec_jucSigPlain_jucPlainForgerEnv (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (forger : Forger) (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) ∅
        (jucPlainForgerEnv m j forger) κ z).eval =
      ProbComp.eval (S.eufCmaGame (tagForger j forger) κ) := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  have hinit : (corruptRouter ∅ (jucSigPlainProtocol m S κ ∅)).init.eval =
      (S.keyGen κ).eval.bind fun keys => PMF.pure ({}, {}, keys, false) := by
    dsimp only [corruptRouter, jucSigPlainProtocol, compose, hybridWrap, jucSigHybrid,
      sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
      sigResource, Machine.comp]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  erw [hinit, PMF.bind_bind]
  rw [WordSignatureScheme.eufCmaGame, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨pk, sk⟩ => ?_)
  erw [PMF.pure_bind]
  let stClean : PlainRealState m := (jucCleanSig m j pk none, { sigOut := none }, (pk, sk), true)
  have hkey : ProbOracleComp.runWith (plainRealStep m S κ)
      (jucPlainForgerEnv m j forger κ z) ({}, {}, (pk, sk), false) =
      (ProbOracleComp.runWith (plainRealStep m S κ)
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (jucPlainForgerSignHandler m j))
          (forger κ pk)).run []) stClean).bind fun out =>
        if out.1.2.contains out.1.1.1 then PMF.pure (false, out.2)
        else ProbOracleComp.runWith (plainRealStep m S κ) (do
          let _ ← queryParty 1 ⟨j, .verify pk out.1.1.1 out.1.1.2⟩
          let _ ← queryAdv (.inr (.inl (.submit 1 j)))
          let _ ← queryAdv (.inr (.inr (.inr .tickVerify)))
          let verReply ← queryParty 1 ⟨j, .pollVerify⟩
          return match verReply with | some (.verified ok) => ok | _ => false) out.2 := by
    dsimp only [jucPlainForgerEnv]
    rw [← bind_assoc, ← bind_assoc, ← bind_assoc, ← bind_assoc, ProbOracleComp.runWith_bind]
    conv_lhs =>
      arg 1; simp only [queryParty, queryAdv, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, PMF.bind_bind]; rw [plainRealStep_keyPhase]
    rw [PMF.pure_bind, ← jucCleanSig_none m j pk, ProbOracleComp.runWith_bind]
    dsimp only [stClean]
    refine congrArg (PMF.bind _) (funext fun out => ?_)
    split_ifs
    · simp [ProbOracleComp.runWith_pure]
    · rfl
  erw [hkey, PMF.map_bind, eval_exec_jucSigPlain_signLoop]
  dsimp only [tagForger]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.bind_bind,
    PMF.pure_bind, runWith_tagForger_eq]

section ConverseIdeal

private noncomputable def idealMultiEnvStep (m : ℕ)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)
    (st : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State) :
    PMF (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
        (JucPlainRoutedQ m) JucPlainRoutedR q ×
      (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State) :=
  Machine.closeEval
    (((execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).handle q).run st)

private theorem multiSig_backdoor_preserves (m : ℕ) (j : Fin m)
    (P : Option SigState → Prop) (hnone : P none → P (some { signerCorrupt := false }))
    (hback : ∀ q s, P (some s) → P (some (fsigOnBackdoor q s).2)) (κ : ℕ)
    (j' : Fin m) (sq : SigBackQ) (fs : MultiSessionState 2 (Fin m) SigState)
    (hc : fs.corrupted = ∅) (hfs : P (fs.sessions j))
    {b : RoutedNetR SigOutput SigBackR} {fs' : MultiSessionState 2 (Fin m) SigState}
    (hstep : (b, fs') ∈ (Machine.closeEval
      (((corruptRouter ∅ ((fsig.multiSession (Fin m)).toProtocol κ ∅)).handle
        (.inr (.inr ⟨j', sq⟩))).run fs)).support) :
    fs'.corrupted = ∅ ∧ P (fs'.sessions j) := by
  have hs : Machine.closeEval (((corruptRouter ∅
      ((fsig.multiSession (Fin m)).toProtocol κ ∅)).handle (.inr (.inr ⟨j', sq⟩))).run fs) =
      (lazySessionStep (fsig.init fs.secParam fs.corrupted) (fsig.onBackdoor sq) j'
        fs.sessions fun sessions' => { fs with sessions := sessions' }).eval.map fun p =>
        (.inr p.1, p.2) := by
    erw [corruptRouter_handle_inr_inr]
    simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession]
    erw [StateT.run_map]; dsimp only [StateT.run]
    erw [Machine.closeEval_map, Machine.closeEval_sample]; rfl
  rw [hs] at hstep; supp_cases hstep with ⟨⟨b', fs₁⟩, hstep', hrfl⟩
  rcases hrfl with ⟨rfl, hfsEq⟩
  have ⟨s0, hP0, heq⟩ : ∃ s0 : SigState, (j' = j → P (some s0)) ∧
      (b', fs₁) = ((fsigOnBackdoor sq s0).1,
        ({ fs with sessions := Function.update fs.sessions j' (some (fsigOnBackdoor sq s0).2) } :
          MultiSessionState 2 (Fin m) SigState)) := by
    rcases hopt : fs.sessions j' with _ | s
    · simp only [lazySessionStep, hopt, fsig, hc, Finset.notMem_empty, decide_false, StateT.run,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hstep'
      erw [PMF.mem_support_pure_iff] at hstep'
      exact ⟨{ signerCorrupt := false }, fun hj => hnone ((hj ▸ hopt) ▸ hfs), hc ▸ hstep'⟩
    · simp only [lazySessionStep, hopt, fsig, StateT.run] at hstep'
      erw [PMF.mem_support_pure_iff] at hstep'
      exact ⟨s, fun hj => (hj ▸ hopt) ▸ hfs, hstep'⟩
  have hfs' : fs' = { fs with
      sessions := Function.update fs.sessions j' (some (fsigOnBackdoor sq s0).2) } :=
    hfsEq.symm.trans (Prod.mk.inj heq).2
  rw [hfs']
  by_cases hj : j' = j
  · subst hj; exact ⟨hc, by simpa only [Function.update_self] using hback sq s0 (hP0 rfl)⟩
  · exact ⟨hc, by simpa only [Function.update_of_ne (Ne.symm hj)] using hfs⟩

private theorem runWith_liftNet_multiFsig_preserves (m : ℕ) (j : Fin m) {α : Type}
    (P : Option SigState → Prop) (hnone : P none → P (some { signerCorrupt := false }))
    (hback : ∀ q s, P (some s) → P (some (fsigOnBackdoor q s).2)) (κ : ℕ)
    (prog : ProbOracleComp (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR)) α)
    (fs : MultiSessionState 2 (Fin m) SigState) (hc : fs.corrupted = ∅) (hfs : P (fs.sessions j)) :
    ∀ x ∈ (ProbOracleComp.runWith
        (fun q t => Machine.closeEval
          (((corruptRouter ∅ ((fsig.multiSession (Fin m)).toProtocol κ ∅)).handle (.inr q)).run t))
        prog fs).support,
      x.2.corrupted = ∅ ∧ P (x.2.sessions j) := by
  let step : (q : JucIdealQ m) → MultiSessionState 2 (Fin m) SigState →
      PMF (RoutedNetR SigOutput SigBackR × MultiSessionState 2 (Fin m) SigState) :=
    fun q t => Machine.closeEval
      (((corruptRouter ∅ ((fsig.multiSession (Fin m)).toProtocol κ ∅)).handle (.inr q)).run t)
  change ∀ x ∈ (ProbOracleComp.runWith step prog fs).support,
    x.2.corrupted = ∅ ∧ P (x.2.sessions j)
  induction prog generalizing fs with
  | pure a =>
    intro x hx
    rw [show PFunctor.FreeM.pure a = pure a from rfl,
      ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    cases hx; exact ⟨hc, hfs⟩
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      rw [show PFunctor.FreeM.liftBind (Sum.inl k) cont =
        ProbOracleComp.sample (ProbComp.unifFin k) >>= cont from rfl,
        ProbOracleComp.runWith_sample_bind]
      intro x hx; simp only [PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨a, -, hx'⟩; exact ih a fs hc hfs x hx'
    | inr rq =>
      rw [show PFunctor.FreeM.liftBind (Sum.inr rq) cont =
        ProbOracleComp.query rq >>= cont from rfl,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      intro x hx; simp only [PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨r, fs₁⟩, hstep, hx'⟩
      cases rq with
      | inl p =>
        dsimp only [step, corruptRouter, routeNet] at hstep
        simp only [Finset.notMem_empty, ↓reduceIte] at hstep
        erw [StateT.run_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hstep
        rcases hstep with ⟨rfl, rfl⟩; exact ih (.inl none) fs hc hfs x hx'
      | inr bq =>
        rcases bq with ⟨j', sq⟩
        obtain ⟨hc1, hfs1⟩ := multiSig_backdoor_preserves m j P hnone hback κ j' sq fs hc hfs hstep
        exact ih r fs₁ hc1 hfs1 x hx'

private theorem idealMultiEnvStep_inr_preserves (m : ℕ) (j : Fin m) (P : Option SigState → Prop)
    (hnone : P none → P (some { signerCorrupt := false }))
    (hback : ∀ q s, P (some s) → P (some (fsigOnBackdoor q s).2))
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (q : JucPlainRoutedQ m)
    (st : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State)
    (hc : st.2.corrupted = ∅) (hfs : P (st.2.sessions j))
    {x : JucPlainRoutedR × (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State}
    (hx : x ∈ (idealMultiEnvStep m sim κ (.inr q) st).support) :
    x.2.2.corrupted = ∅ ∧ P (x.2.2.sessions j) := by
  rw [idealMultiEnvStep, execMachine_handle_inr, Machine.closeEval_map] at hx
  supp_cases hx with ⟨y, hy, rfl⟩
  rw [closeEval_runFrom_liftNet] at hy
  exact runWith_liftNet_multiFsig_preserves m j P hnone hback κ (((sim κ ∅).handle q).run st.1)
    st.2 hc hfs y hy

private theorem idealMultiEnvStep_inl (m : ℕ)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (i : Fin 2) (req : SubSessionInput (Fin m) SigInput)
    (st : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State)
    (hc : st.2.corrupted = ∅) :
    idealMultiEnvStep m sim κ (.inl (i, req)) st =
      let s0 := (st.2.sessions req.ssid).getD { signerCorrupt := false }
      let res := fsigOnInput i req.input s0
      PMF.pure (res.1, (st.1, { st.2 with
        sessions := Function.update st.2.sessions req.ssid (some res.2) })) := by
  rw [idealMultiEnvStep, execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i)]
  rcases hopt : st.2.sessions req.ssid with _ | s0 <;>
    · simp only [IdealFunctionality.toProtocol, IdealFunctionality.multiSession, fsig,
        lazySessionStep, hopt, hc, Finset.notMem_empty, decide_false, StateT.run,
        Machine.closeEval]
      uc_norm

private def MultiLogInv (log : List (List Bool)) (fs : SigState) : Prop :=
  fs.signerCorrupt = false ∧ (∀ m, fs.pendingSign = some m → m ∈ log) ∧
    (∀ p ∈ fs.signedPairs, p.2 ∈ log) ∧ fs.pendingVerify = none

private theorem multiLogInv_onBackdoor (log : List (List Bool)) (q : SigBackQ) (fs : SigState)
    (h : MultiLogInv log fs) : MultiLogInv log (fsigOnBackdoor q fs).2 := by
  obtain ⟨hc, hpend, hpairs, hvp⟩ := h
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverKeyGen _ => dsimp only [fsigOnBackdoor]; split_ifs <;> exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverSign _ =>
    dsimp only [fsigOnBackdoor]
    rcases hm : fs.pendingSign with _ | m
    · exact ⟨hc, hpend, hpairs, hvp⟩
    · dsimp only; split_ifs
      · exact ⟨hc, (fun _ h => nomatch h), fun p hp => (List.mem_cons.mp hp).elim
          (fun he => he ▸ hpend m hm) (hpairs p), hvp⟩
      · exact ⟨hc, hpend, hpairs, hvp⟩
  | deliverVerify _ => simp only [fsigOnBackdoor, hvp]; exact ⟨hc, hpend, hpairs, hvp⟩

private def MultiVerifyInv (pk msg : List Bool) (fs : SigState) : Prop :=
  fs.signerCorrupt = false ∧ fs.vk = some pk ∧ hasSignedMsg fs.signedPairs msg = false ∧
    fs.pendingSign ≠ some msg ∧
    (∀ pk' m' s', fs.pendingVerify = some (pk', m', s') → pk' = pk ∧ m' = msg) ∧
    fs.verifyOut ≠ some true

private theorem multiVerifyInv_onBackdoor (pk msg : List Bool) (q : SigBackQ) (fs : SigState)
    (h : MultiVerifyInv pk msg fs) : MultiVerifyInv pk msg (fsigOnBackdoor q fs).2 := by
  obtain ⟨hc, hvk, hns, hps, hvp, hvo⟩ := h
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverKeyGen pk' =>
    simp only [fsigOnBackdoor, SigState.acceptsKey, hvk, Option.isNone_some, Bool.false_and,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverSign sig =>
    dsimp only [fsigOnBackdoor]
    rcases hm : fs.pendingSign with _ | m
    · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
    · dsimp only; split_ifs
      · have hne : m ≠ msg := fun he => hps (by rw [← he]; exact hm)
        have hns' : hasSignedMsg ((sig, m) :: fs.signedPairs) msg = false := by
          change (m == msg || hasSignedMsg fs.signedPairs msg) = false
          rw [beq_eq_false_iff_ne.mpr hne, hns, Bool.false_or]
        exact ⟨hc, hvk, hns', by simp, hvp, hvo⟩
      · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
  | deliverVerify ok =>
    dsimp only [fsigOnBackdoor]
    rcases hv : fs.pendingVerify with _ | ⟨pk', m', s'⟩
    · exact ⟨hc, hvk, hns, hps, hvp, hvo⟩
    · obtain ⟨hpk, hm⟩ := hvp pk' m' s' hv
      have hpair : hasSignedPair fs.signedPairs m' s' = false := by
        rw [hm, Bool.eq_false_iff]; intro hp
        obtain ⟨⟨s₀, m₀⟩, hmem, he⟩ := List.any_eq_true.mp hp
        exact absurd (hns.symm.trans
          (List.any_eq_true.mpr ⟨(s₀, m₀), hmem, (Bool.and_eq_true_iff.mp he).2⟩)) (by decide)
      have hver : (fs.verdict pk' m' s' ok).1 = false := by
        rw [hm] at hpair; rw [hpk, hm]
        simp only [SigState.verdict, hvk, hpair, hc, hns, Bool.false_eq_true, and_false,
          ↓reduceIte, and_self]
      refine ⟨hc, hvk, hns, hps, (fun _ _ _ h => nomatch h), ?_⟩
      simp [hver]

private theorem multiSig_signOracle_pres (m : ℕ) (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (pk : List Bool) :
    let idOracle : Unit × List Bool → StateT (List (List Bool) ×
        (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State) PMF (List Bool) :=
      fun req st => (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
        (jucPlainForgerSignHandler m j req st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2))
    let inv2 : List (List Bool) ×
        (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State → Prop :=
      fun st => st.2.2.corrupted = ∅ ∧
        ∃ s, st.2.2.sessions j = some s ∧ s.vk = some pk ∧ MultiLogInv st.1 s
    ∀ req st, inv2 st → ∀ a st', (a, st') ∈ (idOracle req st).support → inv2 st' := by
  rintro idOracle inv2 req ⟨log, st⟩ ⟨hc, sj, hsome, hvk, hml⟩ a ⟨log', st'⟩ hmem
  supp_cases hmem [idOracle] with ⟨⟨_, _⟩, hstep, -, rfl, rfl⟩
  simp only [jucPlainForgerSignHandler, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hstep
  rw [idealMultiEnvStep_inl m sim κ 0 ⟨j, .sign req.2⟩ st hc] at hstep; dsimp only at hstep
  rw [hsome] at hstep; dsimp only [Option.getD] at hstep; erw [PMF.pure_bind] at hstep
  supp_cases hstep with ⟨⟨_, st2⟩, h2', hstep⟩
  let s1 := (fsigOnInput 0 (.sign req.2) sj).2
  have hs1Vk : s1.vk = some pk := by
    simp only [s1, fsigOnInput, SigSlots.onInput, ↓reduceIte, SigSlots.onSigner]; exact hvk
  have hs1Log : MultiLogInv (req.2 :: log) s1 := by
    obtain ⟨hcs, hpend, hpairs, hvp⟩ := hml
    have hp' : ∀ p ∈ sj.signedPairs, p.2 ∈ req.2 :: log :=
      fun p hp => List.mem_cons_of_mem _ (hpairs p hp)
    simp only [s1, fsigOnInput, SigSlots.onInput, ↓reduceIte, SigSlots.onSigner]
    split_ifs
    · exact ⟨hcs, fun _ hm => by cases hm; exact List.mem_cons_self, hp', hvp⟩
    · exact ⟨hcs, fun m' hm => List.mem_cons_of_mem _ (hpend m' hm), hp', hvp⟩
  let P2 : Option SigState → Prop :=
    fun opt => ∃ s, opt = some s ∧ s.vk = some pk ∧ MultiLogInv (req.2 :: log) s
  have hback2 : ∀ q s, P2 (some s) → P2 (some (fsigOnBackdoor q s).2) := by
    rintro q s ⟨s', hs', hsvk, hslog⟩; cases hs'
    refine ⟨_, rfl, ?_, multiLogInv_onBackdoor _ q s hslog⟩
    exact (fsigOnBackdoor_vk_eq_or q s).elim (fun h => h.trans hsvk)
      fun ⟨_, hnone, _⟩ => absurd (hsvk.symm.trans hnone) (Option.some_ne_none pk)
  let st1' : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State :=
    (st.1, { st.2 with sessions := Function.update st.2.sessions j (some s1) })
  have ⟨hc2', hP2⟩ := idealMultiEnvStep_inr_preserves m j P2 (fun ⟨_, h, _⟩ => by cases h)
    hback2 sim κ (.inr (.inl (.submit 0 j))) st1' hc
    (by dsimp only [st1']; rw [Function.update_self]; exact ⟨s1, rfl, hs1Vk, hs1Log⟩) h2'
  rcases hstep with ⟨⟨_, st3⟩, h3', ⟨_, st4⟩, h4', heq1, hstEq⟩
  have ⟨hc3', hP3⟩ := idealMultiEnvStep_inr_preserves m j P2 (fun ⟨_, h, _⟩ => by cases h)
    hback2 sim κ (.inr (.inr (.inr .tickSign))) st2 hc2' hP2 h3'
  rw [idealMultiEnvStep_inl m sim κ 0 ⟨j, .pollSign⟩ st3 hc3'] at h4'
  dsimp only at h4'; erw [PMF.mem_support_pure_iff] at h4'
  obtain ⟨hresEq, rfl⟩ := h4'; rw [hstEq]
  rcases hP3 with ⟨s3, hs3, hs3vk, hs3log⟩
  refine ⟨hc3', _, Function.update_self .., ?_, ?_⟩
  · erw [hs3]; simp only [fsigOnInput, SigSlots.onInput, SigSlots.onSigner]; exact hs3vk
  · rw [heq1]; erw [hs3]; simp only [fsigOnInput, SigSlots.onInput, SigSlots.onSigner]; exact hs3log

private theorem multiSig_verifyPhase_false (m : ℕ) (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (pk m0 s0' : List Bool) (l0 : List (List Bool))
    (st0 : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State)
    (sj0 : SigState) (hc0 : st0.2.corrupted = ∅) (hsj0 : st0.2.sessions j = some sj0)
    (hvk0 : sj0.vk = some pk) (hlog0 : MultiLogInv l0 sj0) (stEnd : _)
    (hmem : l0.contains m0 = false) :
    (true, stEnd) ∉ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ) (do
      let _ ← queryParty 1 ⟨j, .verify pk m0 s0'⟩
      let _ ← queryAdv (.inr (.inl (.submit 1 j)))
      let _ ← queryAdv (.inr (.inr (.inr .tickVerify)))
      let verReply ← queryParty 1 ⟨j, .pollVerify⟩
      return match verReply with | some (.verified ok) => ok | _ => false) st0).support := by
  intro hver
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure] at hver
  rw [idealMultiEnvStep_inl m sim κ 1 ⟨j, .verify pk m0 s0'⟩ st0 hc0] at hver
  dsimp only at hver; rw [hsj0] at hver; dsimp only [Option.getD] at hver
  erw [PMF.pure_bind] at hver
  supp_cases hver with ⟨⟨_, st5⟩, h5, hver⟩
  rcases hver with ⟨⟨_, st6⟩, h6, ⟨verReply, stEnd'⟩, h7, hvr, rfl⟩
  obtain ⟨hcs0, hpend0, hpairs0, hvp0⟩ := hlog0
  have hnotmem : m0 ∉ l0 := fun hm => by rw [List.contains_iff_mem.mpr hm] at hmem; cases hmem
  have hns0 : hasSignedMsg sj0.signedPairs m0 = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
    exact hnotmem (beq_iff_eq.mp he ▸ hpairs0 p hp)
  let fsVerify : SigState := (fsigOnInput 1 (.verify pk m0 s0') sj0).2
  have hfsVerify : fsVerify =
      { sj0 with pendingVerify := some (pk, m0, s0'), verifyOut := none } := by
    simp only [fsVerify, fsigOnInput, SigSlots.onInput, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, SigSlots.onVerifier, hvp0, Option.isNone_none]
  have hpre5 : MultiVerifyInv pk m0 fsVerify := by
    rw [hfsVerify]
    refine ⟨hcs0, hvk0, hns0, (fun hm => hnotmem (hpend0 m0 hm)), ?_, by simp⟩
    intro pk' m' s' he; simp only [Option.some.injEq, Prod.mk.injEq] at he
    exact ⟨he.1.symm, he.2.1.symm⟩
  let Pver : Option SigState → Prop := fun opt => ∃ s, opt = some s ∧ MultiVerifyInv pk m0 s
  have hbackV : ∀ q s, Pver (some s) → Pver (some (fsigOnBackdoor q s).2) := by
    rintro q s ⟨s', hs', hs⟩; cases hs'; exact ⟨_, rfl, multiVerifyInv_onBackdoor pk m0 q s hs⟩
  let stV : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State :=
    (st0.1, { st0.2 with sessions := Function.update st0.2.sessions j (some fsVerify) })
  have ⟨hc5, hP5⟩ := idealMultiEnvStep_inr_preserves m j Pver (fun ⟨_, h, _⟩ => by cases h)
    hbackV sim κ (.inr (.inl (.submit 1 j))) stV hc0
    (by dsimp only [stV]; rw [Function.update_self]; exact ⟨fsVerify, rfl, hpre5⟩) h5
  have ⟨hc6, hP6⟩ := idealMultiEnvStep_inr_preserves m j Pver (fun ⟨_, h, _⟩ => by cases h)
    hbackV sim κ (.inr (.inr (.inr .tickVerify))) st5 hc5 hP5 h6
  erw [idealMultiEnvStep_inl m sim κ 1 ⟨j, .pollVerify⟩ st6 hc6,
    PMF.mem_support_pure_iff] at h7
  rcases h7 with ⟨rfl, rfl⟩
  have hok := hvr.symm
  rcases hP6 with ⟨s6, hs6, hmv6⟩
  erw [hs6] at hok; dsimp only [Option.getD] at hok
  simp only [fsigOnInput, SigSlots.onInput, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    SigSlots.onVerifier] at hok
  rcases hres : s6.verifyOut with _ | (_ | _)
  · rw [hres] at hok; cases hok
  · rw [hres] at hok; cases hok
  · exact hmv6.2.2.2.2.2 hres

private def jucPlainForgerVerify (m : ℕ) (j : Fin m) (forger : Forger) (κ : ℕ)
    (pk : List Bool) : ProbOracleComp (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR) Bool := do
  let out ← (OracleComp.interpret (OracleComp.sumHandler
    (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
    (jucPlainForgerSignHandler m j)) (forger κ pk)).run []
  if out.2.contains out.1.1 then return false
  else
    let _ ← queryParty 1 ⟨j, .verify pk out.1.1 out.1.2⟩
    let _ ← queryAdv (.inr (.inl (.submit 1 j)))
    let _ ← queryAdv (.inr (.inr (.inr .tickVerify)))
    let verReply ← queryParty 1 ⟨j, .pollVerify⟩
    return match verReply with | some (.verified ok) => ok | _ => false

private theorem multiSig_keyPhase_step {m : ℕ} (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (forger : Forger) (κ : ℕ) (z : List Bool) (sA0 : (sim κ ∅).State) (stEnd : _) :
    let fsInit : MultiSessionState 2 (Fin m) SigState :=
      { secParam := κ, corrupted := ∅, sessions := fun _ => none }
    (true, stEnd) ∈ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerEnv m j forger κ z) (sA0, fsInit)).support →
    ∃ st4 : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State,
      (true, stEnd) ∈ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ) (do
        let keyReply ← queryParty 0 ⟨j, .pollKey⟩
        match keyReply with
        | some (.key pk) => jucPlainForgerVerify m j forger κ pk
        | _ => return false) st4).support ∧
      st4.2.corrupted = ∅ ∧ ∀ s, st4.2.sessions j = some s → MultiLogInv [] s := by
  intro fsInit hsupp
  let sKey := (fsigOnInput 0 .keyGen { signerCorrupt := false }).2
  let st1 : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State :=
    (sA0, { fsInit with sessions := Function.update fsInit.sessions j (some sKey) })
  have hstep1 : ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerEnv m j forger κ z) (sA0, fsInit) =
      (idealMultiEnvStep m sim κ (.inr (.inr (.inl (.key j)))) st1).bind fun p2 =>
      (idealMultiEnvStep m sim κ (.inr (.inr (.inr (.inr .tickKeyGen)))) p2.2).bind fun p3 =>
      (idealMultiEnvStep m sim κ (.inr (.inr (.inl (.key j)))) p3.2).bind fun p4 =>
        ProbOracleComp.runWith (idealMultiEnvStep m sim κ) (do
          let keyReply ← queryParty 0 ⟨j, .pollKey⟩
          match keyReply with
          | some (.key pk) => jucPlainForgerVerify m j forger κ pk
          | _ => return false) p4.2 := by
    dsimp only [jucPlainForgerEnv, jucPlainForgerVerify, queryParty, queryAdv]
    erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      idealMultiEnvStep_inl m sim κ 0 ⟨j, .keyGen⟩ (sA0, fsInit) rfl]; dsimp only
    erw [PMF.pure_bind]; rfl
  supp_cases hsupp [hstep1] with ⟨⟨_, st2⟩, h2, ⟨_, st3⟩, h3, ⟨_, st4⟩, h4, hsupp⟩
  let Plog : Option SigState → Prop := fun opt => ∀ s, opt = some s → MultiLogInv [] s
  have hnoneLog : Plog none → Plog (some { signerCorrupt := false }) :=
    fun _ _ h => by cases h; simp [MultiLogInv]
  have hbackLog : ∀ q s, Plog (some s) → Plog (some (fsigOnBackdoor q s).2) :=
    fun q s hs _ hs' => by cases hs'; exact multiLogInv_onBackdoor [] q s (hs s rfl)
  have hlogInit : MultiLogInv [] sKey := by
    simp [sKey, MultiLogInv, fsigOnInput, SigSlots.onInput, SigSlots.onSigner]
  have ⟨hc2, hlog2⟩ := idealMultiEnvStep_inr_preserves m j Plog hnoneLog hbackLog sim κ _ _ rfl
    (fun _ hs => by dsimp only [st1, fsInit] at hs; erw [Function.update_self] at hs
                    cases hs; exact hlogInit) h2
  have ⟨hc3, hlog3⟩ := idealMultiEnvStep_inr_preserves m j Plog hnoneLog hbackLog
    sim κ _ st2 hc2 hlog2 h3
  have ⟨hc4, hlog4⟩ := idealMultiEnvStep_inr_preserves m j Plog hnoneLog hbackLog
    sim κ _ st3 hc3 hlog3 h4
  exact ⟨st4, hsupp, hc4, hlog4⟩

private theorem multiSig_keyPhase_false {m : ℕ} (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (forger : Forger) (κ : ℕ) (z : List Bool) (sA0 : (sim κ ∅).State) (stEnd : _) :
    let fsInit : MultiSessionState 2 (Fin m) SigState :=
      { secParam := κ, corrupted := ∅, sessions := fun _ => none }
    (true, stEnd) ∈ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerEnv m j forger κ z) (sA0, fsInit)).support →
    ∃ (pk : List Bool) (fsPoll : SigState)
      (st4' : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State),
      st4'.2.corrupted = ∅ ∧
      st4'.2.sessions j = some (fsigOnInput 0 .pollKey fsPoll).2 ∧
      (fsigOnInput 0 .pollKey fsPoll).2.vk = some pk ∧
      MultiLogInv [] (fsigOnInput 0 .pollKey fsPoll).2 ∧
      (true, stEnd) ∈ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
        (jucPlainForgerVerify m j forger κ pk) st4').support := by
  intro fsInit hsupp
  obtain ⟨st4, hsupp, hc4, hlog4⟩ := multiSig_keyPhase_step j sim forger κ z sA0 stEnd hsupp
  rcases st4 with ⟨st4a, st4b⟩
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    idealMultiEnvStep_inl m sim κ 0 ⟨j, .pollKey⟩ (st4a, st4b) hc4] at hsupp
  dsimp only at hsupp; erw [PMF.pure_bind] at hsupp
  let fsPoll := st4b.sessions j |>.getD { signerCorrupt := false }
  have hlogPoll : MultiLogInv [] fsPoll := by
    rcases hopt : st4b.sessions j with _ | s4
    · have hfp : fsPoll = { signerCorrupt := false } := by dsimp only [fsPoll]; erw [hopt]; rfl
      rw [hfp]; simp [MultiLogInv]
    · have hfp : fsPoll = s4 := by dsimp only [fsPoll]; erw [hopt]; rfl
      rw [hfp]; exact hlog4 s4 hopt
  have hvkEq : (fsigOnInput 0 .pollKey fsPoll).1 = fsPoll.vk.map SigOutput.key := by
    simp [fsigOnInput, SigSlots.onInput, SigSlots.onSigner]
  dsimp only at hsupp; rw [hvkEq] at hsupp
  rcases hvk1 : fsPoll.vk with _ | pk
  · rw [hvk1, Option.map_none] at hsupp; dsimp only at hsupp
    erw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hsupp; cases hsupp
  · rw [hvk1, Option.map_some] at hsupp; dsimp only at hsupp
    let upd := Function.update st4b.sessions j (some (fsigOnInput 0 .pollKey fsPoll).2)
    let st4' : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State :=
      (st4a, { st4b with sessions := upd })
    refine ⟨pk, fsPoll, st4', hc4, Function.update_self .., ?_, ?_, hsupp⟩
    · simpa [fsigOnInput, SigSlots.onInput, SigSlots.onSigner] using hvk1
    · obtain ⟨h1, h2, h3, h4⟩ := hlogPoll
      exact ⟨h1, fun _ hm => h2 _ hm, fun _ hp => h3 _ hp, h4⟩

end ConverseIdeal

/-- In the ideal execution of `fsig.multiSession (Fin m)` against **any** simulator `sim` (no
efficiency assumption) at `C = ∅`, `jucPlainForgerEnv m j forger` outputs `false` with probability
`1`. -/
theorem eval_exec_multiSig_jucPlainForgerEnv (m : ℕ) (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (forger : Forger) (κ : ℕ) (z : List Bool) :
    (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
        (jucPlainForgerEnv m j forger) κ z).eval = PMF.pure false := by
  suffices hnt : true ∉ (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
      (jucPlainForgerEnv m j forger) κ z).eval.support by
    have ht : (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
        (jucPlainForgerEnv m j forger) κ z).eval true = 0 := by
      simpa only [PMF.mem_support_iff, not_not] using hnt
    have hsum := (tsum_fintype _).symm.trans
      (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
        (jucPlainForgerEnv m j forger) κ z).eval.tsum_coe
    rw [Fintype.sum_bool, ht, zero_add] at hsum; ext b; cases b <;> simp [hsum, ht]
  rw [exec, SSP.eval_run_eq_runWith]; intro htrue
  supp_cases htrue with ⟨⟨sA0, fs0⟩, hinit, ⟨b, stEnd⟩, hsupp, hb⟩
  supp_cases hinit [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, IdealFunctionality.multiSession]
  subst hb
  obtain ⟨pk, fsPoll, st4', hc4', hs4', hvk4', hlog4', hloop⟩ :=
    multiSig_keyPhase_false j sim forger κ z sA0 stEnd hsupp
  dsimp only [jucPlainForgerVerify] at hloop
  rw [ProbOracleComp.runWith_bind] at hloop
  supp_cases hloop with ⟨⟨⟨⟨m0, s0'⟩, _⟩, _⟩, hf, hver⟩
  have hf' := ProbOracleComp.runWith_run_interpret (Hidden := List (List Bool))
    (jucPlainForgerSignHandler m j) (idealMultiEnvStep m sim κ) (forger κ pk) [] st4' ▸ hf
  supp_cases hf' with ⟨⟨⟨_, _⟩, l0, st0⟩, hf0, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  let idOracle : Unit × List Bool → StateT (List (List Bool) ×
      (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State) PMF (List Bool) :=
    fun req st => (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerSignHandler m j req st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2))
  let inv2 : List (List Bool) ×
      (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State → Prop :=
    fun st => st.2.2.corrupted = ∅ ∧
      ∃ s, st.2.2.sessions j = some s ∧ s.vk = some pk ∧ MultiLogInv st.1 s
  have hinv4' : inv2 ([], st4') := ⟨hc4', (fsigOnInput 0 .pollKey fsPoll).2, hs4', hvk4', hlog4'⟩
  obtain ⟨hc0, sj0, hsj0, hvk0, hlog0⟩ := ProbOracleComp.runWith_invariant idOracle inv2
    (multiSig_signOracle_pres m j sim κ pk) (forger κ pk) ([], st4') hinv4' (m0, s0') (l0, st0) hf0
  dsimp only at hver
  rcases hmem : l0.contains m0 with _ | _
  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hver
    exact multiSig_verifyPhase_false m j sim κ pk m0 s0' l0 st0 sj0 hc0 hsj0 hvk0 hlog0 stEnd
      hmem hver
  · simp only [hmem, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hver
    cases hver

/-- Exact distinguishing advantage equality: for every simulator `sim` on
`fsig.multiSession (Fin m)`, `jucPlainForgerEnv m j forger` achieves distinguishing advantage
against `jucSigPlainProtocol m S` equal to
`Game.succProbability (ProbComp.eval (S.eufCmaGame (tagForger j forger) κ))`. -/
theorem advantage_jucSigPlain_jucPlainForgerEnv (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (forger : Forger) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (ucDummyGame (jucSigPlainProtocol m S) ⟨∅, jucPlainForgerEnv m j forger, z⟩ κ)
      (ucGame (fsig.multiSession (Fin m)).toProtocol sim
        ⟨∅, jucPlainForgerEnv m j forger, z⟩ κ) =
      Game.succProbability (ProbComp.eval (S.eufCmaGame (tagForger j forger) κ)) := by
  simp only [ucDummyGame, ucGame, eval_exec_jucSigPlain_jucPlainForgerEnv,
    eval_exec_multiSig_jucPlainForgerEnv, Game.advantage_pure_false]

section ConversePPT

private abbrev jucEnvPartyCall (m : ℕ) [NeZero m] (limit : ℕ)
    (q : Fin 2 × SubSessionInput (Fin m) SigInput) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel
      (Option SigOutput) :=
  (jucPartyPort m).replyDecoder.decode <$>
    (List.take limit <$> ProbOracleComp.query (Sum.inl (), (jucPartyPort m).query q))

private abbrev jucEnvNetCall (m : ℕ) [NeZero m] (limit : ℕ) (q : JucPlainRoutedQ m) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel
      JucPlainRoutedR :=
  (jucSigPlainNetPort m).replyDecoder.decode <$>
    (List.take limit <$> ProbOracleComp.query (Sum.inr (), (jucSigPlainNetPort m).query q))

private def jucReplyHasKey : Option SigOutput → Bool
  | some (.key _) => true
  | _ => false

private def jucReplyGetKey : Option SigOutput → List Bool
  | some (.key pk) => pk
  | _ => []

private def jucReplyGetSig : Option SigOutput → List Bool
  | some (.signature sig) => sig
  | _ => []

private def jucReplyGetVer : Option SigOutput → Bool
  | some (.verified ok) => ok
  | _ => false

private theorem computable_jucReplySum {m : ℕ} [NeZero m] :
    ComputableInPolyTime
      (fun o : Option SigOutput => o.elim (.inl () : Unit ⊕ List Bool ⊕ List Bool ⊕ Bool)
        fun x => match x with
          | .key pk => .inr (.inl pk)
          | .signature s => .inr (.inr (.inl s))
          | .verified ok => .inr (.inr (.inr ok)))
      (jucPartyPort m).reply
      (encSum encUnit (encSum encBits (encSum encBits encBool))) := by
  let encS := encSum encUnit (encSum encBits (encSum encBits encBool))
  have hg0 : ComputableInPolyTime (fun p : Unit × List Bool => (.inr (.inl p.2) : _))
      (encProd encUnit encBits) encS := by dsimp only [encS]; realize_ppt
  have hg1 : ComputableInPolyTime (fun p : Unit × List Bool => (.inr (.inr (.inl p.2)) : _))
      (encProd encUnit encBits) encS := by dsimp only [encS]; realize_ppt
  have hg2 : ComputableInPolyTime (fun p : Unit × Bool => (.inr (.inr (.inr p.2)) : _))
      (encProd encUnit encBool) encS := by dsimp only [encS]; realize_ppt
  have hinner : ComputableInPolyTime
      (fun x : SigOutput => match x with
        | .key pk => (.inr (.inl pk) : Unit ⊕ List Bool ⊕ List Bool ⊕ Bool)
        | .signature s => .inr (.inr (.inl s))
        | .verified ok => .inr (.inr (.inr ok))) encSigOutput encS := by
    refine ((encSigOutput_elim_polyTime hg0 hg1 hg2).comp
      ((ComputableInPolyTime.const ()).prod ComputableInPolyTime.id')).of_enc_eq fun x => by
      cases x <;> rfl
  change ComputableInPolyTime _ (encSilentOption encSigOutput) encS
  realize_ppt

private theorem computable_jucReplyHasKey (m : ℕ) [NeZero m] :
    ComputableInPolyTime jucReplyHasKey (jucPartyPort m).reply encBool :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const false))).comp computable_jucReplySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_jucReplyGetKey (m : ℕ) [NeZero m] :
    ComputableInPolyTime jucReplyGetKey (jucPartyPort m).reply encBits :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const [])
    (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
      (ComputableInPolyTime.const []))).comp computable_jucReplySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_jucReplyGetSig (m : ℕ) [NeZero m] :
    ComputableInPolyTime jucReplyGetSig (jucPartyPort m).reply encBits :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const [])
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const [])
      (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
        (ComputableInPolyTime.const [])))).comp computable_jucReplySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_jucReplyGetVer (m : ℕ) [NeZero m] :
    ComputableInPolyTime jucReplyGetVer (jucPartyPort m).reply encBool :=
  ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
    (ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
      (ComputableInPolyTime.sumElim (ComputableInPolyTime.const false)
        ComputableInPolyTime.id'))).comp computable_jucReplySum).of_enc_eq fun o => by
    rcases o with _ | (_ | _ | _) <;> rfl

private theorem computable_jucSignQuery (m : ℕ) [NeZero m] (j : Fin m) :
    ComputableInPolyTime
      (fun msg : List Bool =>
        ((0 : Fin 2), (⟨j, SigInput.sign msg⟩ : SubSessionInput (Fin m) SigInput)))
      encBits (jucPartyPort m).query := by
  change ComputableInPolyTime _ encBits (encProd (encFinEnum (Fin 2)) (jucIOPort m).query)
  refine (show ComputableInPolyTime
      (fun msg : List Bool => ((0 : Fin 2), (j, SigInput.sign msg)))
      encBits (encProd (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin m)) encSigInput)) by
    realize_ppt).of_enc_eq fun _ => rfl

private theorem computable_jucVerifyQuery (m : ℕ) [NeZero m] (j : Fin m) :
    ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool =>
        ((1 : Fin 2), (⟨j, SigInput.verify t.1 t.2.1 t.2.2⟩ : SubSessionInput (Fin m) SigInput)))
      (encProd encBits (encProd encBits encBits)) (jucPartyPort m).query := by
  change ComputableInPolyTime _ (encProd encBits (encProd encBits encBits))
    (encProd (encFinEnum (Fin 2)) (jucIOPort m).query)
  refine (show ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool =>
        ((1 : Fin 2), (j, SigInput.verify t.1 t.2.1 t.2.2)))
      _ (encProd (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin m)) encSigInput)) by
    realize_ppt).of_enc_eq fun _ => rfl

private theorem isOraclePPTOn_jucPartyConst (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    (lim : α → ℕ) (hlim : ComputableInPolyTime lim encIn encUnary)
    (q : Fin 2 × SubSessionInput (Fin m) SigInput) :
    IsOraclePPTOn encIn (jucPartyPort m).reply (fun a => jucEnvPartyCall m (lim a) q) :=
  (IsOraclePPTOn.query_take (Sum.inl ()) (ComputableInPolyTime.const _) hlim).map
    (jucPartyPort m).replyDecoder.computableInPolyTime

private theorem isOraclePPTOn_jucNetConst (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    (lim : α → ℕ) (hlim : ComputableInPolyTime lim encIn encUnary)
    (q : JucPlainRoutedQ m) :
    IsOraclePPTOn encIn (jucSigPlainNetPort m).reply (fun a => jucEnvNetCall m (lim a) q) :=
  (IsOraclePPTOn.query_take (Sum.inr ()) (ComputableInPolyTime.const _) hlim).map
    (jucSigPlainNetPort m).replyDecoder.computableInPolyTime

private theorem lowerWith_run_interpret_juc {ι α σ : Type} {E : ι → Type}
    (I : WordInterface E) (limit : ℕ)
    (h : Unit × List Bool → σ → ProbOracleComp E (List Bool × σ))
    (prog : FunctionOracleComp Unit α) (s : σ) :
    ProbOracleComp.lowerWith I limit ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h) prog).run s) =
      (OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (fun req st => ProbOracleComp.lowerWith I limit (h req st))) prog).run s := by
  induction prog generalizing s with
  | pure a => simp [ProbOracleComp.lowerWith, OracleComp.interpret_pure]
  | liftBind q cont ih =>
    cases q with
    | inl k =>
      have heq : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Unit × List Bool) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [heq]
      simp only [OracleComp.interpret_bind, ProbOracleComp.interpret_sample, ProbComp.unifFin,
        OracleComp.interpret_query, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
      exact bind_congr fun a => ih a s
    | inr req =>
      have heq : PFunctor.FreeM.liftBind (Sum.inr req : ℕ ⊕ Unit × List Bool) cont =
          (ProbOracleComp.query req >>= cont) := rfl
      rw [heq]
      simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.query,
        OracleComp.interpret_query, OracleComp.sumHandler, ProbOracleComp.lowerWith_bind]
      exact bind_congr fun (p : List Bool × σ) => ih p.1 p.2

private def envJucSignWord (m : ℕ) [NeZero m] (j : Fin m) (limit : ℕ)
    (req : Unit × List Bool) (log : List (List Bool)) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel
      (List Bool × List (List Bool)) :=
  (fun sigReply => (jucReplyGetSig sigReply, req.2 :: log)) <$>
    (jucEnvPartyCall m limit (0, ⟨j, .sign req.2⟩) >>= fun _ =>
     jucEnvNetCall m limit (.inr (.inl (.submit 0 j))) >>= fun _ =>
     jucEnvNetCall m limit (.inr (.inr (.inr .tickSign))) >>= fun _ =>
     jucEnvPartyCall m limit (0, ⟨j, .pollSign⟩))

private theorem computable_envJucSignOut (m : ℕ) [NeZero m] :
    ComputableInPolyTime
      (fun p : ((EnvParam × List Bool) × (Unit × List Bool) × List (List Bool)) ×
          Option SigOutput =>
        (jucReplyGetSig p.2, p.1.2.1.2 :: p.1.2.2))
      (encProd
        (encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits))
        (jucPartyPort m).reply)
      (encProd encBits (encList encBits)) :=
  let EIn := encProd
    (encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits))
    (jucPartyPort m).reply
  let hid := ComputableInPolyTime.id' (encIn := EIn)
  let hsig := (computable_jucReplyGetSig m).comp hid.snd'
  let hcall : ComputableInPolyTime
      (fun p : ((EnvParam × List Bool) × (Unit × List Bool) × List (List Bool)) ×
          Option SigOutput => p.1.2)
      EIn (encProd (encProd (encFinite Unit) encBits) (encList encBits)) := hid.fst'.snd'
  hsig.prod ((ComputableInPolyTime.cons encBits).comp (hcall.fst'.snd'.prod hcall.snd'))

private theorem computable_envJucSignQuery (m : ℕ) [NeZero m] (j : Fin m) :
    ComputableInPolyTime
      (fun x : (EnvParam × List Bool) × (Unit × List Bool) × List (List Bool) =>
        (jucPartyPort m).query (0, ⟨j, .sign x.2.1.2⟩))
      (encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits))
      encBits :=
  let hid := ComputableInPolyTime.id'
    (encIn := encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits))
  ((computable_jucSignQuery m j).comp hid.snd'.fst'.snd').encoding_comp

private theorem isOraclePPTOn_envJucSignWord (m : ℕ) [NeZero m] (j : Fin m) :
    IsOraclePPTOn
      (encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits))
      (encProd encBits (encList encBits))
      (fun x : (EnvParam × List Bool) × (Unit × List Bool) × List (List Bool) =>
        envJucSignWord m j x.1.1.replyBound x.2.1 x.2.2) := by
  let EIn := encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits)
  let hid := ComputableInPolyTime.id' (encIn := EIn)
  have hlim : ComputableInPolyTime
      (fun x : (EnvParam × List Bool) × (Unit × List Bool) × List (List Bool) =>
        x.1.1.replyBound) EIn encUnary :=
    (show ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary by
      realize_ppt).comp hid.fst'.fst'
  have _ : IsOraclePPTOn EIn (jucPartyPort m).reply
      (fun x => jucEnvPartyCall m x.1.1.replyBound (0, ⟨j, .sign x.2.1.2⟩)) :=
    (IsOraclePPTOn.query_take (Sum.inl ()) (computable_envJucSignQuery m j) hlim).map
      (jucPartyPort m).replyDecoder.computableInPolyTime
  have _ := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inl (.submit 0 j)))
  have _ := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inr (.inr .tickSign)))
  have _ := isOraclePPTOn_jucPartyConst m _ hlim (0, ⟨j, .pollSign⟩)
  have _ := computable_jucSignQuery m j
  have _ := computable_jucReplyGetSig m
  have _ := computable_envJucSignOut m
  realize_ppt [envJucSignWord, encHandlerCall]

private theorem isOraclePPTOn_envJucRun (m : ℕ) [NeZero m] (j : Fin m) {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPTOn (encProd encEnvParam encBits)
      (encProd (encProd encBits encBits) (encList encBits))
      (fun a : EnvParam × List Bool =>
        (OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (envJucSignWord m j a.1.replyBound)) (forger a.1.secParam a.2)).run []) := by
  refine IsOraclePPTOn.run_interpret_preprocess_open_of_cons_le hforger.on
    (entryEncoding := encBits) (operationEncoding := encFinite Unit)
    (prepare := fun a : EnvParam × List Bool => (a.1.secParam, a.2))
    (initial := fun _ => ([] : List (List Bool))) (entryBound := fun _ w => w.length)
    (by realize_ppt) (isOraclePPTOn_envJucSignWord m j) (ComputableInPolyTime.const [])
    (by growth_poly) fun _ req _ _ hres => ?_
  rw [envJucSignWord, OracleComp.mem_supportWith_map_iff] at hres
  obtain ⟨_, _, rfl⟩ := hres
  exact Or.inr ⟨req.2, rfl, le_rfl⟩

private def envJucPost (m : ℕ) [NeZero m] (j : Fin m)
    (p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool)) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel Bool :=
  let ((msg, sig), log) := p.2
  if log.contains msg then pure false
  else jucReplyGetVer <$>
    (jucEnvPartyCall m p.1.1.replyBound (1, ⟨j, .verify p.1.2 msg sig⟩) >>= fun _ =>
     jucEnvNetCall m p.1.1.replyBound (.inr (.inl (.submit 1 j))) >>= fun _ =>
     jucEnvNetCall m p.1.1.replyBound (.inr (.inr (.inr .tickVerify))) >>= fun _ =>
     jucEnvPartyCall m p.1.1.replyBound (1, ⟨j, .pollVerify⟩))

private theorem isOraclePPTOn_envJucPost (m : ℕ) [NeZero m] (j : Fin m) :
    IsOraclePPTOn
      (encProd (encProd encEnvParam encBits) (encProd (encProd encBits encBits) (encList encBits)))
      encBool (envJucPost m j) := by
  let EIn := encProd (encProd encEnvParam encBits)
    (encProd (encProd encBits encBits) (encList encBits))
  have _ := computable_jucVerifyQuery m j
  have _ := computable_jucReplyGetVer m
  have hlim : ComputableInPolyTime
      (fun p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool) =>
        p.1.1.replyBound) EIn encUnary := by dsimp only [EIn]; realize_ppt
  have hp1 : IsOraclePPTOn EIn (jucPartyPort m).reply
      (fun p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool) =>
        jucEnvPartyCall m p.1.1.replyBound (1, ⟨j, .verify p.1.2 p.2.1.1 p.2.1.2⟩)) :=
    (IsOraclePPTOn.query_take (Sum.inl ()) (by dsimp only [EIn]; realize_ppt) hlim).map
      (jucPartyPort m).replyDecoder.computableInPolyTime
  have hn1 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inl (.submit 1 j)))
  have hn2 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inr (.inr .tickVerify)))
  have hp2 := isOraclePPTOn_jucPartyConst m _ hlim (1, ⟨j, .pollVerify⟩)
  have hbranch := (((hp1.seq hn1).seq hn2).seq hp2).map (computable_jucReplyGetVer m)
  exact IsOraclePPTOn.cond (by realize_ppt)
    ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn) hbranch

private def envJucWord (m : ℕ) [NeZero m] (j : Fin m) (forger : Forger) (e : EnvParam) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel Bool :=
  jucEnvPartyCall m e.replyBound (0, ⟨j, .keyGen⟩) >>= fun _ =>
  jucEnvNetCall m e.replyBound (.inr (.inl (.key j))) >>= fun _ =>
  jucEnvNetCall m e.replyBound (.inr (.inr (.inr .tickKeyGen))) >>= fun _ =>
  jucEnvNetCall m e.replyBound (.inr (.inl (.key j))) >>= fun _ =>
  jucEnvPartyCall m e.replyBound (0, ⟨j, .pollKey⟩) >>= fun kr =>
    if jucReplyHasKey kr then
      ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (envJucSignWord m j e.replyBound)) (forger e.secParam (jucReplyGetKey kr))).run []) >>=
          fun out => envJucPost m j ((e, jucReplyGetKey kr), out)
    else pure false

end ConversePPT

/-- Reduction efficiency witness: `jucPlainForgerEnv m j forger` is a uniform strict-PPT UC
environment at `(jucPartyPort m, jucSigPlainNetPort m)` whenever `forger` is uniform strict oracle
PPT. -/
theorem isPPT_jucPlainForgerEnv (m : ℕ) [NeZero m] (j : Fin m) {forger : Forger}
    (hf : IsOraclePPT (encProd encBits encBits) forger) :
    (jucPlainForgerEnv m j forger).IsPPT (jucPartyPort m) (jucSigPlainNetPort m) := by
  have _ := isOraclePPTOn_envJucRun m j hf
  have _ := isOraclePPTOn_envJucPost m j
  have _ := computable_jucReplyHasKey m
  have _ := computable_jucReplyGetKey m
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hp1 := isOraclePPTOn_jucPartyConst m _ hlim (0, ⟨j, .keyGen⟩)
  have hn1 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inl (.key j)))
  have hn2 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inr (.inr .tickKeyGen)))
  have hn3 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inl (.key j)))
  have hp2 := isOraclePPTOn_jucPartyConst m _ hlim (0, ⟨j, .pollKey⟩)
  have hword : IsOraclePPTOn encEnvParam encBool (envJucWord m j forger) := by
    realize_ppt [envJucWord]
  refine hword.of_eq fun e => ?_
  have hql : ∀ limit i req, ProbOracleComp.lowerWith
      (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)) limit (queryParty i req) =
      jucEnvPartyCall m limit (i, req) := fun _ _ _ => rfl
  have hqn : ∀ limit q, ProbOracleComp.lowerWith
      (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)) limit (queryAdv q) =
      jucEnvNetCall m limit q := fun _ _ => rfl
  have hsignEq : (fun req st => ProbOracleComp.lowerWith
      (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)) e.replyBound
      (jucPlainForgerSignHandler m j req st)) = envJucSignWord m j e.replyBound := by
    funext req st
    simp only [jucPlainForgerSignHandler, envJucSignWord, map_eq_bind_pure_comp,
      Function.comp_def, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, hql, hqn,
      bind_assoc]
    congr 1
  simp only [jucPlainForgerEnv, ProbOracleComp.lowerWith_bind, hqn]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun kr => ?_
  rcases kr with _ | (pk | _ | _)
  · rfl
  · simp only [jucReplyHasKey, jucReplyGetKey, ↓reduceIte, envJucPost,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure,
      lowerWith_run_interpret_juc, hql, hqn, hsignEq]
    congr 1
  · rfl
  · rfl

section ConverseReplyFit

private theorem repliesFitOn_query_bind_juc {α State : Type} (S : WordSignatureScheme)
    (κ b cap : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    {q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ}
    {k : (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit) q) → ProbOracleComp _ α}
    {s0 : (corruptRouter ∅ (sigProtocol S κ ∅)).State} {sO : State}
    (hlen : ∀ r s', (r, s') ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty b
          (((corruptRouter ∅ (sigProtocol S κ ∅)).handle q).run s0)) →
      ((WordInterface.exec sigPartyPort sigRealNetPort).reply q r).length ≤ cap)
    (hk : ∀ r s', (r, s') ∈ OracleComp.support
        (ProbOracleComp.lowerWith WordInterface.empty b
          (((corruptRouter ∅ (sigProtocol S κ ∅)).handle q).run s0)) →
      ∀ sO', RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
        WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
        b cap oracle (k r) s' sO') :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
      b cap oracle (ProbOracleComp.query q >>= k) s0 sO :=
  RepliesFitOn.query
    (fun ⟨⟨r, s'⟩, _⟩ hx => hlen r s' (ProbOracleComp.mem_support_of_mem oracle hx))
    (fun ⟨⟨r, s'⟩, sO'⟩ hx => hk r s' (ProbOracleComp.mem_support_of_mem oracle hx) sO')

private theorem repliesFitOn_pure_step_juc {α State : Type} (S : WordSignatureScheme)
    (κ b cap : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    {q : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ}
    {k : (execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit) q) → ProbOracleComp _ α}
    {s0 s1 : (corruptRouter ∅ (sigProtocol S κ ∅)).State} {sO : State}
    {r : execSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
        (RoutedNetR SigOutput Unit) q}
    (hstep : ((corruptRouter ∅ (sigProtocol S κ ∅)).handle q).run s0 = pure (r, s1))
    (hr : ((WordInterface.exec sigPartyPort sigRealNetPort).reply q r).length ≤ cap)
    (hnext : ∀ sO', RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
      b cap oracle (k r) s1 sO') :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
      b cap oracle (ProbOracleComp.query q >>= k) s0 sO := by
  refine repliesFitOn_query_bind_juc S κ b cap oracle (fun r' s' hx => ?_) fun r' s' hx sO' => ?_
  · rw [hstep, ProbOracleComp.lowerWith_pure] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx); exact hr
  · rw [hstep, ProbOracleComp.lowerWith_pure] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx); exact hnext sO'

private theorem sigStep_tickSign_support (S : WordSignatureScheme) (κ b : ℕ)
    (pk sk msg : List Bool) {r s'}
    (hx : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inr (.inr .tickSign))).run
        ({ pendingSign := some msg }, (pk, sk), true)))) :
    ∃ sig ∈ (S.sign sk msg).eval.support,
      r = .inr () ∧ s' = ({ sigOut := some sig }, (pk, sk), true) := by
  rw [sigStep_tickSign] at hx
  erw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample] at hx
  obtain ⟨sig, hsig, hpur⟩ := OracleComp.mem_supportWith_bind_iff.mp hx
  erw [ProbOracleComp.lowerWith_pure] at hpur
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hpur)
  exact ⟨sig, by simpa [ProbOracleComp.support_sample, ProbComp.eval] using hsig, rfl, rfl⟩

private abbrev JucHybridSpec (m : ℕ) :=
  protocolSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
    (RoutedNetQ 2 (SubSessionInput (Fin m) SigInput)
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ))
    (RoutedNetR SigOutput (Unit ⊕ RoutedNetR SigOutput Unit))

private theorem runFrom_juc_bind {m κ : ℕ} {α β : Type}
    (p : ProbOracleComp (JucHybridSpec m) α) (k : α → ProbOracleComp (JucHybridSpec m) β)
    (s : JucState m) :
    (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (p >>= k) s =
      (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom p s >>= fun x : α × JucState m =>
        (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (k x.1) x.2 :=
  Machine.runFrom_bind (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))) p k s

private theorem repliesFitOn_juc_sign_step {β State : Type} (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ b cap L : ℕ) (pk sk msg : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (hsigLen : ∀ sig ∈ (S.sign sk (tagSession j msg)).eval.support, sig.length ≤ L)
    (hbound : L + 4 ≤ cap ∧ 8 ≤ cap) (so : Option (List Bool))
    (hso : ∀ s', so = some s' → s'.length ≤ L)
    (k : List Bool → JucState m → ProbOracleComp _ β)
    (hk : ∀ sig, sig ∈ (S.sign sk (tagSession j msg)).eval.support → ∀ sO',
      RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
        WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
        b cap oracle (k sig (jucCleanSig m j pk (some sig)))
        ({ sigOut := some sig }, (pk, sk), true) sO') :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
        (jucPlainForgerSignHandler m j ((), msg) [] >>= fun p => pure p.1)
        (jucCleanSig m j pk so) >>= fun x => k x.1 x.2)
      ({ sigOut := so }, (pk, sk), true) sO := by
  have hnone : (sigPartyPort.reply none).length ≤ cap := (by decide : _ ≤ 8).trans hbound.2
  have hsigReplyCap : ∀ s' : List Bool, s'.length ≤ L →
      (sigPartyPort.reply (some (.signature s'))).length ≤ cap := fun s' hs' => by
    have : (sigPartyPort.reply (some (.signature s'))).length ≤ s'.length + 4 := by
      simp [sigPartyPort, sigIOPort, WordPort.party, WordPort.ofDecoder,
        encSigOutputPayload, encSigOutput_toSum, encSum, encBits]
    omega
  have hsoCap : (sigPartyPort.reply (so.map SigOutput.signature)).length ≤ cap := by
    cases so with | none => exact hnone | some s' => exact hsigReplyCap s' (hso s' rfl)
  simp only [jucPlainForgerSignHandler, bind_assoc, pure_bind]
  erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_party, bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S { sigOut := so } pk sk true 0 (sigPoll 0)) hsoCap fun _ => ?_; dsimp only
  let js0 := jucCleanSig m j pk so
  let js1 := (js0.onParty (so.map SigOutput.signature) 0 ⟨j, .sign msg⟩).2
  have hc1 : (js1.side 0).collect (so.map SigOutput.signature) = js1.side 0 := by
    cases so <;> simp [js1, js0, jucCleanSig, JucState.onParty, JucSide.collect]
  have hnext : (js1.side 0).next 0 j = some (.sign (tagSession j msg)) := by
    cases so <;> simp [js1, js0, jucCleanSig, JucSide.next, JucState.onParty, JucSide.collect,
      SigSlots.onInput, SigSlots.onSigner, SigSlots.unanswered, tagInput]
  let js2 : JucState m :=
    { js1 with side := Function.update js1.side 0 { js1.side 0 with active := some j } }
  dsimp only [js0, js1] at hc1 hnext; simp only [sigPoll, SigSlots.onInput, SigSlots.onSigner]
  erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_submit, bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S { sigOut := so } pk sk true 0 (sigPoll 0)) hsoCap fun _ => ?_
  dsimp only; simp only [PFunctor.FreeM.bind_eq_bind]; erw [pure_bind]
  simp only [sigPoll, ↓reduceIte, SigSlots.onInput, SigSlots.onSigner, hc1, hnext]; erw [bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S { sigOut := so } pk sk true 0 (.sign (tagSession j msg))) hnone fun _ => ?_
  simp only [SigSlots.onInput, SigSlots.onSigner, Option.isSome_some, Option.isNone_none,
    Bool.true_and, ↓reduceIte]
  erw [pure_bind, runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_tick, bind_assoc]
  refine repliesFitOn_query_bind_juc S κ b cap oracle (q := .inr (.inr .tickSign))
    (fun r s' hx => ?_) fun r s' hx _ => ?_
  · obtain ⟨sig, _, rfl, rfl⟩ := sigStep_tickSign_support S κ b pk sk (tagSession j msg) hx
    exact (by decide : (sigRealNetPort.reply (.inr ())).length ≤ 8).trans hbound.2
  · obtain ⟨sig, hsig, rfl, rfl⟩ := sigStep_tickSign_support S κ b pk sk (tagSession j msg) hx
    dsimp only; erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_party, bind_assoc]
    refine repliesFitOn_pure_step_juc S κ b cap oracle
      (sigStep_party S { sigOut := some sig } pk sk true 0 (sigPoll 0))
      (hsigReplyCap sig (hsigLen sig hsig)) fun sO5 => ?_
    have hpoll : js2.onParty (some (.signature sig)) 0 ⟨j, .pollSign⟩ =
        (some (.signature sig), jucCleanSig m j pk (some sig)) := by
      dsimp only [js2, js1, js0, jucCleanSig, JucState.onParty, JucSide.collect,
        SigSlots.onInput, SigSlots.onSigner, SigSlots.deliver]
      cases so <;> simp [↓reduceIte, Function.update_self, Function.update_idem]
    simp only [sigPoll, ↓reduceIte, Option.map, SigSlots.onInput, SigSlots.onSigner]
    erw [hpoll, Machine.runFrom_pure, pure_bind]; exact hk sig hsig sO5

private theorem repliesFitOn_juc_forger_loop {α β State : Type} (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ b cap M L : ℕ) (pk sk : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (hsigCap : ∀ msg, msg.length ≤ M →
      ∀ sig ∈ (S.sign sk (tagSession j msg)).eval.support, sig.length ≤ L)
    (hbound : L + 4 ≤ cap ∧ 8 ≤ cap)
    (prog : FunctionOracleComp Unit α) (hq : prog.QueriesSatisfy fun req => req.2.length ≤ M)
    (cont : α × List (List Bool) → JucState m → ProbOracleComp _ β)
    (hcont : ∀ (out : α × List (List Bool)) (so : Option (List Bool)) (sO' : State),
      (∀ s', so = some s' → s'.length ≤ L) →
      RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
        WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
        (cont out (jucCleanSig m j pk so)) ({ sigOut := so }, (pk, sk), true) sO')
    (log : List (List Bool)) (so : Option (List Bool))
    (hso : ∀ s', so = some s' → s'.length ≤ L) :
    let H := routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (H.runFrom ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (jucPlainForgerSignHandler m j)) prog).run log) (jucCleanSig m j pk so) >>= fun x =>
        cont x.1 x.2) ({ sigOut := so }, (pk, sk), true) sO := by
  induction prog generalizing log so sO with
  | pure a => exact hcont (a, log) so sO hso
  | liftBind op cont' ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hq
    cases op with
    | inl k =>
      have heq : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Unit × List Bool) cont' =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont') := rfl
      rw [heq]
      simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_sample,
        ProbComp.unifFin, OracleComp.interpret_query, StateT.run_lift, bind_assoc]
      exact RepliesFitOn.coin fun a => ih a sO (hq.2 a) log so hso
    | inr req =>
      have heq : PFunctor.FreeM.liftBind (Sum.inr req : ℕ ⊕ Unit × List Bool) cont' =
          (ProbOracleComp.query req >>= cont') := rfl
      let interp : List Bool → StateT (List (List Bool)) (ProbOracleComp _) α :=
        fun sig => OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (jucPlainForgerSignHandler m j)) (cont' sig)
      have hsub : (jucPlainForgerSignHandler m j req log >>= fun p =>
            (interp p.1).run p.2) =
          ((jucPlainForgerSignHandler m j ((), req.2) [] >>= fun p => pure p.1) >>= fun sig =>
            (interp sig).run (req.2 :: log)) := by
        simp [jucPlainForgerSignHandler, bind_assoc]
      rw [heq]
      simp only [ProbOracleComp.query, OracleComp.interpret_bind, StateT.run_bind,
        OracleComp.interpret_query, OracleComp.sumHandler]
      erw [hsub, Machine.runFrom_bind, bind_assoc]
      exact repliesFitOn_juc_sign_step m j S κ b cap L pk sk req.2 oracle sO
        (hsigCap req.2 hq.1) hbound so hso
        (fun sig js => (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
          ((interp sig).run (req.2 :: log)) js >>= fun x => cont x.1 x.2)
        fun sig hsig sO5 =>
          ih sig sO5 (hq.2 sig) (req.2 :: log) (some sig) fun _ hs' => by
            cases hs'; exact hsigCap req.2 hq.1 sig hsig

private theorem jucPlainForgerEnv_capVerifyPhase {State : Type} (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ b cap : ℕ) (pk sk : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (h8 : 8 ≤ cap) (out : (List Bool × List Bool) × List (List Bool))
    (so : Option (List Bool)) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (if out.2.contains out.1.1 then
        pure false else
        queryParty 1 ⟨j, .verify pk out.1.1 out.1.2⟩ >>= fun _ =>
        queryAdv (.inr (.inl (.submit 1 j))) >>= fun _ =>
        queryAdv (.inr (.inr (.inr .tickVerify))) >>= fun _ =>
        queryParty 1 ⟨j, .pollVerify⟩ >>= fun verReply =>
        pure (match verReply with | some (.verified ok) => ok | _ => false))
        (jucCleanSig m j pk so) >>= fun x => pure x.1) ({ sigOut := so }, (pk, sk), true) sO := by
  have hnone : (sigPartyPort.reply none).length ≤ cap := (by decide : _ ≤ 8).trans h8
  have hunit : (sigRealNetPort.reply (.inr ())).length ≤ cap := (by decide : _ ≤ 8).trans h8
  have hverCap : ∀ vb : Bool, (sigPartyPort.reply (some (.verified vb))).length ≤ cap :=
    fun vb => (by cases vb <;> decide : _ ≤ 8).trans h8
  cases out.2.contains out.1.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_party, bind_assoc]
    refine repliesFitOn_pure_step_juc S κ b cap oracle
      (sigStep_party S { sigOut := so } pk sk true 1 (sigPoll 1)) hnone fun _ => ?_; dsimp only
    let jv1 := ((jucCleanSig m j pk so).onParty none 1 ⟨j, .verify pk out.1.1 out.1.2⟩).2
    have hvn : (jv1.side 1).next 1 j = some (.verify pk (tagSession j out.1.1) out.1.2) := by
      simp [jv1, jucCleanSig, JucSide.next, JucState.onParty, JucSide.collect, SigSlots.onInput,
        SigSlots.onVerifier, SigSlots.unanswered, tagInput]
    dsimp only [jv1] at hvn; simp only [sigPoll, SigSlots.onInput, SigSlots.onVerifier]
    erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_submit, bind_assoc]
    refine repliesFitOn_pure_step_juc S κ b cap oracle
      (sigStep_party S { sigOut := so } pk sk true 1 (sigPoll 1)) hnone fun _ => ?_
    dsimp only; simp only [PFunctor.FreeM.bind_eq_bind]; erw [pure_bind]
    simp only [sigPoll, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Option.map, SigSlots.onInput,
      SigSlots.onVerifier, JucSide.collect, hvn]; erw [bind_assoc]
    refine repliesFitOn_pure_step_juc S κ b cap oracle
      (sigStep_party S { sigOut := so } pk sk true 1
        (.verify pk (tagSession j out.1.1) out.1.2)) hnone fun _ => ?_
    simp only [SigSlots.onInput, SigSlots.onVerifier, Option.isNone_none, ↓reduceIte]
    erw [pure_bind, runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_tick, bind_assoc]
    refine repliesFitOn_pure_step_juc S κ b cap oracle
      (sigStep_tickVerify S pk sk pk (tagSession j out.1.1) out.1.2 so) hunit fun _ => ?_
    dsimp only
    erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_party, bind_assoc]
    refine repliesFitOn_pure_step_juc S κ b cap oracle
      (sigStep_party S { sigOut := so, verifyOut := some (S.verify pk (tagSession j out.1.1)
        out.1.2) } pk sk true 1 (sigPoll 1)) (hverCap _) fun _ => by
        dsimp only; simp only [sigPoll, SigSlots.onInput, SigSlots.onVerifier]
        erw [Machine.runFrom_pure, pure_bind]; exact RepliesFitOn.pure _ _ _
  · simp only [↓reduceIte]; erw [Machine.runFrom_pure, pure_bind]; exact RepliesFitOn.pure false _ _

private theorem jucPlainForgerEnv_capKeyPhase {State : Type} (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ b cap : ℕ) (pk sk : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (hpkCap : (sigPartyPort.reply (some (.key pk))).length ≤ cap) (h8 : 8 ≤ cap)
    (rest : Option SigOutput → ProbOracleComp _ Bool)
    (hcont : ∀ sO', RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
      b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (rest (some (.key pk)))
        (jucCleanSig m j pk none) >>= fun x => pure x.1) ({}, (pk, sk), true) sO') :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (queryParty 0 ⟨j, .keyGen⟩ >>=
        fun _ => queryAdv (.inr (.inl (.key j))) >>= fun _ =>
        queryAdv (.inr (.inr (.inr .tickKeyGen))) >>= fun _ =>
        queryAdv (.inr (.inl (.key j))) >>= fun _ => queryParty 0 ⟨j, .pollKey⟩ >>= rest) {} >>=
        fun x => pure x.1) ({}, (pk, sk), false) sO := by
  have hnone : (sigPartyPort.reply none).length ≤ cap := (by decide : _ ≤ 8).trans h8
  have hunit : (sigRealNetPort.reply (.inr ())).length ≤ cap := (by decide : _ ≤ 8).trans h8
  erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_party, bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S {} pk sk false 0 (sigPoll 0)) hnone fun _ => ?_; dsimp only
  let js1 := (({} : JucState m).onParty none 0 ⟨j, .keyGen⟩).2
  have hjs1 : ((js1.side 0).slots j).keyGenPending = true := by
    simp [js1, JucState.onParty, JucSide.collect, SigSlots.onInput, SigSlots.onSigner]
  dsimp only [js1] at hjs1; simp only [sigPoll, SigSlots.onInput, SigSlots.onSigner]
  erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_key, bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S {} pk sk false 0 (sigPoll 0)) hnone fun _ => ?_
  dsimp only; simp only [PFunctor.FreeM.bind_eq_bind]; erw [pure_bind]
  simp only [sigPoll, ↓reduceIte, Option.map, SigSlots.onInput, SigSlots.onSigner, JucSide.collect,
    hjs1]
  erw [bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S {} pk sk false 0 .keyGen) hnone fun _ => ?_; erw [bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S { keyGenPending := true } pk sk false 0 .pollKey) hnone fun _ => ?_
  let js2 := js1.fetchKey none j none
  have hjs2 : ((js2.side 0).slots j).keyGenPending = true := by
    simpa [js2, JucState.fetchKey, JucSide.collect] using hjs1
  erw [pure_bind, runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_tick, bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle (sigStep_tickKeyGen S pk sk) hunit fun _ => ?_
  dsimp only; erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_key, bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S {} pk sk true 0 (sigPoll 0)) hnone fun _ => ?_
  dsimp only; simp only [PFunctor.FreeM.bind_eq_bind]; erw [pure_bind]
  dsimp only [js2, js1] at hjs2
  simp only [sigPoll, Bool.false_eq_true, ↓reduceIte, Option.map, SigSlots.onInput,
    SigSlots.onSigner, JucSide.collect, show sigKeyOf none = none from rfl, hjs2]
  erw [bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S {} pk sk true 0 .keyGen) hnone fun _ => ?_; erw [bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S {} pk sk true 0 .pollKey) hpkCap fun _ => ?_
  have hclean : js2.fetchKey none j (some pk) = jucCleanKey m j pk := by
    simp [js2, js1, JucState.fetchKey, JucState.onParty, JucSide.collect, SigSlots.onInput,
      SigSlots.onSigner, jucCleanKey, Function.update_idem, Function.update_eq_self]
  simp only [sigKeyOf]; erw [hclean, pure_bind]
  erw [runFrom_juc_bind, Machine.runFrom_query, jucHybrid_handle_party, bind_assoc]
  refine repliesFitOn_pure_step_juc S κ b cap oracle
    (sigStep_party S {} pk sk true 0 (sigPoll 0)) hnone fun sO9 => ?_
  have hpollOut : ((jucCleanKey m j pk).onParty none 0 ⟨j, .pollKey⟩) =
      (some (.key pk), jucCleanKey m j pk) := by
    simp [JucState.onParty, JucSide.collect, jucCleanKey, SigSlots.onInput, SigSlots.onSigner]
  simp only [sigPoll, ↓reduceIte, Option.map, SigSlots.onInput, SigSlots.onSigner, hpollOut]
  erw [← jucCleanSig_none m j pk]; exact hcont sO9

end ConverseReplyFit

/-- Child `sigProtocol S` reachable reply-length cap for
`innerTester (jucSigHybrid m) ∅ (dummyAdversary 2 _ _) (jucPlainForgerEnv m j forger)`. -/
theorem jucPlainForgerEnv_protocolCap (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    {forger : Forger} (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort ∅
      (Computational.innerTester (jucSigHybrid m) ∅ (dummyAdversary 2 _ _)
        (jucPlainForgerEnv m j forger)) := by
  dsimp only [Computational.innerTester]; rw [absorbAdversary_dummy]
  obtain ⟨ck, dk, hkeyLen⟩ := S.keyGen_ppt.length_le
  obtain ⟨cq, dq, hqBound⟩ := hforger.query_bounds
  obtain ⟨cs, ds, hsigLen⟩ := S.sign_ppt.length_le
  let K : ℕ → ℕ := fun κ => ck * (κ + 1) ^ dk
  let M : ℕ → ℕ := fun κ => cq * (κ + K κ + 2) ^ dq
  let L : ℕ → ℕ := fun κ => cs * (2 * K κ + (m + M κ) + 2) ^ ds
  let cap : EnvParam → ℕ := fun e => K e.secParam + L e.secParam + 8
  refine ⟨cap, by dsimp only [cap, L, M, K]; realize_ppt, fun e State oracle sO s0 hs0 => ?_⟩
  have hinitEq : ((corruptRouter ∅ (sigProtocol S e.secParam ∅)).init.eval :
      PMF (SigSlots × (List Bool × List Bool) × Bool)) =
      (S.keyGen e.secParam).eval.bind fun keys => PMF.pure ({}, keys, false) := by
    simp [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      sigHybrid, sigResource, Machine.comp]; rfl
  supp_cases hs0 [hinitEq] with ⟨⟨pk, sk⟩, hkeys, rfl⟩
  have hpksk := hkeyLen e.secParam (pk, sk) hkeys
  simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hpksk
  have hsat : (forger e.secParam pk).QueriesSatisfy fun req => req.2.length ≤ M e.secParam :=
    (hqBound e.secParam pk).2.mono fun _ hlen =>
      hlen.trans (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by dsimp only [K]; omega) dq))
  have hsigCap : ∀ msg, msg.length ≤ M e.secParam →
      ∀ sig ∈ (S.sign sk (tagSession j msg)).eval.support, sig.length ≤ L e.secParam := by
    intro msg hmsg sig hsig
    have hs := hsigLen (sk, tagSession j msg) sig hsig
    simp only [length_encProd, encBits_apply, tagSession, List.length_append, List.length_replicate,
      List.length_cons] at hs
    exact hs.trans (Nat.mul_le_mul_left cs
      (Nat.pow_le_pow_left (by have := j.isLt; dsimp only [K]; omega) ds))
  have h8 : 8 ≤ cap e := by dsimp only [cap]; omega
  have hpkCap : (sigPartyPort.reply (some (.key pk))).length ≤ cap e :=
    (show (sigPartyPort.reply (some (.key pk))).length ≤ pk.length + 4 by
      simp [sigPartyPort, sigIOPort, WordPort.party, WordPort.ofDecoder, encSigOutputPayload,
        encSigOutput_toSum, encSum, encBits]).trans (by dsimp only [cap, K] at hpksk ⊢; omega)
  dsimp only [absorbHybrid, Machine.link, jucPlainForgerEnv]
  erw [show (ProbOracleComp.sample _ : ProbOracleComp _ (JucState m)) = pure {} from rfl]
  simp only [map_eq_bind_pure_comp]
  refine jucPlainForgerEnv_capKeyPhase m j S e.secParam e.replyBound (cap e) pk sk oracle sO
    hpkCap h8 _ fun sO9 => ?_
  dsimp only; erw [Machine.runFrom_bind, bind_assoc]
  refine repliesFitOn_juc_forger_loop m j S e.secParam e.replyBound (cap e) (M e.secParam)
    (L e.secParam) pk sk oracle sO9 hsigCap ⟨by dsimp only [cap]; omega, h8⟩
    (forger e.secParam pk) hsat
    (fun out js => (routeCorrupt ∅ (hybridWrap (jucSigHybrid m e.secParam ∅))).runFrom
      (if out.2.contains out.1.1 then pure false else
        queryParty 1 ⟨j, .verify pk out.1.1 out.1.2⟩ >>= fun _ =>
        queryAdv (.inr (.inl (.submit 1 j))) >>= fun _ =>
        queryAdv (.inr (.inr (.inr .tickVerify))) >>= fun _ =>
        queryParty 1 ⟨j, .pollVerify⟩ >>= fun verReply =>
        pure (match verReply with | some (.verified ok) => ok | _ => false)) js >>= fun y =>
      pure y.1)
    (fun out so sO' _ => ?_) [] none (fun _ h => by cases h)
  exact jucPlainForgerEnv_capVerifyPhase m j S e.secParam e.replyBound (cap e) pk sk oracle sO' h8
    out so

/-- **Converse necessity (`jucSigPlainProtocol m S` → session-tagged EUF-CMA):**
if `jucSigPlainProtocol m S` computationally emulates `(fsig.multiSession (Fin m)).toProtocol` on
`jucSigPlainSource m S (jucSigPlainNetPort m)` (indeed even just against `dummyAdversary` at
`C = ∅`), then for every session `j : Fin m` and every uniform oracle-PPT `forger`, `S` has
negligible forging probability on `tagForger j forger`. -/
theorem eufCmaOnTagged_of_jucSigPlain_emulatesOn (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (h : Computational.EmulatesOn (jucPartyPort m) (jucSigPlainNetPort m)
      (jucSigPlainSource m S (jucSigPlainNetPort m)) (jucSigTarget m _ _)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol) :
    ∀ (j : Fin m) (forger : Forger), IsOraclePPT (encProd encBits encBits) forger →
      Negligible (fun κ =>
        Game.succProbability (ProbComp.eval (S.eufCmaGame (tagForger j forger) κ))) := by
  obtain ⟨sim, hw⟩ := h (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 (jucSigPlainNetPort m),
      steadyAdversaryAdmissible_dummy 2 (jucSigPlainNetPort m)⟩
  intro j forger hforger
  have hdummyCap : Computational.AdversaryCap (jucPartyPort m) (jucSigPlainNetPort m)
      (jucSigPlainNetPort m) (dummyAdversary 2 _ _) ∅ (jucPlainForgerEnv m j forger) := by
    apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      (Machine.isReplyBounded_id (n := 2)
        (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)))
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    eval_exec_jucSigPlain_jucPlainForgerEnv, eval_exec_multiSig_jucPlainForgerEnv,
    Game.advantage_pure_false] using hw.close ∅ (jucPlainForgerEnv m j forger)
    ⟨isPPT_jucPlainForgerEnv m j hforger, hdummyCap, jucPlainForgerEnv_protocolCap m j S hforger⟩
    (fun _ => pure [])
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn

/-- `0`-query forger outputting the fixed candidate pair `([], [])`. -/
@[expose] def fixedPairForger : Forger := fun _ _ => pure ([], [])

/-- `fixedPairForger` is uniform strict oracle PPT (`IsOraclePPT`). -/
theorem isOraclePPT_fixedPairForger : IsOraclePPT (encProd encBits encBits) fixedPairForger :=
  IsOraclePPTOn.isOraclePPT
    ((ComputableInPolyTime.const ([], [])).isPPTOn (input := encProd encUnary encBits)
      (output := encProd encBits encBits)).isOraclePPTOn

end Cslib.Crypto.Protocols.UC
