/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.WordDefs
import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIHAT.Unforgeability.WordPhaseA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Uniform Strict Oracle-PPT Word Realizations for VOLE-IHAT Salted-UOV Forgers

Certifies both explicit salted-UOV forger reductions (`def2SaltedForgerWord` and
`def2SaltedForgerSharpWord`) over `AnonymousToken.encParamInput` via a unified Phase-2 lazy-cache
extractor step (`wordExtStep`), iterated post-processing loops, and exact `PMF` coupling to typed
Phase 2.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleIHAT.Internal

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.AnonymousToken
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Unified Phase-2 Lazy-Cache Handler, Certificates, and Coupling -/

/-- Lazily maintained word-level `(comCache, deriveCache)` pair for Phase 2. -/
private abbrev ExtCacheState :=
  List (List Bool × List Bool) × List ((List Bool × List Bool × ℕ) × List Bool)

/-- Framed word encoding for `ExtCacheState`. -/
private abbrev encExtCacheState : ExtCacheState ↪ List Bool :=
  encProd (encList (encProd encBits encBits))
    (encList (encProd (encProd encBits (encProd encBits encNat)) encBits))

/-- Encode typed `WCaches W n` into `ExtCacheState`. -/
private def encodeExtCaches (W : WordVoleIhatBundle) (n : ℕ) (caches : WCaches W n) :
    ExtCacheState :=
  (caches.1.map fun (k, c) => (k, encBitString (W.comLen n) c),
   caches.2.map fun (kcc, nf) => (kcc, encBitString (W.nfLen n) nf))

/-- Unified decoded Phase-2 extractor query step (shared by `wordExtHandler` and
`wordCandExtHandler`). -/
private noncomputable def wordExtStep (W : WordVoleIhatBundle) (n : ℕ)
    (q : WordExtQuerySum) (st : ExtCacheState) :
    FunctionOracleComp Bool (List Bool × ExtCacheState) :=
  match q with
  | .inl k => do
    let (c, cc') ← ProbOracleComp.sample (wordLazyLookupOrSample (W.comLen n) k st.1)
    return (c, (cc', st.2))
  | .inr (.inl (c, salt, ctx)) => do
    let cN := normalizeBits (W.comLen n) c
    let rN := normalizeBits (W.saltLen n) salt
    let w ← List.take (W.sys.targetLen n) <$>
      ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
        (true, encProd encBits encBits (encProd encBits encBits (cN, ctx), rN))
    return (normalizeBits (W.sys.targetLen n) w, st)
  | .inr (.inr (k, ctx, ctr)) =>
    if ctr < W.maxCtr n then do
      let (nf, dc') ← ProbOracleComp.sample
        (wordLazyLookupOrSample (W.nfLen n) (k, ctx, ctr) st.2)
      return (nf, (st.1, dc'))
    else pure (List.replicate (W.nfLen n) false, st)

/-- Word-level realizing handler for `Ext.extractProg` under `liftExtToForgerLazy`. -/
private noncomputable def wordExtHandler (W : WordVoleIhatBundle) (n : ℕ)
    (req : Unit × List Bool) (st : ExtCacheState) :
    FunctionOracleComp Bool (List Bool × ExtCacheState) :=
  wordExtStep W n (wordExtQueryDecoder.decode req.2) st

/-- Word-level realizing handler for `CExt.candProg` under `liftExtToForgerLazy`. -/
private noncomputable def wordCandExtHandler (W : WordVoleIhatBundle) (n : ℕ)
    (req : Unit × List Bool) (st : ExtCacheState) :
    FunctionOracleComp Bool (List Bool × ExtCacheState) :=
  wordExtStep W n ((wordCandExtQueryDecoder.decode req.2).elim .inl (.inr ∘ .inr)) st

/-- Named call wrapper running `Ext.extractProg` through `wordExtHandler`. -/
private noncomputable def wordExtCall (W : WordVoleIhatBundle) (Ext : WordVitHExtractor)
    (p : WordExtIn × ExtCacheState) :
    FunctionOracleComp Bool (Option WordRedeemWitness × ExtCacheState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (wordExtHandler W p.1.secParam))
    (Ext.extractProg p.1)).run p.2

/-- Named call wrapper running `CExt.candProg` through `wordCandExtHandler`. -/
private noncomputable def wordCandExtCall (W : WordVoleIhatBundle)
    (CExt : WordVitHCandidateExtractor) (p : WordExtIn × ExtCacheState) :
    FunctionOracleComp Bool (List WordRedeemWitness × ExtCacheState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (wordCandExtHandler W p.1.secParam))
    (CExt.candProg p.1)).run p.2

private lemma wordExtStep_growth (W : WordVoleIhatBundle) (n Q : ℕ) (q : WordExtQuerySum)
    (hq : (encSum encBits (encSum (encProd encBits (encProd encBits encBits))
      (encProd encBits (encProd encBits encNat))) q).length ≤ Q)
    (st : ExtCacheState) {res : List Bool × ExtCacheState}
    (hres : res ∈ OracleComp.support (wordExtStep W n q st)) :
    (encExtCacheState res.2).length ≤
      (encExtCacheState st).length + (8 * Q + 4 * W.comLen n + 4 * W.nfLen n + 32) := by
  rcases q with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩
  all_goals
    simp only [encSum_inl, encSum_inr, length_encProd, encBits_apply, List.length_cons] at hq
    simp only [wordExtStep] at hres
  · supp_cases hres [OracleComp.support,
      ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)]
    have hcc := wordLazyLookupOrSample_len_le encBits (W.comLen n) k st.1 ‹_›
    simp only [encBits_apply] at hcc
    enc_len
  · supp_cases hres [OracleComp.support, ProbOracleComp.supportWith_query]
    exact Nat.le_add_right _ _
  · supp_cases hres [OracleComp.support,
      ProbOracleComp.support_sample (spec := fun _ : Bool × List Bool => List Bool)]
    · have hdc := wordLazyLookupOrSample_len_le (encProd encBits (encProd encBits encNat))
        (W.nfLen n) (k, ctx, ctr) st.2 ‹_›
      simp only [length_encProd, encBits_apply] at hdc
      enc_len
    · exact Nat.le_add_right _ _

/-- Shared uniform strict oracle-PPT certification template for Phase-2 extractor calls. -/
private theorem isOraclePPTOn_wordExtCall_of {β : Type} (W : WordVoleIhatBundle)
    (encB : β ↪ List Bool) (prog : WordExtIn → FunctionOracleComp Unit β)
    (hProg : IsOraclePPTOn encWordExtIn encB prog)
    (handler : ℕ → Unit × List Bool → ExtCacheState →
      FunctionOracleComp Bool (List Bool × ExtCacheState))
    (hHandler : IsOraclePPTOn
      (encHandlerCall (encProd encWordExtIn encExtCacheState) encUnit encExtCacheState)
      (encProd encBits encExtCacheState)
      (fun ⟨p, req, st⟩ => handler p.1.secParam req st))
    (decC decD : ℕ)
    (hStep : ∀ n raw st res, res ∈ OracleComp.support (handler n ((), raw) st) →
      (encExtCacheState res.2).length ≤
        (encExtCacheState st).length +
          (8 * (decC * (raw.length + 1) ^ decD + 2) + 4 * W.comLen n + 4 * W.nfLen n + 32)) :
    IsOraclePPTOn (encProd encWordExtIn encExtCacheState) (encProd encB encExtCacheState)
      (fun p =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (handler p.1.secParam))
          (prog p.1)).run p.2) :=
  hProg.run_interpret_preprocess_open_of_bounded_growth
    (input := encProd encWordExtIn encExtCacheState) (operationEncoding := encUnit)
    (stateEncoding := encExtCacheState) (handler := fun p => handler p.1.secParam)
    (prepare := Prod.fst) (initial := Prod.snd)
    (growth := fun p raw =>
      8 * (decC * (raw.length + 1) ^ decD + 2) + 4 * W.comLen p.1.secParam +
        4 * W.nfLen p.1.secParam + 32)
    (by fun_prop) hHandler (by fun_prop) (fun _ _ => True) (fun _ => trivial) (by
      have hSecP : ComputableInPolyTime
          (fun p : WordExtIn × ExtCacheState => p.1.secParam)
          (encProd encWordExtIn encExtCacheState) encUnary := by fun_prop
      have hCom := (W.comLen_poly.comp hSecP).polyBounded_length
      have hNf := (W.nfLen_poly.comp hSecP).polyBounded_length
      growth_poly)
    (fun p ⟨_, raw⟩ st _ res hres => ⟨trivial, hStep p.1.secParam raw st res hres⟩)

private lemma encCandToExt_len_le (q : WordCandExtQuerySum) :
    (encSum encBits (encSum (encProd encBits (encProd encBits encBits))
      (encProd encBits (encProd encBits encNat))) (q.elim .inl (.inr ∘ .inr))).length ≤
      (encSum encBits (encProd encBits (encProd encBits encNat)) q).length + 2 := by
  cases q <;> simp [encSum_inl, encSum_inr]

private theorem isOraclePPTOn_wordExtCall (W : WordVoleIhatBundle) (Ext : WordVitHExtractor) :
    IsOraclePPTOn (encProd encWordExtIn encExtCacheState)
      (encProd (encSilentOption encWordRedeemWitness) encExtCacheState)
      (wordExtCall W Ext) := by
  have _ := W.comLen_poly
  have _ := W.saltLen_poly
  have _ := W.nfLen_poly
  have _ := W.maxCtr_poly
  obtain ⟨decC, decD, hdec⟩ :=
    wordExtQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  exact isOraclePPTOn_wordExtCall_of W (encSilentOption encWordRedeemWitness) Ext.extractProg
    Ext.extractProg_ppt (wordExtHandler W)
    (by
      unfold wordExtHandler wordExtStep wordLazyLookupOrSample
      realize_ppt) decC decD
    fun n raw st _ hres => wordExtStep_growth W n (decC * (raw.length + 1) ^ decD + 2) _
      (Nat.le_trans (by simpa [encBits_apply] using hdec raw) (Nat.le_add_right _ 2)) st hres

private theorem isOraclePPTOn_wordCandExtCall (W : WordVoleIhatBundle)
    (CExt : WordVitHCandidateExtractor) :
    IsOraclePPTOn (encProd encWordExtIn encExtCacheState)
      (encProd (encList encWordRedeemWitness) encExtCacheState)
      (wordCandExtCall W CExt) := by
  have _ := W.comLen_poly
  have _ := W.nfLen_poly
  have _ := W.maxCtr_poly
  obtain ⟨decC, decD, hdec⟩ :=
    wordCandExtQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  exact isOraclePPTOn_wordExtCall_of W (encList encWordRedeemWitness) CExt.candProg
    CExt.candProg_ppt (wordCandExtHandler W)
    (by
      have hLift : ComputableInPolyTime
          (fun raw => (wordCandExtQueryDecoder.decode raw).elim Sum.inl (Sum.inr ∘ Sum.inr))
          encBits
          (encSum encBits (encSum (encProd encBits (encProd encBits encBits))
            (encProd encBits (encProd encBits encNat)))) := by
        unfold Function.comp
        fun_prop
      unfold wordCandExtHandler wordExtStep wordLazyLookupOrSample
      realize_ppt) decC decD
    fun n raw st _ hres => wordExtStep_growth W n (decC * (raw.length + 1) ^ decD + 2) _
      ((encCandToExt_len_le _).trans
        (Nat.add_le_add_right (by simpa [encBits_apply] using hdec raw) 2)) st hres

private lemma wordExtStep_coupling (W : WordVoleIhatBundle) (n : ℕ) {EState : Type}
    (oracle : Bool × List Bool → EState → PMF (List Bool × EState)) (q : WordExtQuerySum)
    (caches : WCaches W n) (e' : EState) :
    let typedQ : ProbOracleComp (WExtSpec W n) (List Bool) :=
      match q with
      | .inl k => encBitString (W.comLen n) <$> ProbOracleComp.query (spec := WExtSpec W n) (.com k)
      | .inr (.inl (c, salt, ctx)) =>
        encBitString (W.sys.targetLen n) <$> ProbOracleComp.query (spec := WExtSpec W n)
          (.tag (BitString.ofList (W.comLen n) c) (BitString.ofList (W.saltLen n) salt) ctx)
      | .inr (.inr (k, ctx, ctr)) =>
        encBitString (W.nfLen n) <$>
          ProbOracleComp.query (spec := WExtSpec W n) (.derive k ctx ctr)
    (ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        ((liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n) typedQ).run caches)) e').map
      (fun ((r, c'), e'') => (r, (encodeExtCaches W n c', e''))) =
    (ProbOracleComp.runWith oracle
      (wordExtStep W n q (encodeExtCaches W n caches)) e').map
      (fun ((r, wc'), e'') => (r, (wc', e''))) := by
  rcases caches with ⟨cc, dc⟩
  rcases q with k | ⟨c, salt, ctx⟩ | ⟨k, ctx, ctr⟩
  · dsimp only [liftExtToForgerLazy, wordExtStep]
    rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
    simp only [StateT.run, encodeExtCaches, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, pmf_norm,
      bind_eval_wordLazyLookupOrSample]
  · dsimp only [liftExtToForgerLazy, wordExtStep]
    rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
    simp only [StateT.run, ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, saltedForgerToWordQuery,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, Prod.map_apply, id_eq, encBitString_ofList_eq_normalizeBits,
      encodeExtCaches, pmf_norm, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨w, e₁⟩ _ => ?_
    simp only [Prod.map_apply, id_eq, encBitString_ofList_eq_normalizeBits]
  · dsimp only [liftExtToForgerLazy, wordExtStep]
    rw [ProbOracleComp.simulateState_map, StateT.run_map, ProbOracleComp.simulateState_query]
    simp only [StateT.run]
    split_ifs with hctr
    · simp only [encodeExtCaches, ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
        Prod.map_apply, id_eq, pmf_norm, bind_eval_wordLazyLookupOrSample]
    · simp [encodeExtCaches, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]

private lemma extCall_runWith_eq (W : WordVoleIhatBundle) (n : ℕ) {α EState : Type}
    (prog : FunctionOracleComp Unit α)
    (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (caches : WCaches W n) (e : EState) :
    (ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        ((liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
          (ProbOracleComp.simulate (wordExtQueryToTyped W n) prog)).run caches)) e).map
      (fun ((r, c'), e') => (r, encodeExtCaches W n c', e')) =
    (ProbOracleComp.runWith oracle
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (wordExtHandler W n)) prog).run (encodeExtCaches W n caches)) e).map
      (fun ((r, wc'), e') => (r, wc', e')) :=
  runWith_simulate_simulateState_map_eq (wordExtQueryToTyped W n) _
    (saltedForgerToWordQuery W n) (wordExtHandler W n) (encodeExtCaches W n) oracle
    (fun ⟨_, raw⟩ c e' => by
      have h := wordExtStep_coupling W n oracle (wordExtQueryDecoder.decode raw) c e'
      rcases hd : wordExtQueryDecoder.decode raw with k | ⟨c', salt, ctx⟩ | ⟨k, ctx, ctr⟩ <;>
        simpa only [wordExtQueryToTyped, wordExtHandler, hd, liftExtToForgerLazy] using h)
    prog caches e

private lemma candExtCall_runWith_eq (W : WordVoleIhatBundle) (n : ℕ) {α EState : Type}
    (prog : FunctionOracleComp Unit α)
    (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (caches : WCaches W n) (e : EState) :
    (ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        ((liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
          (ProbOracleComp.simulate (wordCandExtQueryToTyped W n) prog)).run caches)) e).map
      (fun ((r, c'), e') => (r, encodeExtCaches W n c', e')) =
    (ProbOracleComp.runWith oracle
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (wordCandExtHandler W n)) prog).run (encodeExtCaches W n caches)) e).map
      (fun ((r, wc'), e') => (r, wc', e')) :=
  runWith_simulate_simulateState_map_eq (wordCandExtQueryToTyped W n) _
    (saltedForgerToWordQuery W n) (wordCandExtHandler W n) (encodeExtCaches W n) oracle
    (fun ⟨_, raw⟩ c e' => by
      have h := wordExtStep_coupling W n oracle
        ((wordCandExtQueryDecoder.decode raw).elim .inl (.inr ∘ .inr)) c e'
      rcases hd : wordCandExtQueryDecoder.decode raw with k | ⟨k, ctx, ctr⟩ <;>
        simpa only [wordCandExtQueryToTyped, wordCandExtHandler, hd, liftExtToForgerLazy,
          Sum.elim_inl, Sum.elim_inr, Function.comp_apply] using h)
    prog caches e

/-! ### Phase-2 Loop Structures, Steps, and Shared PPT Certificate -/

private structure PostPhaseIn where
  secParam : ℕ
  pkStar : List Bool
  outs : List WordDef2Tuple
  state : WordForgerState

private enc_structure encPostPhaseIn : PostPhaseIn where
  secParam : encUnary, pkStar : encBits, outs : (encList encWordDef2Tuple),
  state : encWordForgerState

attribute [fun_prop] encPostPhaseIn_secParam_polyTime encPostPhaseIn_pkStar_polyTime
  encPostPhaseIn_outs_polyTime encPostPhaseIn_state_polyTime encPostPhaseIn_mk_polyTime

private structure PostLoopState where
  rem : List WordDef2Tuple
  found : Option WordSaltedForgerOut
  caches : ExtCacheState

private enc_structure encPostLoopState : PostLoopState where
  rem : (encList encWordDef2Tuple), found : (encSilentOption encWordSaltedForgerOut),
  caches : encExtCacheState

attribute [fun_prop] encPostLoopState_rem_polyTime encPostLoopState_found_polyTime
  encPostLoopState_caches_polyTime encPostLoopState_mk_polyTime

private def defaultWordDef2Tuple : WordDef2Tuple := ⟨[], [], [], [], 0, [], []⟩

/-- Polynomial-time sharp candidate filter against recorded `tagLog` and `signedAtStar`. -/
private def findSharpHit (W : WordVoleIhatBundle) (inp : PostPhaseIn) (t : WordDef2Tuple)
    (ws : List WordRedeemWitness) : Option WordRedeemWitness :=
  let n := inp.secParam
  ws.find? fun w =>
    let cN := normalizeBits (W.comLen n) w.com
    let rN := normalizeBits (W.saltLen n) w.salt
    decide (t.policy[w.anchorIdx]? = some inp.pkStar) &&
      decide (inp.state.tagLog.lookup ((cN, t.ctxIss), rN) =
        some (W.sys.eval n inp.pkStar w.preimage)) &&
      !inp.state.signedAtStar.contains (cN, t.ctxIss)

private lemma computableInPolyTime_findSharpHit (W : WordVoleIhatBundle) :
    ComputableInPolyTime
      (fun p : (PostPhaseIn × WordDef2Tuple) × List WordRedeemWitness =>
        findSharpHit W p.1.1 p.1.2 p.2)
      (encProd (encProd encPostPhaseIn encWordDef2Tuple) (encList encWordRedeemWitness))
      (encSilentOption encWordRedeemWitness) := by
  have _ := W.comLen_poly
  have _ := W.saltLen_poly
  have _ := W.sys.eval_poly
  unfold findSharpHit
  polytime

/-- Single loop iteration realizing `extractAndFindForgeryCore` (Theorem 1A). -/
private noncomputable def wordPostCoreStep (W : WordVoleIhatBundle) (Ext : WordVitHExtractor)
    (inp : PostPhaseIn) (st : PostLoopState) : FunctionOracleComp Bool PostLoopState :=
  let n := inp.secParam
  if st.found.isSome || st.rem.isEmpty then pure ⟨[], st.found, st.caches⟩
  else do
    let t := st.rem.headD defaultWordDef2Tuple
    let x : WordRedeemInst :=
      ⟨t.policy, normalizeBits (W.nfLen n) t.nf, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
    let (w?, caches') ← wordExtCall W Ext (⟨n, inp.state.simState, x, t.pf⟩, st.caches)
    match w? with
    | none => return ⟨st.rem.tail, none, caches'⟩
    | some w => do
      let cN := normalizeBits (W.comLen n) w.com
      let rN := normalizeBits (W.saltLen n) w.salt
      let tw ← List.take (W.sys.targetLen n) <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
          (true, encProd encBits encBits (encProd encBits encBits (cN, t.ctxIss), rN))
      let tagVal := normalizeBits (W.sys.targetLen n) tw
      let goodHere : Bool :=
        match t.policy[w.anchorIdx]? with
        | some pkI =>
          decide (pkI = inp.pkStar) && decide (W.sys.eval n inp.pkStar w.preimage = tagVal) &&
            !inp.state.signedAtStar.contains (cN, t.ctxIss)
        | none => false
      if goodHere then return ⟨[], some ((cN, t.ctxIss), (rN, some w.preimage)), caches'⟩
      else return ⟨st.rem.tail, none, caches'⟩

/-- Single loop iteration realizing `extractAndFindForgerySharpCore` (Theorem 1B). -/
private noncomputable def wordPostSharpStep (W : WordVoleIhatBundle)
    (CExt : WordVitHCandidateExtractor) (inp : PostPhaseIn) (st : PostLoopState) :
    FunctionOracleComp Bool PostLoopState :=
  let n := inp.secParam
  if st.found.isSome || st.rem.isEmpty then pure ⟨[], st.found, st.caches⟩
  else do
    let t := st.rem.headD defaultWordDef2Tuple
    let x : WordRedeemInst :=
      ⟨t.policy, normalizeBits (W.nfLen n) t.nf, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
    let (ws, caches') ← wordCandExtCall W CExt (⟨n, inp.state.simState, x, t.pf⟩, st.caches)
    match findSharpHit W inp t ws with
    | some w =>
      let cN := normalizeBits (W.comLen n) w.com
      let rN := normalizeBits (W.saltLen n) w.salt
      return ⟨[], some ((cN, t.ctxIss), (rN, some w.preimage)), caches'⟩
    | none => return ⟨st.rem.tail, none, caches'⟩

private def finishPostOut (W : WordVoleIhatBundle) (n : ℕ) (found : Option WordSaltedForgerOut) :
    WordSaltedForgerOut :=
  found.getD ((List.replicate (W.comLen n) false, []), (List.replicate (W.saltLen n) false, none))

private lemma extIn_length_le_of_mem (W : WordVoleIhatBundle) (a : PostPhaseIn)
    {t : WordDef2Tuple} (ht : t ∈ a.outs) :
    (encWordExtIn ⟨a.secParam, a.state.simState,
      ⟨t.policy, normalizeBits (W.nfLen a.secParam) t.nf, t.ctxIss, t.ctxRed, t.chal, t.bound⟩,
      t.pf⟩).length ≤ 16 * ((encPostPhaseIn a).length + W.nfLen a.secParam) + 64 := by
  have htL : (encWordDef2Tuple t).length ≤ (encList encWordDef2Tuple a.outs).length :=
    length_le_encList_of_mem encWordDef2Tuple ht
  have haO := encPostPhaseIn_outs_length_le a
  have haS := encPostPhaseIn_state_length_le a
  have haN := encPostPhaseIn_secParam_length_le a
  simp only [encUnary_apply, List.length_replicate] at haN
  have hSim : a.state.simState.length ≤ (encWordForgerState a.state).length := by
    enc_len [encWordForgerState_apply]
  have hT : 2 * (encList encBits t.policy).length + 1 +
      (2 * t.ctxIss.length + 1 + (2 * t.ctxRed.length + 1 +
        (2 * t.chal.length + 1 + (2 * (encNat t.bound).length + 1 +
          (2 * t.nf.length + 1 + t.pf.length))))) ≤ (encPostPhaseIn a).length := by
    have := htL.trans haO
    simpa only [encWordDef2Tuple_apply, length_encProd, encBits_apply] using this
  enc_len [encWordExtIn_apply, encWordRedeemInst_apply, normalizeBits_length, encUnary_apply]

/-- Shared Phase-2 cache and witness-bound certification for `wordPostCoreStep` and
`wordPostSharpStep`. -/
private theorem isOraclePPTOn_wordPostLoop_of_ext {β : Type} (W : WordVoleIhatBundle)
    (encB : β ↪ List Bool) (prog : WordExtIn → FunctionOracleComp Unit β)
    (hProg : IsOraclePPTOn encWordExtIn encB prog)
    (handler : ℕ → Unit × List Bool → ExtCacheState →
      FunctionOracleComp Bool (List Bool × ExtCacheState))
    (decC decD : ℕ)
    (hStepGrowth : ∀ n Q raw st res, raw.length ≤ Q →
      res ∈ OracleComp.support (handler n ((), raw) st) →
      (encExtCacheState res.2).length ≤ (encExtCacheState st).length +
        (8 * (decC * (Q + 1) ^ decD + 2) + 4 * W.comLen n + 4 * W.nfLen n + 32))
    (step : PostPhaseIn → PostLoopState → FunctionOracleComp Bool PostLoopState)
    (hStepPPT : IsOraclePPTOn (encProd encPostPhaseIn encPostLoopState) encPostLoopState
      (fun p => step p.1 p.2))
    (hStepDone : ∀ a found caches,
      step a ⟨[], found, caches⟩ = pure ⟨[], found, caches⟩)
    (hStepActive : ∀ a i caches (hi : i < a.outs.length) next,
      next ∈ OracleComp.support (step a ⟨a.outs.drop i, none, caches⟩) →
      let xI : WordRedeemInst := ⟨a.outs[i].policy, normalizeBits (W.nfLen a.secParam) a.outs[i].nf,
        a.outs[i].ctxIss, a.outs[i].ctxRed, a.outs[i].chal, a.outs[i].bound⟩
      let extIn : WordExtIn := ⟨a.secParam, a.state.simState, xI, a.outs[i].pf⟩
      ∃ r ∈ OracleComp.support ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (handler a.secParam))
          (prog extIn)).run caches),
        next.caches = r.2 ∧
        ((next.found = none ∧ next.rem = a.outs.drop (i + 1)) ∨
          (next.rem = [] ∧ ∃ w : WordRedeemWitness,
            w.preimage.length ≤ (encB r.1).length ∧
            next.found = some ((normalizeBits (W.comLen a.secParam) w.com, a.outs[i].ctxIss),
              (normalizeBits (W.saltLen a.secParam) w.salt, some w.preimage))))) :
    IsOraclePPTOn encPostPhaseIn encWordSaltedForgerOut (fun inp =>
      (fun st => finishPostOut W inp.secParam st.found) <$>
        OracleComp.iterate inp.outs.length (step inp)
          ⟨inp.outs, none, (inp.state.comCache, inp.state.deriveCache)⟩) := by
  obtain ⟨qC, qD, hqb⟩ := hProg.query_bounds
  obtain ⟨wC, wD, hwLen⟩ :=
    output_length_le_of_mem_support_interpret (Ext := Bool) (S := ExtCacheState) hProg
  have _ := W.comLen_poly
  have _ := W.saltLen_poly
  let ECap (a : PostPhaseIn) : ℕ := 16 * ((encPostPhaseIn a).length + W.nfLen a.secParam) + 64
  let Qraw (a : PostPhaseIn) : ℕ := qC * (ECap a + 1) ^ qD
  let Qdec (a : PostPhaseIn) : ℕ := decC * (Qraw a + 1) ^ decD + 2
  let G (a : PostPhaseIn) : ℕ :=
    Qraw a * (8 * Qdec a + 4 * W.comLen a.secParam + 4 * W.nfLen a.secParam + 32)
  let F (a : PostPhaseIn) : ℕ :=
    16 * (W.comLen a.secParam + W.saltLen a.secParam + (encPostPhaseIn a).length +
      wC * (ECap a + 1) ^ wD) + 64
  let inv (a : PostPhaseIn) (i : ℕ) (st : PostLoopState) : Prop :=
    ((st.found = none ∧ st.rem = a.outs.drop i) ∨
      (st.rem = [] ∧ (encSilentOption encWordSaltedForgerOut st.found).length ≤ F a)) ∧
    (encExtCacheState st.caches).length ≤
      (encExtCacheState (a.state.comCache, a.state.deriveCache)).length + i * G a
  let size (a : PostPhaseIn) : ℕ :=
    4 * (encList encWordDef2Tuple a.outs).length + 4 * F a +
      4 * (encExtCacheState (a.state.comCache, a.state.deriveCache)).length +
      4 * (a.outs.length * G a) + 64
  have hLoop := (IsOraclePPTOn.iterateWith_spec (count := fun a => a.outs.length)
    (initial := fun a => ⟨a.outs, none, (a.state.comCache, a.state.deriveCache)⟩)
    (step := step) (by fun_prop) (by fun_prop) hStepPPT inv (size := size)
    (fun a => ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩)
    (fun a i ⟨rem, found, caches⟩ hi ⟨hRF, hC⟩ next hnext => by
      rcases hRF with ⟨rfl, rfl⟩ | ⟨rfl, hF⟩
      · obtain ⟨r, hr, hCacheEq, hBranch⟩ := hStepActive a i caches hi next hnext
        have hMem : a.outs[i] ∈ a.outs := List.getElem_mem hi
        let extIn : WordExtIn := ⟨a.secParam, a.state.simState,
          ⟨a.outs[i].policy, normalizeBits (W.nfLen a.secParam) a.outs[i].nf, a.outs[i].ctxIss,
            a.outs[i].ctxRed, a.outs[i].chal, a.outs[i].bound⟩, a.outs[i].pf⟩
        have hExtIn : (encWordExtIn extIn).length ≤ ECap a := extIn_length_le_of_mem W a hMem
        have hqb' := hqb extIn
        have hQle : qC * ((encWordExtIn extIn).length + 1) ^ qD ≤ Qraw a :=
          Nat.mul_le_mul_left qC (Nat.pow_le_pow_left (Nat.add_le_add_right hExtIn 1) qD)
        have hCacheStep := run_interpret_step_growth encExtCacheState (handler a.secParam)
          (lenB := Qraw a) (g := 8 * Qdec a + 4 * W.comLen a.secParam + 4 * W.nfLen a.secParam + 32)
          (fun ⟨_, raw⟩ st hrl r' hr' => hStepGrowth a.secParam (Qraw a) raw st r' hrl hr')
          (hqb'.1.mono hQle) (hqb'.2.mono fun _ h => h.trans hQle) caches hr
        have hCacheNext : (encExtCacheState next.caches).length ≤
            (encExtCacheState (a.state.comCache, a.state.deriveCache)).length + (i + 1) * G a := by
          have : (i + 1) * G a = i * G a + G a := Nat.add_one_mul _ _
          rw [hCacheEq]
          dsimp only [G] at *
          omega
        rcases hBranch with ⟨hfn, hrem⟩ | ⟨hrem, w, hwPre, hfn⟩
        · exact ⟨Or.inl ⟨hfn, hrem⟩, hCacheNext⟩
        · have hwB : (encB r.1).length ≤ wC * (ECap a + 1) ^ wD :=
            (hwLen (handler a.secParam) extIn caches r hr).trans
              (Nat.mul_le_mul_left wC (Nat.pow_le_pow_left (Nat.add_le_add_right hExtIn 1) wD))
          have hCtx : a.outs[i].ctxIss.length ≤ (encPostPhaseIn a).length := by
            have := (length_le_encList_of_mem encWordDef2Tuple hMem).trans
              (encPostPhaseIn_outs_length_le a)
            simp only [encWordDef2Tuple_apply, length_encProd, encBits_apply] at this
            omega
          exact ⟨Or.inr ⟨hrem, by
              rw [hfn]
              dsimp only [F]
              enc_len [normalizeBits_length]⟩,
            hCacheNext⟩
      · rw [hStepDone] at hnext
        supp_cases hnext [OracleComp.support]
        have : i * G a ≤ (i + 1) * G a := Nat.mul_le_mul_right _ (Nat.le_succ i)
        dsimp only at hC hF ⊢
        exact ⟨Or.inr ⟨rfl, hF⟩, by omega⟩)
    (by
      have hSecP : ComputableInPolyTime PostPhaseIn.secParam encPostPhaseIn encUnary := by fun_prop
      have hCom := (W.comLen_poly.comp hSecP).polyBounded_length
      have hSalt := (W.saltLen_poly.comp hSecP).polyBounded_length
      have hNf := (W.nfLen_poly.comp hSecP).polyBounded_length
      have hOuts : PolyBounded (fun a : PostPhaseIn => (encPostPhaseIn a).length)
          (fun a => (encList encWordDef2Tuple a.outs).length) :=
        PolyBounded.self.mono encPostPhaseIn_outs_length_le
      have hOutsLen := hOuts.mono fun a => length_le_length_encList encWordDef2Tuple a.outs
      have hCache : PolyBounded (fun a : PostPhaseIn => (encPostPhaseIn a).length)
          (fun a => (encExtCacheState (a.state.comCache, a.state.deriveCache)).length) :=
        PolyBounded.self.mono fun a => by
          have := encPostPhaseIn_state_length_le a
          simp only [encWordForgerState_apply, length_encProd] at this
          enc_len
      dsimp only [size, F, G, Qdec, Qraw, ECap]
      growth_poly)
    (fun a i st hi ⟨hRF, hC⟩ => by
      have hmul : i * G a ≤ a.outs.length * G a := Nat.mul_le_mul_right _ hi
      simp only [length_encProd] at hC
      rcases hRF with ⟨hfn, hrem⟩ | ⟨hrem, hF⟩
      · have hdrop := SizedListEncoding.length_drop_le (encA := encWordDef2Tuple)
          (encL := encList encWordDef2Tuple) a.outs i
        rw [encPostLoopState_apply, hrem, hfn]
        dsimp only [size]
        enc_len
      · rw [encPostLoopState_apply, hrem]
        dsimp only [size]
        enc_len)).1
  exact hLoop.map_with (f := fun inp st => finishPostOut W inp.secParam st.found) (by
    unfold finishPostOut
    polytime)

private theorem isOraclePPTOn_wordPostCore (W : WordVoleIhatBundle) (Ext : WordVitHExtractor) :
    IsOraclePPTOn encPostPhaseIn encWordSaltedForgerOut (fun inp =>
      (fun st => finishPostOut W inp.secParam st.found) <$>
        OracleComp.iterate inp.outs.length (wordPostCoreStep W Ext inp)
          ⟨inp.outs, none, (inp.state.comCache, inp.state.deriveCache)⟩) := by
  have _ := W.comLen_poly
  have _ := W.saltLen_poly
  have _ := W.nfLen_poly
  have _ := isOraclePPTOn_wordExtCall W Ext
  obtain ⟨decC, decD, hdec⟩ :=
    wordExtQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  refine isOraclePPTOn_wordPostLoop_of_ext W (encSilentOption encWordRedeemWitness) Ext.extractProg
    Ext.extractProg_ppt (wordExtHandler W) decC decD
    (fun n Q raw st _ hrl hr' => wordExtStep_growth W n (decC * (Q + 1) ^ decD + 2) _
      (((hdec raw).trans (Nat.mul_le_mul_left decC
        (Nat.pow_le_pow_left (by simpa [encBits_apply] using Nat.add_le_add_right hrl 1)
          decD))).trans (Nat.le_add_right _ 2)) st hr')
    (wordPostCoreStep W Ext) (by
      unfold wordPostCoreStep defaultWordDef2Tuple
      realize_ppt)
    (fun _ _ _ => by simp [wordPostCoreStep]) fun a i caches hi next hnext => ?_
  simp only [wordPostCoreStep, wordExtCall, List.drop_eq_getElem_cons hi, Option.isSome_none,
    List.isEmpty_cons, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
    List.tail_cons] at hnext
  supp_cases hnext [OracleComp.support]
  rename_i r hr htail
  refine ⟨r, hr, ?_⟩
  cases hw : r.1 with
  | none =>
    simp only [hw] at htail
    supp_cases htail [OracleComp.support]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | some w =>
    simp only [hw] at htail
    supp_cases htail [OracleComp.support, ProbOracleComp.supportWith_query]
    · refine ⟨rfl, Or.inr ⟨rfl, w, ?_, rfl⟩⟩
      simp only [encOption_some, encWordRedeemWitness_apply, length_encProd, encBits_apply,
        List.length_cons]
      omega
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

private theorem isOraclePPTOn_wordPostSharp (W : WordVoleIhatBundle)
    (CExt : WordVitHCandidateExtractor) :
    IsOraclePPTOn encPostPhaseIn encWordSaltedForgerOut (fun inp =>
      (fun st => finishPostOut W inp.secParam st.found) <$>
        OracleComp.iterate inp.outs.length (wordPostSharpStep W CExt inp)
          ⟨inp.outs, none, (inp.state.comCache, inp.state.deriveCache)⟩) := by
  have _ := W.comLen_poly
  have _ := W.saltLen_poly
  have _ := W.nfLen_poly
  have _ := isOraclePPTOn_wordCandExtCall W CExt
  have _ := computableInPolyTime_findSharpHit W
  obtain ⟨decC, decD, hdec⟩ :=
    wordCandExtQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  refine isOraclePPTOn_wordPostLoop_of_ext W (encList encWordRedeemWitness) CExt.candProg
    CExt.candProg_ppt (wordCandExtHandler W) decC decD
    (fun n Q raw st _ hrl hr' => wordExtStep_growth W n (decC * (Q + 1) ^ decD + 2) _
      ((encCandToExt_len_le _).trans (Nat.add_le_add_right ((hdec raw).trans (Nat.mul_le_mul_left
        decC (Nat.pow_le_pow_left
          (by simpa [encBits_apply] using Nat.add_le_add_right hrl 1) decD))) 2)) st hr')
    (wordPostSharpStep W CExt) (by
      unfold wordPostSharpStep defaultWordDef2Tuple
      realize_ppt)
    (fun _ _ _ => by simp [wordPostSharpStep]) fun a i caches hi next hnext => ?_
  simp only [wordPostSharpStep, wordCandExtCall, List.drop_eq_getElem_cons hi, Option.isSome_none,
    List.isEmpty_cons, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
    List.tail_cons] at hnext
  supp_cases hnext [OracleComp.support]
  rename_i r hr htail
  refine ⟨r, hr, ?_⟩
  cases hfind : findSharpHit W a a.outs[i] r.1 with
  | none =>
    simp only [hfind] at htail
    supp_cases htail [OracleComp.support]
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | some w =>
    simp only [hfind] at htail
    supp_cases htail [OracleComp.support]
    refine ⟨rfl, Or.inr ⟨rfl, w, ?_, rfl⟩⟩
    exact (show w.preimage.length ≤ (encWordRedeemWitness w).length by
      enc_len [encWordRedeemWitness_apply]).trans
      (length_le_encList_of_mem encWordRedeemWitness (List.mem_of_find?_eq_some hfind))

/-! ### Phase-2 Exact `PMF` Coupling -/

/-- Shared early-exit coupling when a valid witness `w` is found in Phase 2 (reused by both
`postCore_runWith_eq` and `postSharp_runWith_eq`). -/
private lemma post_found_finish (W : WordVoleIhatBundle) (n k : ℕ)
    (step : PostLoopState → FunctionOracleComp Bool PostLoopState)
    {EState : Type} (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (t : WordDef2Tuple) (w : WordRedeemWitness) (c' : WCaches W n) (e₁ : EState)
    (hpure : step ⟨[], some ((normalizeBits (W.comLen n) w.com, t.ctxIss),
        (normalizeBits (W.saltLen n) w.salt, some w.preimage)), encodeExtCaches W n c'⟩ =
      pure ⟨[], some ((normalizeBits (W.comLen n) w.com, t.ctxIss),
        (normalizeBits (W.saltLen n) w.salt, some w.preimage)), encodeExtCaches W n c'⟩) :
    (ProbOracleComp.runWith oracle (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
      ((liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
        (pure ((BitString.ofList (W.comLen n) w.com, t.ctxIss),
          (BitString.ofList (W.saltLen n) w.salt, some w.preimage)))).run c')) e₁).map
      (Prod.map (encOutWord W n) id ∘ Prod.map Prod.fst id) =
    (ProbOracleComp.runWith oracle
      (OracleComp.iterate k step
        ⟨[], some ((normalizeBits (W.comLen n) w.com, t.ctxIss),
          (normalizeBits (W.saltLen n) w.salt, some w.preimage)),
          encodeExtCaches W n c'⟩) e₁).map (Prod.map (fun l => finishPostOut W n l.found) id) := by
  rw [OracleComp.iterate_eq_pure k _ _ hpure]
  simp only [liftExtToForgerLazy, encOutWord, finishPostOut, encBitString_ofList_eq_normalizeBits,
    ProbOracleComp.simulateState_pure, StateT.run_pure, ProbOracleComp.simulate_pure,
    ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_apply, Prod.map_apply, id_eq,
    Option.getD_some]

/-- Shared one-step extractor-bind coupling for both `postCore_runWith_eq` and
`postSharp_runWith_eq`. -/
private lemma postLoop_cons_bind_eq {α α' EState : Type} (W : WordVoleIhatBundle) (n k : ℕ)
    (toTypedQ : Unit × List Bool → ProbOracleComp (WExtSpec W n) (List Bool))
    (wHandler : Unit × List Bool → ExtCacheState →
      FunctionOracleComp Bool (List Bool × ExtCacheState))
    (extProg : FunctionOracleComp Unit α) (f : α → α')
    (typedCont : α' → ProbOracleComp (WExtSpec W n)
      ((BitString (W.comLen n) × List Bool) × (BitString (W.saltLen n) × Option (List Bool))))
    (wordCont : α × ExtCacheState → FunctionOracleComp Bool PostLoopState)
    (step : PostLoopState → FunctionOracleComp Bool PostLoopState)
    (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (caches : WCaches W n) (e : EState)
    (hExt : (ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        ((liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
          (ProbOracleComp.simulate toTypedQ extProg)).run caches)) e).map
      (fun ((r, c'), e') => (r, encodeExtCaches W n c', e')) =
    (ProbOracleComp.runWith oracle
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) wHandler)
        extProg).run (encodeExtCaches W n caches)) e).map
      (fun ((r, wc'), e') => (r, wc', e')))
    (hCont : ∀ a c' e₁,
      (ProbOracleComp.runWith oracle
        (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
          ((liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
            (typedCont (f a))).run c')) e₁).map
        (Prod.map (encOutWord W n) id ∘ Prod.map Prod.fst id) =
      (ProbOracleComp.runWith oracle
        (wordCont (a, encodeExtCaches W n c') >>= OracleComp.iterate k step) e₁).map
        (Prod.map (fun l => finishPostOut W n l.found) id)) :
    ProbOracleComp.runWith oracle
      (encOutWord W n <$> ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        (Prod.fst <$> (liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
          ((f <$> ProbOracleComp.simulate toTypedQ extProg) >>= typedCont)).run caches)) e =
    ProbOracleComp.runWith oracle
      ((fun l => finishPostOut W n l.found) <$>
        (((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) wHandler)
          extProg).run (encodeExtCaches W n caches) >>= wordCont) >>=
          OracleComp.iterate k step)) e := by
  simp only [liftExtToForgerLazy, ProbOracleComp.simulateState_bind,
    ProbOracleComp.simulateState_map, StateT.run_bind, StateT.run_map, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
    pmf_norm]
  have hBind := congrArg (PMF.bind · fun (r, wc', e₁) =>
    (ProbOracleComp.runWith oracle (wordCont (r, wc') >>= OracleComp.iterate k step) e₁).map
      (Prod.map (fun l => finishPostOut W n l.found) id)) hExt.symm
  simp only [PMF.bind_map, Function.comp_def, ProbOracleComp.runWith_bind, PMF.map_bind] at hBind
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨⟨a, c'⟩, e₁⟩ _ => ?_).trans hBind.symm
  dsimp only [Function.comp_apply]
  rw [show Prod.map (fun p => (f p.1, p.2)) id ((a, c'), e₁) = ((f a, c'), e₁) from rfl]
  simpa only [liftExtToForgerLazy, ProbOracleComp.runWith_bind, PMF.map_bind,
    Function.comp_def] using hCont a c' e₁

private lemma signedAtStar_contains_dec_eq (W : WordVoleIhatBundle) (n : ℕ) (st : WForgerSt W n)
    (com ctxIss : List Bool) :
    @List.contains _ instBEqOfDecidableEq st.signedAtStar
        (BitString.ofList (W.comLen n) com, ctxIss) =
      (encodeForgerState W n st).signedAtStar.contains
        (normalizeBits (W.comLen n) com, ctxIss) := by
  rw [signedAtStar_contains_eq, Bool.eq_iff_iff,
    @List.contains_iff_mem _ instBEqOfDecidableEq _, List.contains_iff_mem]

private lemma postCore_runWith_eq (W : WordVoleIhatBundle) (Ext : WordVitHExtractor) (n : ℕ)
    (pkStar : List Bool) (st : WForgerSt W n) (outs : List WordDef2Tuple)
    {EState : Type} (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (rem : List WordDef2Tuple) (caches : WCaches W n) (e : EState) :
    let inp : PostPhaseIn := ⟨n, pkStar, outs, encodeForgerState W n st⟩
    ProbOracleComp.runWith oracle
      (encOutWord W n <$> ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        (Prod.fst <$> (liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
          (extractAndFindForgeryCore (W.toParams n) (Ext.toExtractor W n) pkStar st.simState
            st.signedAtStar (rem.map (toTypedTuple W n)))).run caches)) e =
    ProbOracleComp.runWith oracle
      ((fun l => finishPostOut W n l.found) <$>
        OracleComp.iterate rem.length (wordPostCoreStep W Ext inp)
          ⟨rem, none, encodeExtCaches W n caches⟩) e := by
  induction rem generalizing caches e with
  | nil =>
    simp [extractAndFindForgeryCore, liftExtToForgerLazy, finishPostOut, encOutWord,
      ProbOracleComp.simulateState_pure, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure]
    rfl
  | cons t rest ih =>
    let inp : PostPhaseIn := ⟨n, pkStar, outs, encodeForgerState W n st⟩
    let xW : WordRedeemInst :=
      ⟨t.policy, normalizeBits (W.nfLen n) t.nf, t.ctxIss, t.ctxRed, t.chal, t.bound⟩
    have hInstEq : WordRedeemInst.ofTyped (W.nfLen n)
        ⟨t.policy, BitString.ofList (W.nfLen n) t.nf, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ = xW :=
      by simp only [xW, WordRedeemInst.ofTyped, encBitString_ofList_eq_normalizeBits]
    dsimp only
    rw [List.length_cons, OracleComp.iterate_succ_bind]
    dsimp only [inp, wordPostCoreStep, wordExtCall, List.headD, List.tail, Option.isSome,
      List.isEmpty, Bool.or_false]
    simp only [List.map_cons, extractAndFindForgeryCore, WordVitHExtractor.toExtractor,
      toTypedTuple, WordDef2Tuple.toTyped, hInstEq]
    refine postLoop_cons_bind_eq W n rest.length (wordExtQueryToTyped W n) (wordExtHandler W n)
      (Ext.extractProg ⟨n, st.simState, xW, t.pf⟩)
      (Option.map (WordRedeemWitness.toTyped (W.comLen n) (W.saltLen n))) _ _
      (wordPostCoreStep W Ext inp) oracle caches e
      (extCall_runWith_eq W n _ oracle caches e) fun w? c' e₁ => ?_
    have hRec : ∀ e',
        (ProbOracleComp.runWith oracle (ProbOracleComp.simulate (saltedForgerToWordQuery W n)
          ((liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
            (extractAndFindForgeryCore (W.toParams n) (Ext.toExtractor W n) pkStar st.simState
              st.signedAtStar (rest.map (toTypedTuple W n)))).run c')) e').map
          (Prod.map (encOutWord W n) id ∘ Prod.map Prod.fst id) =
        (ProbOracleComp.runWith oracle
          (OracleComp.iterate rest.length (wordPostCoreStep W Ext inp)
            ⟨rest, none, encodeExtCaches W n c'⟩) e').map
          (Prod.map (fun l => finishPostOut W n l.found) id) := fun e' => by
      simpa only [ProbOracleComp.simulate_map, ProbOracleComp.runWith_map, PMF.map_comp] using
        ih c' e'
    cases w? with
    | none =>
      simp only [Option.map_none, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        PMF.pure_bind]
      simpa only [WordVitHExtractor.toExtractor, toTypedTuple] using hRec e₁
    | some w =>
      dsimp only [Option.map_some, WordRedeemWitness.toTyped]
      rw [bind_map_left]
      simp only [liftExtToForgerLazy]
      rw [ProbOracleComp.simulateState_bind, ProbOracleComp.simulateState_query, StateT.run_bind]
      simp only [StateT.run, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, saltedForgerToWordQuery, encBitString_ofList_eq_normalizeBits,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun ⟨tw, e₂⟩ _ => ?_
      simp only [Prod.map_apply, id_eq]
      have hEval : decide ((W.toParams n).sys.eval pkStar w.preimage =
          BitString.ofList (W.sys.targetLen n) (tw.take (W.sys.targetLen n))) =
          decide (W.sys.eval n pkStar w.preimage =
            normalizeBits (W.sys.targetLen n) (tw.take (W.sys.targetLen n))) := by
        simpa only [encBitString_ofList_eq_normalizeBits] using
          eval_decide_target_eq W n pkStar w.preimage
            (BitString.ofList (W.sys.targetLen n) (tw.take (W.sys.targetLen n)))
      cases hpol : t.policy[w.anchorIdx]? with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_bind]
        simpa only [liftExtToForgerLazy, WordVitHExtractor.toExtractor, toTypedTuple, StateT.run,
          Prod.mk.eta, Function.comp_def] using hRec e₂
      | some pkI =>
        simp only [signedAtStar_contains_dec_eq, hEval]
        split_ifs
        · simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
          simpa only [liftExtToForgerLazy, StateT.run, Prod.mk.eta, Function.comp_def] using
            post_found_finish W n rest.length (wordPostCoreStep W Ext inp) oracle t w c' e₂
              (by simp [wordPostCoreStep])
        · simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
          simpa only [liftExtToForgerLazy, WordVitHExtractor.toExtractor, toTypedTuple, StateT.run,
            Prod.mk.eta, Function.comp_def] using hRec e₂

/-- Word-to-typed correspondence for `findSharpHit` against any predicate matching the typed
sharp-forger filter. -/
private lemma findSharpHit_eq_of_pred (W : WordVoleIhatBundle) (n : ℕ) (pkStar : List Bool)
    (st : WForgerSt W n) (t : WordDef2Tuple) (ws : List WordRedeemWitness)
    (rem : List WordDef2Tuple)
    (pred : RedeemWitness (List Bool) (List Bool) (BitString (W.comLen n))
      (BitString (W.saltLen n)) → Bool)
    (hpred : ∀ w, pred w =
      match t.policy[w.anchorIdx]?,
          @List.lookup _ _ instBEqOfDecidableEq ((w.com, t.ctxIss), w.salt) st.tagLog with
      | some pkI, some tagVal =>
        decide (pkI = pkStar) && decide ((W.toParams n).sys.eval pkStar w.preimage = tagVal) &&
          !@List.contains _ instBEqOfDecidableEq st.signedAtStar (w.com, t.ctxIss)
      | _, _ => false) :
    (ws.map (WordRedeemWitness.toTyped (W.comLen n) (W.saltLen n))).find? pred =
    (findSharpHit W ⟨n, pkStar, rem, encodeForgerState W n st⟩ t ws).map
      (WordRedeemWitness.toTyped (W.comLen n) (W.saltLen n)) := by
  rw [show pred = _ from funext hpred]
  dsimp only [findSharpHit]
  rw [List.find?_map]
  congr 1
  congr 1
  funext w
  rw [Function.comp_apply]
  have hLkEq : ∀ (k : (BitString (W.comLen n) × List Bool) × BitString (W.saltLen n))
      (l : List (((BitString (W.comLen n) × List Bool) × BitString (W.saltLen n)) ×
        BitString (W.sys.targetLen n))),
      @List.lookup _ _ instBEqOfDecidableEq k l = l.lookup k := fun k l => by
    induction l with
    | nil => rfl
    | cons hd tl iht =>
      have hbeq : @BEq.beq _ instBEqOfDecidableEq k hd.1 = (k == hd.1) := by
        rw [Bool.eq_iff_iff, @beq_iff_eq _ instBEqOfDecidableEq _, beq_iff_eq]
      simp only [List.lookup, hbeq, iht]
  have hInjTag : Function.Injective (fun p : (BitString (W.comLen n) × List Bool) ×
      BitString (W.saltLen n) =>
      ((encBitString (W.comLen n) p.1.1, p.1.2), encBitString (W.saltLen n) p.2)) :=
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext ((encBitString _).injective h.1.1) h.1.2)
        ((encBitString _).injective h.2)
  have hLk := lookup_map_inj hInjTag (encBitString (W.sys.targetLen n)) st.tagLog
    ((BitString.ofList (W.comLen n) w.com, t.ctxIss), BitString.ofList (W.saltLen n) w.salt)
  simp only [encBitString_ofList_eq_normalizeBits] at hLk
  have hCont := signedAtStar_contains_dec_eq W n st w.com t.ctxIss
  simp only [encodeForgerState] at hCont
  simp only [WordRedeemWitness.toTyped, encodeForgerState, hLkEq, hLk, hCont]
  cases t.policy[w.anchorIdx]? with
  | none => simp
  | some pkI =>
    cases st.tagLog.lookup
        ((BitString.ofList (W.comLen n) w.com, t.ctxIss), BitString.ofList (W.saltLen n) w.salt)
    with
    | none => simp
    | some tagVal =>
      simp only [Option.map_some, Option.some.injEq]
      congr 2
      simpa only [eq_comm] using eval_decide_target_eq W n pkStar w.preimage tagVal

private lemma postSharp_runWith_eq (W : WordVoleIhatBundle) (CExt : WordVitHCandidateExtractor)
    (n : ℕ) (pkStar : List Bool) (st : WForgerSt W n) (outs : List WordDef2Tuple)
    {EState : Type} (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
    (rem : List WordDef2Tuple) (caches : WCaches W n) (e : EState) :
    let inp : PostPhaseIn := ⟨n, pkStar, outs, encodeForgerState W n st⟩
    ProbOracleComp.runWith oracle
      (encOutWord W n <$> ProbOracleComp.simulate (saltedForgerToWordQuery W n)
        (Prod.fst <$> (liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
          (extractAndFindForgerySharpCore (W.toParams n) (CExt.toCandidateExtractor W n) pkStar
            st.simState st.signedAtStar st.tagLog (rem.map (toTypedTuple W n)))).run caches)) e =
    ProbOracleComp.runWith oracle
      ((fun l => finishPostOut W n l.found) <$>
        OracleComp.iterate rem.length (wordPostSharpStep W CExt inp)
          ⟨rem, none, encodeExtCaches W n caches⟩) e := by
  induction rem generalizing caches e with
  | nil =>
    simp [extractAndFindForgerySharpCore, liftExtToForgerLazy, finishPostOut, encOutWord,
      ProbOracleComp.simulateState_pure, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure]
    rfl
  | cons t rest ih =>
    let inp : PostPhaseIn := ⟨n, pkStar, outs, encodeForgerState W n st⟩
    have hInstEq : WordRedeemInst.ofTyped (W.nfLen n)
        ⟨t.policy, BitString.ofList (W.nfLen n) t.nf, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ =
        ⟨t.policy, normalizeBits (W.nfLen n) t.nf, t.ctxIss, t.ctxRed, t.chal, t.bound⟩ := by
      simp only [WordRedeemInst.ofTyped, encBitString_ofList_eq_normalizeBits]
    simp only [List.map_cons, extractAndFindForgerySharpCore,
      WordVitHCandidateExtractor.toCandidateExtractor, toTypedTuple, WordDef2Tuple.toTyped, hInstEq,
      List.length_cons, OracleComp.iterate_succ_bind, wordPostSharpStep, wordCandExtCall,
      Option.isSome_none, List.isEmpty_cons, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons]
    refine postLoop_cons_bind_eq W n rest.length (wordCandExtQueryToTyped W n)
      (wordCandExtHandler W n) (CExt.candProg ⟨n, st.simState,
        ⟨t.policy, normalizeBits (W.nfLen n) t.nf, t.ctxIss, t.ctxRed, t.chal, t.bound⟩, t.pf⟩)
      (List.map (WordRedeemWitness.toTyped (W.comLen n) (W.saltLen n))) _ _
      (wordPostSharpStep W CExt inp) oracle caches e
      (candExtCall_runWith_eq W n _ oracle caches e) fun ws c' e₁ => ?_
    rw [findSharpHit_eq_of_pred W n pkStar st t ws outs _ fun w => by
      cases t.policy[w.anchorIdx]? <;>
        cases @List.lookup _ _ instBEqOfDecidableEq ((w.com, t.ctxIss), w.salt) st.tagLog <;> rfl]
    cases hfd : findSharpHit W inp t ws with
    | none =>
      simp only [Option.map_none, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
        PMF.pure_bind]
      simpa only [WordVitHCandidateExtractor.toCandidateExtractor, toTypedTuple,
        ProbOracleComp.simulate_map, ProbOracleComp.runWith_map, PMF.map_comp] using ih c' e₁
    | some w =>
      simp only [Option.map_some, WordRedeemWitness.toTyped, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, PMF.pure_bind]
      exact post_found_finish W n rest.length (wordPostSharpStep W CExt inp) oracle t w c' e₁
        (by simp [wordPostSharpStep])

/-- Shared composition of `sampleDyadicIndex` + Phase A + Phase 2 for both forger certificates. -/
private theorem isOraclePPTOn_def2SaltedForgerOfCoreWord (W : WordVoleIhatBundle)
    (A : WordRomDef2Adversary) (recordTagOnNone : Bool)
    (postCore : ∀ n, List Bool → List Bool → List (BitString (W.comLen n) × List Bool) →
      List (((BitString (W.comLen n) × List Bool) × BitString (W.saltLen n)) ×
        BitString (W.sys.targetLen n)) →
      List (WTuple W n) →
      ProbOracleComp (WExtSpec W n)
        ((BitString (W.comLen n) × List Bool) × (BitString (W.saltLen n) × Option (List Bool))))
    (postWord : PostPhaseIn → FunctionOracleComp Bool WordSaltedForgerOut)
    (hPost : IsOraclePPTOn encPostPhaseIn encWordSaltedForgerOut postWord)
    (hPostEq : ∀ n pkStar (st' : WForgerSt W n)
      {EState : Type} (oracle : Bool × List Bool → EState → PMF (List Bool × EState))
      (wOuts : List WordDef2Tuple) (e₁ : EState),
      ProbOracleComp.runWith oracle
        (encOutWord W n <$> ProbOracleComp.simulate (saltedForgerToWordQuery W n)
          (Prod.fst <$> (liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
            (postCore n pkStar st'.simState st'.signedAtStar st'.tagLog
              (wOuts.map (toTypedTuple W n)))).run (st'.comCache, st'.deriveCache))) e₁ =
      ProbOracleComp.runWith oracle (postWord ⟨n, pkStar, wOuts, encodeForgerState W n st'⟩) e₁) :
    IsOraclePPTOn encParamInput encWordSaltedForgerOut (fun inp =>
      encOutWord W inp.1 <$> ProbOracleComp.simulate (saltedForgerToWordQuery W inp.1)
        (def2SaltedForgerOfCore (W.toParams inp.1) (W.maxCtr inp.1) (W.toBudgets inp.1)
          (W.toSim inp.1) (W.toVithVerify inp.1) (A.toAdversary W inp.1) recordTagOnNone
          (postCore inp.1) inp.2)) := by
  have _ : IsPPTOn encParamInput encUnary
      (fun inp : ℕ × List Bool => ProbComp.sampleDyadicIndex (W.qKeyGenBound inp.1)) :=
    isPPTOn_sampleDyadicIndex (by
      have _ := W.qKeyGenBound_poly
      polytime)
  have _ := isOraclePPTOn_wordPhaseA W A recordTagOnNone
  have _ := hPost
  have hReal : IsOraclePPTOn encParamInput encWordSaltedForgerOut (fun inp => do
      let aStar ← ProbOracleComp.sample (ProbComp.sampleDyadicIndex (W.qKeyGenBound inp.1))
      let (outs, st) ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (wordPhaseAHandler W recordTagOnNone ⟨inp.1, inp.2, aStar⟩))
        (A.prog inp.1)).run ⟨W.simInit inp.1, [], [], [], [], [], [], []⟩
      postWord ⟨inp.1, inp.2, outs, st⟩) := by realize_ppt
  refine hReal.congr fun ⟨n, pkStar⟩ EState oracle e => ?_
  dsimp only [def2SaltedForgerOfCore, WordVoleIhatBundle.toBudgets]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    UOV.HashAndSign.eval_sampleDyadicIndex_eq_map_val, ProbComp.eval_unifFin, PMF.map_bind,
    PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun aStar _ => ?_
  simpa only [ProbOracleComp.runWith_map, PMF.map_bind, WordVoleIhatBundle.toSim,
    Function.comp_def] using
    (phaseA_runWith_bind_eq W A recordTagOnNone n pkStar aStar.val oracle e
      (fun outs st' e₁ =>
        ProbOracleComp.runWith oracle
          (encOutWord W n <$> ProbOracleComp.simulate (saltedForgerToWordQuery W n)
            (Prod.fst <$> (liftExtToForgerLazy (Preimage := List Bool) (W.maxCtr n)
              (postCore n pkStar st'.simState st'.signedAtStar st'.tagLog outs)).run
              (st'.comCache, st'.deriveCache))) e₁)
      (fun wOuts ws' e₁ => ProbOracleComp.runWith oracle (postWord ⟨n, pkStar, wOuts, ws'⟩) e₁)
      (fun wOuts st' e₁ => hPostEq n pkStar st' oracle wOuts e₁)).symm

/-! ### Uniform Strict Oracle-PPT Certificates for Both Salted-UOV Forgers -/

/-- Uniform strict oracle-PPT certificate for `def2SaltedForgerWord` over `encParamInput`. -/
theorem isOraclePPTOn_def2SaltedForgerWord (W : WordVoleIhatBundle) (Ext : WordVitHExtractor)
    (A : WordRomDef2Adversary) :
    IsOraclePPTOn encParamInput encWordSaltedForgerOut (def2SaltedForgerWord W Ext A) :=
  isOraclePPTOn_def2SaltedForgerOfCoreWord W A false
    (fun n pkStar simSt signed _ outs =>
      extractAndFindForgeryCore (W.toParams n) (Ext.toExtractor W n) pkStar simSt signed outs)
    (fun inp => (fun st => finishPostOut W inp.secParam st.found) <$>
      OracleComp.iterate inp.outs.length (wordPostCoreStep W Ext inp)
        ⟨inp.outs, none, (inp.state.comCache, inp.state.deriveCache)⟩)
    (isOraclePPTOn_wordPostCore W Ext)
    (fun n pkStar st' {_} oracle wOuts e₁ =>
      postCore_runWith_eq W Ext n pkStar st' wOuts oracle wOuts (st'.comCache, st'.deriveCache) e₁)

/-- Uniform strict oracle-PPT certificate for `def2SaltedForgerSharpWord` over `encParamInput`. -/
theorem isOraclePPTOn_def2SaltedForgerSharpWord (W : WordVoleIhatBundle)
    (CExt : WordVitHCandidateExtractor) (A : WordRomDef2Adversary) :
    IsOraclePPTOn encParamInput encWordSaltedForgerOut (def2SaltedForgerSharpWord W CExt A) :=
  isOraclePPTOn_def2SaltedForgerOfCoreWord W A true
    (fun n pkStar simSt signed tagLog outs =>
      extractAndFindForgerySharpCore (W.toParams n) (CExt.toCandidateExtractor W n) pkStar simSt
        signed tagLog outs)
    (fun inp => (fun st => finishPostOut W inp.secParam st.found) <$>
      OracleComp.iterate inp.outs.length (wordPostSharpStep W CExt inp)
        ⟨inp.outs, none, (inp.state.comCache, inp.state.deriveCache)⟩)
    (isOraclePPTOn_wordPostSharp W CExt)
    (fun n pkStar st' {_} oracle wOuts e₁ =>
      postSharp_runWith_eq W CExt n pkStar st' wOuts oracle wOuts
        (st'.comCache, st'.deriveCache) e₁)

end Cslib.Crypto.AnonymousToken.VoleIHAT.Internal
