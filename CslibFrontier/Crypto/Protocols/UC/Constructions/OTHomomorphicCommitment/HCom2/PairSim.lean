/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom2.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Pair-Simulator and Absorbed-Hybrid PPT Certification for `hCom2Hybrid`

Certifies strict-PPT environment absorption (`absorbMultiHybrid_hCom2Hybrid_isPPT`) for the
`2`-session commitment hybrid `hCom2Hybrid` (Compose) and defines and certifies the
`2`-session pair simulator `hCom2PairSim` (`hCom2PairSim_isPPT`) over `hCom2RealNetPort` and
`hCom2RealNetPortOf` (#1212).

Because `pkgMultiHybridSimMachine` in `CslibFrontier.Crypto.Protocols.UC.HetMultiSession`
(`multiHybridSim` in `CslibFrontier.Crypto.Protocols.UC.MultiSession`) is `private` and opaque
outside `CslibFrontier.Crypto.Protocols.UC.HetMultiSession`, `hCom2PairSim` provides the
`@[expose]`d two-session simulator adapter needed to build a `PPTCertificate`
(`hCom2PairSim_isPPT`) without modifying `CslibFrontier.Crypto.Protocols.UC.HetMultiSession`.
Single-hop distinguishing environments in `HCom2WordRealize` reuse `SSP.hybridReductionDep` and
`SSP.isPPT_hybridReductionDep` directly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hCom2PairSubReply`,
  `Cslib.Crypto.Protocols.UC.liftHCom2PairSub`,
  `Cslib.Crypto.Protocols.UC.hCom2PairSim`: two-session parallel simulator adapter lifting
  per-session directional simulators `(S 0, S 1)` across `hCom2RealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.hCom2HybridWrap_inl_run`,
  `Cslib.Crypto.Protocols.UC.hCom2HybridWrap_inr_inl_run`,
  `Cslib.Crypto.Protocols.UC.hCom2HybridWrap_inr_inr_run`: step-level query behavior of
  `routeCorrupt C (multiHybridWrap (hCom2Hybrid κ C))`.
* `Cslib.Crypto.Protocols.UC.absorbMultiHybrid_hCom2Hybrid_isPPT`: `absorbMultiHybrid C
  hCom2Hybrid` preserves uniform strict-PPT environments over `hCom2RealNetPortOf`.
* `Cslib.Crypto.Protocols.UC.hCom2PairSim_isPPT`: `hCom2PairSim` preserves uniform strict-PPT
  certificates over any sub-network port.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC hybrid composition
  framework, adapted here to the library's static-corruption pull-based word-port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

section ComposeTwoSessions

open SSP

private lemma liftHetMultiParty_query_stateT {NQ NR : Type}
    (c : HetSubSessionCall 2 2 (fun _ => HComInput)) :
    liftHetMultiParty (NQ := fun _ => RoutedNetQ 2 HComInput NQ)
      (NR := fun _ => RoutedNetR HComOutput NR)
      ((StateT.lift (ProbOracleComp.query c :
        ProbOracleComp (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))
          (Option HComOutput))).run PUnit.unit) =
    (ProbOracleComp.query
      (spec := hetSessionSpec 2 (fun _ => HComInput) (fun _ => HComOutput)
        (fun _ => RoutedNetQ 2 HComInput NQ) (fun _ => RoutedNetR HComOutput NR))
      ⟨c.session, Sum.inl (c.party, c.input)⟩) >>= fun a => pure (a, PUnit.unit) := by
  change liftHetMultiParty
      ((ProbOracleComp.query c :
        ProbOracleComp (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))
          (Option HComOutput)) >>= fun a => pure (a, PUnit.unit)) = _
  rw [liftHetMultiParty_bind]
  change (liftHetMultiParty (OracleComp.query (spec := probOracleSpec
      (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))) (Sum.inr c))) >>=
    (fun a => liftHetMultiParty (pure (a, PUnit.unit))) = _
  rw [liftHetMultiParty_query_inr]
  rfl

private lemma hCom2Hybrid_inl_lift {NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : Fin 2 × HComInput) :
    ((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
      (hCom2Hybrid κ C)).handle (.inl p)).run PUnit.unit =
    (ProbOracleComp.query
      (spec := hetSessionSpec 2 (fun _ => HComInput) (fun _ => HComOutput)
        (fun _ => RoutedNetQ 2 HComInput NQ) (fun _ => RoutedNetR HComOutput NR))
      ⟨if hComInputIsSender p.2 then p.1 else 1 - p.1, Sum.inl p⟩) >>=
        fun a => pure (a, PUnit.unit) := by
  rcases p with ⟨i, ix⟩
  cases ix <;> exact liftHetMultiParty_query_stateT _

private lemma hCom2Hybrid_inr_lift {NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2))
    (s0 : Fin 2) (rq : RoutedNetQ 2 HComInput NQ) :
    ((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
      (hCom2Hybrid κ C)).handle (.inr (.sub s0 rq))).run PUnit.unit =
    (ProbOracleComp.query
      (spec := hetSessionSpec 2 (fun _ => HComInput) (fun _ => HComOutput)
        (fun _ => RoutedNetQ 2 HComInput NQ) (fun _ => RoutedNetR HComOutput NR))
      ⟨s0, Sum.inr rq⟩) >>= fun a => pure (Sum.inr a, PUnit.unit) := by
  have h := multiHybridWrap_handle_inr_sub
    (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
    (hCom2Hybrid κ C) s0 rq PUnit.unit
  rw [map_eq_pure_bind] at h
  exact h

/-- Party query behavior on `routeCorrupt C (multiHybridWrap (hCom2Hybrid κ C))`. -/
theorem hCom2HybridWrap_inl_run {NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComInput)
    (s : (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
      (hCom2Hybrid κ C)).State) :
    let q0 : (_ : Fin 2) × ((Fin 2 × HComInput) ⊕ (RoutedNetQ 2 HComInput NQ)) :=
      ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩
    ((routeCorrupt C (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
        (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C))).handle (.inl (i, x))).run s =
      if i ∈ C then pure (none, s)
      else (ProbOracleComp.query q0 >>= fun r : Option HComOutput => pure (r, s)) := by
  by_cases hi : i ∈ C
  · simp [routeCorrupt, hi]
  · simp only [routeCorrupt, hi, ↓reduceIte]
    cases s
    exact hCom2Hybrid_inl_lift (NQ := NQ) (NR := NR) κ C (i, x)

/-- Corrupted party query on `routeCorrupt C (multiHybridWrap (hCom2Hybrid κ C))`. -/
theorem hCom2HybridWrap_inr_inl_run {NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (x : HComInput)
    (s : (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
      (hCom2Hybrid κ C)).State) :
    let q0 : (_ : Fin 2) × ((Fin 2 × HComInput) ⊕ (RoutedNetQ 2 HComInput NQ)) :=
      ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩
    ((routeCorrupt C (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
        (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C))).handle (.inr (.inl (i, x)))).run s =
      (ProbOracleComp.query q0 >>=
        fun r : Option HComOutput => pure (Sum.inl r, s)) := by
  dsimp only [routeCorrupt, routeNet]
  rw [ite_eq_left hi]
  change (Sum.inl <$> (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
      (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C)).handle (.inl (i, x)) :
      StateT (multiHybridWrap (hCom2Hybrid κ C)).State _ _).run s = _
  rw [StateT.run_map]
  cases s
  rw [hCom2Hybrid_inl_lift (NQ := NQ) (NR := NR) κ C (i, x)]
  rfl

/-- Sub-session query behavior on `routeCorrupt C (multiHybridWrap (hCom2Hybrid κ C))`. -/
theorem hCom2HybridWrap_inr_inr_run {NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2))
    (session : Fin 2) (qSub : RoutedNetQ 2 HComInput NQ)
    (s : (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
      (hCom2Hybrid κ C)).State) :
    ((routeCorrupt C (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
        (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C))).handle
          (.inr (.inr (.sub session qSub)))).run s =
      (ProbOracleComp.query
          (spec := depSessionSpec fun _ : Fin 2 =>
            execSpec 2 HComInput HComOutput (Fin 2 × HComInput ⊕ NQ) (Option HComOutput ⊕ NR))
          ⟨session, Sum.inr qSub⟩ >>=
        fun r : RoutedNetR HComOutput NR => pure (Sum.inr (Sum.inr r), s)) := by
  dsimp only [routeCorrupt, routeNet, multiHybridWrap, pkgMultiHybridWrap]
  change (Sum.inr <$> StateT.lift ((fun r => Sum.inr r) <$>
      ProbOracleComp.query (spec := depSessionSpec fun _ : Fin 2 =>
        execSpec 2 HComInput HComOutput (Fin 2 × HComInput ⊕ NQ) (Option HComOutput ⊕ NR))
        ⟨session, Sum.inr qSub⟩) :
      StateT (multiHybridWrap (hCom2Hybrid κ C)).State _ _).run s = _
  rw [StateT.run_map, StateT.run_lift]
  rfl

private lemma exists_word_of_mem_lowerWith_query_map_pure {ιI : Type}
    {I : ιI → Type} (iI : WordInterface I) {St : Type} (u : St)
    (b : ℕ) (q₀ : ιI) {α : Type} (f : I q₀ → α) {y : α × St}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
      (ProbOracleComp.query q₀ >>= fun r => pure (f r, u)))) :
    ∃ w : List Bool, y.1 = f (iI.decodeReply q₀ (List.take b w)) := by
  have hmap : (ProbOracleComp.query q₀ >>= fun r => pure (f r, u)) =
      (fun x : I q₀ × St => (f x.1, x.2)) <$>
        (ProbOracleComp.query q₀ >>= fun r => pure (r, u)) := by
    rw [map_eq_pure_bind, bind_assoc]
    simp only [pure_bind]
  rw [hmap, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hy
  obtain ⟨⟨r', s'⟩, hy', heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iI b _ u hy'
  exact ⟨w, by cases heq; exact congrArg f hw⟩

private lemma hCom2HybridWrap_replyBound_sub {NQ NR : Type} (subNet : WordPort NQ NR) :
    let iSub := WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)
    let iDep := depSessionInterface fun _ : Fin 2 => iSub
    let iOuter := WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)
    ∀ (bDep : PPTParam 2 → ℕ)
      (_hleDep : ∀ (p : PPTParam 2)
        (q : (_ : Fin 2) × ((Fin 2 × HComInput) ⊕ RoutedNetQ 2 HComInput NQ)) (w : List Bool),
        (iDep.reply q (iDep.decodeReply q (List.take p.replyBound w))).length ≤ bDep p)
      (p : PPTParam 2)
      (q : (Fin 2 × HComInput) ⊕
        RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (s : PUnit)
      (y : (execSpec 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)) q) × PUnit),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iDep p.replyBound
        (((routeCorrupt p.corrupted (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
          (NR := RoutedNetR HComOutput NR) (hCom2Hybrid p.secParam p.corrupted))).handle
          q).run s)) →
      (iOuter.reply q y.1).length ≤ bDep p + (hcomPartyPort.reply none).length + 1 := by
  intro iSub iDep iOuter bDep hleDep p q s y hy
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (e | ⟨session, rq⟩))
  · by_cases hi : i ∈ p.corrupted <;> cases s
    · simp only [routeCorrupt, hi, ↓reduceIte] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      change (hcomPartyPort.reply none).length ≤ _
      omega
    · rw [hCom2HybridWrap_inl_run (NQ := NQ) (NR := NR) p.secParam p.corrupted i x (),
        ite_eq_right hi] at hy
      obtain ⟨w, hw⟩ :=
        exists_word_of_mem_support_lowerWith_query_bind_pure iDep p.replyBound _ () hy
      rw [hw]
      exact (hleDep p ⟨if hComInputIsSender x then i else 1 - i, .inl (i, x)⟩ w).trans
        (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
  · by_cases hi : i ∈ p.corrupted <;> cases s
    · rw [hCom2HybridWrap_inr_inl_run (NQ := NQ) (NR := NR) p.secParam p.corrupted hi x ()] at hy
      obtain ⟨w, hw⟩ := exists_word_of_mem_lowerWith_query_map_pure iDep PUnit.unit
        p.replyBound _ (fun r => (Sum.inl r : _)) hy
      rw [hw]
      change (false :: hcomPartyPort.reply _).length ≤ bDep p + _ + 1
      rw [List.length_cons]
      have hbd := hleDep p ⟨if hComInputIsSender x then i else 1 - i, Sum.inl (i, x)⟩ w
      exact (Nat.add_le_add_right hbd 1).trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
    · simp only [routeCorrupt, routeNet, hi, ↓reduceIte] at hy
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
      change (false :: hcomPartyPort.reply none).length ≤ _
      rw [List.length_cons]
      omega
  · exact Empty.elim e
  · cases s
    rw [hCom2HybridWrap_inr_inr_run (NQ := NQ) (NR := NR)
      p.secParam p.corrupted session rq ()] at hy
    obtain ⟨w, hw⟩ := exists_word_of_mem_lowerWith_query_map_pure iDep PUnit.unit
      p.replyBound _ (fun r => (Sum.inr (Sum.inr r) : _)) hy
    rw [hw]
    change (true :: (hcomPartyPort.sum subNet).reply _).length ≤ bDep p + _ + 1
    rw [List.length_cons]
    have hbd := hleDep p ⟨session, Sum.inr rq⟩ w
    exact (Nat.add_le_add_right hbd 1).trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1)

private theorem hCom2HybridWrap_isReplyBounded {NQ NR : Type} (subNet : WordPort NQ NR) :
    let iSub := WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)
    let iDep := depSessionInterface fun _ : Fin 2 => iSub
    let iOuter := WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)
    Machine.IsReplyBounded
      (fun κ C => routeCorrupt C (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
        (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C))) iDep iOuter := by
  intro iSub iDep iOuter
  obtain ⟨bDep, hbDep, hleDep⟩ := WordInterface.exists_polyBounded_reply_take (n := 2) iDep
  exact ⟨fun p => bDep p + (hcomPartyPort.reply none).length + 1, hbDep.add (.const _),
    fun p q s y hy => hCom2HybridWrap_replyBound_sub subNet bDep hleDep p q s y hy⟩

private lemma computable_hComInputIsSender :
    ComputableInPolyTime hComInputIsSender encHComInput encBool := by
  have he : ComputableInPolyTime hcomInputEquiv encHComInput
      (encSum (encProd encNat encBool) (encSum (encList encNat)
        (encSum encNat (encList encNat)))) :=
    ComputableInPolyTime.of_eq fun x => by cases x <;> rfl
  have hb : ComputableInPolyTime
      (Sum.elim (fun _ : ℕ × Bool => true) (Sum.elim (fun _ : List ℕ => true)
        (Sum.elim (fun _ : ℕ => false) (fun _ : List ℕ => false))))
      (encSum (encProd encNat encBool) (encSum (encList encNat)
        (encSum encNat (encList encNat)))) encBool := by
    realize_ppt
  exact (hb.comp he).of_enc_eq fun x => congrArg encBool (by cases x <;> rfl)

private lemma computable_hCom2Session :
    ComputableInPolyTime
      (fun w : List Bool =>
        let p := hcomPartyPort.queryDecoder.decode w
        if hComInputIsSender p.2 then p.1 else 1 - p.1)
      encBits (encFinite (Fin 2)) := by
  have hp := hcomPartyPort.queryDecoder.computableInPolyTime
  have hIdx := WordPort.computable_partyIndex (n := 2) hcomIn
  have hIn : ComputableInPolyTime (Prod.snd : Fin 2 × HComInput → HComInput)
      hcomPartyPort.query encHComInput := by
    realize_ppt [hcomPartyPort, WordPort.party]
  have hb := computable_hComInputIsSender.comp (hIn.comp hp)
  have hITE : ComputableInPolyTime
      (fun x : Bool × Fin 2 => if x.1 = true then x.2 else 1 - x.2)
      (encProd encBool (encFinite (Fin 2))) (encFinite (Fin 2)) := .of_finite _
  exact (hITE.comp (hb.prod hIdx)).of_enc_eq fun _ => rfl

private lemma hCom2HybridWrap_inl_ppt {NQ NR : Type} (subNet : WordPort NQ NR) :
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
    IsOraclePPTOn (Operation := iI.Channel)
      (WordCodec.callEnc 2 (ch := iE.Channel)) (encProd encBits encBits)
      (fun c => wordHandle (fun κ C =>
          multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
            (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec)
          c.param (Sum.inl (), c.request.payload) c.stateWord) := by
  intro iI iE
  have hpay := WordCodec.call_pay_pt (n := 2) (ch := iE.Channel)
  have hch :=
    (ComputableInPolyTime.of_finite (encOut := encFinite iI.Channel)
      fun s : Fin 2 => (⟨s, .inl ()⟩ : iI.Channel)).comp (computable_hCom2Session.comp hpay)
  have hreq : ComputableInPolyTime
      (fun c : WordCodec.Call 2 iE.Channel =>
        hcomPartyPort.query (hcomPartyPort.queryDecoder.decode c.request.payload))
      (WordCodec.callEnc 2 (ch := iE.Channel)) encBits :=
    (hcomPartyPort.queryDecoder.computableInPolyTime.comp hpay).encoding_comp
  have hlim : ComputableInPolyTime (fun c : WordCodec.Call 2 iE.Channel => c.param.replyBound)
      (WordCodec.callEnc 2 (ch := iE.Channel)) encUnary := by
    have := WordCodec.call_param_pt (n := 2) (ch := iE.Channel); realize_ppt
  have hk : ComputableInPolyTime
      (fun p : WordCodec.Call 2 iE.Channel × List Bool => (p.2, ([] : List Bool)))
      (encProd (WordCodec.callEnc 2 (ch := iE.Channel)) encBits) (encProd encBits encBits) := by
    realize_ppt
  refine (iI.isOraclePPTOn_lowerWith_queryBind
    (q := fun c : WordCodec.Call 2 iE.Channel =>
      let p := hcomPartyPort.queryDecoder.decode c.request.payload
      ⟨if hComInputIsSender p.2 then p.1 else 1 - p.1, .inl p⟩)
    (k := fun _ w => pure (w, ([] : List Bool)))
    hch hreq hlim (iI.isOraclePPTOn_lowerWith_pure hk)).congr fun c _ oracle s => ?_
  dsimp only [wordHandle]
  rw [show iE.decodeQuery (.inl ()) c.request.payload =
    .inl (hcomPartyPort.queryDecoder.decode c.request.payload) from rfl]
  cases hst : punitWordCodec.decode c.stateWord
  change ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI _ _) s =
    ProbOracleComp.runWith oracle
      ((fun result : Option HComOutput × PUnit =>
        (iE.reply (.inl (hcomPartyPort.queryDecoder.decode c.request.payload)) result.1,
          ([] : List Bool))) <$>
      ProbOracleComp.lowerWith iI c.param.replyBound
        (((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
          (hCom2Hybrid c.param.secParam c.param.corrupted)).handle
            (.inl (hcomPartyPort.queryDecoder.decode c.request.payload))).run PUnit.unit)) s
  rw [hCom2Hybrid_inl_lift]
  simp only [ProbOracleComp.lowerWith]
  rw [← ProbOracleComp.simulate_map]
  refine congrArg (fun prog => ProbOracleComp.runWith oracle
    (ProbOracleComp.simulate (iI.lowerQuery c.param.replyBound) prog) s) ?_
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

private lemma hCom2HybridWrap_inr_ppt {NQ NR : Type} (subNet : WordPort NQ NR) :
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
    IsOraclePPTOn (Operation := iI.Channel)
      (WordCodec.callEnc 2 (ch := iE.Channel)) (encProd encBits encBits)
      (fun c => wordHandle (fun κ C =>
          multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
            (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec)
          c.param (Sum.inr (), c.request.payload) c.stateWord) := by
  intro iI iE
  let subPort := WordPort.sum hcomPartyPort subNet
  let unpack : MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ) → Fin 2 × RoutedNetQ 2 HComInput NQ
    | .outer e => e.elim
    | .sub s x => (s, x)
  have hunpack : ComputableInPolyTime unpack (hCom2CompNetPortOf subNet).query
      (encProd (encFinEnum (Fin 2)) subPort.query) :=
    ComputableInPolyTime.of_eq fun q => by rcases q with ⟨⟨⟩⟩ | _; rfl
  have hpay := WordCodec.call_pay_pt (n := 2) (ch := iE.Channel)
  have hsub := hunpack.comp
    ((hCom2CompNetPortOf subNet).queryDecoder.computableInPolyTime.comp hpay)
  have hlim : ComputableInPolyTime (fun c : WordCodec.Call 2 iE.Channel => c.param.replyBound)
      (WordCodec.callEnc 2 (ch := iE.Channel)) encUnary := by
    have := WordCodec.call_param_pt (n := 2) (ch := iE.Channel); realize_ppt
  have hk : ComputableInPolyTime
      (fun p : WordCodec.Call 2 iE.Channel × List Bool => (p.2, ([] : List Bool)))
      (encProd (WordCodec.callEnc 2 (ch := iE.Channel)) encBits) (encProd encBits encBits) := by
    realize_ppt
  refine (iI.isOraclePPTOn_lowerWith_queryBind
    (q := fun c : WordCodec.Call 2 iE.Channel =>
      let p := unpack ((hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload)
      ⟨p.1, .inr p.2⟩)
    (k := fun _ w => pure (w, ([] : List Bool)))
    ((ComputableInPolyTime.of_finite (encOut := encFinite iI.Channel)
      fun s : Fin 2 => (⟨s, .inr ()⟩ : iI.Channel)).comp
      ((ComputableInPolyTime.fst _ _).comp hsub))
    ((ComputableInPolyTime.snd _ _).comp hsub).encoding_comp hlim
    (iI.isOraclePPTOn_lowerWith_pure hk)).congr fun c _ oracle s => ?_
  dsimp only [wordHandle]
  rw [show iE.decodeQuery (.inr ()) c.request.payload =
    .inr ((hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload) from rfl]
  rcases (hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload with ⟨⟨⟩⟩ | ⟨s0, rq⟩
  cases hst : punitWordCodec.decode c.stateWord
  change ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith iI c.param.replyBound
      (ProbOracleComp.query (spec := hetSessionSpec 2 (fun _ => HComInput) (fun _ => HComOutput)
        (fun _ => RoutedNetQ 2 HComInput NQ) (fun _ => RoutedNetR HComOutput NR)) ⟨s0, .inr rq⟩ >>=
        fun r => pure (iI.reply ⟨s0, .inr rq⟩ r, ([] : List Bool)))) s =
    ProbOracleComp.runWith oracle
      ((fun result : (Empty ⊕ RoutedNetR HComOutput NR) × PUnit =>
        (iE.reply (.inr (.sub s0 rq)) result.1, ([] : List Bool))) <$>
      ProbOracleComp.lowerWith iI c.param.replyBound
        (((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
          (hCom2Hybrid c.param.secParam c.param.corrupted)).handle (.inr (.sub s0 rq))).run
          PUnit.unit)) s
  rw [hCom2Hybrid_inr_lift]
  simp only [ProbOracleComp.lowerWith]
  rw [← ProbOracleComp.simulate_map]
  refine congrArg (fun prog => ProbOracleComp.runWith oracle
    (ProbOracleComp.simulate (iI.lowerQuery c.param.replyBound) prog) s) ?_
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

private noncomputable def hCom2HybridWrapCert {NQ NR : Type} (subNet : WordPort NQ NR) :
    PPTCertificate
      (fun κ C => multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ)
        (NR := RoutedNetR HComOutput NR) (hCom2Hybrid κ C))
      (depSessionInterface fun _ : Fin 2 =>
        WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet))
      (WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)) where
  codec _ _ := punitWordCodec
  init := (isPPTOn_iff_encoded.mp (by realize_ppt : ComputableInPolyTime
    (fun _ : PPTParam 2 => ([] : List Bool)) (encPPTParam 2) encBits).isPPTOn).congr
      fun _ => rfl
  handle := by
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
    refine (IsOraclePPTOn.finite_cases (Tag := iE.Channel) WordCodec.call_ch_pt
      (branch := fun ch c => wordHandle (fun κ C =>
        multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
          (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec) c.param
            (ch, c.request.payload) c.stateWord) ?_).preprocess
      (WordCodec.callEnc_of_handler 2)
    rintro (⟨⟩ | ⟨⟩)
    · exact hCom2HybridWrap_inl_ppt subNet
    · exact hCom2HybridWrap_inr_ppt subNet
  normalize := by realize_ppt [punitWordCodec]
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve _ _ _ _ hresult := by
    dsimp only [wordHandle] at hresult
    supp_cases hresult
    exact le_rfl

/-- `absorbMultiHybrid C hCom2Hybrid` preserves uniform strict-PPT environments. -/
theorem absorbMultiHybrid_hCom2Hybrid_isPPT {NQ NR : Type} (subNet : WordPort NQ NR)
    (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)))
    (hZ : Z.IsPPT hcomPartyPort (hCom2RealNetPortOf subNet)) :
    Probability.IsOraclePPTOn encEnvParam Encoding.encBool fun e =>
      ProbOracleComp.lowerWith
        (depSessionInterface fun _ : Fin 2 =>
          WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet))
        e.replyBound (absorbMultiHybrid C hCom2Hybrid Z e.secParam e.aux) := by
  let iSub := WordInterface.exec hcomPartyPort (hcomPartyPort.sum subNet)
  let iDep := depSessionInterface fun _ : Fin 2 => iSub
  let iOuter := WordInterface.exec hcomPartyPort (hCom2RealNetPortOf subNet)
  let W : ℕ → Finset (Fin 2) → Machine _ _ :=
    fun κ C' => routeCorrupt C'
      (multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
        (hCom2Hybrid κ C'))
  have hW : Machine.IsPPTFamily W iDep iOuter :=
    ⟨(hCom2HybridWrapCert subNet).routeCorrupt (WordPort.computable_partyIndex (n := 2) hcomIn)⟩
  exact Environment.IsPPT.isOraclePPTOn_lowerWith_link hZ hW
    (hCom2HybridWrap_isReplyBounded subNet) C

/-- Extracts directional sub-session replies from `hCom2Hybrid` network replies. -/
@[expose] def hCom2PairSubReply :
    RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) →
      RoutedNetR HComOutput (Option HComOutput)
  | .inr (.inr r) => r
  | _ => .inl none

/-- Lifts a directional sub-session program into `hCom2Hybrid` network session `j`. -/
@[expose] def liftHCom2PairSub {α : Type} (j : Fin 2)
    (prog : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput))) α) :
    ProbOracleComp
      (netSpec (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)))) α :=
  ProbOracleComp.simulate
    (fun q => hCom2PairSubReply <$> ProbOracleComp.query
      (spec := netSpec
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
      (.inr (.sub j q)))
    prog

/-- Two-session parallel simulator lifting session-level simulators `(S 0, S 1)` across the
`hCom2Hybrid` two-session network wrapper `hCom2CompNetPort`. -/
@[expose] def hCom2PairSim {NQ NR : Type}
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR)) :
    Adversary 2
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR))
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) :=
  fun κ C =>
    { State := (j : Fin 2) → (S j κ C).State
      init := OracleComp.pi fun j => (S j κ C).init
      handle
        | .inl p => StateT.lift (outerReply <$> ProbOracleComp.query (.inl p))
        | .inr (.outer q) => Empty.elim q
        | .inr (.sub j q) => fun s =>
            liftHCom2PairSub j
              ((fun x => (Sum.inr (Sum.inr x.1), Function.update s j x.2)) <$>
                ((S j κ C).handle q).run (s j)) }

private noncomputable def hCom2PairPortMap (j : Fin 2) :
    WordInterface.PortMap
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net hCom2RealNetPort) where
  queryMap q := .inr (.sub j q)
  replyBack _ r := hCom2PairSubReply r
  channelMap _ := ()
  wordMap _ w := true :: (delimit (encFinEnum (Fin 2) j) ++ w)
  replyMap _ w := if w.headD false then w.tail
    else (WordPort.sum hcomPartyPort hcomBackPort).reply (.inl none)
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ w := by
    have hnone : (WordPort.sum hcomPartyPort hcomBackPort).replyDecoder.decode
        ((WordPort.sum hcomPartyPort hcomBackPort).reply (.inl none)) = .inl none :=
      (WordPort.sum hcomPartyPort hcomBackPort).replyDecoder.decode_enc (.inl none)
    rcases w with _ | ⟨_ | _, u⟩ <;> [exact hnone; exact hnone; rfl]
  wordMap_poly := by
    have hpre : ComputableInPolyTime (fun _ : Unit × List Bool =>
        true :: delimit (encFinEnum (Fin 2) j))
        (encProd (encFinite Unit) encBits) encBits := .const _
    realize_ppt
  replyMap_poly := by
    have hnone : ComputableInPolyTime
        (fun _ : Unit × List Bool => (WordPort.sum hcomPartyPort hcomBackPort).reply (.inl none))
        (encProd (encFinite Unit) encBits) encBits := .const _
    realize_ppt

private def hCom2PairCNone : ℕ :=
  ((WordPort.sum hcomPartyPort hcomBackPort).reply (.inl none)).length

private def hCom2PairShiftParam (p : PPTParam 2) : PPTParam 2 :=
  ⟨p.secParam, p.replyBound + hCom2PairCNone, p.corrupted⟩

private lemma hCom2PairShiftParam_pt :
    ComputableInPolyTime (fun p : PPTParam 2 => hCom2PairShiftParam p)
      (encPPTParam 2) (encPPTParam 2) := by
  change ComputableInPolyTime
    (fun p : PPTParam 2 => PPTParam.mk p.secParam (p.replyBound + hCom2PairCNone) p.corrupted)
    (encPPTParam 2) (encPPTParam 2)
  realize_ppt

private lemma hCom2PairPortMap_fit (j : Fin 2) (p : PPTParam 2) (c : Unit) (w : List Bool) :
    ((hCom2PairPortMap j).replyMap c (List.take p.replyBound w)).length ≤
      (hCom2PairShiftParam p).replyBound := by
  dsimp only [hCom2PairPortMap, hCom2PairShiftParam, hCom2PairCNone]
  by_cases hw : (List.take p.replyBound w).headD false = true
  · simp only [hw, ↓reduceIte]
    have htl : (List.take p.replyBound w).tail.length ≤ (List.take p.replyBound w).length := by
      rw [List.length_tail]; omega
    exact htl.trans ((List.length_take_le _ _).trans (Nat.le_add_right _ _))
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    exact Nat.le_add_left _ _

private lemma liftHCom2PairSub_map {α β : Type} (j : Fin 2) (f : α → β)
    (p : ProbOracleComp (netSpec (RoutedNetQ 2 HComInput HComBackdoor)
      (RoutedNetR HComOutput (Option HComOutput))) α) :
    liftHCom2PairSub j (f <$> p) = f <$> ((hCom2PairPortMap j).adapt p) := by
  dsimp only [liftHCom2PairSub, WordInterface.PortMap.adapt, hCom2PairPortMap]
  rw [ProbOracleComp.simulate_map]

private lemma hCom2PairSim_handle_inl {NQ NR : Type}
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    {κ : ℕ} {C : Finset (Fin 2)} (q : Fin 2 × HComInput) (s : (hCom2PairSim S κ C).State) :
    ((hCom2PairSim S κ C).handle (Sum.inl q)).run s =
      ((fun r => (outerReply r, s)) <$>
        ProbOracleComp.query
          (spec := netSpec
            (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
            (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
          (Sum.inl q)) := by
  let sFn : (j : Fin 2) → (S j κ C).State := s
  change (StateT.lift (outerReply <$> ProbOracleComp.query
    (spec := netSpec
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
    (Sum.inl q))).run sFn = _
  rw [StateT.run_lift, bind_pure_comp, Functor.map_map]
  rfl

private lemma hCom2PairSim_inl_decode {NQ NR : Type} (subNet : WordPort NQ NR)
    {w : List Bool} (hw : w.headD false = false) :
    (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery () w =
      .inl (hcomPartyPort.queryDecoder.decode w.tail) := by
  rcases hpay : w with _ | ⟨_ | _, _⟩ <;> try rfl
  rw [hpay] at hw
  exact Bool.noConfusion hw

private lemma hCom2PairSim_inl_reply_eq {NQ NR : Type} (subNet : WordPort NQ NR)
    (q : Fin 2 × HComInput)
    (r : Option HComOutput ⊕ (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) :
    (if ((WordInterface.net hCom2RealNetPort).reply (.inl q) r).headD false then
        (hCom2RealNetPortOf subNet).reply (.inl none)
      else (hCom2RealNetPortOf subNet).reply (Sum.inl (hcomPartyPort.replyDecoder.decode
        ((WordInterface.net hCom2RealNetPort).reply (.inl q) r).tail))) =
      (WordInterface.net (hCom2RealNetPortOf subNet)).reply (.inl q) (outerReply r) := by
  rcases r with r₀ | (e | _)
  · change (hCom2RealNetPortOf subNet).reply
      (.inl (hcomPartyPort.replyDecoder.decode (hcomPartyPort.reply r₀))) = _
    rw [hcomPartyPort.replyDecoder.decode_enc r₀]
    rfl
  · exact Empty.elim e
  · rfl

private lemma hCom2PairSim_inl_post_pt {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet))) :
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    let codec := fun κ C => finPiCodec (fun j => (d j).codec κ C)
    ComputableInPolyTime (fun p : WordCodec.Call 2 iOut.Channel × List Bool =>
      (if p.2.headD false then (hCom2RealNetPortOf subNet).reply (.inl none)
        else (hCom2RealNetPortOf subNet).reply
          (Sum.inl (hcomPartyPort.replyDecoder.decode p.2.tail)),
        (codec p.1.param.secParam p.1.param.corrupted).enc
          ((codec p.1.param.secParam p.1.param.corrupted).decode p.1.stateWord)))
      (encProd (WordCodec.callEnc 2 (ch := iOut.Channel)) encBits) (encProd encBits encBits) := by
  intro iOut codec
  have := WordCodec.call_param_pt (n := 2) (ch := iOut.Channel)
  have := WordCodec.call_sw_pt (n := 2) (ch := iOut.Channel)
  have := hcomPartyPort.replyDecoder.computableInPolyTime.encoding_comp
  have := computable_finPiCodec_normalize
    (fun j (p : PPTParam 2) => (d j).codec p.secParam p.corrupted) (fun j => (d j).normalize)
  have : ComputableInPolyTime (fun _ : List Bool =>
      (hCom2RealNetPortOf subNet).reply (.inl none)) encBits encBits := .const _
  realize_ppt

private theorem hCom2PairSim_handle_inl_ppt {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet))) :
    let iIn := WordInterface.net hCom2RealNetPort
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    let codec := fun κ C => finPiCodec (fun j => (d j).codec κ C)
    Probability.IsOraclePPTOn (Operation := iIn.Channel)
      (WordCodec.callEnc 2 (ch := iOut.Channel)) (encProd encBits encBits) fun call =>
        if call.request.payload.headD false = false then
          wordHandle (hCom2PairSim S) iIn iOut codec call.param
            (call.request.channel, call.request.payload) call.stateWord
        else pure ([], []) := by
  intro iIn iOut codec
  have hcond : ComputableInPolyTime (fun call : WordCodec.Call 2 iOut.Channel =>
      decide (call.request.payload.headD false = false))
      (WordCodec.callEnc 2 (ch := iOut.Channel)) Encoding.encBool := by
    have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel); realize_ppt
  have hq : ComputableInPolyTime (fun call : WordCodec.Call 2 iOut.Channel =>
      false :: hcomPartyPort.query (hcomPartyPort.queryDecoder.decode call.request.payload.tail))
      (WordCodec.callEnc 2 (ch := iOut.Channel)) encBits := by
    have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel)
    have := hcomPartyPort.queryDecoder.computableInPolyTime.encoding_comp; realize_ppt
  have hbranch := WordInterface.isOraclePPTOn_lowerWith_queryBind iIn
    (lim := fun c : WordCodec.Call 2 iOut.Channel => c.param.replyBound)
    (q := fun c : WordCodec.Call 2 iOut.Channel =>
      .inl (hcomPartyPort.queryDecoder.decode c.request.payload.tail))
    (k := fun z w => pure
      (if w.headD false then (hCom2RealNetPortOf subNet).reply (.inl none)
        else (hCom2RealNetPortOf subNet).reply (Sum.inl (hcomPartyPort.replyDecoder.decode w.tail)),
        (codec z.param.secParam z.param.corrupted).enc
          ((codec z.param.secParam z.param.corrupted).decode z.stateWord)))
    (.const ()) hq (by have := WordCodec.call_param_pt (n := 2) (ch := iOut.Channel); realize_ppt)
    (WordInterface.isOraclePPTOn_lowerWith_pure iIn
      (lim := fun p : WordCodec.Call 2 iOut.Channel × List Bool => p.1.param.replyBound)
      (hCom2PairSim_inl_post_pt subNet S d))
  refine (Probability.IsOraclePPTOn.cond hcond hbranch
    (ComputableInPolyTime.isOraclePPTOn (.const ([], [])))).congr fun call _ oracle s => ?_
  by_cases hw : call.request.payload.headD false = false
  · simp only [hw, decide_true, ↓reduceIte]
    dsimp only [wordHandle]
    rw [show call.request.channel = () from rfl, hCom2PairSim_inl_decode subNet hw,
      hCom2PairSim_handle_inl]
    simp only [ProbOracleComp.lowerWith]
    rw [← ProbOracleComp.simulate_map]
    refine congrArg (fun prog => ProbOracleComp.runWith oracle
      (ProbOracleComp.simulate (iIn.lowerQuery call.param.replyBound) prog) s) ?_
    simp only [iIn, iOut, hCom2PairSim_inl_reply_eq subNet, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    rfl
  · rw [ite_eq_right fun h => hw (of_decide_eq_true h), ite_eq_right hw]

private lemma hCom2PairSim_lowerWith_sub {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (κ b : ℕ) (C : Finset (Fin 2)) (j : Fin 2) (rq : RoutedNetQ 2 HComInput NQ)
    (sFn : (k : Fin 2) → (S k κ C).State)
    (q0 : RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
    (hq : q0 = .inr (.sub j rq)) :
    ((fun result =>
        (((WordInterface.net (hCom2RealNetPortOf subNet)).reply q0) result.1,
          (finPiCodec fun k => (d k).codec κ C).enc result.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net hCom2RealNetPort) b
        (((hCom2PairSim S κ C).handle q0).run sFn)) =
      ((fun x : RoutedNetR HComOutput NR × (S j κ C).State =>
          (((WordInterface.net (hCom2RealNetPortOf subNet)).reply (.inr (.sub j rq)))
              (Sum.inr (Sum.inr x.1)),
            (finPiCodec fun k => (d k).codec κ C).enc (Function.update sFn j x.2))) <$>
        ProbOracleComp.lowerWith (WordInterface.net hCom2RealNetPort) b
          ((hCom2PairPortMap j).adapt (((S j κ C).handle rq).run (sFn j)))) := by
  subst hq
  have h1 : ((hCom2PairSim S κ C).handle (.inr (.sub j rq))).run sFn =
      (fun x : RoutedNetR HComOutput NR × (S j κ C).State =>
        ((Sum.inr (Sum.inr x.1) : Option HComOutput ⊕ (Empty ⊕ RoutedNetR HComOutput NR)),
          Function.update sFn j x.2)) <$>
        (hCom2PairPortMap j).adapt (((S j κ C).handle rq).run (sFn j)) :=
    liftHCom2PairSub_map j _ _
  rw [h1]
  dsimp only [hCom2PairSim]
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, Functor.map_map]

private lemma hCom2PairSim_sub_decode {NQ NR : Type} (subNet : WordPort NQ NR)
    {w : List Bool} {j : Fin 2} {rq : RoutedNetQ 2 HComInput NQ}
    (hq : (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery () w = .inr (.sub j rq)) :
    rq = (WordPort.sum hcomPartyPort subNet).queryDecoder.decode
      (Encoding.dropDelimited w.tail) := by
  rcases w with _ | ⟨_ | _, t⟩
  · contradiction
  · contradiction
  · have hq' : (Sum.inr (HetMultiNetQ.sub ((WordPort.finDecoder 2).decode (Encoding.undelimit t))
        ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode (Encoding.dropDelimited t))) :
      (Fin 2 × HComInput) ⊕ HetMultiNetQ 2 Empty fun _ => RoutedNetQ 2 HComInput NQ) =
      Sum.inr (HetMultiNetQ.sub j rq) := hq
    cases hq'
    rfl

private lemma hCom2PairSim_sub_decode_of_cond {NQ NR : Type} (subNet : WordPort NQ NR)
    {w : List Bool} {j : Fin 2} (h1 : w.headD false = true)
    (h2 : (WordPort.finDecoder 2).decode (Encoding.undelimit w.tail) = j) :
    (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery () w =
      .inr (.sub j ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode
        (Encoding.dropDelimited w.tail))) := by
  rcases hpay : w with _ | ⟨_ | _, _⟩ <;> [exact absurd h1 (by simp [hpay]);
    exact absurd h1 (by simp [hpay]); skip]
  rw [hpay] at h2
  change Sum.inr (HetMultiNetQ.sub (SubRoutedQ := fun _ : Fin 2 => RoutedNetQ 2 HComInput NQ)
    ((WordPort.finDecoder 2).decode _)
    ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode _)) = _
  rw [h2]

private lemma hCom2PairSim_sub_branch_ppt {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (j : Fin 2) :
    let iIn := WordInterface.net hCom2RealNetPort
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    Probability.IsOraclePPTOn (Operation := iIn.Channel)
      (WordCodec.callEnc 2 (ch := iOut.Channel)) (encProd encBits encBits) fun call =>
        let rq := (WordPort.sum hcomPartyPort subNet).queryDecoder.decode
          (Encoding.dropDelimited call.request.payload.tail)
        let sDecFn := (finPiCodec fun k => (d k).codec call.param.secParam
          call.param.corrupted).decode call.stateWord
        (fun x : RoutedNetR HComOutput NR × (S j call.param.secParam call.param.corrupted).State =>
            (iOut.reply (.inr (.sub j rq)) (.inr (.inr x.1)),
              (finPiCodec fun k => (d k).codec call.param.secParam call.param.corrupted).enc
                (Function.update sDecFn j x.2))) <$>
          ProbOracleComp.lowerWith iIn call.param.replyBound
            ((hCom2PairPortMap j).adapt (((S j call.param.secParam call.param.corrupted).handle
              rq).run (sDecFn j))) := by
  intro iIn iOut
  let chSub : (WordInterface.net (WordPort.sum hcomPartyPort subNet)).Channel := ()
  have had := CertifiedStep.adapt
    (chOut := (WordInterface.net (WordPort.sum hcomPartyPort subNet)).Channel)
    (d j) (hCom2PairPortMap j) hCom2PairShiftParam hCom2PairShiftParam_pt
    (fun _ => rfl) (fun _ => rfl) (hCom2PairPortMap_fit j) chSub
    (fun w => Encoding.dropDelimited w.tail) (by realize_ppt) fun _ _ => le_rfl
  have harg : ComputableInPolyTime (fun call : WordCodec.Call 2 iOut.Channel =>
      (call.param, (chSub, call.request.payload),
        (Decoder.finFn 2 Decoder.bits).decode call.stateWord j))
      (WordCodec.callEnc 2 (ch := iOut.Channel)) (Probability.encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net (WordPort.sum hcomPartyPort subNet)).Channel) encBits) := by
    have := (Decoder.finFn 2 Decoder.bits).computableInPolyTime
    have := WordCodec.call_param_pt (n := 2) (ch := iOut.Channel)
    have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel)
    have := WordCodec.call_sw_pt (n := 2) (ch := iOut.Channel)
    dsimp only [Probability.encHandlerCall]; realize_ppt
  have hpost : ComputableInPolyTime
      (fun z : WordCodec.Call 2 iOut.Channel × (List Bool × List Bool) =>
        (true :: z.2.1, finPiUpdateWord
          (fun k => (d k).codec z.1.param.secParam z.1.param.corrupted) j z.1.stateWord z.2.2))
      (encProd (WordCodec.callEnc 2 (ch := iOut.Channel)) (encProd encBits encBits))
      (encProd encBits encBits) := by
    have := computable_finPiUpdateWord
      (fun k (p : PPTParam 2) => (d k).codec p.secParam p.corrupted) (fun k => (d k).normalize) j
    have := WordCodec.call_param_pt (n := 2) (ch := iOut.Channel)
    have := WordCodec.call_sw_pt (n := 2) (ch := iOut.Channel)
    realize_ppt
  refine ((had.ppt.preprocess harg).map_with
    (f := fun c out => (true :: out.1, finPiUpdateWord
      (fun k => (d k).codec c.param.secParam c.param.corrupted) j c.stateWord out.2))
    hpost).congr fun call _ oracle s => ?_
  refine congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
  rw [Functor.map_map]
  refine congrArg₂ (fun f p => f <$> p) (funext fun res => Prod.ext rfl ?_) rfl
  exact (finPiUpdateWord_eq (fun k => (d k).codec call.param.secParam call.param.corrupted)
    j call.stateWord res.2)

private theorem hCom2PairSim_handle_sub_ppt {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (j : Fin 2) :
    let iIn := WordInterface.net hCom2RealNetPort
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    let codec := fun κ C => finPiCodec (fun k => (d k).codec κ C)
    Probability.IsOraclePPTOn (Operation := iIn.Channel)
      (WordCodec.callEnc 2 (ch := iOut.Channel)) (encProd encBits encBits) fun call =>
        if call.request.payload.headD false = true ∧
            decide ((WordPort.finDecoder 2).decode
              (Encoding.undelimit call.request.payload.tail) = j)
          then wordHandle (hCom2PairSim S) iIn iOut codec call.param
            (call.request.channel, call.request.payload) call.stateWord
        else pure ([], []) := by
  intro iIn iOut codec
  have htag : ComputableInPolyTime (fun call : WordCodec.Call 2 iOut.Channel =>
      decide (call.request.payload.headD false = true ∧
        (WordPort.finDecoder 2).decode (Encoding.undelimit call.request.payload.tail) = j))
      (WordCodec.callEnc 2 (ch := iOut.Channel)) Encoding.encBool := by
    have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel)
    have := (WordPort.finDecoder 2).computableInPolyTime; realize_ppt
  refine (Probability.IsOraclePPTOn.cond htag (hCom2PairSim_sub_branch_ppt subNet S d j)
    (ComputableInPolyTime.isOraclePPTOn (.const ([], [])))).congr fun call _ oracle s => ?_
  by_cases hcond : call.request.payload.headD false = true ∧
      (WordPort.finDecoder 2).decode (Encoding.undelimit call.request.payload.tail) = j
  · rw [ite_eq_left (decide_eq_true hcond), ite_eq_left ⟨hcond.1, decide_eq_true hcond.2⟩]
    have hchdec : iOut.decodeQuery call.request.channel call.request.payload =
        .inr (.sub j ((WordPort.sum hcomPartyPort subNet).queryDecoder.decode
          (Encoding.dropDelimited call.request.payload.tail))) := by
      rw [show call.request.channel = () from rfl]
      exact hCom2PairSim_sub_decode_of_cond subNet hcond.1 hcond.2
    have hsub := hCom2PairSim_lowerWith_sub subNet S d call.param.secParam call.param.replyBound
      call.param.corrupted j _ ((codec call.param.secParam call.param.corrupted).decode
        call.stateWord) _ hchdec
    refine congrArg (fun p => ProbOracleComp.runWith oracle p s) ?_
    dsimp only [wordHandle]
    exact hsub.symm
  · rw [ite_eq_right fun h => hcond (of_decide_eq_true h),
      ite_eq_right fun h => hcond ⟨h.1, of_decide_eq_true h.2⟩]

private lemma hCom2PairSimCert_handle {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet))) :
    let iIn := WordInterface.net hCom2RealNetPort
    let iOut := WordInterface.net (hCom2RealNetPortOf subNet)
    let codec := fun κ C => finPiCodec (fun j => (d j).codec κ C)
    Probability.IsOraclePPTOn (Operation := iIn.Channel)
      (Probability.encHandlerCall (encPPTParam 2) (encFinite iOut.Channel) encBits)
      (encProd encBits encBits) fun x =>
        wordHandle (hCom2PairSim S) iIn iOut codec x.1 x.2.1 x.2.2 := by
  intro iIn iOut codec
  have htag0 : ComputableInPolyTime
      (fun call : WordCodec.Call 2 iOut.Channel => call.request.payload.headD false)
      (WordCodec.callEnc 2 (ch := iOut.Channel)) Encoding.encBool := by
    have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel); realize_ppt
  have htag1 : ComputableInPolyTime
      (fun call : WordCodec.Call 2 iOut.Channel =>
        decide ((WordPort.finDecoder 2).decode (Encoding.undelimit call.request.payload.tail) = 0))
      (WordCodec.callEnc 2 (ch := iOut.Channel)) Encoding.encBool := by
    have := WordCodec.call_pay_pt (n := 2) (ch := iOut.Channel)
    have := (WordPort.finDecoder 2).computableInPolyTime; realize_ppt
  have hcomb := Probability.IsOraclePPTOn.cond htag0
    (Probability.IsOraclePPTOn.cond htag1
      (hCom2PairSim_handle_sub_ppt subNet S d 0) (hCom2PairSim_handle_sub_ppt subNet S d 1))
    (hCom2PairSim_handle_inl_ppt subNet S d)
  refine (hcomb.congr
    (program' := fun call => wordHandle (hCom2PairSim S) iIn iOut codec call.param
      (call.request.channel, call.request.payload) call.stateWord)
    fun call _ oracle s => ?_).preprocess (WordCodec.callEnc_of_handler 2)
  by_cases hw : call.request.payload.headD false = false
  · simp only [hw, ↓reduceIte]; rfl
  · have hwT : call.request.payload.headD false = true := by
      cases h : call.request.payload.headD false <;> simp_all
    by_cases hj0 : (WordPort.finDecoder 2).decode (Encoding.undelimit call.request.payload.tail) = 0
    · simp only [hwT, hj0, decide_true, ↓reduceIte, and_self]; rfl
    · have hj1 :
          (WordPort.finDecoder 2).decode (Encoding.undelimit call.request.payload.tail) = 1 :=
        by omega
      have hdec10 : decide ((1 : Fin 2) = 0) = false := rfl
      simp only [hwT, hj1, hdec10, ↓reduceIte]; rfl

private lemma hCom2PairSimCert_preserve_sub {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (p : PPTParam 2) (req : (WordInterface.net (hCom2RealNetPortOf subNet)).Channel × List Bool)
    (s : (hCom2PairSim S p.secParam p.corrupted).State) (j : Fin 2)
    (rq : RoutedNetQ 2 HComInput NQ)
    (hq : (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery req.1 req.2 =
      .inr (.sub j rq))
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (((fun result =>
          ((WordInterface.net (hCom2RealNetPortOf subNet)).reply (.inr (.sub j rq)) result.1,
            (finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net hCom2RealNetPort) p.replyBound
          (((hCom2PairSim S p.secParam p.corrupted).handle (.inr (.sub j rq))).run
            ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).decode
              ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s)))))) :
    res.2.length ≤
      ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s).length +
        (2 * ((d 0).growth (hCom2PairShiftParam p) (Encoding.dropDelimited req.2.tail) +
          (d 1).growth (hCom2PairShiftParam p) (Encoding.dropDelimited req.2.tail)) + 4) := by
  let c := fun k => (d k).codec p.secParam p.corrupted
  let sFn : (k : Fin 2) → (S k p.secParam p.corrupted).State :=
    (finPiCodec c).decode ((finPiCodec c).enc s)
  have hcs : ((finPiCodec c).enc sFn).length = ((finPiCodec c).enc s).length :=
    congrArg (fun t => ((finPiCodec c).enc t).length) ((finPiCodec c).decode_enc s)
  have hres' : res ∈ OracleComp.support
      ((fun x : RoutedNetR HComOutput NR × (S j p.secParam p.corrupted).State =>
          (((WordInterface.net (hCom2RealNetPortOf subNet)).reply (.inr (.sub j rq)))
              (Sum.inr (Sum.inr x.1)),
            (finPiCodec fun k => (d k).codec p.secParam p.corrupted).enc
              (Function.update sFn j x.2))) <$>
        ProbOracleComp.lowerWith (WordInterface.net hCom2RealNetPort) p.replyBound
          ((hCom2PairPortMap j).adapt (((S j p.secParam p.corrupted).handle rq).run (sFn j)))) := by
    rw [← hCom2PairSim_lowerWith_sub subNet S d _ _ _ j rq sFn _ rfl]
    exact hres
  obtain ⟨⟨r', sj'⟩, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres'
  have hpad := support_lowerWith_portMap_subset (hCom2PairPortMap j)
    (hCom2PairPortMap_fit j p) (((S j p.secParam p.corrupted).handle rq).run (sFn j)) hy
  have hdec := hCom2PairSim_sub_decode subNet hq
  let wTail : List Bool := Encoding.dropDelimited req.2.tail
  have hp : ((c j).enc sj').length ≤ ((c j).enc (sFn j)).length +
      (d j).growth (hCom2PairShiftParam p) wTail := by
    refine (d j).preserve ⟨p.secParam, p.replyBound + hCom2PairCNone, p.corrupted⟩
      ((), wTail) (sFn j) (((WordPort.sum hcomPartyPort subNet).reply r', (c j).enc sj')) ?_
    dsimp only [wordHandle]
    rw [show (WordInterface.net (WordPort.sum hcomPartyPort subNet)).decodeQuery () wTail = rq
      from hdec.symm, WordCodec.decode_enc]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨(r', sj'), hpad, rfl⟩
  have hu := (length_finPiCodec_update_le c sFn j sj' hp).trans (by rw [hcs])
  have hsum : (d j).growth (hCom2PairShiftParam p) wTail ≤
      (d 0).growth (hCom2PairShiftParam p) wTail +
      (d 1).growth (hCom2PairShiftParam p) wTail := by
    fin_cases j <;> simp
  dsimp only [c, wTail, sFn] at hu hsum
  exact hu.trans (by omega)

private lemma hCom2PairSimCert_preserve {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet)))
    (p : PPTParam 2) (req : (WordInterface.net (hCom2RealNetPortOf subNet)).Channel × List Bool)
    (s : (hCom2PairSim S p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (hCom2PairSim S) (WordInterface.net hCom2RealNetPort)
        (WordInterface.net (hCom2RealNetPortOf subNet))
        (fun κ C => finPiCodec (fun j => (d j).codec κ C)) p req
        ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s))) :
    res.2.length ≤
      ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s).length +
        (2 * ((d 0).growth (hCom2PairShiftParam p) (Encoding.dropDelimited req.2.tail) +
          (d 1).growth (hCom2PairShiftParam p) (Encoding.dropDelimited req.2.tail)) + 4) := by
  let c := fun j => (d j).codec p.secParam p.corrupted
  dsimp only [wordHandle] at hres
  cases hq : (WordInterface.net (hCom2RealNetPortOf subNet)).decodeQuery req.1 req.2 with
  | inl qInl =>
    rw [hq] at hres
    rw [hCom2PairSim_handle_inl S qInl ((finPiCodec c).decode ((finPiCodec c).enc s)),
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, Functor.map_map] at hres
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    change ((finPiCodec c).enc ((finPiCodec c).decode ((finPiCodec c).enc s))).length ≤ _
    rw [(finPiCodec c).decode_enc s]
    exact Nat.le_add_right _ _
  | inr qNet =>
    rcases qNet with e | ⟨j, rq⟩
    · exact Empty.elim e
    · rw [hq] at hres
      exact hCom2PairSimCert_preserve_sub subNet S d p req s j rq hq res hres

private noncomputable def hCom2PairSimCert {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (d : (j : Fin 2) → PPTCertificate (S j)
      (WordInterface.net (WordPort.sum hcomPartyPort hcomBackPort))
      (WordInterface.net (WordPort.sum hcomPartyPort subNet))) :
    PPTCertificate (hCom2PairSim S) (WordInterface.net hCom2RealNetPort)
      (WordInterface.net (hCom2RealNetPortOf subNet)) where
  codec κ C := finPiCodec (fun j => (d j).codec κ C)
  init := isPPTOn_finPiCodec_init
    (fun j (p : PPTParam 2) => (S j p.secParam p.corrupted).init)
    (fun j (p : PPTParam 2) => (d j).codec p.secParam p.corrupted)
    (fun j => (d j).init)
  handle := hCom2PairSimCert_handle subNet S d
  normalize := computable_finPiCodec_normalize
    (fun (j : Fin 2) (p : PPTParam 2) => (d j).codec p.secParam p.corrupted)
    (fun j => (d j).normalize)
  growth p w :=
    2 * ((d 0).growth (hCom2PairShiftParam p) (Encoding.dropDelimited w.tail) +
      (d 1).growth (hCom2PairShiftParam p) (Encoding.dropDelimited w.tail)) + 4
  growth_poly := by
    have harg : ComputableInPolyTime
        (fun pair : PPTParam 2 × List Bool =>
          (hCom2PairShiftParam pair.1, Encoding.dropDelimited pair.2.tail))
        (encProd (encPPTParam 2) encBits) (encProd (encPPTParam 2) encBits) := by
      have hshift := hCom2PairShiftParam_pt
      realize_ppt
    have hd0 := PolyBounded.comp (d 0).growth_poly harg.polyBounded_length
    have hd1 := PolyBounded.comp (d 1).growth_poly harg.polyBounded_length
    exact ((PolyBounded.const 2).mul (hd0.add hd1)).add (PolyBounded.const 4)
  preserve := hCom2PairSimCert_preserve subNet S d

/-- `hCom2PairSim` preserves uniform strict-PPT certificates over any sub-network port
`subNet`. -/
theorem hCom2PairSim_isPPT {NQ NR : Type} (subNet : WordPort NQ NR)
    (S : Fin 2 → ExecAdversary 2 HComInput HComOutput HComBackdoor (Option HComOutput)
      (RoutedNetQ 2 HComInput NQ) (RoutedNetR HComOutput NR))
    (hS : ∀ j : Fin 2, (S j).IsPPT (WordPort.sum hcomPartyPort hcomBackPort)
      (WordPort.sum hcomPartyPort subNet)) :
    (hCom2PairSim S).IsPPT hCom2RealNetPort (hCom2RealNetPortOf subNet) := by
  obtain ⟨d0⟩ := hS 0
  obtain ⟨d1⟩ := hS 1
  exact ⟨hCom2PairSimCert subNet S fun | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1⟩

end ComposeTwoSessions

end Cslib.Crypto.Protocols.UC

end
