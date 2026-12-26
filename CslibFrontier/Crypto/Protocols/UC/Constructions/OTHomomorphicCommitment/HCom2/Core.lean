/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
/-!
# Core Uniform Strict-PPT Certification and Realization of `fHCom2Word`

Certifies and realizes the bidirectional linear homomorphic commitment functionality
`fHCom2Word cap` (and its abstract-state counterpart `fHCom2 cap`) from two directional commitment
sessions `fHComWord 0 cap` and `fHComWord 1 cap` composed via the stateless `2`-session hybrid
`hCom2Hybrid` (`Compose.lean`), together with `embedPair` swap symmetry for `fHComWord`
(#1212, #5293, #8377, #11047).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
`CslibFrontier/Crypto/Protocols/UC/RuntimeConcrete.lean`), with zero computational hardness
assumptions (no equivalence with interactive Turing machine UC [Canetti2020] is claimed):

* `hCom2Source Q R` is `Computational.Profile.all hCom2RealNetPort`, admitting every uniform
  strict-PPT adversary over `hCom2RealNetPort` and imposing no extra restriction (`tester := True`)
  on uniform strict-PPT environments `Z`.
* `hCom2Target Q R` is uncapped `Computational.Profile.all hCom2IdealNetPort` without an `ExecCap`
  bound (unresolved scope tracked under #10521).
* Against `dummyAdversary` at `hCom2RealNetPort`, `hCom2Source_eligible_dummy` and
  `hCom2DummyWitness` cover every strict-PPT environment `Z` and uniform strict-PPT
  auxiliary-input sampler across all four static corruption sets `C ⊆ Fin 2` directly via
  `hCom2Sim` (`Compose.lean`), while `hCom2_concreteWitness`, `hCom2_concreteEmulates`,
  `hCom2_witness`, `hCom2_emulatesOn_fHCom2Word`, and `hCom2_emulatesOn` handle every strict-PPT
  adversary `A` via `compSim hCom2Sim A`.
* All advantage bounds are identically `0`: `hCom2_concreteWitness`, `hCom2_concreteEmulates`,
  `hCom2DummyWitness`, `hCom2_witness`, `hCom2_emulatesOn_fHCom2Word`, and `hCom2_emulatesOn` hold
  for arbitrary `cap : ℕ → ℕ`, whereas only the protocol PPT certificates
  (`fHComWord_stepPolyBounded`, `hCom2WordProtocol_isPPT`, `fHCom2Word_isPPT`) require
  `ComputableInPolyTime cap encUnary encNat` (no `PolynomiallyBounded cap` needed).
* Separate unresolved scope tracked under #1212 / #5293 / #10521 covers upstream directional
  `fOT -> StringOT -> fHComWord` realization steps, strict-PPT `embedPair 1 0` party-swap
  transport for general directional protocols, and lifting general pairs of directional realizations
  via `hCom2Hybrid`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hCom2CompNetPortOf`, `Cslib.Crypto.Protocols.UC.hCom2CompNetPort`:
  total polynomial-time network ports for arbitrary `composeFamily hCom2Hybrid π` instances
  (consumed by `hCom2Hybrid_composeFamily_isPPT`) and for `hCom2WordProtocol cap`.
* `Cslib.Crypto.Protocols.UC.hCom2RealNetPortOf`, `Cslib.Crypto.Protocols.UC.hCom2RealNetPort`,
  `Cslib.Crypto.Protocols.UC.hCom2IdealNetPort`: routed real and ideal word ports consumed by
  `hCom2Source`, `hCom2Target`, `hCom2Sim_isPPT`, and `hCom2_emulatesOn_fHCom2Word`.
* `Cslib.Crypto.Protocols.UC.hCom2WordProtocol`: two-session composed word-state commitment
  protocol `composeFamily hCom2Hybrid fun s => (fHComWord s cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.hCom2Source`, `Cslib.Crypto.Protocols.UC.hCom2Target`,
  `Cslib.Crypto.Protocols.UC.hCom2RuntimeSource`, `Cslib.Crypto.Protocols.UC.hCom2RuntimeTarget`:
  real- and ideal-world `Computational.Profile`s and `Computational.RuntimeBudget`-indexed concrete
  profiles consumed by downstream `hCom2_*` realization theorems.

## Main results

* `Cslib.Crypto.Protocols.UC.fHComWord_embedPair_swap`,
  `Cslib.Crypto.Protocols.UC.fHComWord_toProtocol_embedPair_swap`: exact party-swap symmetry
  between `fHComWord 0 cap` and `fHComWord 1 cap` for directional protocol swap consumers.
* `Cslib.Crypto.Protocols.UC.fHComWord_stepPolyBounded`,
  `Cslib.Crypto.Protocols.UC.hCom2Hybrid_composeFamily_isPPT`,
  `Cslib.Crypto.Protocols.UC.hCom2WordProtocol_isPPT`: uniform strict-PPT certificates for
  `fHComWord`, arbitrary `composeFamily hCom2Hybrid π` compositions, and `hCom2WordProtocol cap`.
* `Cslib.Crypto.Protocols.UC.hCom2Sim_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_hCom2Sim`: uniform strict-PPT certificates for the
  stateless simulator `hCom2Sim` and `compSim hCom2Sim A`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hCom2Word_dummy_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_hCom2Word_compSim_eq`,
  `Cslib.Crypto.Protocols.UC.advantage_hCom2Word_compSim_eq_zero`: exact `0`-error execution
  equivalences bridging `hCom2WordProtocol cap` and `(fHCom2Word cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.hCom2Source_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.hCom2_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.hCom2DummyWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2_witness`,
  `Cslib.Crypto.Protocols.UC.hCom2_emulatesOn_fHCom2Word`,
  `Cslib.Crypto.Protocols.UC.hCom2_emulatesOn`: concrete and asymptotic uniform strict-PPT UC
  realization theorems for `fHCom2Word cap` and `fHCom2 cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model; adapted here to this library's static-corruption pull-based word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Certified binary word ports for `hCom2Hybrid` and `fHCom2Word` -/

/-- Total polynomial-time word port for the multi-session network interface of
`composeFamily hCom2Hybrid π` over an arbitrary subroutine network port `subNet`, exploiting
`Empty`-elimination on the outer summand (`MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)` is
equivalent to `Fin 2 × RoutedNetQ 2 HComInput NQ`, avoiding `Decoder Empty`). -/
@[expose] def hCom2CompNetPortOf {NQ NR : Type} (subNet : WordPort NQ NR) :
    WordPort (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ))
      (Empty ⊕ RoutedNetR HComOutput NR) :=
  let subRouted := WordPort.sum hcomPartyPort subNet
  WordPort.ofEquiv
    { toFun := fun
        | .outer e => Empty.elim e
        | .sub s q => (s, q)
      invFun := fun p => .sub p.1 p.2
      left_inv := fun
        | .outer e => Empty.elim e
        | .sub _ _ => rfl
      right_inv := fun _ => rfl }
    (Decoder.pair (WordPort.finDecoder 2) subRouted.queryDecoder)
    { toFun := fun
        | .inl e => Empty.elim e
        | .inr r => r
      invFun := .inr
      left_inv := fun
        | .inl e => Empty.elim e
        | .inr _ => rfl
      right_inv := fun _ => rfl }
    subRouted.replyDecoder

/-- Canonical `hCom2Hybrid` composition network port specialized to `fHComWord`'s backdoor port
`hcomBackPort`. -/
abbrev hCom2CompNetPort :
    WordPort (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) :=
  hCom2CompNetPortOf hcomBackPort

/-- Canonical routed real network port for `composeFamily hCom2Hybrid π` over `subNet`,
consumed by `composeFamily hCom2Hybrid` callers via `hCom2CompNetPortOf subNet`. -/
abbrev hCom2RealNetPortOf {NQ NR : Type} (subNet : WordPort NQ NR) :
    WordPort (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)) :=
  WordPort.sum hcomPartyPort (hCom2CompNetPortOf subNet)

/-- Canonical routed real network port for `hCom2WordProtocol cap`. -/
abbrev hCom2RealNetPort :
    WordPort (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) :=
  hCom2RealNetPortOf hcomBackPort

/-- Canonical routed ideal network port for `(fHCom2Word cap).toProtocol` and
`(fHCom2 cap).toProtocol`. -/
abbrev hCom2IdealNetPort :
    WordPort (RoutedNetQ 2 HComInput HCom2Backdoor) (RoutedNetR HComOutput (Option HComOutput)) :=
  WordPort.sum hcomPartyPort hcom2BackPort

private theorem computable_hCom2CompNetPortOf_unpack {NQ NR : Type} (subNet : WordPort NQ NR) :
    ComputableInPolyTime
      (fun q : MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ) =>
        match q with | .outer e => Empty.elim e | .sub s rq => (s, rq))
      (hCom2CompNetPortOf subNet).query
      (encProd (encFinEnum (Fin 2)) (WordPort.sum hcomPartyPort subNet).query) :=
  ComputableInPolyTime.of_eq fun q => by
    cases q with
    | outer e => exact Empty.elim e
    | sub _ _ => rfl

private theorem computable_hCom2CompNetPortOf_query_fst {NQ NR : Type} (subNet : WordPort NQ NR) :
    ComputableInPolyTime
      (fun q : MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ) =>
        match q with | .outer e => Empty.elim e | .sub s _ => s)
      (hCom2CompNetPortOf subNet).query (encFinite (Fin 2)) := by
  have h1 := computable_hCom2CompNetPortOf_unpack subNet
  have h2 : ComputableInPolyTime (fun p : Fin 2 × ((Fin 2 × HComInput) ⊕ NQ) => p.1)
      (encProd (encFinEnum (Fin 2)) (WordPort.sum hcomPartyPort subNet).query)
      (encFinite (Fin 2)) := by
    have hfst : ComputableInPolyTime
        (fun p : Fin 2 × ((Fin 2 × HComInput) ⊕ NQ) => p.1)
        (encProd (encFinEnum (Fin 2)) (WordPort.sum hcomPartyPort subNet).query)
        (encFinEnum (Fin 2)) := by
      realize_ppt
    exact (ComputableInPolyTime.of_finite (id : Fin 2 → Fin 2)).comp hfst
  exact (h2.comp h1).of_enc_eq fun q => by
    cases q with | outer e => exact Empty.elim e | sub _ _ => rfl

private theorem computable_hCom2CompNetPortOf_query_snd {NQ NR : Type} (subNet : WordPort NQ NR) :
    ComputableInPolyTime
      (fun q : MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ) =>
        match q with | .outer e => Empty.elim e | .sub _ rq => rq)
      (hCom2CompNetPortOf subNet).query (WordPort.sum hcomPartyPort subNet).query :=
  ((ComputableInPolyTime.snd (encFinEnum (Fin 2))
    (WordPort.sum hcomPartyPort subNet).query).comp
    (computable_hCom2CompNetPortOf_unpack subNet)).of_enc_eq
    fun q => by cases q with | outer e => exact Empty.elim e | sub _ _ => rfl

/-! ### 2. Party-swap symmetry for `fHComWord` (`embedPair`) -/

/-- Exact party-swap symmetry for the word-state commitment functionality: embedding `fHComWord 0`
at party pair `(1, 0)` yields `fHComWord 1`. -/
theorem fHComWord_embedPair_swap (cap : ℕ → ℕ) :
    (fHComWord 0 cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide) = fHComWord 1 cap := by
  dsimp only [fHComWord, IdealFunctionality.embedPair]
  congr 1
  funext i x
  fin_cases i <;> rfl

/-- Exact protocol-level party-swap symmetry bridging `(fHComWord 0 cap).toProtocol` and
`(fHComWord 1 cap).toProtocol`. -/
theorem fHComWord_toProtocol_embedPair_swap (cap : ℕ → ℕ) :
    (fHComWord 0 cap).toProtocol.embedPair (1 : Fin 2) (0 : Fin 2) (by decide) =
      (fHComWord 1 cap).toProtocol := by
  rw [← IdealFunctionality.toProtocol_embedPair, fHComWord_embedPair_swap]

/-! ### 3. Strict-PPT certificates for `fHComWord`, `hCom2Hybrid`, and `hCom2Sim` -/

private theorem length_hcomPartyPort_reply_stepInput_le (sender i : Fin 2) (x : HComInput)
    (st : HComWordState) :
    (hcomPartyPort.reply (st.stepInput sender i x).1).length ≤
      2 * (hcomPartyPort.query (i, x)).length + 8 := by
  have hu : (encUnit ()).length = 0 := rfl
  have hxle : (encHComInput x).length ≤ (hcomPartyPort.query (i, x)).length := by
    change (encHComInput x).length ≤ (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length
    enc_len []
  change (encSilentOption encHComOutput (st.stepInput sender i x).1).length ≤ _
  by_cases h : i = sender <;> dsimp only [HComWordState.stepInput]
  · simp only [h, ↓reduceIte]
    cases x with
    | commit _ _ | openLin _ =>
      dsimp only [HComWordState.stepSender]
      split_ifs <;> simp
    | queryCommit _ | queryOpen _ =>
      dsimp only [HComWordState.stepSender]
      simp
  · simp only [h, ↓reduceIte]
    cases x with
    | commit _ _ | openLin _ =>
      dsimp only [HComWordState.stepReceiver]
      simp
    | queryCommit id =>
      dsimp only [HComWordState.stepReceiver]
      have h1 : (encSilentOption encHComOutput (if st.comDelivered.contains id then
          some (.committed id) else if st.aborted then some .aborted else none)).length ≤
          2 * (encHComInput (.queryCommit id)).length + 8 := by
        split_ifs <;> enc_len [encHComInput_apply, encHComInput_toSum,
          encHComOutput_apply, encHComOutput_toSum]
      exact h1.trans (by omega)
    | queryOpen ids =>
      dsimp only [HComWordState.stepReceiver]
      have h1 : (encSilentOption encHComOutput (if st.openDelivered.contains ids then
          match st.opened.lookup ids with | some v => some (.openedLin ids v) | none => none
          else if st.aborted then some .aborted else none)).length ≤
          2 * (encHComInput (.queryOpen ids)).length + 8 := by
        split_ifs
        · cases st.opened.lookup ids <;>
            enc_len [encHComInput_apply, encHComInput_toSum,
              encHComOutput_apply, encHComOutput_toSum]
        · enc_len [encHComOutput_apply, encHComOutput_toSum]
        · simp
      exact h1.trans (by omega)

private theorem length_hcomBackPort_reply_stepBackdoor_le (bq : HComBackdoor)
    (st : HComWordState) :
    (hcomBackPort.reply (st.stepBackdoor bq).1).length ≤
      2 * (hcomBackPort.query bq).length + 8 := by
  have hu : (encUnit ()).length = 0 := rfl
  change (encSilentOption encHComOutput (st.stepBackdoor bq).1).length ≤
    2 * (encHComBackdoor bq).length + 8
  cases bq with
  | queryCommit _ =>
    dsimp only [HComWordState.stepBackdoor]
    split_ifs <;> enc_len [encHComBackdoor_apply, encHComBackdoor_toSum,
      encHComOutput_apply, encHComOutput_toSum]
  | queryOpen ids =>
    dsimp only [HComWordState.stepBackdoor]
    cases st.opened.lookup ids <;> dsimp only <;> try split_ifs
    all_goals enc_len [encHComBackdoor_apply, encHComBackdoor_toSum,
      encHComOutput_apply, encHComOutput_toSum]
  | deliverCommit _ | deliverOpen _ =>
    dsimp only [HComWordState.stepBackdoor]
    split_ifs <;> simp
  | abort => simp [HComWordState.stepBackdoor]

/-- `StepPolyBounded` certificate for `(fHComWord sender cap).toProtocol`. -/
theorem fHComWord_stepPolyBounded (sender : Fin 2) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ (c d : ℕ) (cert : PPTCertificate (fHComWord sender cap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomPartyPort hcomBackPort)), StepPolyBounded cert c d := by
  refine StepPolyBounded.exists_ideal (cR := 8) (fHComWord_isPPT sender hcap) ?_ ?_
  · intro i x s y hy
    dsimp only [fHComWord] at hy
    supp_cases hy
    exact (length_hcomPartyPort_reply_stepInput_le sender i x s).trans (by omega)
  · intro bq s y hy
    dsimp only [fHComWord] at hy
    supp_cases hy
    exact (length_hcomBackPort_reply_stepBackdoor_le bq s).trans (by omega)

private theorem computable_hComInputIsSender :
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

private theorem computable_hCom2Session :
    ComputableInPolyTime
      (fun w : List Bool =>
        let p := hcomPartyPort.queryDecoder.decode w
        if hComInputIsSender p.2 then p.1 else 1 - p.1)
      encBits (encFinite (Fin 2)) := by
  have hp : ComputableInPolyTime hcomPartyPort.queryDecoder.decode encBits hcomPartyPort.query :=
    hcomPartyPort.queryDecoder.computableInPolyTime
  have hIdx : ComputableInPolyTime
      (fun w : List Bool => (hcomPartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) :=
    WordPort.computable_partyIndex hcomIn
  have hIn : ComputableInPolyTime (Prod.snd : Fin 2 × HComInput → HComInput)
      hcomPartyPort.query encHComInput := by
    realize_ppt [hcomPartyPort, WordPort.party]
  have hb := computable_hComInputIsSender.comp (hIn.comp hp)
  have hITE : ComputableInPolyTime
      (fun x : Bool × Fin 2 => if x.1 = true then x.2 else 1 - x.2)
      (encProd encBool (encFinite (Fin 2))) (encFinite (Fin 2)) := .of_finite _
  exact (hITE.comp (hb.prod hIdx)).of_enc_eq fun _ => rfl

private theorem liftHetMultiParty_query_stateT {NQ NR : Type}
    (c : HetSubSessionCall 2 2 (fun _ => HComInput)) :
    liftHetMultiParty (NQ := fun _ => RoutedNetQ 2 HComInput NQ)
      (NR := fun _ => RoutedNetR HComOutput NR)
      ((StateT.lift (ProbOracleComp.query c :
        ProbOracleComp (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))
          (Option HComOutput))).run PUnit.unit :
        ProbOracleComp (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))
          (Option HComOutput × PUnit)) =
    (ProbOracleComp.query
      (spec := hetSessionSpec 2 (fun _ => HComInput) (fun _ => HComOutput)
        (fun _ => RoutedNetQ 2 HComInput NQ) (fun _ => RoutedNetR HComOutput NR))
      ⟨c.session, Sum.inl (c.party, c.input)⟩ :
        ProbOracleComp (hetSessionSpec 2 (fun _ => HComInput) (fun _ => HComOutput)
          (fun _ => RoutedNetQ 2 HComInput NQ) (fun _ => RoutedNetR HComOutput NR))
          (Option HComOutput)) >>= fun a => pure (a, PUnit.unit) := by
  change liftHetMultiParty (NQ := fun _ => RoutedNetQ 2 HComInput NQ)
      (NR := fun _ => RoutedNetR HComOutput NR)
      ((ProbOracleComp.query c :
        ProbOracleComp (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))
          (Option HComOutput)) >>= fun a => pure (a, PUnit.unit)) = _
  rw [liftHetMultiParty_bind]
  change (liftHetMultiParty (NQ := fun _ => RoutedNetQ 2 HComInput NQ)
      (NR := fun _ => RoutedNetR HComOutput NR)
      (OracleComp.query (spec := probOracleSpec
        (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))) (Sum.inr c))) >>=
      (fun a => liftHetMultiParty (pure (a, PUnit.unit))) = _
  rw [liftHetMultiParty_query_inr]
  rfl

private theorem hCom2Hybrid_inl_lift {NQ NR : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : Fin 2 × HComInput) :
    ((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
      (hCom2Hybrid κ C)).handle (.inl p)).run PUnit.unit =
    (ProbOracleComp.query
      (spec := hetSessionSpec 2 (fun _ => HComInput) (fun _ => HComOutput)
        (fun _ => RoutedNetQ 2 HComInput NQ) (fun _ => RoutedNetR HComOutput NR))
      ⟨if hComInputIsSender p.2 then p.1 else 1 - p.1, Sum.inl p⟩ :
        ProbOracleComp (hetSessionSpec 2 (fun _ => HComInput) (fun _ => HComOutput)
          (fun _ => RoutedNetQ 2 HComInput NQ) (fun _ => RoutedNetR HComOutput NR))
          (Option HComOutput)) >>= fun a => pure (a, PUnit.unit) := by
  rcases p with ⟨i, ix⟩
  cases ix <;>
    · change liftHetMultiParty (NQ := fun _ => RoutedNetQ 2 HComInput NQ)
          (NR := fun _ => RoutedNetR HComOutput NR)
          ((StateT.lift (ProbOracleComp.query _ :
            ProbOracleComp (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))
              (Option HComOutput))).run PUnit.unit :
            ProbOracleComp (hetMultiPartySpec 2 2 (fun _ => HComInput) (fun _ => HComOutput))
              (Option HComOutput × PUnit)) = _
      exact liftHetMultiParty_query_stateT _

private theorem hCom2HybridWrap_handle_inl_aux {NQ NR : Type} (subNet : WordPort NQ NR)
    (b κ : ℕ) (C : Finset (Fin 2)) (p : Fin 2 × HComInput)
    (State : Type)
    (oracle : (SSP.depSessionInterface fun _ : Fin 2 =>
        WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)).Channel ×
        List Bool → StateT State PMF (List Bool))
    (s : State) :
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let q : (_s : Fin 2) × ((Fin 2 × HComInput) ⊕ ((Fin 2 × HComInput) ⊕ NQ)) :=
      Sigma.mk (if hComInputIsSender p.2 then p.1 else 1 - p.1) (.inl p)
    ProbOracleComp.runWith oracle
      (ProbOracleComp.lowerWith iI b do
        let r ← ProbOracleComp.query q
        pure (hcomPartyPort.reply (hcomPartyPort.replyDecoder.decode (iI.reply q r)),
          ([] : List Bool))) s =
    ProbOracleComp.runWith oracle
      ((fun result : Option HComOutput × PUnit =>
          (hcomPartyPort.reply result.1, ([] : List Bool))) <$>
        ProbOracleComp.lowerWith iI b
          (((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
            (hCom2Hybrid κ C)).handle (.inl p)).run PUnit.unit)) s := by
  intro iI q
  rw [hCom2Hybrid_inl_lift]
  simp only [ProbOracleComp.lowerWith]
  rw [← ProbOracleComp.simulate_map]
  refine congrArg
    (fun prog => ProbOracleComp.runWith oracle (ProbOracleComp.simulate (iI.lowerQuery b) prog) s)
    ?_
  have hrep : ∀ r : Option HComOutput,
      hcomPartyPort.replyDecoder.decode (iI.reply q r) = r :=
    fun r => hcomPartyPort.replyDecoder.decode_enc r
  simp only [hrep, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

private theorem hCom2HybridWrap_handle_inl_ppt {NQ NR : Type} (subNet : WordPort NQ NR) :
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
    IsOraclePPTOn (Operation := iI.Channel)
      (WordCodec.callEnc 2 (ch := iE.Channel)) (encProd encBits encBits)
      (fun c => wordHandle (fun κ C =>
          multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
            (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec)
          c.param (Sum.inl (), c.request.payload) c.stateWord) := by
  let iI := SSP.depSessionInterface fun _ : Fin 2 =>
    WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
  let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
  let q : WordCodec.Call 2 iE.Channel →
      (s : Fin 2) × ((Fin 2 × HComInput) ⊕ ((Fin 2 × HComInput) ⊕ NQ)) := fun c =>
    let p := hcomPartyPort.queryDecoder.decode c.request.payload
    Sigma.mk (if hComInputIsSender p.2 then p.1 else 1 - p.1) (.inl p)
  have hchIdx := computable_hCom2Session.comp (WordCodec.call_pay_pt (n := 2) (ch := iE.Channel))
  have hchFin : ComputableInPolyTime (fun s : Fin 2 => (⟨s, Sum.inl ()⟩ : iI.Channel))
      (encFinite (Fin 2)) (encFinite iI.Channel) :=
    ComputableInPolyTime.of_finite _
  have hreq : ComputableInPolyTime
      (fun c : WordCodec.Call 2 iE.Channel =>
        hcomPartyPort.query (hcomPartyPort.queryDecoder.decode c.request.payload))
      (WordCodec.callEnc 2 (ch := iE.Channel)) encBits :=
    (hcomPartyPort.queryDecoder.computableInPolyTime.comp
      (WordCodec.call_pay_pt (n := 2) (ch := iE.Channel))).encoding_comp
  have hk : ComputableInPolyTime
      (fun p : WordCodec.Call 2 iE.Channel × List Bool =>
        (hcomPartyPort.reply (hcomPartyPort.replyDecoder.decode p.2), ([] : List Bool)))
      (encProd (WordCodec.callEnc 2 (ch := iE.Channel)) encBits) (encProd encBits encBits) :=
    ((hcomPartyPort.replyDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd _ _)).encoding_comp).prod
      (@ComputableInPolyTime.const _ (List Bool)
        (encProd (WordCodec.callEnc 2 (ch := iE.Channel)) encBits) encBits ([] : List Bool))
  refine (WordInterface.isOraclePPTOn_lowerWith_queryBind iI (lim := fun c => c.param.replyBound)
    (q := q)
    (k := fun _ w => pure
      ((hcomPartyPort.reply (hcomPartyPort.replyDecoder.decode w), ([] : List Bool)) :
        List Bool × List Bool))
    (hchFin.comp hchIdx) hreq
    (by have := WordCodec.call_param_pt (n := 2) (ch := iE.Channel); realize_ppt)
    (WordInterface.isOraclePPTOn_lowerWith_pure iI hk)).congr fun c _ oracle s => ?_
  have hiE_dec : iE.decodeQuery (Sum.inl ()) c.request.payload =
      Sum.inl (hcomPartyPort.queryDecoder.decode c.request.payload) := rfl
  dsimp only [wordHandle]
  rw [hiE_dec]
  exact hCom2HybridWrap_handle_inl_aux subNet c.param.replyBound c.param.secParam c.param.corrupted
    (hcomPartyPort.queryDecoder.decode c.request.payload) _ oracle s

private theorem hCom2HybridWrap_handle_inr_aux {NQ NR : Type} (subNet : WordPort NQ NR)
    (b κ : ℕ) (C : Finset (Fin 2)) (x : MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ))
    (State : Type)
    (oracle : (SSP.depSessionInterface fun _ : Fin 2 =>
        WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)).Channel ×
        List Bool → StateT State PMF (List Bool))
    (s : State) :
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let subR := WordPort.sum hcomPartyPort subNet
    let q : (_s : Fin 2) × ((Fin 2 × HComInput) ⊕ ((Fin 2 × HComInput) ⊕ NQ)) :=
      match x with | .outer e => Empty.elim e | .sub s0 rq => Sigma.mk s0 (.inr rq)
    ProbOracleComp.runWith oracle
      (ProbOracleComp.lowerWith iI b do
        let r ← ProbOracleComp.query q
        pure (((hCom2CompNetPortOf subNet).reply (.inr (subR.replyDecoder.decode (iI.reply q r))),
          ([] : List Bool)) : List Bool × List Bool)) s =
    ProbOracleComp.runWith oracle
      ((fun y : (Empty ⊕ RoutedNetR HComOutput NR) × PUnit =>
          ((hCom2CompNetPortOf subNet).reply y.1, ([] : List Bool))) <$>
        ProbOracleComp.lowerWith iI b
          (((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
            (hCom2Hybrid κ C)).handle (.inr x)).run PUnit.unit)) s := by
  intro iI subR q
  rcases x with ⟨e⟩ | ⟨s0, rq⟩
  · exact Empty.elim e
  · dsimp only [multiHybridWrap, pkgMultiHybridWrap, hCom2Hybrid]
    simp only [ProbOracleComp.lowerWith]
    rw [← ProbOracleComp.simulate_map]
    refine congrArg
      (fun prog => ProbOracleComp.runWith oracle (ProbOracleComp.simulate (iI.lowerQuery b) prog) s)
      ?_
    dsimp only [q, multiHybridWrap, pkgMultiHybridWrap, hCom2Hybrid, StateT.lift, StateT.run]
    have hrep : ∀ r : RoutedNetR HComOutput NR,
        subR.replyDecoder.decode (iI.reply (Sigma.mk s0 (Sum.inr rq)) r) = r :=
      fun r => subR.replyDecoder.decode_enc r
    simp only [hrep, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem hCom2HybridWrap_handle_inr_ppt {NQ NR : Type} (subNet : WordPort NQ NR) :
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
    IsOraclePPTOn (Operation := iI.Channel)
      (WordCodec.callEnc 2 (ch := iE.Channel)) (encProd encBits encBits)
      (fun c => wordHandle (fun κ C =>
          multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
            (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec)
          c.param (Sum.inr (), c.request.payload) c.stateWord) := by
  let iI := SSP.depSessionInterface fun _ : Fin 2 =>
    WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
  let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
  let subR := WordPort.sum hcomPartyPort subNet
  let q : WordCodec.Call 2 iE.Channel →
      (s : Fin 2) × ((Fin 2 × HComInput) ⊕ ((Fin 2 × HComInput) ⊕ NQ)) := fun c =>
    match (hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload with
    | .outer e => Empty.elim e
    | .sub s rq => Sigma.mk s (.inr rq)
  have hdec := (hCom2CompNetPortOf subNet).queryDecoder.computableInPolyTime.comp
    (WordCodec.call_pay_pt (n := 2) (ch := iE.Channel))
  have hch : ComputableInPolyTime (fun c => iI.channel (q c))
      (WordCodec.callEnc 2 (ch := iE.Channel)) (encFinite iI.Channel) :=
    ((ComputableInPolyTime.of_finite
        (fun s : Fin 2 => (⟨s, Sum.inr ()⟩ : iI.Channel))).comp
        ((computable_hCom2CompNetPortOf_query_fst subNet).comp hdec)).of_enc_eq fun c => by
      rcases hq : (hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload with ⟨e⟩ | _
      · exact Empty.elim e
      · rfl
  have hreq : ComputableInPolyTime (fun c => iI.request (q c))
      (WordCodec.callEnc 2 (ch := iE.Channel)) encBits :=
    ((ComputableInPolyTime.of_eq (fun _ => rfl) :
        ComputableInPolyTime subR.query subR.query encBits).comp
      ((computable_hCom2CompNetPortOf_query_snd subNet).comp hdec)).of_enc_eq fun c => by
      rcases hq : (hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload with ⟨e⟩ | _
      · exact Empty.elim e
      · rfl
  refine (WordInterface.isOraclePPTOn_lowerWith_queryBind iI (lim := fun c => c.param.replyBound)
    (q := q) (k := fun _ w => pure
      (((hCom2CompNetPortOf subNet).reply (.inr (subR.replyDecoder.decode w)),
        ([] : List Bool)) : List Bool × List Bool))
    hch hreq (by have := WordCodec.call_param_pt (n := 2) (ch := iE.Channel); realize_ppt)
    (WordInterface.isOraclePPTOn_lowerWith_pure iI
      (((subR.replyDecoder.computableInPolyTime.comp (.snd _ _)).encoding_comp).prod
        (.const _)))).congr fun c _ oracle s => ?_
  dsimp only [wordHandle]
  rw [show iE.decodeQuery (Sum.inr ()) c.request.payload =
    Sum.inr ((hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload) from rfl]
  exact hCom2HybridWrap_handle_inr_aux subNet c.param.replyBound c.param.secParam c.param.corrupted
    ((hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload) _ oracle s

private theorem hCom2HybridWrap_handle_ppt {NQ NR : Type} (subNet : WordPort NQ NR) :
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
    IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ C =>
          multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
            (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) := by
  let iI := SSP.depSessionInterface fun _ : Fin 2 =>
    WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
  let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
  have hch : ∀ ch : iE.Channel,
      IsOraclePPTOn (Operation := iI.Channel)
        (WordCodec.callEnc 2 (ch := iE.Channel)) (encProd encBits encBits)
        (fun c => wordHandle (fun κ C =>
            multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
              (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec)
            c.param (ch, c.request.payload) c.stateWord) := by
    rintro (⟨⟩ | ⟨⟩)
    · exact hCom2HybridWrap_handle_inl_ppt subNet
    · exact hCom2HybridWrap_handle_inr_ppt subNet
  exact ((IsOraclePPTOn.finite_cases (Tag := iE.Channel)
    (WordCodec.call_ch_pt (n := 2) (ch := iE.Channel)) hch).preprocess
    (WordCodec.callEnc_of_handler 2)).congr fun ⟨_, ⟨_, _⟩, _⟩ _ _ _ => rfl

private noncomputable def hCom2HybridWrapCert {NQ NR : Type} (subNet : WordPort NQ NR) :
    PPTCertificate
      (fun κ C =>
        multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
          (hCom2Hybrid κ C))
      (SSP.depSessionInterface fun _ : Fin 2 =>
        WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet))
      (WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)) where
  codec _ _ := punitWordCodec
  init := (isPPTOn_iff_encoded.mp (by realize_ppt : ComputableInPolyTime
    (fun _ : PPTParam 2 => ([] : List Bool)) (encPPTParam 2) encBits).isPPTOn).congr
      fun _ => rfl
  handle := hCom2HybridWrap_handle_ppt subNet
  normalize := by realize_ppt [punitWordCodec]
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve _ _ _ _ hresult := by
    dsimp only [wordHandle] at hresult
    supp_cases hresult
    exact le_rfl

private theorem hCom2HybridWrap_sends {NQ NR : Type} (subNet : WordPort NQ NR) :
    ∃ budget : PPTParam 2 → List Bool → ℕ,
      ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
        (encProd (encPPTParam 2) encBits) encUnary ∧
      ∀ (p : PPTParam 2)
        (req : (WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)).Channel ×
          List Bool) (s : PUnit),
        OracleComp.IsCostBounded
          (SSP.depSessionInterface fun _ : Fin 2 =>
            WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)).requestCost
          (((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
              (hCom2Hybrid p.secParam p.corrupted)).handle
            ((WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)).decodeQuery
              req.1 req.2)).run s)
          (budget p req.2) := by
  let iI := SSP.depSessionInterface fun _ : Fin 2 =>
    WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
  let subR := WordPort.sum hcomPartyPort subNet
  let budget : PPTParam 2 → List Bool → ℕ := fun _ w =>
    (hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w)).length +
    (subR.query (match (hCom2CompNetPortOf subNet).queryDecoder.decode w with
      | .outer e => Empty.elim e | .sub _ rq => rq)).length + 1
  refine ⟨budget, ?_, fun p req _ => ?_⟩
  · have hs := computable_hCom2CompNetPortOf_query_snd subNet
    unfold budget
    realize_ppt
  · rcases req with ⟨ch, w⟩
    rcases ch with c | c
    · have hdecL : ∀ c' w',
          (WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)).decodeQuery
            (Sum.inl c') w' = Sum.inl (hcomPartyPort.queryDecoder.decode w') := fun _ _ => rfl
      dsimp only
      rw [hdecL]
      dsimp only [multiHybridWrap, pkgMultiHybridWrap, hCom2Hybrid,
        liftMultiParty, liftHetMultiParty, StateT.run]
      cases hix : (hcomPartyPort.queryDecoder.decode w).2 <;>
        · simp only [StateT.lift]
          refine ((OracleComp.IsCostBounded.query (cost := iI.requestCost) _).bind
            fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
          have hcost : ∀ (sess : Fin 2) (p' : Fin 2 × HComInput),
              iI.requestCost (Sum.inr ⟨sess, Sum.inl p'⟩) =
                (hcomPartyPort.query p').length + 1 := fun _ _ => rfl
          rw [hcost]
          have hpair : hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w) =
              hcomPartyPort.query ((hcomPartyPort.queryDecoder.decode w).1,
                (hcomPartyPort.queryDecoder.decode w).2) := by rw [Prod.eta]
          change _ + 0 ≤ budget p w
          dsimp only [budget]
          rw [hpair, hix]
          omega
    · have hdecR : ∀ c' w',
          (WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)).decodeQuery
            (Sum.inr c') w' = Sum.inr ((hCom2CompNetPortOf subNet).queryDecoder.decode w') :=
        fun _ _ => rfl
      dsimp only
      rw [hdecR]
      cases hq : (hCom2CompNetPortOf subNet).queryDecoder.decode w with
      | outer e => exact Empty.elim e
      | sub s' rq =>
        dsimp only [multiHybridWrap, pkgMultiHybridWrap, hCom2Hybrid, StateT.lift, StateT.run]
        simp only [map_eq_bind_pure_comp]
        refine ((OracleComp.IsCostBounded.query (cost := iI.requestCost) _).bind
          fun _ => OracleComp.IsCostBounded.pure _ 0).mono ?_
        have hcost : ∀ rq', iI.requestCost (Sum.inr ⟨s', Sum.inr rq'⟩) =
            (subR.query rq').length + 1 := fun _ => rfl
        rw [hcost]
        change _ + 0 ≤ budget p w
        simp only [budget, hq]
        omega

/-- Uniform strict-PPT composition theorem for `composeFamily hCom2Hybrid π` whenever each
subroutine protocol `π s` carries a `StepPolyBounded` certificate. -/
theorem hCom2Hybrid_composeFamily_isPPT {NQ NR : Type} {subNet : WordPort NQ NR}
    {π : Fin 2 → Protocol 2 HComInput HComOutput NQ NR} {c₀ c₁ d₀ d₁ : ℕ}
    {cert₀ : PPTCertificate (π 0) WordInterface.empty (WordInterface.protocol hcomPartyPort subNet)}
    {cert₁ : PPTCertificate (π 1) WordInterface.empty (WordInterface.protocol hcomPartyPort subNet)}
    (h₀ : StepPolyBounded cert₀ c₀ d₀) (h₁ : StepPolyBounded cert₁ c₁ d₁) :
    (composeFamily hCom2Hybrid π).IsPPT hcomPartyPort (hCom2CompNetPortOf subNet) := by
  let c := max c₀ c₁
  let d := max d₀ d₁
  have hm₀ : StepPolyBounded cert₀ c d := h₀.mono (le_max_left _ _) (le_max_left _ _)
  have hm₁ : StepPolyBounded cert₁ c d := h₁.mono (le_max_right _ _) (le_max_right _ _)
  let certs : (s : Fin 2) → PPTCertificate (π s) WordInterface.empty
      (WordInterface.protocol hcomPartyPort subNet) := fun s =>
    match s with | ⟨0, _⟩ => cert₀ | ⟨1, _⟩ => cert₁
  have hc : ∀ s, StepPolyBounded (certs s) c d := fun s => by fin_cases s <;> assumption
  have hpar : StepPolyBounded
      (parFinDepCert fun s => (certs s).routeCorrupt (WordPort.computable_partyIndex hcomIn))
      (2 * (c + 1)) (d + 1) :=
    StepPolyBounded.parFinDep fun s => (hc s).routeCorrupt
  obtain ⟨budget, hbudget, hsends⟩ := hCom2HybridWrap_sends subNet
  exact hpar.isPPT_comp (hCom2HybridWrapCert subNet)
    (fun _ _ _ => by dsimp only [hCom2HybridWrapCert]; exact le_rfl)
    budget hbudget hsends

/-- Bidirectional word-state commitment protocol formed by composing `hCom2Hybrid` with the two
directional word-state commitment functionalities `fHComWord 0 cap` and `fHComWord 1 cap`. -/
abbrev hCom2WordProtocol (cap : ℕ → ℕ) :
    Protocol 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) :=
  composeFamily hCom2Hybrid fun s => (fHComWord s cap).toProtocol

/-- In the word-port UC model over `(hcomPartyPort, hCom2CompNetPort)`, `hCom2WordProtocol cap`
is uniform strict PPT whenever `cap` is computable in polynomial time from unary `κ` to binary
`encNat`. -/
theorem hCom2WordProtocol_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hCom2WordProtocol cap).IsPPT hcomPartyPort hCom2CompNetPort := by
  obtain ⟨c₀, d₀, cert₀, h₀⟩ := fHComWord_stepPolyBounded 0 hcap
  obtain ⟨c₁, d₁, cert₁, h₁⟩ := fHComWord_stepPolyBounded 1 hcap
  exact hCom2Hybrid_composeFamily_isPPT h₀ h₁

private noncomputable abbrev HCom2FlatQuery :=
  (Fin 2 × HComInput) ⊕ (Fin 2 × ((Fin 2 × HComInput) ⊕ HComBackdoor))

private noncomputable abbrev encHCom2FlatQuery : HCom2FlatQuery ↪ List Bool :=
  encSum hcomPartyPort.query
    (encProd (encFinEnum (Fin 2)) (WordPort.sum hcomPartyPort hcomBackPort).query)

private noncomputable def hCom2RealToFlatQuery
    (q : RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))) :
    HCom2FlatQuery :=
  match q with
  | .inl p => .inl p
  | .inr (.outer e) => Empty.elim e
  | .inr (.sub s rq) => .inr (s, rq)

private theorem computable_hCom2RealToFlatQuery :
    ComputableInPolyTime hCom2RealToFlatQuery hCom2RealNetPort.query encHCom2FlatQuery :=
  ComputableInPolyTime.of_eq fun q => by
    rcases q with _ | ⟨e⟩ | ⟨_, _⟩
    · rfl
    · exact e.elim
    · rfl

private noncomputable abbrev HCom2FlatReply :=
  Option HComOutput ⊕ (Option HComOutput ⊕ Option HComOutput)

private noncomputable abbrev encHCom2FlatReply : HCom2FlatReply ↪ List Bool :=
  encSum hcomPartyPort.reply (encSum hcomPartyPort.reply hcomBackPort.reply)

private theorem hCom2RealNetPort_reply_eq_flat (x : HCom2FlatReply) :
    encHCom2FlatReply x =
      hCom2RealNetPort.reply (match x with
        | .inl o => .inl o
        | .inr (.inl o) => .inr (.inr (.inl o))
        | .inr (.inr o) => .inr (.inr (.inr o))) := by
  rcases x with _ | _ | _ <;>
    simp [hCom2RealNetPort, hCom2RealNetPortOf, hCom2CompNetPortOf, WordPort.sum, WordPort.ofEquiv]

private noncomputable def hCom2SimFlatStep (p : PPTParam 2) (q : HCom2FlatQuery) :
    ProbOracleComp (netSpec (RoutedNetQ 2 HComInput HCom2Backdoor)
      (RoutedNetR HComOutput (Option HComOutput))) (HCom2FlatReply × Unit) :=
  match q with
  | .inl _ => pure (.inl none, ())
  | .inr (s, .inl (i, ix)) =>
    if i ∈ p.corrupted ∧ ((s = i ∧ hComInputIsSender ix = true) ∨
        (s ≠ i ∧ hComInputIsSender ix = false)) then do
      let r ← ProbOracleComp.query (.inl (i, ix))
      pure (Sum.elim (fun o => Sum.inr (Sum.inl o)) (fun _ => Sum.inr (Sum.inl none)) r, ())
    else pure (.inr (.inl none), ())
  | .inr (s, .inr bq) => do
    let r ← ProbOracleComp.query (.inr ⟨s, bq⟩)
    pure (Sum.elim (fun _ => Sum.inr (Sum.inr none)) (fun o => Sum.inr (Sum.inr o)) r, ())

private noncomputable abbrev encHCom2SubInl :=
  encProd (encPPTParam 2) (encProd (encFinEnum (Fin 2)) hcomPartyPort.query)

private noncomputable abbrev encHCom2SubInr :=
  encProd (encPPTParam 2) (encProd (encFinEnum (Fin 2)) hcomBackPort.query)

private noncomputable abbrev encHCom2FlatOut :=
  encProd encHCom2FlatReply encUnit

private theorem hCom2Sim_flat_sub_inl_cond_pt :
    ComputableInPolyTime
      (fun z : PPTParam 2 × Fin 2 × Fin 2 × HComInput =>
        decide (z.2.2.1 ∈ z.1.corrupted) &&
          ((decide (z.2.1 = z.2.2.1) && hComInputIsSender z.2.2.2) ||
           (!decide (z.2.1 = z.2.2.1) && !hComInputIsSender z.2.2.2)))
      encHCom2SubInl encBool := by
  have hC : ComputableInPolyTime (fun z : PPTParam 2 × Fin 2 × Fin 2 × HComInput => z.1.corrupted)
      encHCom2SubInl (encFinite (Finset (Fin 2))) := by realize_ppt
  have hS : ComputableInPolyTime (fun z : PPTParam 2 × Fin 2 × Fin 2 × HComInput => z.2.1)
      encHCom2SubInl (encFinEnum (Fin 2)) := by realize_ppt
  have hI : ComputableInPolyTime (fun z : PPTParam 2 × Fin 2 × Fin 2 × HComInput => z.2.2.1)
      encHCom2SubInl (encFinEnum (Fin 2)) := by
    realize_ppt [encHCom2SubInl, hcomPartyPort, WordPort.party]
  have hIn : ComputableInPolyTime (fun z : PPTParam 2 × Fin 2 × Fin 2 × HComInput => z.2.2.2)
      encHCom2SubInl encHComInput := by
    realize_ppt [encHCom2SubInl, hcomPartyPort, WordPort.party]
  exact (.comp (.of_finite fun t : (Finset (Fin 2) × Fin 2) × (Fin 2 × Bool) =>
      decide (t.2.1 ∈ t.1.1) && ((decide (t.1.2 = t.2.1) && t.2.2) ||
        (!decide (t.1.2 = t.2.1) && !t.2.2)))
    ((hC.prod hS).prod (hI.prod (computable_hComInputIsSender.comp hIn))))

private theorem hCom2Sim_flat_sub_inl_hk_pt :
    ComputableInPolyTime
      (fun p : (PPTParam 2 × Fin 2 × Fin 2 × HComInput) ×
          RoutedNetR HComOutput (Option HComOutput) =>
        (Sum.elim (fun o => Sum.inr (Sum.inl o)) (fun _ => Sum.inr (Sum.inl none)) p.2, ()))
      (encProd encHCom2SubInl hCom2IdealNetPort.reply) encHCom2FlatOut := by
  have hL : ComputableInPolyTime
      (fun p : (PPTParam 2 × Fin 2 × Fin 2 × HComInput) × Option HComOutput =>
        ((.inr (.inl p.2) : HCom2FlatReply), ()))
      (encProd encHCom2SubInl hcomPartyPort.reply) encHCom2FlatOut := by realize_ppt
  exact (ComputableInPolyTime.sumElimSnd
    (ea := hcomPartyPort.reply) (eb := hcom2BackPort.reply)
    (left := fun _ o => ((.inr (.inl o) : HCom2FlatReply), ()))
    (right := fun _ _ => ((.inr (.inl none) : HCom2FlatReply), ()))
    hL (.const _)).of_enc_eq fun ⟨_, r⟩ => by cases r <;> rfl

private theorem hCom2Sim_flat_step_sub_inl_ppt :
    IsOraclePPTOn encHCom2SubInl encHCom2FlatOut fun z : PPTParam 2 × Fin 2 × Fin 2 × HComInput =>
      ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort) z.1.replyBound
        (hCom2SimFlatStep z.1 (.inr (z.2.1, .inl z.2.2))) := by
  have hq : ComputableInPolyTime (fun z : PPTParam 2 × Fin 2 × Fin 2 × HComInput =>
      (Sum.inl z.2.2 : RoutedNetQ 2 HComInput HCom2Backdoor))
      encHCom2SubInl hCom2IdealNetPort.query := by realize_ppt
  have hTrue : IsOraclePPTOn encHCom2SubInl encHCom2FlatOut (fun z =>
      ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort) z.1.replyBound do
        let r ← ProbOracleComp.query (Sum.inl z.2.2 : RoutedNetQ 2 HComInput HCom2Backdoor)
        pure (Sum.elim (fun o => Sum.inr (Sum.inl o)) (fun _ => Sum.inr (Sum.inl none)) r, ())) :=
    hCom2IdealNetPort.lowerWith_bind (hCom2IdealNetPort.isOraclePPTOn_netCall hq (by realize_ppt))
      (hCom2IdealNetPort.lowerWith_pure (lim := fun p => p.1.1.replyBound)
        hCom2Sim_flat_sub_inl_hk_pt)
  refine (hCom2IdealNetPort.lowerWith_cond hCom2Sim_flat_sub_inl_cond_pt hTrue
    (hCom2IdealNetPort.lowerWith_pure (@ComputableInPolyTime.const _ _ encHCom2SubInl
      encHCom2FlatOut ((.inr (.inl none) : HCom2FlatReply), ())))).congr
    fun ⟨p, s, i, ix⟩ _ _ _ => ?_
  dsimp only [hCom2SimFlatStep]
  have hiff : (decide (i ∈ p.corrupted) &&
      ((decide (s = i) && hComInputIsSender ix) ||
       (!decide (s = i) && !hComInputIsSender ix))) = true ↔
      i ∈ p.corrupted ∧ ((s = i ∧ hComInputIsSender ix = true) ∨
        (s ≠ i ∧ hComInputIsSender ix = false)) := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not]
  by_cases hc : i ∈ p.corrupted ∧ ((s = i ∧ hComInputIsSender ix = true) ∨
      (s ≠ i ∧ hComInputIsSender ix = false))
  · simp [hc]
  · simp [Bool.eq_false_iff.mpr (mt hiff.mp hc), hc]

private theorem hCom2Sim_flat_step_sub_inr_ppt :
    IsOraclePPTOn encHCom2SubInr encHCom2FlatOut fun z : PPTParam 2 × Fin 2 × HComBackdoor =>
      ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort) z.1.replyBound
        (hCom2SimFlatStep z.1 (.inr (z.2.1, .inr z.2.2))) := by
  have hq : ComputableInPolyTime
      (fun z : PPTParam 2 × Fin 2 × HComBackdoor =>
        (Sum.inr ⟨z.2.1, z.2.2⟩ : RoutedNetQ 2 HComInput HCom2Backdoor))
      encHCom2SubInr hCom2IdealNetPort.query := by realize_ppt [hCom2IdealNetPort, hcom2BackPort]
  have hR : ComputableInPolyTime
      (fun p : (PPTParam 2 × Fin 2 × HComBackdoor) × Option HComOutput =>
        ((.inr (.inr p.2) : HCom2FlatReply), ()))
      (encProd encHCom2SubInr hcom2BackPort.reply) encHCom2FlatOut :=
    (by realize_ppt : ComputableInPolyTime (fun o : Option HComOutput =>
        ((.inr (.inr o) : HCom2FlatReply), ())) hcomBackPort.reply encHCom2FlatOut).comp
      (by dsimp only [hcom2BackPort, hcomBackPort, WordPort.ofDecoder]; exact .snd _ _)
  have hk : ComputableInPolyTime
      (fun p : (PPTParam 2 × Fin 2 × HComBackdoor) ×
          RoutedNetR HComOutput (Option HComOutput) =>
        (Sum.elim (fun _ => Sum.inr (Sum.inr none)) (fun o => Sum.inr (Sum.inr o)) p.2, ()))
      (encProd encHCom2SubInr hCom2IdealNetPort.reply) encHCom2FlatOut :=
    (ComputableInPolyTime.sumElimSnd
      (ea := hcomPartyPort.reply) (eb := hcom2BackPort.reply)
      (left := fun _ _ => ((.inr (.inr none) : HCom2FlatReply), ()))
      (right := fun _ o => ((.inr (.inr o) : HCom2FlatReply), ())) (.const _) hR).of_enc_eq
      fun ⟨_, r⟩ => by cases r <;> rfl
  exact hCom2IdealNetPort.lowerWith_bind
    (hCom2IdealNetPort.isOraclePPTOn_netCall hq (by realize_ppt))
    (hCom2IdealNetPort.lowerWith_pure (lim := fun p => p.1.1.replyBound) hk)

private noncomputable abbrev encHCom2SubInlIn :=
  encProd (encProd (encPPTParam 2) (encFinEnum (Fin 2))) hcomPartyPort.query

private noncomputable abbrev encHCom2SubInrIn :=
  encProd (encProd (encPPTParam 2) (encFinEnum (Fin 2))) hcomBackPort.query

private noncomputable abbrev encHCom2SubIn :=
  encProd (encPPTParam 2)
    (encProd (encFinEnum (Fin 2)) (WordPort.sum hcomPartyPort hcomBackPort).query)

private theorem hCom2Sim_flat_step_ppt :
    IsOraclePPTOn (encProd (encPPTParam 2) encHCom2FlatQuery) encHCom2FlatOut
      fun z : PPTParam 2 × HCom2FlatQuery =>
        ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort) z.1.replyBound
          (hCom2SimFlatStep z.1 z.2) := by
  have hInl : IsOraclePPTOn (encProd (encPPTParam 2) hcomPartyPort.query) encHCom2FlatOut
      fun z : PPTParam 2 × Fin 2 × HComInput =>
        ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort) z.1.replyBound
          (hCom2SimFlatStep z.1 (.inl z.2)) :=
    hCom2IdealNetPort.lowerWith_pure (@ComputableInPolyTime.const _ _
      (encProd (encPPTParam 2) hcomPartyPort.query) encHCom2FlatOut
      ((.inl none : HCom2FlatReply), ()))
  have hSubL := hCom2Sim_flat_step_sub_inl_ppt.preprocess (by realize_ppt :
    ComputableInPolyTime (fun z : (PPTParam 2 × Fin 2) × (Fin 2 × HComInput) =>
      (z.1.1, (z.1.2, z.2))) encHCom2SubInlIn encHCom2SubInl)
  have hSubR := hCom2Sim_flat_step_sub_inr_ppt.preprocess (by realize_ppt :
    ComputableInPolyTime (fun z : (PPTParam 2 × Fin 2) × HComBackdoor =>
      (z.1.1, (z.1.2, z.2))) encHCom2SubInrIn encHCom2SubInr)
  have hSub := (IsOraclePPTOn.sumElimSnd hSubL hSubR).preprocess (by realize_ppt :
    ComputableInPolyTime (fun z : PPTParam 2 × Fin 2 × ((Fin 2 × HComInput) ⊕ HComBackdoor) =>
      ((z.1, z.2.1), z.2.2)) encHCom2SubIn (encProd (encProd (encPPTParam 2) (encFinEnum (Fin 2)))
        (WordPort.sum hcomPartyPort hcomBackPort).query))
  exact (IsOraclePPTOn.sumElimSnd hInl hSub).of_eq fun ⟨_, q⟩ => by
    rcases q with _ | ⟨_, _ | _⟩ <;> rfl

private lemma hCom2Sim_runWith_sumElim_eq {State : Type}
    (oracle : (WordInterface.net hCom2IdealNetPort).Channel × List Bool →
      StateT State PMF (List Bool)) (s : State) (b : ℕ)
    (q₀ : RoutedNetQ 2 HComInput HCom2Backdoor)
    (f₁ f₂ : Option HComOutput → HCom2FlatReply)
    (g₁ g₂ : Option HComOutput →
      Option HComOutput ⊕ (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)))
    (m : RoutedNetR HComOutput (Option HComOutput) →
      ProbOracleComp (netSpec (RoutedNetQ 2 HComInput HCom2Backdoor)
        (RoutedNetR HComOutput (Option HComOutput)))
        ((Option HComOutput ⊕ (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) × Unit))
    (hm : (∀ o, m (.inl o) = pure (g₁ o, ())) ∧ (∀ o, m (.inr o) = pure (g₂ o, ())))
    (hg : (∀ o, encHCom2FlatReply (f₁ o) = hCom2RealNetPort.reply (g₁ o)) ∧
      (∀ o, encHCom2FlatReply (f₂ o) = hCom2RealNetPort.reply (g₂ o))) :
    ProbOracleComp.runWith oracle
      ((fun y : HCom2FlatReply × Unit => (encHCom2FlatReply y.1, ([] : List Bool))) <$>
        ProbOracleComp.simulate ((WordInterface.net hCom2IdealNetPort).lowerQuery b)
          (ProbOracleComp.query q₀ >>= fun r => pure (Sum.elim f₁ f₂ r, ()))) s =
    ProbOracleComp.runWith oracle
      ((fun res : (Option HComOutput ⊕ (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) ×
          Unit => (hCom2RealNetPort.reply res.1, punitWordCodec.enc res.2)) <$>
        ProbOracleComp.simulate ((WordInterface.net hCom2IdealNetPort).lowerQuery b)
          (ProbOracleComp.query q₀ >>= m)) s := by
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.runWith_bind, PMF.map, PMF.bind_bind,
    Function.comp_def]
  refine congrArg _ (funext fun ⟨a, s'⟩ => ?_)
  rcases a with o | o
  · simp only [Sum.elim_inl, hm.1, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
      PMF.pure_bind, Prod.map_apply, id_eq, hg.1]
    rfl
  · simp only [Sum.elim_inr, hm.2, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
      PMF.pure_bind, Prod.map_apply, id_eq, hg.2]
    rfl

private lemma hCom2Sim_handle_sub_inl_eq (p : PPTParam 2) (s0 i : Fin 2) (ix : HComInput)
    (State : Type) (oracle : (WordInterface.net hCom2IdealNetPort).Channel × List Bool →
      StateT State PMF (List Bool)) (s : State) :
    let iI := WordInterface.net hCom2IdealNetPort
    ProbOracleComp.runWith oracle ((fun y : HCom2FlatReply × Unit =>
      (encHCom2FlatReply y.1, ([] : List Bool))) <$> ProbOracleComp.lowerWith iI p.replyBound
      (hCom2SimFlatStep p (hCom2RealToFlatQuery (.inr (.sub s0 (.inl (i, ix))))))) s =
    ProbOracleComp.runWith oracle ((fun res => (hCom2RealNetPort.reply res.1,
      punitWordCodec.enc res.2)) <$> ProbOracleComp.simulate (iI.lowerQuery p.replyBound)
      (((hCom2Sim p.secParam p.corrupted).handle (.inr (.sub s0 (.inl (i, ix))))).run ())) s := by
  dsimp only [hCom2RealToFlatQuery, hCom2SimFlatStep, hCom2Sim, StateT.run,
    ProbOracleComp.lowerWith]
  split_ifs
  · exact hCom2Sim_runWith_sumElim_eq oracle s p.replyBound (.inl (i, ix))
      (fun o => .inr (.inl o)) (fun _ => .inr (.inl none))
      (fun o => .inr (.inr (.inl o))) (fun _ => .inr (.inr (.inl none))) _
      ⟨fun _ => rfl, fun _ => rfl⟩
      ⟨fun o => hCom2RealNetPort_reply_eq_flat (.inr (.inl o)),
       fun _ => hCom2RealNetPort_reply_eq_flat (.inr (.inl none))⟩
  · simp only [ProbOracleComp.runWith_map, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.map, Function.comp_def, PMF.pure_bind, Prod.map_apply,
      id_eq]
    rfl

private lemma hCom2Sim_handle_sub_inr_eq (p : PPTParam 2) (s0 : Fin 2) (bq : HComBackdoor)
    (State : Type) (oracle : (WordInterface.net hCom2IdealNetPort).Channel × List Bool →
      StateT State PMF (List Bool)) (s : State) :
    let iI := WordInterface.net hCom2IdealNetPort
    ProbOracleComp.runWith oracle ((fun y : HCom2FlatReply × Unit =>
      (encHCom2FlatReply y.1, ([] : List Bool))) <$> ProbOracleComp.lowerWith iI p.replyBound
      (hCom2SimFlatStep p (hCom2RealToFlatQuery (.inr (.sub s0 (.inr bq)))))) s =
    ProbOracleComp.runWith oracle ((fun res => (hCom2RealNetPort.reply res.1,
      punitWordCodec.enc res.2)) <$> ProbOracleComp.simulate (iI.lowerQuery p.replyBound)
      (((hCom2Sim p.secParam p.corrupted).handle (.inr (.sub s0 (.inr bq)))).run ())) s := by
  dsimp only [hCom2RealToFlatQuery, hCom2SimFlatStep, hCom2Sim, StateT.run,
    ProbOracleComp.lowerWith]
  exact hCom2Sim_runWith_sumElim_eq oracle s p.replyBound (.inr ⟨s0, bq⟩)
    (fun _ => .inr (.inr none)) (fun o => .inr (.inr o))
    (fun _ => .inr (.inr (.inr none))) (fun o => .inr (.inr (.inr o))) _
    ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨fun _ => hCom2RealNetPort_reply_eq_flat (.inr (.inr none)),
     fun o => hCom2RealNetPort_reply_eq_flat (.inr (.inr o))⟩

private theorem hCom2Sim_handle_eq
    (x : PPTParam 2 × ((WordInterface.net hCom2RealNetPort).Channel × List Bool) × List Bool)
    (State : Type)
    (oracle : (WordInterface.net hCom2IdealNetPort).Channel × List Bool →
      StateT State PMF (List Bool))
    (s : State) :
    let iI := WordInterface.net hCom2IdealNetPort
    let iE := WordInterface.net hCom2RealNetPort
    ProbOracleComp.runWith oracle
      ((fun y : HCom2FlatReply × Unit => (encHCom2FlatReply y.1, ([] : List Bool))) <$>
        ProbOracleComp.lowerWith iI x.1.replyBound
          (hCom2SimFlatStep x.1 (hCom2RealToFlatQuery
            (hCom2RealNetPort.queryDecoder.decode x.2.1.2)))) s =
    ProbOracleComp.runWith oracle
      (wordHandle hCom2Sim iI iE (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) s := by
  intro iI iE
  dsimp only [iI, wordHandle]
  rw [show iE.decodeQuery x.2.1.1 x.2.1.2 = hCom2RealNetPort.queryDecoder.decode x.2.1.2 from rfl,
    show iE.reply = fun _ => hCom2RealNetPort.reply from rfl]
  rcases hCom2RealNetPort.queryDecoder.decode x.2.1.2 with _ | ⟨e⟩ | ⟨s0, ⟨i, ix⟩ | bq⟩
  · simp [ProbOracleComp.lowerWith, hCom2RealToFlatQuery, hCom2SimFlatStep, hCom2Sim,
      ProbOracleComp.simulate_pure, hCom2RealNetPort_reply_eq_flat]
    rfl
  · exact Empty.elim e
  · exact hCom2Sim_handle_sub_inl_eq x.1 s0 i ix State oracle s
  · exact hCom2Sim_handle_sub_inr_eq x.1 s0 bq State oracle s

private theorem hCom2Sim_handle_ppt :
    let iI := WordInterface.net hCom2IdealNetPort
    let iE := WordInterface.net hCom2RealNetPort
    IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle hCom2Sim iI iE (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) := by
  let iE := WordInterface.net hCom2RealNetPort
  let eX := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits
  have harg : ComputableInPolyTime
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
        (x.1, hCom2RealToFlatQuery (hCom2RealNetPort.queryDecoder.decode x.2.1.2)))
      eX (encProd (encPPTParam 2) encHCom2FlatQuery) :=
    (by realize_ppt :
        ComputableInPolyTime (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool => x.1)
          eX (encPPTParam 2)).prod
      (computable_hCom2RealToFlatQuery.comp
        (hCom2RealNetPort.queryDecoder.computableInPolyTime.comp (by
          unfold eX encHandlerCall
          realize_ppt)))
  have hMap : ComputableInPolyTime
      (fun y : HCom2FlatReply × Unit => (encHCom2FlatReply y.1, ([] : List Bool)))
      (encProd encHCom2FlatReply encUnit) (encProd encBits encBits) :=
    (ComputableInPolyTime.fst encHCom2FlatReply encUnit).encoding_comp.prod (.const _)
  exact ((hCom2Sim_flat_step_ppt.preprocess harg).map hMap).congr hCom2Sim_handle_eq

private noncomputable def hCom2SimCertificate :
    PPTCertificate hCom2Sim
      (WordInterface.net hCom2IdealNetPort) (WordInterface.net hCom2RealNetPort) where
  codec _ _ := punitWordCodec
  init := (isPPTOn_iff_encoded.mp (by realize_ppt : ComputableInPolyTime
    (fun _ : PPTParam 2 => ([] : List Bool)) (encPPTParam 2) encBits).isPPTOn).congr
      fun _ => rfl
  handle := hCom2Sim_handle_ppt
  normalize := by realize_ppt [punitWordCodec]
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve _ _ _ _ hresult := by
    dsimp only [wordHandle] at hresult
    supp_cases hresult
    exact le_rfl

/-- Uniform strict-PPT certificate `Adversary.IsPPT` for `hCom2Sim` over `hCom2IdealNetPort` and
`hCom2RealNetPort`. -/
theorem hCom2Sim_isPPT : hCom2Sim.IsPPT hCom2IdealNetPort hCom2RealNetPort :=
  ⟨hCom2SimCertificate⟩

private theorem length_hCom2RealNetPort_reply_inl (out : Option HComOutput) :
    (hCom2RealNetPort.reply (.inl out)).length ≤ (hcomPartyPort.reply out).length + 1 := by
  change (encSum hcomPartyPort.reply (hCom2CompNetPortOf hcomBackPort).reply (.inl out)).length ≤ _
  enc_len [encSum_inl]

private theorem length_hCom2RealNetPort_reply_inr_inl (out : Option HComOutput) :
    (hCom2RealNetPort.reply (.inr (.inr (.inl out)))).length ≤
      (hcomPartyPort.reply out).length + 2 := by
  rw [← hCom2RealNetPort_reply_eq_flat (.inr (.inl out))]
  enc_len [encSum_inr, encSum_inl]

private theorem length_hCom2RealNetPort_reply_inr_inr (out : Option HComOutput) :
    (hCom2RealNetPort.reply (.inr (.inr (.inr out)))).length ≤
      (hcomBackPort.reply out).length + 2 := by
  rw [← hCom2RealNetPort_reply_eq_flat (.inr (.inr out))]
  enc_len [encSum_inr]

private theorem length_hCom2Sim_step_sub_inl_le (cR dR : ℕ)
    (hR : ∀ r w, ((WordInterface.net hCom2IdealNetPort).reply r
      ((WordInterface.net hCom2IdealNetPort).decodeReply r w)).length ≤ cR * (w.length + 1) ^ dR)
    (p : PPTParam 2) (session i : Fin 2) (ix : HComInput) (s : Unit)
    (y : RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) × Unit)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort)
      p.replyBound (((hCom2Sim p.secParam p.corrupted).handle
        (.inr (.sub session (.inl (i, ix))))).run s))) :
    ((WordInterface.net hCom2RealNetPort).reply (.inr (.sub session (.inl (i, ix)))) y.1).length ≤
      cR * (p.replyBound + 1) ^ dR +
        (hcomPartyPort.reply none).length + (hcomBackPort.reply none).length + 4 := by
  dsimp only [hCom2Sim, StateT.run] at hy
  split_ifs at hy
  · rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hy
    supp_cases hy with ⟨r, hr, hy2⟩
    change r ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort)
      p.replyBound (ProbOracleComp.query (.inl (i, ix)))) at hr
    obtain ⟨w, hwlen, rfl⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query
      (WordInterface.net hCom2IdealNetPort) p.replyBound (.inl (i, ix)) hr
    have hrl := (hR (.inl (i, ix)) w).trans
      (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (Nat.add_le_add_right hwlen 1) dR))
    dsimp only [WordInterface.net, WordInterface.decodeReply] at hy2 hrl ⊢
    rcases hrdec : hCom2IdealNetPort.replyDecoder.decode w with out | _
    · rw [hrdec] at hrl
      simp only [hrdec] at hy2
      supp_cases hy2 [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      have h1 := length_hCom2RealNetPort_reply_inr_inl out
      have h2 : (hCom2IdealNetPort.reply (.inl out)).length =
          (hcomPartyPort.reply out).length + 1 := by
        change (encSum hcomPartyPort.reply hcom2BackPort.reply (.inl out)).length = _
        enc_len [encSum_inl]
      change (hCom2RealNetPort.reply (.inr (.inr (.inl out)))).length ≤ _
      omega
    · simp only [hrdec] at hy2
      supp_cases hy2 [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      change (hCom2RealNetPort.reply (.inr (.inr (.inl none)))).length ≤ _
      exact (length_hCom2RealNetPort_reply_inr_inl none).trans (by omega)
  · supp_cases hy [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    dsimp only [WordInterface.net]
    exact (length_hCom2RealNetPort_reply_inr_inl none).trans (by omega)

private theorem length_hCom2Sim_step_sub_inr_le (cR dR : ℕ)
    (hR : ∀ r w, ((WordInterface.net hCom2IdealNetPort).reply r
      ((WordInterface.net hCom2IdealNetPort).decodeReply r w)).length ≤ cR * (w.length + 1) ^ dR)
    (p : PPTParam 2) (session : Fin 2) (bq : HComBackdoor) (s : Unit)
    (y : RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) × Unit)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort)
      p.replyBound (((hCom2Sim p.secParam p.corrupted).handle
        (.inr (.sub session (.inr bq)))).run s))) :
    ((WordInterface.net hCom2RealNetPort).reply (.inr (.sub session (.inr bq))) y.1).length ≤
      cR * (p.replyBound + 1) ^ dR +
        (hcomPartyPort.reply none).length + (hcomBackPort.reply none).length + 4 := by
  dsimp only [hCom2Sim, StateT.run] at hy
  rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hy
  supp_cases hy with ⟨r, hr, hy2⟩
  change r ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort)
    p.replyBound (ProbOracleComp.query (.inr ⟨session, bq⟩))) at hr
  obtain ⟨w, hwlen, rfl⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query
    (WordInterface.net hCom2IdealNetPort) p.replyBound (.inr ⟨session, bq⟩) hr
  have hrl := (hR (.inr ⟨session, bq⟩) w).trans
    (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (Nat.add_le_add_right hwlen 1) dR))
  dsimp only [WordInterface.net, WordInterface.decodeReply] at hy2 hrl ⊢
  rcases hrdec : hCom2IdealNetPort.replyDecoder.decode w with _ | out
  · simp only [hrdec] at hy2
    supp_cases hy2 [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    change (hCom2RealNetPort.reply (.inr (.inr (.inr none)))).length ≤ _
    exact (length_hCom2RealNetPort_reply_inr_inr none).trans (by omega)
  · rw [hrdec] at hrl
    simp only [hrdec] at hy2
    supp_cases hy2 [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    have h1 := length_hCom2RealNetPort_reply_inr_inr out
    have h2 : (hCom2IdealNetPort.reply (.inr out)).length =
        (hcomBackPort.reply out).length + 1 := by
      change (encSum hcomPartyPort.reply hcom2BackPort.reply (.inr out)).length = _
      dsimp only [hcom2BackPort, hcomBackPort, WordPort.ofDecoder]
      enc_len [encSum_inr]
    change (hCom2RealNetPort.reply (.inr (.inr (.inr out)))).length ≤ _
    omega

private theorem length_hCom2Sim_step_le (cR dR : ℕ)
    (hR : ∀ r w, ((WordInterface.net hCom2IdealNetPort).reply r
      ((WordInterface.net hCom2IdealNetPort).decodeReply r w)).length ≤ cR * (w.length + 1) ^ dR)
    (p : PPTParam 2)
    (q : RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
    (s : Unit)
    (y : RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) × Unit)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort)
      p.replyBound (((hCom2Sim p.secParam p.corrupted).handle q).run s))) :
    ((WordInterface.net hCom2RealNetPort).reply q y.1).length ≤
      cR * (p.replyBound + 1) ^ dR +
        (hcomPartyPort.reply none).length + (hcomBackPort.reply none).length + 4 := by
  rcases q with _ | ⟨e⟩ | ⟨session, ⟨i, ix⟩ | bq⟩
  · dsimp only [hCom2Sim, StateT.run, StateT.pure, ProbOracleComp.lowerWith] at hy
    change y ∈ OracleComp.support
      (ProbOracleComp.simulate ((WordInterface.net hCom2IdealNetPort).lowerQuery p.replyBound)
        (Pure.pure (Sum.inl none, s))) at hy
    rw [ProbOracleComp.simulate_pure] at hy
    supp_cases hy
    dsimp only [WordInterface.net]
    have h0 := length_hCom2RealNetPort_reply_inl none
    omega
  · exact Empty.elim e
  · exact length_hCom2Sim_step_sub_inl_le cR dR hR p session i ix s y hy
  · exact length_hCom2Sim_step_sub_inr_le cR dR hR p session bq s y hy

private theorem hCom2Sim_isReplyBounded :
    Machine.IsReplyBounded hCom2Sim (WordInterface.net hCom2IdealNetPort)
      (WordInterface.net hCom2RealNetPort) := by
  obtain ⟨cR, dR, hR⟩ := hCom2IdealNetPort.exists_decodeReply_length_bound
  let c0 := (hcomPartyPort.reply none).length + (hcomBackPort.reply none).length + 4
  have hB : ComputableInPolyTime
      (fun p : PPTParam 2 => cR * (p.replyBound + 1) ^ dR + c0)
      (encPPTParam 2) encUnary := by
    realize_ppt
  obtain ⟨poly, hpolyB, hpoly⟩ := hB.polyBounded_length
  refine ⟨fun p => cR * (p.replyBound + 1) ^ dR + c0, ⟨poly, hpolyB, fun p => ?_⟩,
    fun p q s y hy => ?_⟩
  · exact (List.length_replicate (a := true) (n := cR * (p.replyBound + 1) ^ dR + c0)).symm.le.trans
      (hpoly p)
  · have hstep := length_hCom2Sim_step_le cR dR (fun _ w => hR w.length w le_rfl) p q s y hy
    dsimp only [c0]
    omega

/-- Composing `hCom2Sim` with any uniform strict-PPT real-world adversary `A` yields a uniform
strict-PPT ideal-world adversary `compSim hCom2Sim A` over `hCom2IdealNetPort` and `control`,
via `Machine.IsPPTFamily.comp_of_replyBounded_subsingleton` (no `SteadyAdversaryAdmissible`
required). -/
theorem isPPT_compSim_hCom2Sim {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : A.IsPPT hCom2RealNetPort control) :
    (compSim hCom2Sim A).IsPPT hCom2IdealNetPort control :=
  Machine.IsPPTFamily.comp_of_replyBounded_subsingleton hA hCom2Sim_isPPT hCom2Sim_isReplyBounded
    fun _ _ => ⟨fun _ _ => rfl⟩

/-! ### 4. Exact zero-error UC execution equivalences -/

private theorem eval_exec_composeFamily_fHComWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
    (κ : ℕ) (z : List Bool) :
    (exec (hCom2WordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
        (dummyAdversary 2 _ _) C Z κ z).eval := by
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  change UC.advantage (composeFamily hCom2Hybrid fun s => (fHComWord s cap).toProtocol)
      (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) C Z κ z ≤ 0
  rw [UC.advantage, exec_composeFamily_dummy, exec_composeFamily_dummy]
  refine (SSP.advantage_parFinDep_le_sum
    (fun s => corruptRouter C ((fHComWord s cap).toProtocol κ C))
    (fun s => corruptRouter C ((fHCom s cap).toProtocol κ C))
    (absorbMultiHybrid C hCom2Hybrid Z κ z)).trans_eq (Finset.sum_eq_zero fun s _ => ?_)
  rw [SSP.advantage, Game.advantage_eq_zero_iff]
  let D := SSP.hybridDistinguisherDep
    (fun j => corruptRouter C ((fHComWord j cap).toProtocol κ C))
    (fun j => corruptRouter C ((fHCom j cap).toProtocol κ C))
    (absorbMultiHybrid C hCom2Hybrid Z κ z) s
  have h1 := exec_dummyAdversary (fHComWord s cap).toProtocol C (fun _ _ => D) κ []
  have h2 := exec_dummyAdversary (fHCom s cap).toProtocol C (fun _ _ => D) κ []
  change ((corruptRouter C ((fHComWord s cap).toProtocol κ C)).run D).eval =
    ((corruptRouter C ((fHCom s cap).toProtocol κ C)).run D).eval
  rw [← congrArg ProbComp.eval h1, ← congrArg ProbComp.eval h2]
  exact eval_exec_fHComWord_eq s cap (dummyAdversary 2 _ _) C (fun _ _ => D) κ []

/-- Exact `0`-error dummy-adversary execution equivalence between `hCom2WordProtocol cap` and
`(fHCom2Word cap).toProtocol` with `hCom2Sim`, chaining `eval_exec_composeFamily_fHComWord_eq`,
`eval_exec_hCom2_dummy_eq` (`Compose.lean`), and `eval_exec_fHCom2Word_eq`. -/
theorem eval_exec_hCom2Word_dummy_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
    (κ : ℕ) (z : List Bool) :
    (exec (hCom2WordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom2Word cap).toProtocol hCom2Sim C Z κ z).eval :=
  (eval_exec_composeFamily_fHComWord_eq cap C Z κ z).trans
    ((eval_exec_hCom2_dummy_eq cap C Z κ z).trans
      (eval_exec_fHCom2Word_eq cap hCom2Sim C Z κ z).symm)

/-- Exact `0`-error composed-simulator execution equivalence between `hCom2WordProtocol cap` under
any adversary `A` and `(fHCom2Word cap).toProtocol` under `compSim hCom2Sim A`. -/
theorem eval_exec_hCom2Word_compSim_eq (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R) (κ : ℕ) (z : List Bool) :
    (exec (hCom2WordProtocol cap) A C Z κ z).eval =
      (exec (fHCom2Word cap).toProtocol (compSim hCom2Sim A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy (hCom2WordProtocol cap) A, exec_compSim]
  exact eval_exec_hCom2Word_dummy_eq cap C (absorbAdversary C A Z) κ z

/-- Exact `0`-error pointwise distinguishing advantage between `hCom2WordProtocol cap` under any
adversary `A` and `(fHCom2Word cap).toProtocol` under `compSim hCom2Sim A`. -/
theorem advantage_hCom2Word_compSim_eq_zero (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A
      (compSim hCom2Sim A) C Z κ z = 0 := by
  dsimp only [advantage]
  rw [eval_exec_hCom2Word_compSim_eq]
  exact Game.advantage_self _

/-! ### 5. Source/target profiles, `ConcreteEmulates`, and `EmulatesOn` -/

/-- Library construction (no cited definition): unrestricted uniform strict-PPT real-world
computational UC profile for `hCom2WordProtocol cap` at `hCom2RealNetPort` (#1212, #8377). -/
@[expose] def hCom2Source (Q R : Type) :
    Computational.Profile 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R :=
  Computational.Profile.all hCom2RealNetPort

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fHCom2Word cap).toProtocol` and `(fHCom2 cap).toProtocol` at `hCom2IdealNetPort`, imposing no
extra predicates beyond strict PPT (#1212, #8377). -/
@[expose] def hCom2Target (Q R : Type) :
    Computational.Profile 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R :=
  Computational.Profile.all hCom2IdealNetPort

/-- Concrete `RuntimeBudget`-indexed real-world profile for `hCom2WordProtocol cap` over control
port `control` (#11047, #1212). -/
@[expose] def hCom2RuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hCom2Source Q R) (fun _ => 0)

/-- Concrete `RuntimeBudget`-indexed ideal-world profile for `(fHCom2Word cap).toProtocol` over
control port `control` (#11047, #1212). -/
@[expose] def hCom2RuntimeTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput
      HCom2Backdoor (Option HComOutput) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hCom2Target Q R) (fun _ => 0)

/-- `dummyAdversary` satisfies `hCom2Source` eligibility over `hCom2RealNetPort`. -/
theorem hCom2Source_eligible_dummy :
    (hCom2Source
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)))).Eligible
      hCom2RealNetPort (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hCom2RealNetPort, trivial⟩

/-- Intermediate step toward `#1212` (leaves `hCom2Target` uncapped without `ExecCap`, `#10521`;
pull-based word-port model, not ITM UC [Canetti2020]): `RuntimeBudget`-indexed `0`-error
`Computational.ConcreteWitness` pairing any strict-PPT adversary `A` with `compSim hCom2Sim A`
across all four static corruption sets `C ⊆ Fin 2`. -/
theorem hCom2_concreteWitness (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : (hCom2Source Q R).Eligible control A) :
    Computational.ConcreteWitness (hCom2RuntimeSource control) (hCom2RuntimeTarget control)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A (compSim hCom2Sim A)
      (fun _ b => b) (fun _ _ => 0) where
  eligible := ⟨isPPT_compSim_hCom2Sim hA.1, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ :=
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_hCom2Word_compSim_eq_zero cap A C Z κ z).le

/-- Intermediate step toward `#1212` (leaves `hCom2Target` uncapped without `ExecCap`, `#10521`;
pull-based word-port model, not ITM UC [Canetti2020]): `RuntimeBudget`-indexed `0`-error
`Computational.ConcreteEmulates` of `(fHCom2Word cap).toProtocol` by `hCom2WordProtocol cap` over
any control port `control`, with identity budget map and zero statistical error. -/
theorem hCom2_concreteEmulates (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hCom2RuntimeSource control) (hCom2RuntimeTarget control)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim hCom2Sim _, hCom2_concreteWitness cap control hA⟩

/-- Intermediate step toward `#1212` (pull-based word-port model with uncapped target `#10521`, not
ITM UC [Canetti2020]): designated uniform strict-PPT `Computational.Witness` pairing
`dummyAdversary` directly with `hCom2Sim` over `hCom2RealNetPort`, for every strict-PPT
environment `Z` and uniform strict-PPT sampler `draw` across all four static corruption sets. -/
theorem hCom2DummyWitness (cap : ℕ → ℕ) :
    Computational.Witness hcomPartyPort hCom2RealNetPort
      (hCom2Source
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
      (hCom2Target
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) hCom2Sim where
  eligible := ⟨hCom2Sim_isPPT, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le negligible_zero fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => by
      rw [Game.advantage, eval_exec_hCom2Word_dummy_eq]
      exact (Game.advantage_self _).le

/-- Intermediate step toward `#1212` (leaves `hCom2Target` uncapped without `ExecCap`, `#10521`;
pull-based word-port model, not ITM UC [Canetti2020]): designated uniform strict-PPT
`Computational.Witness` pairing any strict-PPT adversary `A` with `compSim hCom2Sim A`. -/
theorem hCom2_witness (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : (hCom2Source Q R).Eligible control A) :
    Computational.Witness hcomPartyPort control (hCom2Source Q R) (hCom2Target Q R)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A (compSim hCom2Sim A) :=
  (hCom2_concreteWitness cap control hA).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate step toward `#1212` (leaves `hCom2Target` uncapped without `ExecCap`, `#10521`;
pull-based word-port model, not ITM UC [Canetti2020]): uniform strict-PPT
`Computational.EmulatesOn` realizing `(fHCom2Word cap).toProtocol` from `hCom2WordProtocol cap`
(`hCom2WordProtocol_isPPT` certifies the real protocol endpoint and `fHCom2Word_isPPT` certifies
the ideal endpoint). -/
theorem hCom2_emulatesOn_fHCom2Word (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hCom2Source Q R) (hCom2Target Q R)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol :=
  (hCom2_concreteEmulates cap control).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate step toward `#1212` (same model boundary and uncapped-target restriction as
`hCom2_emulatesOn_fHCom2Word`, `#10521`): transfers `hCom2_emulatesOn_fHCom2Word` to the
abstract-state ideal functionality `(fHCom2 cap).toProtocol` via exact execution equivalence
`eval_exec_fHCom2Word_eq`. -/
theorem hCom2_emulatesOn (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hCom2Source Q R) (hCom2Target Q R)
      (hCom2WordProtocol cap) (fHCom2 cap).toProtocol :=
  fun A hA =>
    let w := hCom2_witness cap control hA
    ⟨compSim hCom2Sim A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq fun κ z => eval_exec_fHCom2Word_eq cap _ C Z κ z)⟩

/-! ### 6. Checked boundary and non-vacuity witnesses (`private example`) -/

private example : (hCom2WordProtocol (fun κ => κ)).IsPPT hcomPartyPort hCom2CompNetPort :=
  hCom2WordProtocol_isPPT (by realize_ppt)

private example : hCom2Sim.IsPPT hCom2IdealNetPort hCom2RealNetPort :=
  hCom2Sim_isPPT

private example :
    (compSim hCom2Sim (dummyAdversary 2 _ _)).IsPPT hCom2IdealNetPort hCom2RealNetPort :=
  isPPT_compSim_hCom2Sim (Adversary.isPPT_dummyAdversary 2 hCom2RealNetPort)

private example :
    (hCom2Source
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)))).Eligible
      hCom2RealNetPort (dummyAdversary 2 _ _) :=
  hCom2Source_eligible_dummy

private example (cap : ℕ → ℕ) :
    Computational.ConcreteWitness (hCom2RuntimeSource hCom2RealNetPort)
      (hCom2RuntimeTarget hCom2RealNetPort)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) (compSim hCom2Sim (dummyAdversary 2 _ _))
      (fun _ b => b) (fun _ _ => 0) :=
  hCom2_concreteWitness cap hCom2RealNetPort hCom2Source_eligible_dummy

private example (cap : ℕ → ℕ) :
    Computational.ConcreteEmulates (hCom2RuntimeSource hCom2RealNetPort)
      (hCom2RuntimeTarget hCom2RealNetPort)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  hCom2_concreteEmulates cap hCom2RealNetPort

private example (cap : ℕ → ℕ) :
    Computational.Witness hcomPartyPort hCom2RealNetPort
      (hCom2Source _ _) (hCom2Target _ _)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) hCom2Sim :=
  hCom2DummyWitness cap

private example (cap : ℕ → ℕ) :
    Computational.EmulatesOn hcomPartyPort hCom2RealNetPort
      (hCom2Source _ _) (hCom2Target _ _)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol :=
  hCom2_emulatesOn_fHCom2Word cap hCom2RealNetPort

private example (cap : ℕ → ℕ) :
    Computational.EmulatesOn hcomPartyPort hCom2RealNetPort
      (hCom2Source _ _) (hCom2Target _ _)
      (hCom2WordProtocol cap) (fHCom2 cap).toProtocol :=
  hCom2_emulatesOn cap hCom2RealNetPort

private example :
    (fHComWord 0 (fun κ => 2 ^ κ)).embedPair (1 : Fin 2) (0 : Fin 2) (by decide) =
      fHComWord 1 (fun κ => 2 ^ κ) :=
  fHComWord_embedPair_swap _

private example :
    (fHComWord 0 (fun _ => 0)).toProtocol.embedPair (1 : Fin 2) (0 : Fin 2) (by decide) =
      (fHComWord 1 (fun _ => 0)).toProtocol :=
  fHComWord_toProtocol_embedPair_swap _

private example (cap : ℕ → ℕ) (C : Finset (Fin 2)) (Z κ z) :
    advantage (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) (compSim hCom2Sim (dummyAdversary 2 _ _)) C Z κ z = 0 :=
  advantage_hCom2Word_compSim_eq_zero cap _ C Z κ z

end Cslib.Crypto.Protocols.UC

end
