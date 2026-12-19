/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveDummy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT closure for adaptive UC hybrid absorption

Library infrastructure toward #5293 and #6043 (no cited result): equips adaptive hybrid protocols
(`CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition`) with total hybrid-view codecs, a uniform
strict-PPT predicate (`AdaptiveHybridProtocol.PPTCertificate`, `AdaptiveHybridProtocol.IsPPT`),
and directly certifies `absorbAdaptiveHybrid` in this library's word model.

No implication is claimed between these strict-PPT predicates and the call-budget predicates
(`PolyBounded`) of `UC.Adaptive`, nor to Canetti's ITM adaptive UC model ([Canetti2020],
Section 7.1).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encAdaptiveHybridView`,
  `Cslib.Crypto.Protocols.UC.adaptiveHybridViewDecoder`: canonical total codec for
  `AdaptiveHybridView`.
* `Cslib.Crypto.Protocols.UC.AdaptiveStateArg`,
  `Cslib.Crypto.Protocols.UC.encAdaptiveStateArg`: input record for adaptive view and corruption
  transition certificates.
* `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.PPTCertificate`,
  `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.IsPPT`: strict-PPT predicates for adaptive
  hybrid protocols in this library's word model.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_reachable`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_erasing`: direct
  strict-PPT witnesses for `absorbAdaptiveHybrid`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM

/-! ### Hybrid-view codec and strict-PPT certificate for adaptive hybrid protocols -/

/-- Library construction (no cited definition): binary encoding of an `AdaptiveHybridView` as the
framed outer corruption report followed by the subroutine corruption report. -/
enc_structure encAdaptiveHybridView (Viewρ : Type) (Viewσ : Type)
    (encρ : Viewρ ↪ List Bool) (encσ : Viewσ ↪ List Bool) :
    AdaptiveHybridView Viewρ Viewσ where
  outer : (encCorruptionReport Viewρ encρ), sub : (encCorruptionReport Viewσ encσ)

/-- Library construction (no cited definition): total polynomial-time decoder for
`encAdaptiveHybridView`. -/
def adaptiveHybridViewDecoder {Viewρ Viewσ : Type}
    {encρ : Viewρ ↪ List Bool} {encσ : Viewσ ↪ List Bool}
    (dρ : Decoder encρ) (dσ : Decoder encσ) :
    Decoder (encAdaptiveHybridView Viewρ Viewσ encρ encσ) :=
  (Decoder.pair (corruptionReportDecoder dρ) (corruptionReportDecoder dσ)).map
    (fun p => ⟨p.1, p.2⟩) (fun v => (v.outer, v.sub)) (fun _ => rfl) (fun _ => rfl)


/-- Library construction (no cited definition): input record `(secParam, party, stateWord)` for
adaptive view projection and corruption state transitions. -/
structure AdaptiveStateArg (n : ℕ) : Type where
  /-- The security parameter. -/
  secParam : ℕ
  /-- Target party index. -/
  party : Fin n
  /-- Encoded inner machine state word. -/
  stateWord : List Bool

noncomputable section

/-- Library construction (no cited definition): binary encoding of `AdaptiveStateArg n` as framed
unary `secParam`, framed `encFinite (Fin n)` party index, and raw `stateWord`. -/
enc_structure encAdaptiveStateArg (n : ℕ) : AdaptiveStateArg n where
  secParam : encUnary, party : (encFinite (Fin n)), stateWord : encBits

end

/-- Library construction (no cited definition): strict-PPT certificate for an
`AdaptiveHybridProtocol` in this library's word model, equipping `ρ.machine` with a
`PPTCertificate`, polynomial-time bounded-length `view` snapshots, and polynomial-time
additive-growth `onCorrupt` transitions. -/
structure AdaptiveHybridProtocol.PPTCertificate
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {encView : Viewρ ↪ List Bool} (dView : Decoder encView) : Type where
  /-- Strict-PPT certificate for the underlying hybrid protocol machine family. -/
  machine : UC.PPTCertificate (n := 0) (fun κ _ => ρ.machine κ)
    (WordInterface.net subParty) (WordInterface.protocol party net)
  /-- Projecting party `i`'s view from a decoded inner state is computable in polynomial time. -/
  view_poly : ComputableInPolyTime
    (fun x : AdaptiveStateArg n =>
      ρ.view x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord))
    (encAdaptiveStateArg n) encView
  /-- State-independent upper bound on encoded view snapshot lengths. -/
  viewBound : ℕ → ℕ
  /-- `viewBound` is polynomially bounded in unary `κ`. -/
  viewBound_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) viewBound
  /-- Every party's encoded view snapshot fits in `viewBound κ` bits. -/
  view_le : ∀ κ i s, (encView (ρ.view κ i s)).length ≤ viewBound κ
  /-- Applying `ρ.onCorrupt` to a decoded inner state and re-encoding is polynomial time. -/
  onCorrupt_poly : ComputableInPolyTime
    (fun x : AdaptiveStateArg n =>
      (machine.codec x.secParam ∅).enc
        (ρ.onCorrupt x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord)))
    (encAdaptiveStateArg n) encBits
  /-- Additive encoded-state growth bound for one `ρ.onCorrupt` transition. -/
  corruptGrowth : ℕ → ℕ
  /-- `corruptGrowth` is polynomially bounded in unary `κ`. -/
  corruptGrowth_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) corruptGrowth
  /-- Corrupting a party grows the encoded inner state by at most `corruptGrowth κ` bits. -/
  corrupt_le : ∀ κ i s,
    ((machine.codec κ ∅).enc (ρ.onCorrupt κ i s)).length ≤
      ((machine.codec κ ∅).enc s).length + corruptGrowth κ

/-- Library construction (no cited definition): an adaptive hybrid protocol is strict PPT in this
library's word model when it admits an `AdaptiveHybridProtocol.PPTCertificate`. -/
@[expose] def AdaptiveHybridProtocol.IsPPT
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {encView : Viewρ ↪ List Bool} (dView : Decoder encView) : Prop :=
  Nonempty (AdaptiveHybridProtocol.PPTCertificate ρ party net subParty dView)


/-! ### Adaptive hybrid absorption (`absorbAdaptiveMachine`, `absorbAdaptiveHybrid`) -/

section AbsorbHybrid

private noncomputable def liftSubPartyPortMap {n : ℕ} {SubIn SubOut AdvQ AdvR : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subAdv : WordPort AdvQ AdvR) :
    WordInterface.PortMap (WordInterface.net subParty)
      (WordInterface.adaptiveExec subParty subAdv) where
  queryMap p := .inl (.party p.1 p.2)
  replyBack _ r := r
  channelMap _ := .inl false
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_liftSubPartyPortMap {n : ℕ} {SubIn SubOut AdvQ AdvR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subAdv : WordPort AdvQ AdvR)
    (prog : ProbOracleComp (partySpec n SubIn SubOut) α) :
    (liftSubPartyPortMap subParty subAdv).adapt prog = liftSubParty prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext fun | .inl _ => rfl | .inr _ => id_map _)

private theorem support_lowerWith_liftSubParty {n : ℕ} {SubIn SubOut AdvQ AdvR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subAdv : WordPort AdvQ AdvR)
    (limit : ℕ) (prog : ProbOracleComp (partySpec n SubIn SubOut) α) :
    OracleComp.support (ProbOracleComp.lowerWith (WordInterface.adaptiveExec subParty subAdv) limit
        (liftSubParty prog)) =
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net subParty) limit prog) :=
  adapt_liftSubPartyPortMap subParty subAdv prog ▸
    (liftSubPartyPortMap subParty subAdv).support_lowerWith_adapt (fun _ _ => rfl) limit prog

private noncomputable def routerStateCodec {n : ℕ} {S Viewρ : Type}
    (inner : WordCodec S) {encView : Viewρ ↪ List Bool} (dView : Decoder encView) :
    WordCodec (AdaptiveRouterState S Viewρ n) where
  enc :=
    let toTuple : AdaptiveRouterState S Viewρ n ↪ S × (Finset (Fin n) × (Fin n → List Viewρ)) :=
      ⟨fun s => (s.inner, s.corrupted, s.trace), fun a b h => by
        cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩
    toTuple.trans (encProd inner.enc (encProd (encFinite (Finset (Fin n)))
      (encFinFn n (encList encView))))
  decode w :=
    let rest := dropDelimited w
    { inner := inner.decode (undelimit w)
      corrupted := (Decoder.finite (Finset (Fin n))).decode (undelimit rest)
      trace := fun j => (Decoder.list dView).decode
        (((Decoder.list Decoder.bits).decode (dropDelimited rest)).getD j.val []) }
  decode_enc s := by
    cases s with | mk inn cor tr =>
    have hget (j : Fin n) :
        (((Decoder.list Decoder.bits).decode
          (encFinFn n (encList encView) tr)).getD j.val []) = encList encView (tr j) := by
      have heq : encFinFn n (encList encView) tr =
          encList encBits (List.ofFn fun i : Fin n => encList encView (tr i)) := by
        rw [encFinFn_apply, encList_eq_encList_bits_map, List.map_ofFn]
        rfl
      rw [heq, (Decoder.list Decoder.bits).decode_enc]
      simp [List.getD_eq_getElem?_getD]
    change ({
      inner := inner.decode (undelimit (delimit (inner.enc inn) ++
        (delimit (encFinite (Finset (Fin n)) cor) ++ encFinFn n (encList encView) tr))),
      corrupted := (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited
        (delimit (inner.enc inn) ++
          (delimit (encFinite (Finset (Fin n)) cor) ++ encFinFn n (encList encView) tr)))),
      trace := fun j => (Decoder.list dView).decode (((Decoder.list Decoder.bits).decode
        (dropDelimited (dropDelimited (delimit (inner.enc inn) ++
          (delimit (encFinite (Finset (Fin n)) cor) ++
            encFinFn n (encList encView) tr))))).getD j.val []) } :
      AdaptiveRouterState S Viewρ n) = ⟨inn, cor, tr⟩
    rw [undelimit_delimit_append, dropDelimited_delimit_append, undelimit_delimit_append,
      dropDelimited_delimit_append, inner.decode_enc,
      (Decoder.finite (Finset (Fin n))).decode_enc]
    congr 1
    funext j
    rw [hget j, (Decoder.list dView).decode_enc]

private noncomputable def traceWordDecode {n : ℕ} {Viewρ : Type} {encView : Viewρ ↪ List Bool}
    (dView : Decoder encView) (w : List Bool) : Fin n → List Viewρ :=
  fun j => (Decoder.list dView).decode
    (((Decoder.list Decoder.bits).decode (dropDelimited (dropDelimited w))).getD j.val [])

private theorem computable_traceWordDecode {n : ℕ} {Viewρ : Type} {encView : Viewρ ↪ List Bool}
    (dView : Decoder encView) :
    ComputableInPolyTime (traceWordDecode (n := n) dView)
      encBits (encFinFn n (encList encView)) := by
  have _ := (Decoder.list dView).computableInPolyTime
  have _ := (Decoder.list Decoder.bits).computableInPolyTime
  refine ComputableInPolyTime.finFn fun j => ?_
  dsimp only [traceWordDecode]
  realize_ppt

private noncomputable def packRouterWord {n : ℕ} {Viewρ : Type} (encView : Viewρ ↪ List Bool)
    (innerW : List Bool) (C : Finset (Fin n)) (tr : Fin n → List Viewρ) : List Bool :=
  encProd encBits (encProd (encFinite (Finset (Fin n))) (encFinFn n (encList encView)))
    (innerW, C, tr)

private theorem packRouterWord_eq {n : ℕ} {S Viewρ : Type} (inner : WordCodec S)
    {encView : Viewρ ↪ List Bool} (dView : Decoder encView) (s : AdaptiveRouterState S Viewρ n) :
    packRouterWord encView (inner.enc s.inner) s.corrupted s.trace =
      (routerStateCodec inner dView).enc s := rfl

private theorem length_encList_append_singleton {α : Type} (enc : α ↪ List Bool)
    (l : List α) (x : α) :
    (encList enc (l ++ [x])).length = (encList enc l).length + (2 * (enc x).length + 1) := by
  induction l with
  | nil => simp [encList_cons, length_delimit]
  | cons a l ih =>
    simp only [List.cons_append, encList_cons, List.length_append, length_delimit]
    omega

private theorem length_routerStateCodec_recordSnapshot_le {n : ℕ} {S Viewρ : Type}
    (inner : WordCodec S) {encView : Viewρ ↪ List Bool} (dView : Decoder encView)
    (s : AdaptiveRouterState S Viewρ n) (s' : S) (v : Fin n → Viewρ) {g vB : ℕ}
    (hg : (inner.enc s').length ≤ (inner.enc s.inner).length + g)
    (hv : ∀ j, (encView (v j)).length ≤ vB) :
    ((routerStateCodec inner dView).enc
      ⟨s', s.corrupted, fun j => s.trace j ++ [v j]⟩).length ≤
      ((routerStateCodec inner dView).enc s).length + (2 * g + n * (4 * vB + 2)) := by
  change (encProd inner.enc (encProd (encFinite (Finset (Fin n)))
      (encFinFn n (encList encView))) (s', s.corrupted, fun j => s.trace j ++ [v j])).length ≤
    (encProd inner.enc (encProd (encFinite (Finset (Fin n)))
      (encFinFn n (encList encView))) (s.inner, s.corrupted, s.trace)).length + _
  have htr : (encFinFn n (encList encView) (fun j => s.trace j ++ [v j])).length ≤
      (encFinFn n (encList encView) s.trace).length + n * (4 * vB + 2) := by
    rw [length_encFinFn, length_encFinFn]
    calc
      ∑ j : Fin n, (2 * (encList encView (s.trace j ++ [v j])).length + 1)
          ≤ ∑ j : Fin n, ((2 * (encList encView (s.trace j)).length + 1) + (4 * vB + 2)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [length_encList_append_singleton]
        have := hv j
        omega
      _ = (∑ j : Fin n, (2 * (encList encView (s.trace j)).length + 1)) + n * (4 * vB + 2) := by
        simp [Finset.sum_add_distrib]
  simp only [length_encProd]
  omega

private theorem length_routerStateCodec_corrupt_le {n : ℕ} {S Viewρ : Type}
    (inner : WordCodec S) {encView : Viewρ ↪ List Bool} (dView : Decoder encView)
    (s : AdaptiveRouterState S Viewρ n) (s' : S) (C' : Finset (Fin n)) {g : ℕ}
    (hg : (inner.enc s').length ≤ (inner.enc s.inner).length + g) :
    ((routerStateCodec inner dView).enc ⟨s', C', s.trace⟩).length ≤
      ((routerStateCodec inner dView).enc s).length + (2 * g + 2 * Nat.card (Finset (Fin n))) := by
  change (encProd inner.enc (encProd (encFinite (Finset (Fin n)))
      (encFinFn n (encList encView))) (s', C', s.trace)).length ≤
    (encProd inner.enc (encProd (encFinite (Finset (Fin n)))
      (encFinFn n (encList encView))) (s.inner, s.corrupted, s.trace)).length + _
  have hC : (encFinite (Finset (Fin n)) C').length ≤ Nat.card (Finset (Fin n)) :=
    (length_encFinite_lt C').le
  simp only [length_encProd]
  omega

private theorem computable_applyInitialCorruptions_word
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {encView : Viewρ ↪ List Bool} {dView : Decoder encView}
    (cert : ρ.PPTCertificate party net subParty dView) (l : List (Fin n)) :
    ComputableInPolyTime
      (fun x : (ℕ × Finset (Fin n)) × List Bool =>
        (cert.machine.codec x.1.1 ∅).enc
          (l.foldl (fun acc i => if i ∈ x.1.2 then ρ.onCorrupt x.1.1 i acc else acc)
            ((cert.machine.codec x.1.1 ∅).decode x.2)))
      (encProd (encProd encUnary (encFinite (Finset (Fin n)))) encBits) encBits := by
  induction l using List.reverseRecOn with
  | nil =>
    have hnorm := cert.machine.normalize
    have hprep : ComputableInPolyTime
        (fun x : (ℕ × Finset (Fin n)) × List Bool =>
          ((⟨x.1.1, 0, ∅⟩ : PPTParam 0), x.2))
        (encProd (encProd encUnary (encFinite (Finset (Fin n)))) encBits)
        (encProd (encPPTParam 0) encBits) := by realize_ppt
    exact (hnorm.comp hprep).of_enc_eq fun _ => rfl
  | append_singleton l i ih =>
    have hon := cert.onCorrupt_poly
    have hstep : ComputableInPolyTime
        (fun x : (ℕ × Finset (Fin n)) × List Bool =>
          let prev := (cert.machine.codec x.1.1 ∅).enc
            (l.foldl (fun acc j => if j ∈ x.1.2 then ρ.onCorrupt x.1.1 j acc else acc)
              ((cert.machine.codec x.1.1 ∅).decode x.2))
          if i ∈ x.1.2 then
            (cert.machine.codec x.1.1 ∅).enc
              (ρ.onCorrupt x.1.1 i ((cert.machine.codec x.1.1 ∅).decode prev))
          else prev)
        (encProd (encProd encUnary (encFinite (Finset (Fin n)))) encBits) encBits := by
      have hcond : ComputableInPolyTime
          (fun x : (ℕ × Finset (Fin n)) × List Bool => decide (i ∈ x.1.2))
          (encProd (encProd encUnary (encFinite (Finset (Fin n)))) encBits) encBool := by
        realize_ppt
      have hbranch : ComputableInPolyTime
          (fun x : (ℕ × Finset (Fin n)) × List Bool =>
            (cert.machine.codec x.1.1 ∅).enc
              (ρ.onCorrupt x.1.1 i ((cert.machine.codec x.1.1 ∅).decode
                ((cert.machine.codec x.1.1 ∅).enc
                  (l.foldl (fun acc j => if j ∈ x.1.2 then ρ.onCorrupt x.1.1 j acc else acc)
                    ((cert.machine.codec x.1.1 ∅).decode x.2))))))
          (encProd (encProd encUnary (encFinite (Finset (Fin n)))) encBits) encBits :=
        hon.comp (by
          have : ComputableInPolyTime
              (fun x : (ℕ × Finset (Fin n)) × List Bool =>
                (⟨x.1.1, i, (cert.machine.codec x.1.1 ∅).enc
                  (l.foldl (fun acc j => if j ∈ x.1.2 then ρ.onCorrupt x.1.1 j acc else acc)
                    ((cert.machine.codec x.1.1 ∅).decode x.2))⟩ : AdaptiveStateArg n))
              (encProd (encProd encUnary (encFinite (Finset (Fin n)))) encBits)
              (encAdaptiveStateArg n) := by realize_ppt
          exact this)
      exact ComputableInPolyTime.ite_decide hcond hbranch ih
    refine hstep.of_enc_eq fun x => ?_
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hi : i ∈ x.1.2
    · simp only [hi, ↓reduceIte, (cert.machine.codec x.1.1 ∅).decode_enc]
    · simp only [hi, ↓reduceIte]

private theorem isPPTOn_absorbAdaptiveInit
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {encView : Viewρ ↪ List Bool} {dView : Decoder encView}
    (cert : ρ.PPTCertificate party net subParty dView) :
    IsPPTOn (encPPTParam 0) encBits fun p =>
      (routerStateCodec (cert.machine.codec p.secParam ∅) dView).enc <$>
        (do let s₀ ← (ρ.machine p.secParam).init
            return hybridRouterInit ρ p.secParam (C₀ p.secParam) s₀) := by
  have happly := computable_applyInitialCorruptions_word cert (List.finRange n)
  have hview := cert.view_poly
  let post (p : PPTParam 0) (w : List Bool) : List Bool :=
    let s₁W := (cert.machine.codec p.secParam ∅).enc
      (ρ.applyInitialCorruptions p.secParam (C₀ p.secParam)
        ((cert.machine.codec p.secParam ∅).decode w))
    packRouterWord encView s₁W (C₀ p.secParam)
      (fun i => [ρ.view p.secParam i ((cert.machine.codec p.secParam ∅).decode s₁W)])
  have hpost : ComputableInPolyTime (fun x : PPTParam 0 × List Bool => post x.1 x.2)
      (encProd (encPPTParam 0) encBits) encBits := by
    have hprep : ComputableInPolyTime
        (fun x : PPTParam 0 × List Bool => ((x.1.secParam, C₀ x.1.secParam), x.2))
        (encProd (encPPTParam 0) encBits)
        (encProd (encProd encUnary (encFinite (Finset (Fin n)))) encBits) := by realize_ppt
    have hs₁ : ComputableInPolyTime
        (fun x : PPTParam 0 × List Bool =>
          (cert.machine.codec x.1.secParam ∅).enc
            (ρ.applyInitialCorruptions x.1.secParam (C₀ x.1.secParam)
              ((cert.machine.codec x.1.secParam ∅).decode x.2)))
        (encProd (encPPTParam 0) encBits) encBits :=
      (happly.comp hprep).of_enc_eq fun _ => rfl
    have htr : ComputableInPolyTime
        (fun x : PPTParam 0 × List Bool => fun i : Fin n =>
          [ρ.view x.1.secParam i ((cert.machine.codec x.1.secParam ∅).decode
            ((cert.machine.codec x.1.secParam ∅).enc
              (ρ.applyInitialCorruptions x.1.secParam (C₀ x.1.secParam)
                ((cert.machine.codec x.1.secParam ∅).decode x.2))))])
        (encProd (encPPTParam 0) encBits) (encFinFn n (encList encView)) := by
      refine ComputableInPolyTime.finFn fun i => ?_
      have hv : ComputableInPolyTime
          (fun x : PPTParam 0 × List Bool =>
            ρ.view x.1.secParam i ((cert.machine.codec x.1.secParam ∅).decode
              ((cert.machine.codec x.1.secParam ∅).enc
                (ρ.applyInitialCorruptions x.1.secParam (C₀ x.1.secParam)
                  ((cert.machine.codec x.1.secParam ∅).decode x.2)))))
          (encProd (encPPTParam 0) encBits) encView :=
        hview.comp (by
          have : ComputableInPolyTime
              (fun x : PPTParam 0 × List Bool =>
                (⟨x.1.secParam, i, (cert.machine.codec x.1.secParam ∅).enc
                  (ρ.applyInitialCorruptions x.1.secParam (C₀ x.1.secParam)
                    ((cert.machine.codec x.1.secParam ∅).decode x.2))⟩ : AdaptiveStateArg n))
              (encProd (encPPTParam 0) encBits) (encAdaptiveStateArg n) := by realize_ppt
          exact this)
      realize_ppt
    dsimp only [post, packRouterWord]
    realize_ppt
  refine (cert.machine.init.map_with (f := post) hpost).congr fun p => ?_
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.map · _) (funext fun s₀ => ?_)
  have hcor : p.corrupted = ∅ := Subsingleton.elim _ _
  rw [hcor]
  simp only [post, (cert.machine.codec p.secParam ∅).decode_enc]
  exact packRouterWord_eq (cert.machine.codec p.secParam ∅) dView
    (hybridRouterInit ρ p.secParam (C₀ p.secParam) s₀)

private theorem computable_routerNormalize
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {encView : Viewρ ↪ List Bool} {dView : Decoder encView}
    (cert : ρ.PPTCertificate party net subParty dView) :
    ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dView).enc
          ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dView).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits := by
  have hnorm := cert.machine.normalize
  have hcor := (Decoder.finite (Finset (Fin n))).computableInPolyTime
  have htr := computable_traceWordDecode (n := n) dView
  have hinner : ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (cert.machine.codec x.1.secParam ∅).enc
          ((cert.machine.codec x.1.secParam ∅).decode (undelimit x.2)))
      (encProd (encPPTParam 0) encBits) encBits :=
    (hnorm.comp (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool => (x.1, undelimit x.2)) _ _)).of_enc_eq fun x => by
        dsimp only [Function.comp_apply]
        have hx : x.1.corrupted = ∅ := Subsingleton.elim _ _
        rw [hx]
  have hpack : ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        packRouterWord encView
          ((cert.machine.codec x.1.secParam ∅).enc
            ((cert.machine.codec x.1.secParam ∅).decode (undelimit x.2)))
          ((Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2)))
          (traceWordDecode (n := n) dView x.2))
      (encProd (encPPTParam 0) encBits) encBits := by
    unfold packRouterWord
    realize_ppt
  exact hpack.of_enc_eq fun _ => rfl

private theorem computable_routerNormalizeCall
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {encView : Viewρ ↪ List Bool} {dView : Decoder encView}
    (cert : ρ.PPTCertificate party net subParty dView) {chOut : Type} [Finite chOut] :
    ComputableInPolyTime
      (fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
        (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dView).enc
          ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dView).decode x.2.2))
      (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits) encBits :=
  (computable_routerNormalize cert).comp (by
    have : ComputableInPolyTime
        (fun x : PPTParam 0 × (chOut × List Bool) × List Bool => (x.1, x.2.2))
        (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits)
        (encProd (encPPTParam 0) encBits) := by unfold encHandlerCall; realize_ppt
    exact this)

private theorem isOraclePPTOn_absorbAdaptive_innerCall
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    {chOut : Type} [Finite chOut]
    (cE : (WordInterface.protocol party net).Channel)
    (reqMap : List Bool → List Bool) (hreq : ComputableInPolyTime reqMap encBits encBits)
    (repMap : List Bool → List Bool) (hrep : ComputableInPolyTime repMap encBits encBits) :
    let iIn := WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits) (encProd encBits encBits)
      fun x =>
        let q := (WordInterface.protocol party net).decodeQuery cE (reqMap x.2.1.2)
        let st := (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
        (fun result =>
          (repMap ((WordInterface.protocol party net).reply q result.1),
            (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc
              (ρ.recordSnapshot x.1.secParam result.2 st.corrupted st.trace))) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (liftSubParty (((ρ.machine x.1.secParam).handle q).run st.inner)) := by
  intro iIn
  let pm := liftSubPartyPortMap subParty (WordPort.adaptiveNet subParty nq dView₁)
  have hbase : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits) (encProd encBits encBits)
      fun x =>
        let q := (WordInterface.protocol party net).decodeQuery cE (reqMap x.2.1.2)
        (fun result => ((WordInterface.protocol party net).reply q result.1,
            (cert.machine.codec x.1.secParam ∅).enc result.2)) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (pm.adapt (((ρ.machine x.1.secParam).handle q).run
              ((cert.machine.codec x.1.secParam ∅).decode (undelimit x.2.2)))) := by
    have hstep := (CertifiedStep.adapt (chOut := chOut) cert.machine pm id ComputableInPolyTime.id'
      (fun _ => rfl) (fun _ => rfl) (fun p _ w => List.length_take_le p.replyBound w)
      cE reqMap hreq (g := fun p w => cert.machine.growth p (reqMap w))
      (fun _ _ => le_rfl)).ppt
    refine (hstep.preprocess
      (prepare := fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
        (x.1, (x.2.1.1, x.2.1.2), undelimit x.2.2))
      (by unfold encHandlerCall; realize_ppt)).congr fun x _ _ _ => ?_
    rw [Subsingleton.elim x.1.corrupted ∅]
  have hview := cert.view_poly
  have hcor := (Decoder.finite (Finset (Fin n))).computableInPolyTime
  have htr := computable_traceWordDecode (n := n) dViewρ
  let post (x : PPTParam 0 × (chOut × List Bool) × List Bool) (res : List Bool × List Bool) :
      List Bool × List Bool :=
    (repMap res.1,
      packRouterWord encViewρ res.2
        ((Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2)))
        (fun j => traceWordDecode (n := n) dViewρ x.2.2 j ++
          [ρ.view x.1.secParam j ((cert.machine.codec x.1.secParam ∅).decode res.2)]))
  have hpost : ComputableInPolyTime
      (fun z : (PPTParam 0 × (chOut × List Bool) × List Bool) × (List Bool × List Bool) =>
        post z.1 z.2)
      (encProd (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits) (encProd encBits encBits))
      (encProd encBits encBits) := by
    have htr' : ComputableInPolyTime
        (fun z : (PPTParam 0 × (chOut × List Bool) × List Bool) × (List Bool × List Bool) =>
          fun j : Fin n => traceWordDecode (n := n) dViewρ z.1.2.2 j ++
            [ρ.view z.1.1.secParam j ((cert.machine.codec z.1.1.secParam ∅).decode z.2.2)])
        (encProd (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits)
          (encProd encBits encBits))
        (encFinFn n (encList encViewρ)) := by
      refine ComputableInPolyTime.finFn fun j => ?_
      have harg : ComputableInPolyTime
          (fun z : (PPTParam 0 × (chOut × List Bool) × List Bool) × (List Bool × List Bool) =>
            (⟨z.1.1.secParam, j, z.2.2⟩ : AdaptiveStateArg n))
          (encProd (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits)
            (encProd encBits encBits))
          (encAdaptiveStateArg n) := by unfold encHandlerCall; realize_ppt
      have hv := hview.comp harg
      unfold encHandlerCall
      realize_ppt
    dsimp only [post, packRouterWord]
    unfold encHandlerCall
    realize_ppt
  refine (hbase.map_with (f := post) hpost).congr fun x _ _ _ => ?_
  dsimp only [pm]
  rw [adapt_liftSubPartyPortMap]
  simp only [Functor.map_map]
  refine congrArg (fun prog => ProbOracleComp.runWith _ prog _)
    (congrArg (· <$> _) (funext fun result => ?_))
  simp only [post, (cert.machine.codec x.1.secParam ∅).decode_enc,
    AdaptiveHybridProtocol.recordSnapshot]
  rfl

private theorem computable_combineHybridCorruptRep
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let outerNet := WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
    ComputableInPolyTime
      (fun p : CorruptionReport Viewρ × AdaptiveNetR SubOut NR View₁ =>
        outerNet.reply (.corrupt (combineHybridCorruptRep p.1 p.2)))
      (encProd (encCorruptionReport Viewρ encViewρ) subNet.reply) encBits := by
  intro subNet outerNet
  have hbits : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        if p.2.headD false && !p.2.tail.headD false && p.2.tail.tail.headD false then
          true :: false :: true :: delimit (delimit p.1 ++ p.2.tail.tail.tail)
        else [true, false])
      (encProd encBits encBits) encBits := by realize_ppt
  have hlift : ComputableInPolyTime
      (fun p : CorruptionReport Viewρ × AdaptiveNetR SubOut NR View₁ =>
        (encCorruptionReport Viewρ encViewρ p.1, subNet.reply p.2))
      (encProd (encCorruptionReport Viewρ encViewρ) subNet.reply) (encProd encBits encBits) :=
    (ComputableInPolyTime.id' : ComputableInPolyTime id
      (encProd (encCorruptionReport Viewρ encViewρ) subNet.reply)
      (encProd (encCorruptionReport Viewρ encViewρ) subNet.reply)).of_enc_eq fun _ => rfl
  refine (hbits.comp hlift).of_enc_eq fun ⟨outerRep, r⟩ => ?_
  cases r with
  | party _ => rfl
  | net _ => rfl
  | corrupt o =>
    cases o with
    | none => rfl
    | some repSub =>
      change (true :: false :: true ::
        delimit (delimit (encCorruptionReport Viewρ encViewρ outerRep) ++
          encCorruptionReport View₁ encView₁ repSub) ++ []) =
        true :: false :: true ::
          delimit (delimit (encCorruptionReport Viewρ encViewρ outerRep) ++
            encCorruptionReport View₁ encView₁ repSub)
      simp only [List.append_nil]

private theorem computable_routerCorruptionReport
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    ComputableInPolyTime
      (fun p : (ℕ × Fin n) × List Bool =>
        let s := (routerStateCodec (cert.machine.codec p.1.1 ∅) dViewρ).decode p.2
        ρ.corruptionReport p.1.1 p.1.2 s)
      (encProd (encProd encUnary (encFinite (Fin n))) encBits)
      (encCorruptionReport Viewρ encViewρ) := by
  have htrDec := computable_traceWordDecode (n := n) dViewρ
  have hcur : ComputableInPolyTime
      (fun p : (ℕ × Fin n) × List Bool =>
        ρ.view p.1.1 p.1.2 ((cert.machine.codec p.1.1 ∅).decode (undelimit p.2)))
      (encProd (encProd encUnary (encFinite (Fin n))) encBits) encViewρ :=
    cert.view_poly.comp (by
      have : ComputableInPolyTime
          (fun p : (ℕ × Fin n) × List Bool =>
            (⟨p.1.1, p.1.2, undelimit p.2⟩ : AdaptiveStateArg n))
          (encProd (encProd encUnary (encFinite (Fin n))) encBits) (encAdaptiveStateArg n) := by
        realize_ppt
      exact this)
  have hhist : ComputableInPolyTime
      (fun p : (ℕ × Fin n) × List Bool =>
        if ρ.memory = .nonErasing then some (traceWordDecode (n := n) dViewρ p.2 p.1.2) else none)
      (encProd (encProd encUnary (encFinite (Fin n))) encBits)
      (encSilentOption (encList encViewρ)) := by
    cases ρ.memory
    · simp only [reduceCtorEq, ↓reduceIte]; realize_ppt
    · simp only [↓reduceIte]
      have hidx : ComputableInPolyTime
          (fun p : (ℕ × Fin n) × List Bool => traceWordDecode (n := n) dViewρ p.2 p.1.2)
          (encProd (encProd encUnary (encFinite (Fin n))) encBits) (encList encViewρ) :=
        ComputableInPolyTime.finFn_apply' (by realize_ppt) (by realize_ppt)
      realize_ppt
  have hmk : ComputableInPolyTime
      (fun p : (ℕ × Fin n) × List Bool =>
        (⟨ρ.view p.1.1 p.1.2 ((cert.machine.codec p.1.1 ∅).decode (undelimit p.2)),
          if ρ.memory = .nonErasing then some (traceWordDecode (n := n) dViewρ p.2 p.1.2)
          else none⟩ : CorruptionReport Viewρ))
      (encProd (encProd encUnary (encFinite (Fin n))) encBits)
      (encCorruptionReport Viewρ encViewρ) := by realize_ppt
  exact hmk.of_enc_eq fun _ => rfl

private theorem computable_corruptHybridStateWord
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    {chOut : Type} [Finite chOut] :
    letI : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
    ComputableInPolyTime
      (fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
        let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
        let s := (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
        (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc
          (corruptHybridState ρ x.1.secParam i s))
      (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits) encBits := by
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  have hfin := (Decoder.finite (Fin n)).computableInPolyTime
  have hcorDec := (Decoder.finite (Finset (Fin n))).computableInPolyTime
  have htrDec := computable_traceWordDecode (n := n) dViewρ
  have hnorm := computable_routerNormalize cert
  have hcond : ComputableInPolyTime
      (fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
        decide ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail ∈
          (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))))
      (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits) encBool := by
    unfold encHandlerCall
    realize_ppt
  have hstay := computable_routerNormalizeCall cert (chOut := chOut)
  have honW : ComputableInPolyTime
      (fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
        (cert.machine.codec x.1.secParam ∅).enc
          (ρ.onCorrupt x.1.secParam ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail)
            ((cert.machine.codec x.1.secParam ∅).decode (undelimit x.2.2))))
      (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits) encBits :=
    cert.onCorrupt_poly.comp (by
      have : ComputableInPolyTime
          (fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
            (⟨x.1.secParam, (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail,
              undelimit x.2.2⟩ : AdaptiveStateArg n))
          (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits)
          (encAdaptiveStateArg n) := by
        unfold encHandlerCall
        realize_ppt
      exact this)
  have hins : ComputableInPolyTime
      (fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
        insert ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail)
          ((Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))))
      (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits)
      (encFinite (Finset (Fin n))) :=
    (ComputableInPolyTime.of_finite
      (encIn := encProd (encFinite (Fin n)) (encFinite (Finset (Fin n))))
      (encOut := encFinite (Finset (Fin n)))
      (fun p => insert p.1 p.2)).comp (by
        have : ComputableInPolyTime
            (fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
              ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail,
                (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))))
            (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits)
            (encProd (encFinite (Fin n)) (encFinite (Finset (Fin n)))) := by
          unfold encHandlerCall
          realize_ppt
        exact this)
  have hupd : ComputableInPolyTime
      (fun x : PPTParam 0 × (chOut × List Bool) × List Bool =>
        let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
        packRouterWord encViewρ
          ((cert.machine.codec x.1.secParam ∅).enc
            (ρ.onCorrupt x.1.secParam i
              ((cert.machine.codec x.1.secParam ∅).decode (undelimit x.2.2))))
          (insert i ((Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))))
          (traceWordDecode (n := n) dViewρ x.2.2))
      (encHandlerCall (encPPTParam 0) (encFinite chOut) encBits) encBits := by
    unfold packRouterWord encHandlerCall
    realize_ppt
  refine (ComputableInPolyTime.ite_decide hcond hstay hupd).of_enc_eq fun x => ?_
  dsimp only [corruptHybridState, routerStateCodec]
  split_ifs <;> rfl

private theorem isOraclePPTOn_subCorruptQuery
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let outerNet := WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
    let iIn := WordInterface.adaptiveExec subParty subNet
    let iOut := WordInterface.adaptiveExec party outerNet
    letI : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits
      fun x =>
        let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
        iIn.reply (.inr (.corrupt i)) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
              (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)) (.inr (.corrupt i))) := by
  intro subNet outerNet iIn iOut
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  have hfin := (Decoder.finite (Fin n)).computableInPolyTime
  refine iIn.isOraclePPTOn_lowerWith_query (by unfold encHandlerCall; realize_ppt) ?_
    (by unfold encHandlerCall; realize_ppt)
  change ComputableInPolyTime
    (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool =>
      true :: false :: encFinite (Fin n) ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail))
    (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits
  unfold encHandlerCall; realize_ppt

private theorem isOraclePPTOn_absorbAdaptive_corrupt_static
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let outerNet := WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
    let iIn := WordInterface.adaptiveExec subParty subNet
    let iOut := WordInterface.adaptiveExec party outerNet
    letI : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x =>
        let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
        let s := (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
        if i ∈ s.corrupted then
          (fun rep => (outerNet.reply (.corrupt
              (combineHybridCorruptRep (ρ.corruptionReport x.1.secParam i s) rep)),
            (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc s)) <$>
            ProbOracleComp.lowerWith iIn x.1.replyBound
              (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
                (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)) (.inr (.corrupt i)))
        else
          pure (outerNet.reply (.corrupt none),
            (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc s) := by
  intro subNet outerNet iIn iOut
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  have hfin := (Decoder.finite (Fin n)).computableInPolyTime
  have hcorDec := (Decoder.finite (Finset (Fin n))).computableInPolyTime
  have hnormCall := computable_routerNormalizeCall cert (chOut := iOut.Channel)
  have hsubRep := subNet.replyDecoder.computableInPolyTime
  have hquery := isOraclePPTOn_subCorruptQuery (party := party) (net := net)
    (subParty := subParty) (nq := nq) dViewρ dView₁
  have hcombPoly := computable_combineHybridCorruptRep (party := party) (net := net)
    (subParty := subParty) (nq := nq) dViewρ dView₁
  have hrepPoly := computable_routerCorruptionReport cert
  have hcond : ComputableInPolyTime
      (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool =>
        decide ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail ∈
          (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))))
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBool := by
    unfold encHandlerCall; realize_ppt
  have hrepArg : ComputableInPolyTime
      (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        ((z.1.1.secParam, (Decoder.finite (Fin n)).decode z.1.2.1.2.tail.tail), z.1.2.2))
      (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
      (encProd (encProd encUnary (encFinite (Fin n))) encBits) := by
    unfold encHandlerCall; realize_ppt
  have hdecArg : ComputableInPolyTime
      (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        subNet.replyDecoder.decode z.2)
      (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
      subNet.reply := by unfold encHandlerCall; realize_ppt
  have hpairOut : ComputableInPolyTime
      (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        let i := (Decoder.finite (Fin n)).decode z.1.2.1.2.tail.tail
        let s := (routerStateCodec (n := n) (cert.machine.codec z.1.1.secParam ∅) dViewρ).decode
          z.1.2.2
        (outerNet.reply (.corrupt
            (combineHybridCorruptRep (ρ.corruptionReport z.1.1.secParam i s)
              (subNet.replyDecoder.decode z.2))),
          (routerStateCodec (n := n) (cert.machine.codec z.1.1.secParam ∅) dViewρ).enc s))
      (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
      (encProd encBits encBits) :=
    (ComputableInPolyTime.pair
      (hcombPoly.comp (ComputableInPolyTime.pair (hrepPoly.comp hrepArg) hdecArg))
      (hnormCall.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl
  have htrue := hquery.map_with (f := fun x repW =>
      let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
      let s := (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
      (outerNet.reply (.corrupt
          (combineHybridCorruptRep (ρ.corruptionReport x.1.secParam i s)
            (subNet.replyDecoder.decode repW))),
        (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc s)) hpairOut
  have hfalse : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => pure (outerNet.reply (.corrupt none),
        (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc
          ((routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2)) :=
    (ComputableInPolyTime.pair
      (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 0)
        (encFinite iOut.Channel) encBits) (encOut := encBits) (outerNet.reply (.corrupt none)))
      hnormCall).isOraclePPTOn
  refine (IsOraclePPTOn.cond hcond htrue hfalse).congr fun x _ _ _ => ?_
  dsimp only [routerStateCodec]
  simp only [decide_eq_true_eq]
  split_ifs with hmem
  · simp only [Functor.map_map]
    refine congrArg (fun p => ProbOracleComp.runWith _ p _)
      (congrArg (· <$> _) (funext fun r => ?_))
    dsimp only [iIn, WordInterface.adaptiveExec, WordInterface.sum, WordInterface.net]
    rw [subNet.replyDecoder.decode_enc]
  · rfl

private theorem isOraclePPTOn_absorbAdaptive_corrupt_adaptive
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let outerNet := WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
    let iIn := WordInterface.adaptiveExec subParty subNet
    let iOut := WordInterface.adaptiveExec party outerNet
    letI : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x =>
        let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
        let s := (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
        let s' := corruptHybridState ρ x.1.secParam i s
        (fun rep => (outerNet.reply (.corrupt
            (combineHybridCorruptRep (ρ.corruptionReport x.1.secParam i s') rep)),
          (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc s')) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
              (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)) (.inr (.corrupt i))) := by
  intro subNet outerNet iIn iOut
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  have hfin := (Decoder.finite (Fin n)).computableInPolyTime
  have hsubRep := subNet.replyDecoder.computableInPolyTime
  have hquery := isOraclePPTOn_subCorruptQuery (party := party) (net := net)
    (subParty := subParty) (nq := nq) dViewρ dView₁
  have hcombPoly := computable_combineHybridCorruptRep (party := party) (net := net)
    (subParty := subParty) (nq := nq) dViewρ dView₁
  have hrepPoly := computable_routerCorruptionReport cert
  have hcorState := computable_corruptHybridStateWord cert (chOut := iOut.Channel)
  have harg : ComputableInPolyTime
      (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        ((z.1.1.secParam, (Decoder.finite (Fin n)).decode z.1.2.1.2.tail.tail),
          (routerStateCodec (n := n) (cert.machine.codec z.1.1.secParam ∅) dViewρ).enc
            (corruptHybridState ρ z.1.1.secParam
              ((Decoder.finite (Fin n)).decode z.1.2.1.2.tail.tail)
              ((routerStateCodec (n := n) (cert.machine.codec z.1.1.secParam ∅) dViewρ).decode
                z.1.2.2))))
      (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
      (encProd (encProd encUnary (encFinite (Fin n))) encBits) :=
    ComputableInPolyTime.pair
      (by
        have : ComputableInPolyTime
            (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
              (z.1.1.secParam, (Decoder.finite (Fin n)).decode z.1.2.1.2.tail.tail))
            (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
            (encProd encUnary (encFinite (Fin n))) := by unfold encHandlerCall; realize_ppt
        exact this)
      (hcorState.comp (ComputableInPolyTime.fst _ _))
  have hdec : ComputableInPolyTime
      (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        subNet.replyDecoder.decode z.2)
      (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
      subNet.reply := by unfold encHandlerCall; realize_ppt
  have hpairOut : ComputableInPolyTime
      (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        let i := (Decoder.finite (Fin n)).decode z.1.2.1.2.tail.tail
        let s := (routerStateCodec (n := n) (cert.machine.codec z.1.1.secParam ∅) dViewρ).decode
          z.1.2.2
        let s' := corruptHybridState ρ z.1.1.secParam i s
        let s'W := (routerStateCodec (n := n) (cert.machine.codec z.1.1.secParam ∅) dViewρ).enc s'
        (outerNet.reply (.corrupt
            (combineHybridCorruptRep
              (ρ.corruptionReport z.1.1.secParam i
                ((routerStateCodec (n := n) (cert.machine.codec z.1.1.secParam ∅) dViewρ).decode
                  s'W))
              (subNet.replyDecoder.decode z.2))),
          s'W))
      (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
      (encProd encBits encBits) :=
    (ComputableInPolyTime.pair
      (hcombPoly.comp (ComputableInPolyTime.pair (hrepPoly.comp harg) hdec))
      (hcorState.comp (ComputableInPolyTime.fst _ _))).of_enc_eq fun _ => rfl
  have hmap := hquery.map_with (f := fun x repW =>
      let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
      let s := (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
      let s' := corruptHybridState ρ x.1.secParam i s
      let s'W := (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc s'
      (outerNet.reply (.corrupt
          (combineHybridCorruptRep
            (ρ.corruptionReport x.1.secParam i
              ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode s'W))
            (subNet.replyDecoder.decode repW))),
        s'W)) hpairOut
  refine hmap.congr fun x _ _ _ => ?_
  simp only [Functor.map_map]
  refine congrArg (fun p => ProbOracleComp.runWith _ p _)
    (congrArg (· <$> _) (funext fun r => ?_))
  dsimp only [iIn, WordInterface.adaptiveExec, WordInterface.sum, WordInterface.net]
  rw [subNet.replyDecoder.decode_enc,
    (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode_enc]

private theorem isOraclePPTOn_absorbAdaptive_corrupt
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode)
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let outerNet := WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
    let iIn := WordInterface.adaptiveExec subParty subNet
    let iOut := WordInterface.adaptiveExec party outerNet
    letI : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x =>
        let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
        let s := (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
        match mode with
        | .static =>
          if i ∈ s.corrupted then
            (fun rep => (outerNet.reply (.corrupt
                (combineHybridCorruptRep (ρ.corruptionReport x.1.secParam i s) rep)),
              (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc s)) <$>
              ProbOracleComp.lowerWith iIn x.1.replyBound
                (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
                  (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)) (.inr (.corrupt i)))
          else
            pure (outerNet.reply (.corrupt none),
              (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc s)
        | .adaptive =>
          let s' := corruptHybridState ρ x.1.secParam i s
          (fun rep => (outerNet.reply (.corrupt
              (combineHybridCorruptRep (ρ.corruptionReport x.1.secParam i s') rep)),
            (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc s')) <$>
            ProbOracleComp.lowerWith iIn x.1.replyBound
              (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
                (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)) (.inr (.corrupt i))) := by
  cases mode with
  | static => exact isOraclePPTOn_absorbAdaptive_corrupt_static dView₁ cert
  | adaptive => exact isOraclePPTOn_absorbAdaptive_corrupt_adaptive dView₁ cert

private theorem isOraclePPTOn_absorbAdaptive_subNetForward
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let outerNet := WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
    let iIn := WordInterface.adaptiveExec subParty subNet
    let iOut := WordInterface.adaptiveExec party outerNet
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x =>
        let q := (WordPort.sum subParty nq).queryDecoder.decode x.2.1.2.tail.tail.tail
        let s := (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
        (fun r => (outerNet.reply (.net (.inr (AdaptiveNetR.toRoutedNetR r))),
            (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc s)) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
              (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁))
              (.inr (routedToAdaptiveNetQ q))) := by
  intro subNet outerNet iIn iOut
  have hnormCall := computable_routerNormalizeCall cert (chOut := iOut.Channel)
  have hqDec := (WordPort.sum subParty nq).queryDecoder.computableInPolyTime
  have hsubRep := subNet.replyDecoder.computableInPolyTime
  have hreq : ComputableInPolyTime
      (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool =>
        subNet.query (routedToAdaptiveNetQ
          ((WordPort.sum subParty nq).queryDecoder.decode x.2.1.2.tail.tail.tail)))
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits := by
    have hmap : ComputableInPolyTime
        (fun q : (Fin n × SubIn) ⊕ NQ => subNet.query (routedToAdaptiveNetQ q))
        (WordPort.sum subParty nq).query encBits :=
      (by realize_ppt : ComputableInPolyTime
        (fun q : (Fin n × SubIn) ⊕ NQ =>
          Sum.elim (fun p => false :: subParty.query p) (fun r => true :: true :: nq.query r) q)
        (encSum subParty.query nq.query) encBits).of_enc_eq fun q => by cases q <;> rfl
    exact hmap.comp (by
      have : ComputableInPolyTime (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool =>
          (WordPort.sum subParty nq).queryDecoder.decode x.2.1.2.tail.tail.tail)
          (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits)
          (WordPort.sum subParty nq).query := by unfold encHandlerCall; realize_ppt
      exact this)
  have hquery : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits
      fun x =>
        let q := (WordPort.sum subParty nq).queryDecoder.decode x.2.1.2.tail.tail.tail
        iIn.reply (.inr (routedToAdaptiveNetQ q)) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
              (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁))
              (.inr (routedToAdaptiveNetQ q))) :=
    iIn.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 0)
        (encFinite iOut.Channel) encBits) (encOut := encFinite iIn.Channel) (.inr ()))
      hreq (by unfold encHandlerCall; realize_ppt)
  have hrepMap : ComputableInPolyTime
      (fun r : AdaptiveNetR SubOut NR View₁ =>
        outerNet.reply (.net (.inr (AdaptiveNetR.toRoutedNetR r))))
      subNet.reply encBits := by
    have hbits : ComputableInPolyTime
        (fun w : List Bool =>
          if !w.headD false then true :: true :: true :: false :: w.tail
          else if !w.tail.headD false then true :: true :: true :: false :: subParty.reply none
          else true :: true :: true :: true :: w.tail.tail)
        encBits encBits := by realize_ppt
    have hlift : ComputableInPolyTime (fun r : AdaptiveNetR SubOut NR View₁ => subNet.reply r)
        subNet.reply encBits :=
      (ComputableInPolyTime.id' : ComputableInPolyTime id subNet.reply subNet.reply).of_enc_eq
        fun _ => rfl
    exact (hbits.comp hlift).of_enc_eq fun r => by
      dsimp only [Function.comp_apply]
      cases r <;> rfl
  have hdecArg : ComputableInPolyTime
      (fun z : (PPTParam 0 × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        subNet.replyDecoder.decode z.2)
      (encProd (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits)
      subNet.reply := by unfold encHandlerCall; realize_ppt
  refine (hquery.map_with (f := fun x repW =>
      (outerNet.reply (.net (.inr (AdaptiveNetR.toRoutedNetR (subNet.replyDecoder.decode repW)))),
        (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc
          ((routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2)))
    (ComputableInPolyTime.pair (hrepMap.comp hdecArg)
      (hnormCall.comp (ComputableInPolyTime.fst _ _)))).congr fun x _ _ _ => ?_
  simp only [Functor.map_map]
  refine congrArg (fun p => ProbOracleComp.runWith _ p _)
    (congrArg (· <$> _) (funext fun r => ?_))
  dsimp only [iIn, WordInterface.adaptiveExec, WordInterface.sum, WordInterface.net]
  rw [subNet.replyDecoder.decode_enc]

private theorem handle_absorbAdaptiveMachine_net
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let outerNet := WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
    let iIn := WordInterface.adaptiveExec subParty subNet
    let iOut := WordInterface.adaptiveExec party outerNet
    let codec : StateCodec (n := 0) (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ) :=
      fun κ _ => routerStateCodec (cert.machine.codec κ ∅) dViewρ
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ) iIn iOut codec
        x.1 (.inr (), x.2.1.2) x.2.2 := by
  intro subNet outerNet iIn iOut codec
  have hnormCall := computable_routerNormalizeCall cert (chOut := iOut.Channel)
  have hcorDec := (Decoder.finite (Finset (Fin n))).computableInPolyTime
  have hhead : ComputableInPolyTime
      (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool => x.2.1.2.headD false)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBool := by
    unfold encHandlerCall
    realize_ppt
  have hhead2 : ComputableInPolyTime
      (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool => x.2.1.2.tail.headD false)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBool := by
    unfold encHandlerCall
    realize_ppt
  have hhead3 : ComputableInPolyTime
      (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool =>
        x.2.1.2.tail.tail.headD false)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBool := by
    unfold encHandlerCall
    realize_ppt
  have hmemCond : ComputableInPolyTime
      (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool =>
        decide ((party.queryDecoder.decode x.2.1.2.tail).1 ∈
          (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))))
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBool := by
    unfold encHandlerCall
    realize_ppt
  have hPartyNone : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => pure (outerNet.reply (.party none),
        (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc
          ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2)) :=
    (ComputableInPolyTime.pair
      (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 0)
        (encFinite iOut.Channel) encBits) (encOut := encBits) (outerNet.reply (.party none)))
      hnormCall).isOraclePPTOn
  have hPartyBranch := IsOraclePPTOn.cond hmemCond
    (isOraclePPTOn_absorbAdaptive_innerCall (nq := nq) dView₁ cert (chOut := iOut.Channel)
      (.inl ()) List.tail ComputableInPolyTime.bitsTail (fun u => false :: u) (by realize_ppt))
    hPartyNone
  have hOuterNetBranch := isOraclePPTOn_absorbAdaptive_innerCall (nq := nq) dView₁ cert
    (chOut := iOut.Channel) (.inr ()) (fun w => w.tail.tail.tail) (by realize_ppt)
    (fun u => true :: true :: false :: u) (by realize_ppt)
  have hNetBranch := IsOraclePPTOn.cond hhead3
    (isOraclePPTOn_absorbAdaptive_subNetForward dView₁ cert) hOuterNetBranch
  have hInrBranch := IsOraclePPTOn.cond hhead2 hNetBranch
    (isOraclePPTOn_absorbAdaptive_corrupt mode dView₁ cert)
  refine (IsOraclePPTOn.cond hhead hInrBranch hPartyBranch).congr fun x _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  have hq : iOut.decodeQuery (.inr ()) x.2.1.2 =
      .inr (if x.2.1.2.headD false then
        if x.2.1.2.tail.headD false then
          if x.2.1.2.tail.tail.headD false then
            .net (.inr ((WordPort.sum subParty nq).queryDecoder.decode x.2.1.2.tail.tail.tail))
          else .net (.inl (net.queryDecoder.decode x.2.1.2.tail.tail.tail))
        else .corrupt ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail)
      else .party (party.queryDecoder.decode x.2.1.2.tail).1
        (party.queryDecoder.decode x.2.1.2.tail).2) := by
    dsimp only [iOut, outerNet, WordInterface.adaptiveExec, WordInterface.sum, WordInterface.net,
      WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder, WordPort.sum, Decoder.mapEquiv,
      Decoder.map, Decoder.sum, Equiv.coe_fn_symm_mk]
    cases x.2.1.2.headD false
    · rfl
    · cases x.2.1.2.tail.headD false
      · rfl
      · cases x.2.1.2.tail.tail.headD false <;> rfl
  have hcor : ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅)
      dViewρ).decode x.2.2).corrupted =
      (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2)) := rfl
  dsimp only [wordHandle, codec]
  rw [hq]
  cases hw1 : x.2.1.2.headD false
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    dsimp only [absorbAdaptiveMachine, StateT.run]
    rw [hcor]
    simp only [decide_eq_true_eq]
    by_cases hmem : (party.queryDecoder.decode x.2.1.2.tail).1 ∈
        (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))
    · simp only [hmem, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        bind_pure_comp, Functor.map_map]
      rfl
    · simp only [hmem, ↓reduceIte, ProbOracleComp.lowerWith_pure, map_pure]
      rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    cases hw2 : x.2.1.2.tail.headD false
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      dsimp only [absorbAdaptiveMachine, StateT.run]
      cases mode
      · rw [hcor]
        by_cases hmem : (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail ∈
            (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))
        · simp only [hmem, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
            bind_pure_comp, Functor.map_map]
          rfl
        · simp only [hmem, ↓reduceIte, ProbOracleComp.lowerWith_pure, map_pure]
          rfl
      · simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, bind_pure_comp,
          Functor.map_map]
        rfl
    · rw [ite_eq_left rfl, ite_eq_left rfl]
      cases hw3 : x.2.1.2.tail.tail.headD false
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
        dsimp only [absorbAdaptiveMachine, StateT.run]
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, bind_pure_comp,
          Functor.map_map]
        rfl
      · rw [ite_eq_left rfl, ite_eq_left rfl]
        dsimp only [absorbAdaptiveMachine, StateT.run, StateT.lift]
        simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, bind_pure_comp,
          Functor.map_map]
        rfl

private theorem handle_absorbAdaptiveMachine_channel
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (ch : (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq))
      (adaptiveHybridViewDecoder dViewρ dView₁))).Channel) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let outerNet := WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
    let iIn := WordInterface.adaptiveExec subParty subNet
    let iOut := WordInterface.adaptiveExec party outerNet
    let codec : StateCodec (n := 0) (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ) :=
      fun κ _ => routerStateCodec (cert.machine.codec κ ∅) dViewρ
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
      fun x => wordHandle (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ) iIn iOut codec
        x.1 (ch, x.2.1.2) x.2.2 := by
  intro subNet outerNet iIn iOut codec
  have hnormCall := computable_routerNormalizeCall cert (chOut := iOut.Channel)
  have hcorDec := (Decoder.finite (Finset (Fin n))).computableInPolyTime
  rcases ch with (_ | _) | ⟨⟨⟩⟩
  · have hmemCond : ComputableInPolyTime
        (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool =>
          decide ((party.queryDecoder.decode x.2.1.2).1 ∈
            (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))))
        (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBool := by
      unfold encHandlerCall; realize_ppt
    have hpure : IsOraclePPTOn (Operation := iIn.Channel)
        (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
        fun x => pure (party.reply none,
          (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc
            ((routerStateCodec (n := n)
              (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2)) :=
      (ComputableInPolyTime.pair
        (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam 0)
          (encFinite iOut.Channel) encBits) (encOut := encBits) (party.reply none))
        hnormCall).isOraclePPTOn
    have hhon := isOraclePPTOn_absorbAdaptive_innerCall (nq := nq) dView₁ cert
      (chOut := iOut.Channel) (.inl ()) id ComputableInPolyTime.id' id ComputableInPolyTime.id'
    refine (IsOraclePPTOn.cond hmemCond hpure hhon).congr fun x _ _ _ => ?_
    dsimp only [wordHandle, iOut, WordInterface.adaptiveExec, WordInterface.adaptiveParty,
      WordInterface.sum, absorbAdaptiveMachine, codec, StateT.run, routerStateCodec]
    simp only [decide_eq_true_eq]
    by_cases hmem : (party.queryDecoder.decode x.2.1.2).1 ∈
        (Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))
    · simp only [hmem, ↓reduceIte, ProbOracleComp.lowerWith_pure, map_pure]; rfl
    · simp only [hmem, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        bind_pure_comp, Functor.map_map, id_eq]; rfl
  · have hcorW : ComputableInPolyTime
        (fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool =>
          encFinite (Finset (Fin n))
            ((Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))))
        (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) encBits := by
      unfold encHandlerCall; realize_ppt
    have hstat : IsOraclePPTOn (Operation := iIn.Channel)
        (encHandlerCall (encPPTParam 0) (encFinite iOut.Channel) encBits) (encProd encBits encBits)
        fun x => pure
          (encFinite (Finset (Fin n))
              ((Decoder.finite (Finset (Fin n))).decode (undelimit (dropDelimited x.2.2))),
            (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc
              ((routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2)) :=
      (ComputableInPolyTime.pair hcorW hnormCall).isOraclePPTOn
    exact hstat.congr fun x _ _ _ => by
      simp only [wordHandle, iOut, WordInterface.adaptiveExec, WordInterface.adaptiveParty,
        WordInterface.sum, absorbAdaptiveMachine, codec, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure, map_pure]
      rfl
  · exact handle_absorbAdaptiveMachine_net mode C₀ dView₁ hparty cert

private theorem preserve_absorbAdaptive_innerStep
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (p : PPTParam 0) (s : AdaptiveRouterState (ρ.machine p.secParam).State Viewρ n)
    (cE : (WordInterface.protocol party net).Channel) (w : List Bool)
    {x : (WordInterface.protocol party net).decodeQuery cE w |>
      fun q => protocolSpec n In Out NetQ NetR q × (ρ.machine p.secParam).State}
    (hx : x ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)) p.replyBound
      (liftSubParty (((ρ.machine p.secParam).handle
        ((WordInterface.protocol party net).decodeQuery cE w)).run s.inner)))) :
    ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc
      (ρ.recordSnapshot p.secParam x.2 s.corrupted s.trace)).length ≤
      ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc s).length +
        (2 * cert.machine.growth p w + n * (4 * cert.viewBound p.secParam + 2)) := by
  rw [support_lowerWith_liftSubParty] at hx
  have hcor : p.corrupted = ∅ := Subsingleton.elim _ _
  have hmem : ((WordInterface.protocol party net).reply
      ((WordInterface.protocol party net).decodeQuery cE w) x.1,
      (cert.machine.codec p.secParam p.corrupted).enc x.2) ∈
      OracleComp.support (wordHandle (fun κ _ => ρ.machine κ) (WordInterface.net subParty)
        (WordInterface.protocol party net) cert.machine.codec p (cE, w)
        ((cert.machine.codec p.secParam p.corrupted).enc s.inner)) := by
    rw [wordHandle, (cert.machine.codec p.secParam p.corrupted).decode_enc,
      OracleComp.mem_supportWith_map_iff]
    exact ⟨x, hx, rfl⟩
  have h1 := cert.machine.preserve p (cE, w) s.inner _ hmem
  rw [hcor] at h1
  exact length_routerStateCodec_recordSnapshot_le (cert.machine.codec p.secParam ∅) dViewρ
    s x.2 (fun j => ρ.view p.secParam j x.2) h1 (fun j => cert.view_le p.secParam j x.2)

private theorem preserve_absorbAdaptive_net
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (p : PPTParam 0) (w : List Bool)
    (s : AdaptiveRouterState (ρ.machine p.secParam).State Viewρ n)
    {out : AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)}
    {st' : AdaptiveRouterState (ρ.machine p.secParam).State Viewρ n}
    (hst' : (out, st') ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)) p.replyBound
      (((absorbAdaptiveMachine mode (C₀ p.secParam) ρ p.secParam).handle (.inr
        ((WordPort.adaptiveNet party (WordPort.sum net (WordPort.sum subParty nq))
          (adaptiveHybridViewDecoder dViewρ dView₁)).queryDecoder.decode w))).run s))) :
    ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc st').length ≤
      ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc s).length +
        (2 * (cert.machine.growth p w + cert.machine.growth p w.tail +
          cert.machine.growth p w.tail.tail.tail + cert.corruptGrowth p.secParam) +
          n * (4 * cert.viewBound p.secParam + 2) + 2 * Nat.card (Finset (Fin n))) := by
  let qdec := (WordPort.adaptiveNet party (WordPort.sum net (WordPort.sum subParty nq))
    (adaptiveHybridViewDecoder dViewρ dView₁)).queryDecoder.decode w
  change (out, st') ∈ OracleComp.support (ProbOracleComp.lowerWith
    (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)) p.replyBound
    (((absorbAdaptiveMachine mode (C₀ p.secParam) ρ p.secParam).handle (.inr qdec)).run s)) at hst'
  cases hq : qdec with
  | party i ix =>
    have hw : (i, ix) = party.queryDecoder.decode w.tail := by
      have : qdec = _ := hq
      dsimp only [qdec, WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder,
        Decoder.mapEquiv, Decoder.map, Decoder.sum] at this
      cases hw1 : w.headD false <;> simp only [hw1, Bool.false_eq_true, ↓reduceIte] at this
      · cases this; rfl
      · cases hw2 : w.tail.headD false <;> simp only [hw2, Bool.false_eq_true, ↓reduceIte] at this
        · cases this
        · cases this
    rw [hq] at hst'
    dsimp only [absorbAdaptiveMachine, StateT.run] at hst'
    split_ifs at hst' with hmem
    · supp_cases hst' [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨x, hx, hEq⟩
      obtain ⟨_, rfl⟩ := hEq
      rw [hw] at hx
      exact (preserve_absorbAdaptive_innerStep dView₁ cert p s (.inl ()) w.tail hx).trans (by omega)
    · rw [ProbOracleComp.lowerWith_pure] at hst'
      obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hst')
      exact Nat.le_add_right _ _
  | corrupt i =>
    rw [hq] at hst'
    dsimp only [absorbAdaptiveMachine, StateT.run] at hst'
    cases mode with
    | static =>
      split_ifs at hst' with hmem
      · supp_cases hst' [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
          ⟨_, _, hEq⟩
        obtain ⟨_, rfl⟩ := hEq; exact Nat.le_add_right _ _
      · rw [ProbOracleComp.lowerWith_pure] at hst'
        obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hst')
        exact Nat.le_add_right _ _
    | adaptive =>
      supp_cases hst' [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨_, _, hEq⟩
      obtain ⟨_, rfl⟩ := hEq
      dsimp only [corruptHybridState]; split_ifs with hmem
      · exact Nat.le_add_right _ _
      · exact (length_routerStateCodec_corrupt_le (cert.machine.codec p.secParam ∅) dViewρ
          s _ (insert _ s.corrupted) (cert.corrupt_le p.secParam _ s.inner)).trans (by omega)
  | net qn =>
    cases qn with
    | inl qOuter =>
      have hw : qOuter = net.queryDecoder.decode w.tail.tail.tail := by
        have : qdec = _ := hq
        dsimp only [qdec, WordPort.adaptiveNet, WordPort.ofEquiv, WordPort.ofDecoder, WordPort.sum,
          Decoder.mapEquiv, Decoder.map, Decoder.sum] at this
        cases hw1 : w.headD false <;> simp only [hw1, Bool.false_eq_true, ↓reduceIte] at this
        · cases this
        · cases hw2 : w.tail.headD false <;> simp only [hw2, Bool.false_eq_true, ↓reduceIte] at this
          · cases this
          · cases hw3 : w.tail.tail.headD false <;>
              simp only [hw3, Bool.false_eq_true, ↓reduceIte] at this
            · cases this; rfl
            · cases this
      rw [hq] at hst'
      dsimp only [absorbAdaptiveMachine, StateT.run] at hst'
      supp_cases hst' [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨x, hx, hEq⟩
      obtain ⟨_, rfl⟩ := hEq
      rw [hw] at hx
      exact (preserve_absorbAdaptive_innerStep dView₁ cert p s (.inr ())
        w.tail.tail.tail hx).trans (by omega)
    | inr qSub =>
      rw [hq] at hst'
      dsimp only [absorbAdaptiveMachine, StateT.run, StateT.lift] at hst'
      supp_cases hst' [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨_, _, hEq⟩
      obtain ⟨_, rfl⟩ := hEq
      exact Nat.le_add_right _ _

private theorem preserve_absorbAdaptiveMachine
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (p : PPTParam 0)
    (req : (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq))
      (adaptiveHybridViewDecoder dViewρ dView₁))).Channel × List Bool)
    (s : AdaptiveRouterState (ρ.machine p.secParam).State Viewρ n)
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁))
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
        (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)))
      (fun κ _ => routerStateCodec (cert.machine.codec κ ∅) dViewρ)
      p req ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc s))) :
    res.2.length ≤ ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc s).length +
      (2 * (cert.machine.growth p req.2 + cert.machine.growth p req.2.tail +
        cert.machine.growth p req.2.tail.tail.tail + cert.corruptGrowth p.secParam) +
        n * (4 * cert.viewBound p.secParam + 2) + 2 * Nat.card (Finset (Fin n))) := by
  dsimp only [wordHandle] at hres
  rw [(routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).decode_enc] at hres
  obtain ⟨⟨_, st'⟩, hst', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  rcases req with ⟨(_ | _) | ⟨⟨⟩⟩, w⟩
  · dsimp only [WordInterface.adaptiveExec, WordInterface.adaptiveParty, WordInterface.sum,
      absorbAdaptiveMachine, StateT.run] at hst'
    split_ifs at hst' with hmem
    · rw [ProbOracleComp.lowerWith_pure] at hst'
      obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hst')
      exact Nat.le_add_right _ _
    · supp_cases hst' [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨x, hx, hEq⟩
      obtain ⟨_, rfl⟩ := Prod.mk.inj hEq
      have hstep := preserve_absorbAdaptive_innerStep dView₁ cert p s (.inl ()) w hx
      dsimp only
      omega
  · dsimp only [WordInterface.adaptiveExec, WordInterface.adaptiveParty, WordInterface.sum,
      absorbAdaptiveMachine, StateT.run] at hst'
    rw [ProbOracleComp.lowerWith_pure] at hst'
    obtain ⟨_, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hst')
    exact Nat.le_add_right _ _
  · exact preserve_absorbAdaptive_net mode C₀ dView₁ cert p w s hst'

private theorem absorbAdaptiveMachine_isPPT
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty dViewρ) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => UC.absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁))
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
        (WordPort.sum net (WordPort.sum subParty nq))
        (adaptiveHybridViewDecoder dViewρ dView₁))) := by
  obtain ⟨cert⟩ := hρ
  let outerNet := WordPort.adaptiveNet party
    (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
  let iOut := WordInterface.adaptiveExec party outerNet
  have hgp : Turing.MultiTapeTM.PolyBounded
      (fun pair : PPTParam 0 × List Bool => (encProd (encPPTParam 0) encBits pair).length)
      (fun pair =>
        2 * (cert.machine.growth pair.1 pair.2 + cert.machine.growth pair.1 pair.2.tail +
          cert.machine.growth pair.1 pair.2.tail.tail.tail + cert.corruptGrowth pair.1.secParam) +
        n * (4 * cert.viewBound pair.1.secParam + 2) + 2 * Nat.card (Finset (Fin n))) := by
    have hsec : ComputableInPolyTime (fun pair : PPTParam 0 × List Bool => pair.1.secParam)
        (encProd (encPPTParam 0) encBits) encUnary := by realize_ppt
    have hviewB := cert.viewBound_poly.comp hsec.polyBounded_length
    have hcorG := cert.corruptGrowth_poly.comp hsec.polyBounded_length
    growth_poly [cert.machine.growth_poly, hviewB, hcorG, List.length_tail]
  refine ⟨{
    codec := fun κ _ => routerStateCodec (cert.machine.codec κ ∅) dViewρ
    init := isPPTOn_absorbAdaptiveInit hC₀ cert
    normalize := computable_routerNormalize cert
    growth := fun p w =>
      2 * (cert.machine.growth p w + cert.machine.growth p w.tail +
        cert.machine.growth p w.tail.tail.tail + cert.corruptGrowth p.secParam) +
      n * (4 * cert.viewBound p.secParam + 2) + 2 * Nat.card (Finset (Fin n))
    growth_poly := hgp
    handle := IsOraclePPTOn.finite_cases
      (Operation := (WordInterface.adaptiveExec subParty
        (WordPort.adaptiveNet subParty nq dView₁)).Channel)
      (tagEncoding := encFinite iOut.Channel)
      (tag := fun x : PPTParam 0 × (iOut.Channel × List Bool) × List Bool => x.2.1.1)
      (branch := fun ch x => wordHandle (fun κ _ => UC.absorbAdaptiveMachine mode (C₀ κ) ρ κ)
        (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)) iOut
        (fun κ _ => routerStateCodec (cert.machine.codec κ ∅) dViewρ) x.1 (ch, x.2.1.2) x.2.2)
      (by unfold encHandlerCall; realize_ppt)
      (handle_absorbAdaptiveMachine_channel mode C₀ dView₁ hparty cert)
    preserve := preserve_absorbAdaptiveMachine mode C₀ dView₁ cert }⟩

private theorem length_outerNet_subNetReply_le
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (r : AdaptiveNetR SubOut NR View₁) {B : ℕ}
    (hr : ((WordPort.adaptiveNet subParty nq dView₁).reply r).length ≤ B) :
    ((WordPort.adaptiveNet party (WordPort.sum net (WordPort.sum subParty nq))
      (adaptiveHybridViewDecoder dViewρ dView₁)).reply
        (.net (.inr (AdaptiveNetR.toRoutedNetR r)))).length ≤
      B + (subParty.reply none).length + 4 := by
  cases r with
  | party out =>
    change (true :: true :: true :: false :: subParty.reply out).length ≤ _
    change (false :: subParty.reply out).length ≤ B at hr
    simp only [List.length_cons] at hr ⊢; omega
  | corrupt _ =>
    change (true :: true :: true :: false :: subParty.reply none).length ≤ _
    simp only [List.length_cons]; omega
  | net nr =>
    change (true :: true :: true :: true :: nq.reply nr).length ≤ _
    change (true :: true :: nq.reply nr).length ≤ B at hr
    simp only [List.length_cons] at hr ⊢; omega

private theorem length_outerNet_combineCorrupt_le
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    {encViewρ : Viewρ ↪ List Bool} (dViewρ : Decoder encViewρ)
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (herasing : ρ.memory = .erasing) (κ : ℕ) (i : Fin n)
    (s' : AdaptiveRouterState (ρ.machine κ).State Viewρ n)
    (rep : AdaptiveNetR SubOut NR View₁) {B vB : ℕ}
    (hrep : ((WordPort.adaptiveNet subParty nq dView₁).reply rep).length ≤ B)
    (hvL : (encViewρ (ρ.view κ i s'.inner)).length ≤ vB) :
    ((WordPort.adaptiveNet party (WordPort.sum net (WordPort.sum subParty nq))
      (adaptiveHybridViewDecoder dViewρ dView₁)).reply
        (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep))).length ≤
      4 * B + 8 * vB +
        ((WordPort.adaptiveNet party (WordPort.sum net (WordPort.sum subParty nq))
          (adaptiveHybridViewDecoder dViewρ dView₁)).reply (.corrupt none)).length + 16 := by
  cases rep with
  | party _ | net _ => dsimp only [combineHybridCorruptRep]; omega
  | corrupt o =>
    cases o with
    | none => dsimp only [combineHybridCorruptRep]; omega
    | some repSub =>
      dsimp only [combineHybridCorruptRep, AdaptiveHybridProtocol.corruptionReport]
      have hmem : (ρ.memory = .nonErasing) ↔ False := by simp [herasing]
      have hsubL : (encCorruptionReport View₁ encView₁ repSub).length ≤ B := by
        change (true :: false :: true :: encCorruptionReport View₁ encView₁ repSub).length ≤ B
          at hrep
        simp only [List.length_cons] at hrep; omega
      change (true :: false :: true :: encProd
        (encProd (encProd encViewρ (encSilentOption (encList encViewρ)))
          (encCorruptionReport View₁ encView₁))
        (encSilentOption (encList (encAdaptiveHybridView Viewρ View₁ encViewρ encView₁)))
        ((⟨ρ.view κ i s'.inner,
            if ρ.memory = .nonErasing then some (s'.trace i) else none⟩, repSub), none)).length ≤ _
      simp only [hmem, ↓reduceIte, List.length_cons, length_encProd, encSilentOption_none,
        List.length_nil]
      omega

private theorem absorbAdaptiveMachine_isReplyBounded_of_erasing
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (herasing : ρ.memory = .erasing)
    (hρR : Machine.IsReplyBounded (n := 0) (fun κ _ => ρ.machine κ)
      (WordInterface.net subParty) (WordInterface.protocol party net))
    {viewBound : ℕ → ℕ} (hviewPoly : PolyBounded (fun κ => (encUnary κ).length) viewBound)
    (hviewLe : ∀ κ i s, (encViewρ (ρ.view κ i s)).length ≤ viewBound κ) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => UC.absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁))
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
        (WordPort.sum net (WordPort.sum subParty nq))
        (adaptiveHybridViewDecoder dViewρ dView₁))) := by
  let subNet := WordPort.adaptiveNet subParty nq dView₁
  let outerNet := WordPort.adaptiveNet party
    (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)
  let iIn := WordInterface.adaptiveExec subParty subNet
  obtain ⟨bM, hbM, hleM⟩ := hρR
  obtain ⟨bIn, hbIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := 0)
  have hsec : ComputableInPolyTime (fun p : PPTParam 0 => p.secParam) (encPPTParam 0) encUnary := by
    realize_ppt
  have hviewP := hviewPoly.comp hsec.polyBounded_length
  let c0 := (party.reply none).length + (outerNet.reply (.party none)).length +
    (outerNet.reply (.corrupt none)).length + (subParty.reply none).length +
    Nat.card (Finset (Fin n)) + 16
  refine ⟨fun p => bM p + 4 * bIn p + 8 * viewBound p.secParam + c0,
    by growth_poly [hbM, hbIn, hviewP], fun p q s ⟨rx, sx⟩ hx => ?_⟩
  dsimp only [c0, absorbAdaptiveMachine] at s hx ⊢
  rcases q with (⟨i, ix⟩ | _) | (⟨i, ix⟩ | i | (qOuter | qSub))
  · dsimp only [StateT.run] at hx
    split_ifs at hx with hmem
    · rw [ProbOracleComp.lowerWith_pure] at hx
      obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
      change (party.reply none).length ≤ _
      omega
    · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨y, hy, hEq⟩
      obtain ⟨rfl, _⟩ := hEq
      change y ∈ OracleComp.support _ at hy
      rw [support_lowerWith_liftSubParty] at hy
      exact (hleM p (.inl (i, ix)) s.inner y hy).trans (by omega)
  · dsimp only [StateT.run] at hx
    rw [ProbOracleComp.lowerWith_pure] at hx
    obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
    have hlt := length_encFinite_lt s.corrupted
    change (encFinite (Finset (Fin n)) s.corrupted).length ≤ _
    omega
  · dsimp only [StateT.run] at hx
    split_ifs at hx with hmem
    · supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨y, hy, hEq⟩
      obtain ⟨rfl, _⟩ := hEq
      change y ∈ OracleComp.support _ at hy
      rw [support_lowerWith_liftSubParty] at hy
      have h1 := hleM p (.inl (i, ix)) s.inner y hy
      change (party.reply y.1).length ≤ bM p at h1
      change (false :: party.reply y.1).length ≤ _
      simp only [List.length_cons]
      omega
    · rw [ProbOracleComp.lowerWith_pure] at hx
      obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
      change (outerNet.reply (.party none)).length ≤ _
      omega
  · dsimp only [StateT.run] at hx
    have hcorStep (s' : AdaptiveRouterState (ρ.machine p.secParam).State Viewρ n)
        (hx' : (rx, sx) ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound (do
          let rep ← ProbOracleComp.query
            (spec := adaptiveExecSpec n SubIn SubOut
              (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁))
            (Sum.inr (AdaptiveNetQ.corrupt i))
          pure (AdaptiveNetR.corrupt (combineHybridCorruptRep
            (ρ.corruptionReport p.secParam i s') rep), s')))) :
        (outerNet.reply rx).length ≤ bM p + 4 * bIn p + 8 * viewBound p.secParam + c0 := by
      supp_cases hx' [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with
        ⟨rep, hrep, hEq⟩
      obtain ⟨rfl, _⟩ := hEq
      supp_cases hrep [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery] with ⟨_, ⟨w, -, rfl⟩, rfl⟩
      have h1 := length_outerNet_combineCorrupt_le party net subParty nq dViewρ dView₁ herasing
        p.secParam i s' _ (hleIn p (.inr (.corrupt i)) w) (hviewLe p.secParam i s'.inner)
      dsimp only [c0, outerNet, iIn, subNet] at *
      omega
    cases mode with
    | static =>
      split_ifs at hx with hmem
      · exact hcorStep s hx
      · rw [ProbOracleComp.lowerWith_pure] at hx
        obtain ⟨rfl, _⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hx)
        change (outerNet.reply (.corrupt none)).length ≤ _
        omega
    | adaptive => exact hcorStep (corruptHybridState ρ p.secParam i s) hx
  · dsimp only [StateT.run] at hx
    supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨y, hy, hEq⟩
    obtain ⟨rfl, _⟩ := hEq
    change y ∈ OracleComp.support _ at hy
    rw [support_lowerWith_liftSubParty] at hy
    have h1 := hleM p (.inr qOuter) s.inner y hy
    change (net.reply y.1).length ≤ bM p at h1
    change (true :: true :: false :: net.reply y.1).length ≤ _
    simp only [List.length_cons]
    omega
  · dsimp only [StateT.run, StateT.lift] at hx
    rw [bind_map_left, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query] at hx
    simp only [ProbOracleComp.simulate_pure] at hx
    supp_cases hx [WordInterface.lowerQuery] with ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, hEq⟩
    obtain ⟨rfl, _⟩ := hEq
    have h1 := length_outerNet_subNetReply_le party net subParty nq dViewρ dView₁ _
      (hleIn p (.inr (routedToAdaptiveNetQ qSub)) w)
    change (outerNet.reply _).length ≤ _
    dsimp only [outerNet, iIn, subNet] at *
    omega

/-- Library infrastructure (no cited result), toward #5293 and #6043: absorbing a strict-PPT
adaptive hybrid protocol into a strict-PPT adaptive environment (`absorbAdaptiveHybrid`) preserves
`AdaptiveEnvironment.IsPPT` under a caller-specific reachable reply cap. -/
theorem AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_reachable
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)))
    (hρ : ρ.IsPPT party net subParty dViewρ)
    (hcap : Computational.ReplyCapOn (n := 0)
      (fun κ _ => UC.absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁))
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
        (WordPort.sum net (WordPort.sum subParty nq))
        (adaptiveHybridViewDecoder dViewρ dView₁))) ∅ Z) :
    (absorbAdaptiveHybrid mode C₀ ρ Z).IsPPT subParty (WordPort.adaptiveNet subParty nq dView₁) :=
  let ⟨cap, hcapPoly, hreach⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ
    (absorbAdaptiveMachine_isPPT mode hC₀ dView₁ hparty hρ) ∅ cap hcapPoly hreach

/-- Library infrastructure (no cited result), toward #5293 and #6043: absorbing a reply-bounded
`.erasing` strict-PPT adaptive hybrid protocol into a strict-PPT adaptive environment
(`absorbAdaptiveHybrid`) preserves `AdaptiveEnvironment.IsPPT`. -/
theorem AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_erasing
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (herasing : ρ.memory = .erasing)
    (hZ : Z.IsPPT party (WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)))
    (hρ : ρ.IsPPT party net subParty dViewρ)
    (hρR : Machine.IsReplyBounded (n := 0) (fun κ _ => ρ.machine κ)
      (WordInterface.net subParty) (WordInterface.protocol party net)) :
    (absorbAdaptiveHybrid mode C₀ ρ Z).IsPPT subParty
      (WordPort.adaptiveNet subParty nq dView₁) := by
  obtain ⟨cert⟩ := hρ
  exact hZ.absorbAdaptiveHybrid_of_reachable mode hC₀ dView₁ hparty ⟨cert⟩
    (Computational.ReplyCapOn.of_global Z ∅
      (absorbAdaptiveMachine_isReplyBounded_of_erasing mode C₀ dView₁ herasing hρR
        cert.viewBound_poly cert.view_le))

end AbsorbHybrid

end Cslib.Crypto.Protocols.UC
