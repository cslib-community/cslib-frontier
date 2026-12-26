/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionWrap
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
public import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-state lazy session tables and strict-PPT certificates for dynamic-SID UC

Library infrastructure (no cited theorem) toward `#1212`, `#5293`, and `#11047`: provides finite
association-list counterparts `parFinLazyWord`, `dynSessionRouterWord`, `composeDynWord`, and
`dynHybridSimWord` for `SSP.parFinLazy`, `dynSessionRouter`, `composeDyn`, and `dynHybridSim`,
proves exact program-level `exec` equality and call-budget / reply-bound preservation, and certifies
uniform strict polynomial time under `WordPort.dynParty` and `WordPort.dynNet`.

## Why association-list state is needed

Both `SSP.parFinLazy` and `dynHybridSimMachine` store `SID → Option S`. Whenever `SID` is infinite
(such as `ℕ`, `List Bool`, or tuple session identifiers) and `S` is nonempty, `SID → Option S` is
uncountable and admits no injection into `List Bool`, so `composeDyn` and `dynHybridSim` cannot
carry a `WordCodec` or `PPTCertificate` directly. Replacing the function table by `List (SID × S)`
read via association-list lookup (List.lookup) and updated in place via
`Cslib.ForMathlib.List.upsertAssoc` keeps exact
program-level `exec` equivalence (`exec_composeDynWord`, `exec_dynHybridSimWord`) while replacing
only the first matching entry on a hit, so additive encoded-state growth holds from every decoded
list without requiring a duplicate-free key invariant.

## Model boundary

All definitions and certificates hold in this library's pull-based, fixed-party, depth-1
dynamic-SID, static-corruption, uniform strict-PPT word-port UC model, with separate call-budget
(`PolyBounded`) and strict-PPT (`PPTCertificate`) premises. No equivalence to interactive Turing
machine UC ([Canetti2020], Theorem 22) is claimed; unresolved scope is tracked under `#1212`,
`#5293`, and `#11047`. Note that `WordPort.dynNet` requires a total `WordPort` on the outer network
type (hence inhabited `NetQ` and `NetR`), and `composeDynWord_isPPT_of_replyBounded` /
`isPPT_compSim_dynHybridSimWord` require a state-independent per-activation
`WordInterface.requestCost` bound on the caller (with `SteadyAdversaryAdmissible` packaging that
premise for general adversaries; unresolved scope tracked under `#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dynOuterNetPort`: full routed network `WordPort` for `composeDyn` and
  `composeDynWord`.
* `Cslib.Crypto.Protocols.UC.assocTableCodec`: framed association-list `WordCodec` for
  `List (SID × S)`.
* `Cslib.Crypto.Protocols.UC.parFinLazyWord`, `Cslib.Crypto.Protocols.UC.dynSessionRouterWord`,
  `Cslib.Crypto.Protocols.UC.composeDynWord`: association-list lazy session runner, router, and
  dynamic-SID composed protocol.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.parFinLazyWord`: strict-PPT certificate combinator for
  `parFinLazyWord`.
* `Cslib.Crypto.Protocols.UC.dynHybridSimWordMachine`,
  `Cslib.Crypto.Protocols.UC.dynHybridSimWord`: association-list lazy parallel simulator.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.dynHybridSimWord`: strict-PPT certificate combinator for
  `dynHybridSimWord`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_composeDynWord`,
  `Cslib.Crypto.Protocols.UC.exec_dynHybridSimWord`,
  `Cslib.Crypto.Protocols.UC.exec_compSim_dynHybridSimWord`: exact program-level `exec` equalities
  against `composeDyn` and `dynHybridSim`.
* `Cslib.Crypto.Protocols.UC.composeDynWord_polyBounded`,
  `Cslib.Crypto.Protocols.UC.dynHybridSimWord_polyBounded`: polynomial call-budget preservation.
* `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.composeDyn`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.composeDynWord`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.dynHybridSim`,
  `Cslib.Crypto.Protocols.UC.Machine.IsReplyBounded.dynHybridSimWord`: reply-bound preservation for
  both function-state and word-state dynamic-SID compositions and simulators.
* `Cslib.Crypto.Protocols.UC.isCostBounded_liftDynParty`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_dynHybridWrap_handle`: `WordInterface.requestCost`
  transport through `liftDynParty` and `dynHybridWrap`.
* `Cslib.Crypto.Protocols.UC.composeDynWord_isPPT_of_replyBounded`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_isPPT_of_stepPolyBounded`: uniform strict-PPT
  certificates for `composeDynWord` over reply-bounded or `StepPolyBounded` subroutines.
* `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.dynHybridSimWord`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_dynHybridSimWord_of_cost`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_dynHybridSimWord`: uniform strict-PPT certificates for
  `dynHybridSimWord` and `compSim (dynHybridSimWord S) A`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 6.1 (Theorem 22): context
  for multi-session universal composition; the word-model certificates here are original library
  infrastructure.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc map_upsertAssoc lookup_map_pair)

/-! ### Full routed dynamic-SID network port -/

/-- Full routed network `WordPort` for a dynamic-SID composed protocol `composeDyn` or
`composeDynWord`, pairing the outer party port with `WordPort.dynNet` over the routed subroutine
network port. -/
noncomputable abbrev dynOuterNetPort {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) :
    WordPort (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR)) :=
  WordPort.sum party (WordPort.dynNet dSID net (WordPort.sum subParty subNet))

/-- Framed encoding of `(PPTParam n, requestWord)` pairs used in per-activation cost bounds. -/
private noncomputable abbrev encParamReq (n : ℕ) : PPTParam n × List Bool ↪ List Bool :=
  encProd (encPPTParam n) encBits

/-- Framed encoding of raw `(SID, stateWord)` association tables. -/
private abbrev encAssocWord {SID : Type} (encSID : SID ↪ List Bool) :
    List (SID × List Bool) ↪ List Bool :=
  encList (encProd encSID encBits)

/-! ### Association-list session-table codec and `upsertAssoc` helpers -/

section AssocTable

variable {n : ℕ} {SID : Type} {encSID : SID ↪ List Bool}
  {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
  {M : ℕ → Finset (Fin n) → Machine I E} {iI : WordInterface I} {iE : WordInterface E}


/-- Framed association-list `WordCodec` for lazy dynamic-SID session tables `List (SID × S)`,
encoding entries via `encList (encProd encSID c.enc)` and decoding elementwise via `frames`. -/
@[expose] def assocTableCodec {S : Type}
    (dSID : Decoder encSID) (c : WordCodec S) : WordCodec (List (SID × S)) where
  enc := encList (encProd encSID c.enc)
  decode w := (frames w).map fun u => (dSID.decode (undelimit u), c.decode (dropDelimited u))
  decode_enc l := by
    rw [frames_encList, List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun ⟨sid, s⟩ _ => ?_
    simp [undelimit_delimit_append, dropDelimited_delimit_append, dSID.decode_enc, c.decode_enc]

private theorem lookup_upsertAssoc_eq_update {K V : Type} [DecidableEq K]
    (k : K) (v : V) (xs : List (K × V)) :
    (fun k' => (upsertAssoc k v xs).lookup k') =
      Function.update (fun k' => xs.lookup k') k (some v) := by
  funext k'
  simp only [lookup_upsertAssoc, Function.update_apply]

private theorem upsertAssoc_eq_findIdx {K V : Type} [DecidableEq K]
    (k : K) (v : V) (xs : List (K × V)) :
    upsertAssoc k v xs =
      if xs.findIdx (fun e => e.1 == k) < xs.length then
        xs.set (xs.findIdx fun e => e.1 == k) (k, v)
      else xs ++ [(k, v)] := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases hk : k' = k
    · subst hk
      simp [upsertAssoc, List.findIdx_cons]
    · have hne : (k' == k) = false := beq_false_of_ne hk
      simp only [upsertAssoc, hk, ↓reduceIte, List.findIdx_cons, hne, Bool.false_eq_true,
        List.length_cons, Nat.succ_lt_succ_iff, List.set_cons_succ, List.cons_append, ih]
      split_ifs <;> rfl

private theorem computable_upsertAssoc_with {γ K V : Type} [DecidableEq K]
    {encIn : γ ↪ List Bool} {encK : K ↪ List Bool} {encV : V ↪ List Bool}
    {key : γ → K} {val : γ → V} {list : γ → List (K × V)}
    (hkey : ComputableInPolyTime key encIn encK)
    (hval : ComputableInPolyTime val encIn encV)
    (hlist : ComputableInPolyTime list encIn (encList (encProd encK encV))) :
    ComputableInPolyTime (fun x => upsertAssoc (key x) (val x) (list x))
      encIn (encList (encProd encK encV)) := by
  let encE := encProd encK encV
  have hidx : ComputableInPolyTime (fun x => (list x).findIdx fun e => e.1 == key x)
      encIn encUnary :=
    ComputableInPolyTime.findIdxWithInput hlist
      (by realize_ppt : ComputableInPolyTime (fun p : γ × (K × V) => p.2.1 == key p.1)
        (encProd encIn encE) encBool)
  have hpair : ComputableInPolyTime (fun x => (key x, val x)) encIn encE := by realize_ppt
  have hset := ComputableInPolyTime.listSetWithInput encE hlist hidx hpair
  have happ := ComputableInPolyTime.listAppend' hlist
    (ComputableInPolyTime.cons' hpair (ComputableInPolyTime.const []))
  have hlt : ComputableInPolyTime
      (fun x => decide ((list x).findIdx (fun e => e.1 == key x) < (list x).length))
      encIn encBool := by realize_ppt
  exact (ComputableInPolyTime.ite_decide hlt hset happ).of_enc_eq fun x =>
    congrArg _ (upsertAssoc_eq_findIdx (key x) (val x) (list x))

private theorem length_encList_upsertAssoc_of_some {K V : Type} [DecidableEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool)
    {xs : List (K × V)} {k : K} {v : V} (v' : V) (h : xs.lookup k = some v) :
    (encList (encProd encK encV) (upsertAssoc k v' xs)).length + 2 * (encV v).length =
      (encList (encProd encK encV) xs).length + 2 * (encV v').length := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', u⟩
    by_cases hk : k' = k
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp only [upsertAssoc, ↓reduceIte]
      enc_len
    · have hne : (k == k') = false := beq_false_of_ne (Ne.symm hk)
      simp only [List.lookup_cons, hne] at h
      have hrec := ih h
      simp only [upsertAssoc, hk, ↓reduceIte]
      enc_len at hrec ⊢

private theorem length_encList_upsertAssoc_of_none {K V : Type} [DecidableEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool)
    {xs : List (K × V)} {k : K} (v' : V) (h : xs.lookup k = none) :
    (encList (encProd encK encV) (upsertAssoc k v' xs)).length =
      (encList (encProd encK encV) xs).length + 4 * (encK k).length + 2 * (encV v').length + 3 := by
  induction xs with
  | nil =>
    simp only [upsertAssoc]
    enc_len
  | cons hd tl ih =>
    rcases hd with ⟨k', u⟩
    by_cases hk : k' = k
    · subst hk
      simp at h
    · have hne : (k == k') = false := beq_false_of_ne (Ne.symm hk)
      simp only [List.lookup_cons, hne] at h
      have hrec := ih h
      simp only [upsertAssoc, hk, ↓reduceIte]
      enc_len at hrec ⊢

private theorem length_le_encList_of_lookup_some {K V : Type} [DecidableEq K]
    (encK : K ↪ List Bool) (encV : V ↪ List Bool)
    {xs : List (K × V)} {k : K} {v : V} (h : xs.lookup k = some v) :
    (encV v).length ≤ (encList (encProd encK encV) xs).length := by
  induction xs with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', u⟩
    by_cases hk : k = k'
    · subst hk
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at h
      subst h
      enc_len
    · simp only [List.lookup_cons, beq_false_of_ne hk] at h
      have hrec := ih h
      enc_len at hrec ⊢

private def rawAssocTable
    (dSID : Decoder encSID) (sw : List Bool) : List (SID × List Bool) :=
  (frames sw).map fun u => (dSID.decode (undelimit u), dropDelimited u)

private def normAssocTable {S : Type}
    (dSID : Decoder encSID) (c : WordCodec S) (sw : List Bool) : List (SID × List Bool) :=
  (rawAssocTable dSID sw).map fun e => (e.1, c.enc (c.decode e.2))

private def assocUpdateWord {S : Type} [DecidableEq SID]
    (dSID : Decoder encSID) (c : WordCodec S) (sw : List Bool) (sid : SID)
    (newWord : List Bool) : List Bool :=
  encAssocWord encSID (upsertAssoc sid newWord (normAssocTable dSID c sw))

private theorem encList_assoc_eq_map {SID S : Type} (encSID : SID ↪ List Bool) (c : WordCodec S)
    (l : List (SID × S)) :
    encList (encProd encSID c.enc) l =
      encAssocWord encSID (l.map fun e => (e.1, c.enc e.2)) := by
  rw [encList_eq_encList_bits_map (encProd encSID c.enc), encAssocWord,
    encList_eq_encList_bits_map (encProd encSID encBits), List.map_map]
  rfl

private theorem assocTableCodec_decode_eq_map {S : Type}
    (dSID : Decoder encSID) (c : WordCodec S) (sw : List Bool) :
    (assocTableCodec dSID c).decode sw =
      (rawAssocTable dSID sw).map fun e => (e.1, c.decode e.2) := by
  simp only [assocTableCodec, rawAssocTable, List.map_map, Function.comp_def]

private theorem assocTableCodec_decode_lookup {S : Type} [DecidableEq SID]
    (dSID : Decoder encSID) (c : WordCodec S)
    (sw : List Bool) (sid : SID) :
    ((assocTableCodec dSID c).decode sw).lookup sid =
      ((rawAssocTable dSID sw).lookup sid).map c.decode := by
  rw [assocTableCodec_decode_eq_map]
  exact lookup_map_pair (fun _ => c.decode) (rawAssocTable dSID sw) sid

private theorem normAssocTable_eq_map_decode {S : Type}
    (dSID : Decoder encSID) (c : WordCodec S) (sw : List Bool) :
    ((assocTableCodec dSID c).decode sw).map (fun e => (e.1, c.enc e.2)) =
      normAssocTable dSID c sw := by
  rw [assocTableCodec_decode_eq_map, List.map_map]
  rfl

private theorem assocUpdateWord_eq_enc {S : Type} [DecidableEq SID]
    (dSID : Decoder encSID) (c : WordCodec S)
    (sw : List Bool) (sid : SID) (st' : S) :
    assocUpdateWord dSID c sw sid (c.enc st') =
      (assocTableCodec dSID c).enc
        (upsertAssoc sid st' ((assocTableCodec dSID c).decode sw)) := by
  change encAssocWord encSID _ = encList (encProd encSID c.enc) _
  rw [encList_assoc_eq_map, map_upsertAssoc, normAssocTable_eq_map_decode]

private theorem computable_rawAssocTable
    (dSID : Decoder encSID) :
    ComputableInPolyTime (rawAssocTable dSID) encBits (encAssocWord encSID) := by
  have hsid := dSID.computableInPolyTime
  have hstep : ComputableInPolyTime
      (fun u : List Bool => (dSID.decode (undelimit u), dropDelimited u))
      encBits (encProd encSID encBits) := by realize_ppt
  exact (ComputableInPolyTime.map hstep).comp computableInPolyTime_frames

private theorem computable_normAssocTable {n : ℕ}
    (dSID : Decoder encSID) {S : ℕ → Finset (Fin n) → Type}
    (c : ∀ κ C, WordCodec (S κ C))
    (hnorm : ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        (c x.1.secParam x.1.corrupted).enc ((c x.1.secParam x.1.corrupted).decode x.2))
      (encParamReq n) encBits) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        normAssocTable dSID (c x.1.secParam x.1.corrupted) x.2)
      (encParamReq n) (encAssocWord encSID) := by
  have hraw₀ := computable_rawAssocTable dSID
  have hraw : ComputableInPolyTime (fun x : PPTParam n × List Bool => rawAssocTable dSID x.2)
      (encParamReq n) (encAssocWord encSID) := by realize_ppt
  have hkey : ComputableInPolyTime
      (fun pair : (PPTParam n × List Bool) × (SID × List Bool) => pair.2.1)
      (encProd (encParamReq n) (encProd encSID encBits)) encSID := by realize_ppt
  have harg : ComputableInPolyTime
      (fun pair : (PPTParam n × List Bool) × (SID × List Bool) => (pair.1.1, pair.2.2))
      (encProd (encParamReq n) (encProd encSID encBits)) (encParamReq n) := by realize_ppt
  exact ComputableInPolyTime.mapWithInput hraw (hkey.prod (hnorm.comp harg))

private theorem computable_assocTableCodec_normalize
    (dSID : Decoder encSID) {S : ℕ → Finset (Fin n) → Type}
    (c : ∀ κ C, WordCodec (S κ C))
    (hnorm : ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        (c x.1.secParam x.1.corrupted).enc ((c x.1.secParam x.1.corrupted).decode x.2))
      (encParamReq n) encBits) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        (assocTableCodec dSID (c x.1.secParam x.1.corrupted)).enc
          ((assocTableCodec dSID (c x.1.secParam x.1.corrupted)).decode x.2))
      (encParamReq n) encBits :=
  (computable_normAssocTable dSID c hnorm).encoding_comp.of_enc_eq fun x => by
    change encList (encProd encSID (c x.1.secParam x.1.corrupted).enc) _ =
      encAssocWord encSID (normAssocTable dSID _ x.2)
    rw [encList_assoc_eq_map, normAssocTable_eq_map_decode]

private theorem isPPTOn_assocTableCodec_init {n : ℕ}
    (dSID : Decoder encSID) {S : ℕ → Finset (Fin n) → Type}
    (c : ∀ κ C, WordCodec (S κ C)) :
    IsPPTOn (encPPTParam n) encBits
      (fun p => (assocTableCodec dSID (c p.secParam p.corrupted)).enc <$>
        (pure [] : ProbComp (List (SID × S p.secParam p.corrupted)))) :=
  (ComputableInPolyTime.const (encIn := encPPTParam n) (encOut := encBits) []).isPPTOn.congr
    fun _ => by simp only [map_pure]; rfl

private noncomputable def certInitBound
    (cert : PPTCertificate M iI iE) (p : PPTParam n) : ℕ :=
  let c := Classical.choose cert.init.length_le
  let d := Classical.choose (Classical.choose_spec cert.init.length_le)
  c * ((encPPTParam n ⟨p.secParam, 0, p.corrupted⟩).length + 1) ^ d

private theorem certInitBound_le
    (cert : PPTCertificate M iI iE) (p : PPTParam n)
    {st : (M p.secParam p.corrupted).State}
    (hst : st ∈ (M p.secParam p.corrupted).init.eval.support) :
    ((cert.codec p.secParam p.corrupted).enc st).length ≤ certInitBound cert p := by
  refine Classical.choose_spec (Classical.choose_spec cert.init.length_le)
    ⟨p.secParam, 0, p.corrupted⟩ _ ?_
  rw [ProbComp.eval_map, PMF.mem_support_map_iff]
  exact ⟨st, hst, rfl⟩

private theorem computable_certInitBound
    (cert : PPTCertificate M iI iE) :
    ComputableInPolyTime (certInitBound cert) (encPPTParam n) encUnary := by
  have hp0 : ComputableInPolyTime
      (fun p : PPTParam n => (⟨p.secParam, 0, p.corrupted⟩ : PPTParam n))
      (encPPTParam n) (encPPTParam n) := by realize_ppt
  have hlen := (ComputableInPolyTime.encoding_length (encPPTParam n)).comp hp0
  unfold certInitBound
  realize_ppt

private theorem length_assocTableCodec_upsert_le {S : Type} [DecidableEq SID]
    (dSID : Decoder encSID) (c : WordCodec S)
    {tbl : List (SID × S)} {sid : SID} {st st' : S} {initB g : ℕ}
    (hsrc : (tbl.lookup sid = some st) ∨ (tbl.lookup sid = none ∧ (c.enc st).length ≤ initB))
    (hstep : (c.enc st').length ≤ (c.enc st).length + g) :
    ((assocTableCodec dSID c).enc (upsertAssoc sid st' tbl)).length ≤
      ((assocTableCodec dSID c).enc tbl).length +
        (4 * (encSID sid).length + 2 * initB + 2 * g + 3) := by
  rcases hsrc with hsome | ⟨hnone, hinit⟩
  · have hbal := length_encList_upsertAssoc_of_some encSID c.enc st' hsome
    change (encList (encProd encSID c.enc) (upsertAssoc sid st' tbl)).length ≤
      (encList (encProd encSID c.enc) tbl).length + _
    omega
  · have hadd := length_encList_upsertAssoc_of_none encSID c.enc st' hnone
    change (encList (encProd encSID c.enc) (upsertAssoc sid st' tbl)).length ≤
      (encList (encProd encSID c.enc) tbl).length + _
    omega

private theorem lowerWith_map {ι α β : Type} {I : ι → Type} (iI : WordInterface I) (lim : ℕ)
    (f : α → β) (prog : ProbOracleComp I α) :
    ProbOracleComp.lowerWith iI lim (f <$> prog) = f <$> ProbOracleComp.lowerWith iI lim prog :=
  ProbOracleComp.simulate_map _ f prog

private theorem preserve_of_mem_lowerWith
    (cert : PPTCertificate M iI iE) (p : PPTParam n) (req : iE.Channel × List Bool)
    {q : ιE} (hq : iE.decodeQuery req.1 req.2 = q)
    {s : (M p.secParam p.corrupted).State} {y : E q × (M p.secParam p.corrupted).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
      (((M p.secParam p.corrupted).handle q).run s))) :
    ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
      ((cert.codec p.secParam p.corrupted).enc s).length + cert.growth p req.2 := by
  subst hq
  exact cert.preserve p req s (_, _) (by
    dsimp only [wordHandle]
    rw [(cert.codec p.secParam p.corrupted).decode_enc]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩)

private theorem mem_support_lazyBind {ιI S α : Type} {I : ιI → Type} (iI : WordInterface I)
    (lim : ℕ) (opt : Option S) (init : ProbComp S) (k : S → ProbOracleComp I α) {y : α}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI lim
      (opt.elim (ProbOracleComp.sample init >>= k) (fun st => pure st >>= k)))) :
    ∃ st, (opt = some st ∨ (opt = none ∧ st ∈ init.eval.support)) ∧
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI lim (k st)) := by
  cases opt with
  | some s => exact ⟨s, Or.inl rfl, by simpa only [Option.elim_some, pure_bind] using h⟩
  | none =>
    simp only [Option.elim_none, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_sample] at h
    obtain ⟨st, hst, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp h
    change st ∈ OracleComp.support (ProbOracleComp.sample init) at hst
    rw [ProbOracleComp.support_sample] at hst
    exact ⟨st, Or.inr ⟨rfl, hst⟩, hy⟩

private theorem polyBounded_assocGrowth (dSID : Decoder encSID)
    (cert : PPTCertificate M iI iE) (shift : PPTParam n → PPTParam n)
    (hshift : ComputableInPolyTime shift (encPPTParam n) (encPPTParam n))
    (slice : List Bool → List Bool)
    (hslice : ComputableInPolyTime slice encBits encBits) :
    PolyBounded (fun pair : PPTParam n × List Bool => (encParamReq n pair).length)
      (fun pair =>
        4 * (encSID (dSID.decode (undelimit (slice pair.2)))).length +
          2 * certInitBound cert pair.1 +
          2 * cert.growth (shift pair.1) (dropDelimited (slice pair.2)) + 3) := by
  have hsidP : ComputableInPolyTime
      (fun pair : PPTParam n × List Bool => dSID.decode (undelimit (slice pair.2)))
      (encParamReq n) encSID := by
    have := dSID.computableInPolyTime
    realize_ppt
  have hinitB := (computable_certInitBound cert).polyBounded.comp
    (g := Prod.fst) (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
  have hargP : ComputableInPolyTime
      (fun pair : PPTParam n × List Bool => (shift pair.1, dropDelimited (slice pair.2)))
      (encParamReq n) (encParamReq n) := by realize_ppt
  have hsidB := hsidP.polyBounded_length
  have hgB := cert.growth_poly.comp hargP.polyBounded_length
  growth_poly [hsidB, hinitB, hgB]

/-- Shared word-level lazy session activation: look up `sid x` in `rawAssocTable`, sampling an
encoded initial state from `cert.init` on a miss, run `runSession x`, and upsert the updated
encoded session state into the normalized association table. -/
private theorem isOraclePPTOn_lazyTableStep {Caller Op : Type}
    [DecidableEq SID] [DecidableEq Op] [Finite Op] (dSID : Decoder encSID)
    {encC : Caller ↪ List Bool}
    (cert : PPTCertificate M iI iE)
    {param : Caller → PPTParam n} {stateWord : Caller → List Bool} {sid : Caller → SID}
    (hparam : ComputableInPolyTime param encC (encPPTParam n))
    (hsw : ComputableInPolyTime stateWord encC encBits)
    (hsid : ComputableInPolyTime sid encC encSID)
    {runSession : Caller → List Bool → FunctionOracleComp Op (List Bool × List Bool)}
    (hrun : IsOraclePPTOn (Operation := Op) (encProd encC encBits) (encProd encBits encBits)
      (fun z => runSession z.1 z.2)) :
    IsOraclePPTOn (Operation := Op) encC (encProd encBits encBits) fun x =>
      (fun res =>
        (res.1, assocUpdateWord dSID (cert.codec (param x).secParam (param x).corrupted)
          (stateWord x) (sid x) res.2)) <$>
        (((rawAssocTable dSID (stateWord x)).lookup (sid x)).elim
          (ProbOracleComp.sample
            ((cert.codec (param x).secParam (param x).corrupted).enc <$>
              (M (param x).secParam (param x).corrupted).init))
          pure >>= runSession x) := by
  have hlookup : ComputableInPolyTime
      (fun x => (rawAssocTable dSID (stateWord x)).lookup (sid x))
      encC (encSilentOption encBits) :=
    ComputableInPolyTime.listLookup_with ((computable_rawAssocTable dSID).comp hsw) hsid
  have hfetch : IsOraclePPTOn (Operation := Op) encC encBits fun x =>
      ((rawAssocTable dSID (stateWord x)).lookup (sid x)).elim
        (ProbOracleComp.sample
          ((cert.codec (param x).secParam (param x).corrupted).enc <$>
            (M (param x).secParam (param x).corrupted).init))
        pure :=
    IsOraclePPTOn.optionElim hlookup
      ((cert.init.preprocess hparam).isOraclePPTOn (Operation := Op))
      (by realize_ppt)
  let encZ := encProd encC (encProd encBits encBits)
  have hnorm := (computable_normAssocTable dSID cert.codec cert.normalize).comp
    (by realize_ppt : ComputableInPolyTime
      (fun z : Caller × (List Bool × List Bool) => (param z.1, stateWord z.1))
      encZ (encParamReq n))
  have hupd : ComputableInPolyTime
      (fun z : Caller × (List Bool × List Bool) =>
        assocUpdateWord dSID (cert.codec (param z.1).secParam (param z.1).corrupted)
          (stateWord z.1) (sid z.1) z.2.2)
      encZ encBits :=
    (computable_upsertAssoc_with
      (by realize_ppt : ComputableInPolyTime (fun z : Caller × (List Bool × List Bool) => sid z.1)
        encZ encSID)
      (by realize_ppt : ComputableInPolyTime (fun z : Caller × (List Bool × List Bool) => z.2.2)
        encZ encBits) hnorm).encoding_comp
  exact (hfetch.bind_with hrun).map_with (by realize_ppt)

/-- Shared program-level equality matching `isOraclePPTOn_lazyTableStep` with a lowered typed
first-touch activation over `assocTableCodec`. -/
private theorem lazyTableStep_eq {SID S R ιK : Type} [DecidableEq SID] {K : ιK → Type}
    (iK : WordInterface K) (lim : ℕ) {encSID : SID ↪ List Bool} (dSID : Decoder encSID)
    (c : WordCodec S) (init : ProbComp S) (sw : List Bool) (sid : SID)
    (replyEnc : R → List Bool)
    (step : S → ProbOracleComp K (R × S))
    (runW : List Bool → FunctionOracleComp iK.Channel (List Bool × List Bool))
    (hrunW : ∀ u, runW u =
      (fun y => (replyEnc y.1, c.enc y.2)) <$>
        ProbOracleComp.lowerWith iK lim (step (c.decode u))) :
    (fun res => (res.1, assocUpdateWord dSID c sw sid res.2)) <$>
        (((rawAssocTable dSID sw).lookup sid).elim
          (ProbOracleComp.sample (c.enc <$> init)) pure >>= runW) =
      (fun y => (replyEnc y.1, (assocTableCodec dSID c).enc y.2)) <$>
        ProbOracleComp.lowerWith iK lim (do
          let st ← match ((assocTableCodec dSID c).decode sw).lookup sid with
            | some st => pure st
            | none => ProbOracleComp.sample init
          (fun x => (x.1, upsertAssoc sid x.2 ((assocTableCodec dSID c).decode sw))) <$>
            step st) := by
  rw [assocTableCodec_decode_lookup]
  have hbody : ∀ u,
      (fun res => (res.1, assocUpdateWord dSID c sw sid res.2)) <$> runW u =
        (fun y => (replyEnc y.1, (assocTableCodec dSID c).enc y.2)) <$>
          ProbOracleComp.lowerWith iK lim
            ((fun x => (x.1, upsertAssoc sid x.2 ((assocTableCodec dSID c).decode sw))) <$>
              step (c.decode u)) := fun u => by
    rw [hrunW u, Functor.map_map]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, Functor.map_map,
      assocUpdateWord_eq_enc]
  cases h : (rawAssocTable dSID sw).lookup sid with
  | some u =>
    simp only [Option.elim_some, Option.map_some, pure_bind]
    exact hbody u
  | none =>
    simp only [Option.elim_none, Option.map_none, ProbOracleComp.sample_map, bind_map_left,
      map_bind, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
    refine bind_congr fun st => ?_
    simpa only [c.decode_enc] using hbody (c.enc st)

end AssocTable

/-! ### Shared state-map transfer and reply-bounded cost-composition helpers -/

section SharedHelpers

private theorem isBounded_of_map_state {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {M₁ M₂ : Machine I E} (rep : M₁.State → M₂.State) {t : ℕ}
    (hinit : M₂.init = rep <$> M₁.init)
    (hstep : ∀ q s, (M₂.handle q).run (rep s) = Prod.map _root_.id rep <$> (M₁.handle q).run s)
    (h : M₂.IsBounded t) : M₁.IsBounded t :=
  ⟨(OracleComp.isCostBounded_map_iff _ _ _).mp (hinit ▸ h.1), fun q s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mp (hstep q s ▸ h.2 q (rep s))⟩

private theorem isReplyBounded_of_map_state {n : ℕ} {ιI ιE : Type} {I : ιI → Type}
    {E : ιE → Type} {M₁ M₂ : ℕ → Finset (Fin n) → Machine I E}
    {iI : WordInterface I} {iE : WordInterface E}
    (rep : ∀ κ C, (M₁ κ C).State → (M₂ κ C).State)
    (hstep : ∀ κ C q s, ((M₂ κ C).handle q).run (rep κ C s) =
      Prod.map _root_.id (rep κ C) <$> ((M₁ κ C).handle q).run s)
    (h : Machine.IsReplyBounded M₂ iI iE) : Machine.IsReplyBounded M₁ iI iE := by
  obtain ⟨bound, hpoly, hle⟩ := h
  refine ⟨bound, hpoly, fun p q s x hx => ?_⟩
  have hx' : (x.1, rep p.secParam p.corrupted x.2) ∈ OracleComp.support
      (ProbOracleComp.lowerWith iI p.replyBound
        (((M₂ p.secParam p.corrupted).handle q).run (rep p.secParam p.corrupted s))) := by
    rw [hstep, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨x, hx, rfl⟩
  exact hle p q _ _ hx'

private theorem runFrom_replyBounded_cost {ιI ιJ α : Type} {I : ιI → Type} {J : ιJ → Type}
    (m : Machine I J) (iI : WordInterface I) (iJ : WordInterface J)
    (b L B₀ G : ℕ) (size : m.State → ℕ)
    (hrep : ∀ q s (y : J q × m.State),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      (iJ.reply q y.1).length ≤ L)
    (hgrow : ∀ q s (y : J q × m.State), (iJ.request q).length + 1 ≤ B₀ →
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iI b ((m.handle q).run s)) →
      size y.2 ≤ size s + G)
    {prog : ProbOracleComp J α} {B : ℕ}
    (hB : OracleComp.IsCostBounded iJ.requestCost prog B) :
    ∀ (s : m.State) (x : α × m.State), B ≤ B₀ →
      x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b (m.runFrom prog s)) →
      x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L prog) ∧
        size x.2 ≤ size s + G * B := by
  induction hB with
  | pure a k =>
    intro s x _ hx
    obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hx
    exact ⟨by simp [ProbOracleComp.lowerWith, OracleComp.support], Nat.le_add_right _ _⟩
  | liftBind op cont k _ ih =>
    intro s x hle hx
    rcases op with m₀ | q
    · change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.sample (ProbComp.unifFin m₀) >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
        ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample] at hx
      supp_cases hx with ⟨u, hu, hrest⟩
      obtain ⟨hout, hsz⟩ := ih u s x (by simpa using hle) hrest
      refine ⟨?_, by simpa using hsz⟩
      change x.1 ∈ OracleComp.support (ProbOracleComp.lowerWith iJ L
        (ProbOracleComp.sample (ProbComp.unifFin m₀) >>= cont))
      rw [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample]
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨u, hu, hout⟩
    · change x ∈ OracleComp.support (ProbOracleComp.lowerWith iI b
        (m.runFrom (ProbOracleComp.query q >>= cont) s)) at hx
      rw [Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.lowerWith_bind] at hx
      supp_cases hx with ⟨y, hy, hrest⟩
      dsimp only [WordInterface.requestCost, Sum.elim_inr] at hle ⊢
      have hqB : (iJ.request q).length + 1 ≤ B₀ := by omega
      obtain ⟨hout, hsz⟩ := ih y.1 y.2 x (by omega) hrest
      have hstep := hgrow q s y hqB hy
      have hmul : G + G * k ≤ G * (k + ((iJ.request q).length + 1)) := by
        rw [Nat.mul_add]
        have : G ≤ G * ((iJ.request q).length + 1) := Nat.le_mul_of_pos_right G (Nat.succ_pos _)
        omega
      refine ⟨?_, by omega⟩
      change x.1 ∈ OracleComp.support
        (ProbOracleComp.lowerWith iJ L (ProbOracleComp.query q >>= cont))
      rw [ProbOracleComp.lowerWith_bind]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨y.1, iJ.mem_support_lowerWith_query q y.1 L (hrep q s y hy), hout⟩

/-- Compose a strict-PPT caller `A` with a globally reply-bounded strict-PPT callee `D` whose state
grows additively (without requiring `A`'s growth bound to ignore `PPTParam.replyBound`), given a
polynomially bounded per-activation `WordInterface.requestCost` budget on `A`. -/
private theorem comp_of_replyBounded_cost {n : ℕ} {ιI ιJ ιE : Type}
    {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}
    {A : ℕ → Finset (Fin n) → Machine J E} {D : ℕ → Finset (Fin n) → Machine I J}
    {iI : WordInterface I} {iJ : WordInterface J} {iE : WordInterface E}
    (hA : Machine.IsPPTFamily A iJ iE) (hD : Machine.IsPPTFamily D iI iJ)
    (hDR : Machine.IsReplyBounded D iI iJ)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool => (encParamReq n x).length)
      (fun x => budget x.1 x.2))
    (sends : ∀ (p : PPTParam n) (req : iE.Channel × List Bool)
      (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded iJ.requestCost
        (((A p.secParam p.corrupted).handle (iE.decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    Machine.IsPPTFamily (fun κ C => (A κ C).comp (D κ C)) iI iE := by
  obtain ⟨a⟩ := hA
  obtain ⟨d⟩ := hD
  obtain ⟨bR, hbR, hleR⟩ := hDR
  obtain ⟨cR, dR, hR⟩ := hbR.exists_le
  obtain ⟨cG, dG, hG⟩ := d.growth_poly.exists_le
  let L (p : PPTParam n) : ℕ := cR * ((encPPTParam n p).length + 1) ^ dR
  have hL : ComputableInPolyTime L (encPPTParam n) encUnary := by
    have := ComputableInPolyTime.encoding_length (encPPTParam n)
    unfold L
    realize_ppt
  let inner (p : PPTParam n) : PPTParam n := ⟨p.secParam, L p, p.corrupted⟩
  let G (p : PPTParam n) (w : List Bool) : ℕ :=
    cG * (2 * (encPPTParam n p).length + budget p w + 2) ^ dG
  let growth (p : PPTParam n) (w : List Bool) : ℕ :=
    2 * a.growth (inner p) w + G p w * budget p w
  have hgrowth : PolyBounded (fun x : PPTParam n × List Bool => (encParamReq n x).length)
      (fun x => growth x.1 x.2) := by
    have hinner : ComputableInPolyTime (fun x : PPTParam n × List Bool => (inner x.1, x.2))
        (encParamReq n) (encParamReq n) := by dsimp only [inner]; realize_ppt
    have haG := a.growth_poly.comp hinner.polyBounded_length
    have hpL := (ComputableInPolyTime.fst (encPPTParam n) encBits).polyBounded_length
    dsimp only [growth, G]
    growth_poly [haG, hpL, hbudget]
  refine ⟨PPTCertificate.compOfReachable a d (fun x => L x.1)
    (hL.comp (ComputableInPolyTime.fst _ _))
    (fun x _ _ _ => RepliesFitOn.of_global _ _ _ _ _ _
      (fun q s y hy => (hleR x.1 q s y hy).trans (hR x.1)) _ _ _)
    growth hgrowth fun p req
      (st : ((A p.secParam p.corrupted).comp (D p.secParam p.corrupted)).State) r hr => ?_⟩
  dsimp only [wordHandle] at hr
  rw [(a.codec.comp d.codec p.secParam p.corrupted).decode_enc] at hr
  simp only [Machine.comp, StateT.run, lowerWith_map, Functor.map_map] at hr
  supp_cases hr with ⟨⟨⟨rv, sa'⟩, sd'⟩, hv, rfl⟩
  have hstepD : ∀ j s (z : J j × (D p.secParam p.corrupted).State),
      (iJ.request j).length + 1 ≤ budget p req.2 →
      z ∈ OracleComp.support (ProbOracleComp.lowerWith iI p.replyBound
        (((D p.secParam p.corrupted).handle j).run s)) →
      ((d.codec p.secParam p.corrupted).enc z.2).length ≤
        ((d.codec p.secParam p.corrupted).enc s).length + G p req.2 := fun j s z hj hz => by
    refine (preserve_of_mem_lowerWith d p (iJ.channel j, iJ.request j)
      (iJ.decodeQuery_request j) hz).trans (Nat.add_le_add_left ?_ _)
    refine (hG (p, iJ.request j)).trans (Nat.mul_le_mul_left cG (Nat.pow_le_pow_left ?_ dG))
    enc_len
  obtain ⟨hout, hcallee⟩ := runFrom_replyBounded_cost (D p.secParam p.corrupted) iI iJ
    p.replyBound (L p) (budget p req.2) (G p req.2)
    (fun s => ((d.codec p.secParam p.corrupted).enc s).length)
    (fun q s y hy => (hleR p q s y hy).trans (hR p)) hstepD
    (sends p req st.1) st.2 ((rv, sa'), sd') le_rfl hv
  have hcaller : ((a.codec p.secParam p.corrupted).enc sa').length ≤
      ((a.codec p.secParam p.corrupted).enc st.1).length + a.growth (inner p) req.2 :=
    preserve_of_mem_lowerWith a (inner p) req rfl hout
  dsimp only at hcallee
  change (encProd (a.codec p.secParam p.corrupted).enc (d.codec p.secParam p.corrupted).enc
    (sa', sd')).length ≤
    (encProd (a.codec p.secParam p.corrupted).enc (d.codec p.secParam p.corrupted).enc
      (st.1, st.2)).length + (2 * a.growth (inner p) req.2 + G p req.2 * budget p req.2)
  generalize G p req.2 * budget p req.2 = gb at hcallee ⊢
  enc_len

end SharedHelpers

/-! ### Word-state lazy parallel runner and `composeDynWord` -/

section ComposeDynWord

variable {SID : Type} {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ NR AdvQ AdvR : Type}
  {ιE : Type} {E : ιE → Type} {iE : WordInterface E}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {σ : Protocol n SubIn SubOut NQ NR}
  {M : ℕ → Finset (Fin n) → Machine OracleSpec.empty E}

/-- Association-list counterpart of homogeneous `SSP.parFinLazy (fun _ : SID => M)`: stores
initialized session states in `List (SID × M.State)`, reads via `List.lookup`, and updates the first
matching entry in place (or appends on first touch) via `Cslib.ForMathlib.List.upsertAssoc`. -/
@[expose] def parFinLazyWord (SID : Type) [DecidableEq SID] {ιE : Type} {E : ιE → Type}
    (M : Machine OracleSpec.empty E) :
    Machine OracleSpec.empty (SSP.dynSessionSpec SID E) where
  State := List (SID × M.State)
  init := pure []
  handle
    | (sid, q) => fun tbl => do
        let st ← match tbl.lookup sid with
          | some st => pure st
          | none => ProbOracleComp.sample M.init
        let (r, st') ← (M.handle q).run st
        return (r, upsertAssoc sid st' tbl)

/-- Association-list counterpart of `dynSessionRouter`, running lazily initialized instances of
`corruptRouter C σ` indexed by `SID`. -/
@[expose] def dynSessionRouterWord [DecidableEq SID]
    (C : Finset (Fin n))
    (σ : Machine OracleSpec.empty (protocolSpec n SubIn SubOut NQ NR)) :
    Machine OracleSpec.empty
      (SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ)
        (RoutedNetR SubOut NR))) :=
  parFinLazyWord SID (corruptRouter C σ)

/-- Association-list counterpart of `composeDyn`: `ρ` calling lazily initialized independent
instances of `σ` stored in a finite `List (SID × _)` session table so the composed protocol admits
a `WordCodec` and `Protocol.IsPPT` certificate even when `SID` is infinite. -/
@[expose] def composeDynWord [DecidableEq SID]
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) :
    Protocol n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) :=
  fun κ C => (dynHybridWrap (ρ κ C)).comp (dynSessionRouterWord C (σ κ C))

private theorem parFinLazyWord_handle_map_state [DecidableEq SID]
    (M : Machine OracleSpec.empty E)
    (q : SID × ιE) (tbl : List (SID × M.State)) :
    ((SSP.parFinLazy fun _ : SID => M).handle q).run (fun sid => tbl.lookup sid) =
      Prod.map _root_.id (fun t : List (SID × M.State) => fun sid => t.lookup sid) <$>
        ((parFinLazyWord SID M).handle q).run tbl := by
  rcases q with ⟨sid, e⟩
  dsimp only [SSP.parFinLazy, parFinLazyWord, StateT.run]
  cases tbl.lookup sid <;>
    (rw [map_bind]
     refine bind_congr fun st => ?_
     rw [map_bind]
     refine bind_congr fun ⟨r, st'⟩ => ?_
     simp only [map_pure, Prod.map_apply, id_eq, lookup_upsertAssoc_eq_update])

private theorem composeDynWord_init_map_state [DecidableEq SID]
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n)) :
    (composeDyn ρ σ κ C).init =
      Prod.map _root_.id
        (fun t : List (SID × (σ κ C).State) => fun sid => t.lookup sid) <$>
        (composeDynWord ρ σ κ C).init := by
  dsimp only [composeDyn, composeDynWord, Machine.comp, dynSessionRouter, dynSessionRouterWord,
    SSP.parFinLazy, parFinLazyWord]
  simp only [pure_bind]
  let rep : (ρ κ C).State × List (SID × (σ κ C).State) →
      (ρ κ C).State × (SID → Option (σ κ C).State) :=
    Prod.map _root_.id fun t sid => t.lookup sid
  exact ((map_bind (m := ProbComp) rep (ρ κ C).init (fun sA => pure (sA, []))).trans
    (bind_congr fun _ => map_pure (f := ProbComp) rep _)).symm

private theorem composeDynWord_handle_map_state [DecidableEq SID]
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × In) ⊕ DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
    (s : (composeDynWord ρ σ κ C).State) :
    ((composeDyn ρ σ κ C).handle q).run
        (Prod.map _root_.id (fun t : List (SID × (σ κ C).State) => fun sid => t.lookup sid) s) =
      Prod.map _root_.id
        (Prod.map _root_.id (fun t : List (SID × (σ κ C).State) => fun sid => t.lookup sid)) <$>
        ((composeDynWord ρ σ κ C).handle q).run s :=
  Machine.comp_handle_map_state (dynHybridWrap (ρ κ C))
    (dynSessionRouter C (σ κ C)) (dynSessionRouterWord C (σ κ C))
    (fun t sid => t.lookup sid)
    (parFinLazyWord_handle_map_state (corruptRouter C (σ κ C))) q s

/-- Exact program-level UC execution equality between `composeDynWord ρ σ` and `composeDyn ρ σ` for
every adversary `A`, static corruption set `C`, environment `Z`, security parameter `κ`, and
auxiliary word `z`. -/
theorem exec_composeDynWord [DecidableEq SID]
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (σ : Protocol n SubIn SubOut NQ NR)
    (A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ))
      (NetR ⊕ RoutedNetR SubOut NR) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (composeDynWord ρ σ) A C Z κ z = exec (composeDyn ρ σ) A C Z κ z :=
  exec_eq_of_protocol_map_state (composeDynWord ρ σ) (composeDyn ρ σ) A C Z κ z
    (Prod.map _root_.id fun t sid => t.lookup sid)
    (composeDynWord_init_map_state ρ σ κ C)
    (composeDynWord_handle_map_state ρ σ κ C)

/-- `composeDynWord` preserves the exact polynomial call budget of `composeDyn_polyBounded`. -/
theorem composeDynWord_polyBounded [DecidableEq SID]
    {σ : Protocol n SubIn SubOut NQ NR} {pρ pσ : Polynomial ℕ}
    (hρ : ρ.PolyBounded pρ) (hσ : σ.PolyBounded pσ) :
    (composeDynWord ρ σ).PolyBounded ((pρ + 1) * (2 * pσ + 1) + 2 * pσ) := fun κ C =>
  isBounded_of_map_state (Prod.map _root_.id fun t sid => t.lookup sid)
    (composeDynWord_init_map_state ρ σ κ C)
    (composeDynWord_handle_map_state ρ σ κ C)
    (composeDyn_polyBounded hρ hσ κ C)

private theorem isReplyBounded_parFinLazy [DecidableEq SID] (dSID : Decoder encSID)
    (hM : Machine.IsReplyBounded M WordInterface.empty iE) :
    Machine.IsReplyBounded (fun κ C => SSP.parFinLazy fun _ : SID => M κ C)
      WordInterface.empty (WordInterface.dynSession dSID iE) := by
  obtain ⟨bound, hpoly, hle⟩ := hM
  refine ⟨bound, hpoly, fun p ⟨sid, e⟩ s x hx => ?_⟩
  dsimp only [SSP.parFinLazy, StateT.run] at hx
  obtain ⟨st, _, hrest⟩ := mem_support_lazyBind WordInterface.empty p.replyBound (s sid)
    (M p.secParam p.corrupted).init
    (fun st => (M p.secParam p.corrupted).handle e st >>=
      fun x => pure (x.1, Function.update s sid (some x.2)))
    (by cases h : s sid <;> (rw [h] at hx; exact hx))
  rw [ProbOracleComp.lowerWith_bind] at hrest
  obtain ⟨⟨r, st'⟩, hr, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
  obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hret
  exact hle p e st (r, st') hr

/-- `composeDyn` preserves `Machine.IsReplyBounded` under `WordPort.dynNet`. -/
theorem Machine.IsReplyBounded.composeDyn [DecidableEq SID] (dSID : Decoder encSID)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hσR : Machine.IsReplyBounded σ WordInterface.empty (WordInterface.protocol subParty nq)) :
    Machine.IsReplyBounded (UC.composeDyn ρ σ) WordInterface.empty
      (WordInterface.protocol party (WordPort.dynNet dSID net (WordPort.sum subParty nq))) :=
  (hρR.dynHybridWrap dSID (WordPort.sum subParty nq)).comp
    (isReplyBounded_parFinLazy dSID hσR.routeCorrupt)

/-- `composeDynWord` preserves `Machine.IsReplyBounded` under `WordPort.dynNet`. -/
theorem Machine.IsReplyBounded.composeDynWord [DecidableEq SID] (dSID : Decoder encSID)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hσR : Machine.IsReplyBounded σ WordInterface.empty (WordInterface.protocol subParty nq)) :
    Machine.IsReplyBounded (UC.composeDynWord ρ σ) WordInterface.empty
      (WordInterface.protocol party (WordPort.dynNet dSID net (WordPort.sum subParty nq))) :=
  isReplyBounded_of_map_state (M₂ := UC.composeDyn ρ σ)
    (fun _ _ => Prod.map _root_.id fun t sid => t.lookup sid)
    (composeDynWord_handle_map_state ρ σ) (hρR.composeDyn dSID hσR)

private theorem parFinLazyWord_handle_ppt [DecidableEq SID] (dSID : Decoder encSID)
    (cert : PPTCertificate M WordInterface.empty iE) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite (WordInterface.dynSession dSID iE).Channel)
        encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => parFinLazyWord SID (M κ C))
        WordInterface.empty (WordInterface.dynSession dSID iE)
        (fun κ C => assocTableCodec dSID (cert.codec κ C)) x.1 x.2.1 x.2.2) := by
  let eC := WordCodec.callEnc (ch := iE.Channel) n
  have hparam := WordCodec.call_param_pt (n := n) (ch := iE.Channel)
  have hch := WordCodec.call_ch_pt (n := n) (ch := iE.Channel)
  have hpay := WordCodec.call_pay_pt (n := n) (ch := iE.Channel)
  have hsw := WordCodec.call_sw_pt (n := n) (ch := iE.Channel)
  have hsid : ComputableInPolyTime
      (fun call : WordCodec.Call n iE.Channel => dSID.decode (undelimit call.request.payload))
      eC encSID := by
    have := dSID.computableInPolyTime
    realize_ppt
  have harg : ComputableInPolyTime
      (fun z : WordCodec.Call n iE.Channel × List Bool =>
        (z.1.param, (z.1.request.channel, dropDelimited z.1.request.payload), z.2))
      (encProd eC encBits)
      (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) := by
    unfold encHandlerCall; realize_ppt
  have hstep := isOraclePPTOn_lazyTableStep (Op := Empty) dSID cert hparam hsw hsid
    (runSession := fun call stW =>
      wordHandle M WordInterface.empty iE cert.codec call.param
        (call.request.channel, dropDelimited call.request.payload) stW)
    (cert.handle.preprocess harg)
  refine (hstep.preprocess (WordCodec.callEnc_of_handler n)).of_eq fun ⟨p, ⟨ch, w⟩, sw⟩ => ?_
  have heq := lazyTableStep_eq WordInterface.empty p.replyBound dSID
    (cert.codec p.secParam p.corrupted) (M p.secParam p.corrupted).init sw
    (dSID.decode (undelimit w))
    (iE.reply (iE.decodeQuery ch (dropDelimited w)))
    (fun st => ((M p.secParam p.corrupted).handle (iE.decodeQuery ch (dropDelimited w))).run st)
    (fun u => wordHandle M WordInterface.empty iE cert.codec p (ch, dropDelimited w) u)
    (fun _ => rfl)
  refine heq.trans ?_
  dsimp only [wordHandle, parFinLazyWord, WordInterface.dynSession, StateT.run]
  cases ((assocTableCodec dSID (cert.codec p.secParam p.corrupted)).decode sw).lookup
      (dSID.decode (undelimit w)) <;>
    · simp only [map_eq_bind_pure_comp, Function.comp_def]
      rfl

private theorem mem_support_parFinLazyWord [DecidableEq SID]
    (M : Machine OracleSpec.empty E) (lim : ℕ) (sid : SID) (e : ιE)
    (tbl : List (SID × M.State)) {y : E e × List (SID × M.State)}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
      (((parFinLazyWord SID M).handle (sid, e)).run tbl))) :
    ∃ st r st',
      (tbl.lookup sid = some st ∨ (tbl.lookup sid = none ∧ st ∈ M.init.eval.support)) ∧
      (r, st') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty lim
        ((M.handle e).run st)) ∧ y = (r, upsertAssoc sid st' tbl) := by
  dsimp only [parFinLazyWord, StateT.run] at hy
  obtain ⟨st, hst, hrest⟩ := mem_support_lazyBind WordInterface.empty lim (tbl.lookup sid) M.init
    (fun st => M.handle e st >>= fun x => pure (x.1, upsertAssoc sid x.2 tbl))
    (by cases h : tbl.lookup sid <;> (rw [h] at hy; exact hy))
  rw [ProbOracleComp.lowerWith_bind] at hrest
  obtain ⟨⟨r, st'⟩, hr, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
  exact ⟨st, r, st', hst, hr, WordInterface.eq_of_mem_lowerWith_pure hret⟩

private theorem parFinLazyWord_preserve [DecidableEq SID] (dSID : Decoder encSID)
    (cert : PPTCertificate M WordInterface.empty iE)
    (p : PPTParam n) (req : (WordInterface.dynSession dSID iE).Channel × List Bool)
    (tbl : List (SID × (M p.secParam p.corrupted).State))
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (fun κ C => parFinLazyWord SID (M κ C))
        WordInterface.empty (WordInterface.dynSession dSID iE)
        (fun κ C => assocTableCodec dSID (cert.codec κ C)) p req
        ((assocTableCodec dSID (cert.codec p.secParam p.corrupted)).enc tbl))) :
    res.2.length ≤ ((assocTableCodec dSID (cert.codec p.secParam p.corrupted)).enc tbl).length +
      (4 * (encSID (dSID.decode (undelimit req.2))).length +
        2 * certInitBound cert p + 2 * cert.growth p (dropDelimited req.2) + 3) := by
  let c := cert.codec p.secParam p.corrupted
  let sid := dSID.decode (undelimit req.2)
  dsimp only [wordHandle] at hres
  rw [(assocTableCodec dSID c).decode_enc] at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  obtain ⟨st, r, st', hst, hr, rfl⟩ := mem_support_parFinLazyWord (M p.secParam p.corrupted)
    p.replyBound sid (iE.decodeQuery req.1 (dropDelimited req.2)) tbl hy
  have hstep := preserve_of_mem_lowerWith cert p (req.1, dropDelimited req.2) rfl hr
  exact length_assocTableCodec_upsert_le dSID c
    (hst.imp_right fun ⟨hn, hi⟩ => ⟨hn, certInitBound_le cert p hi⟩) hstep

/-- Library construction (no cited definition): uniform strict-PPT certificate combinator for
`parFinLazyWord SID` over any `[DecidableEq SID]` equipped with a total `Decoder encSID`. -/
noncomputable def PPTCertificate.parFinLazyWord [DecidableEq SID] (dSID : Decoder encSID)
    (cert : PPTCertificate M WordInterface.empty iE) :
    PPTCertificate (fun κ C => UC.parFinLazyWord SID (M κ C))
      WordInterface.empty (WordInterface.dynSession dSID iE) where
  codec κ C := assocTableCodec dSID (cert.codec κ C)
  init := isPPTOn_assocTableCodec_init dSID cert.codec
  handle := parFinLazyWord_handle_ppt dSID cert
  normalize := computable_assocTableCodec_normalize dSID cert.codec cert.normalize
  growth p w :=
    4 * (encSID (dSID.decode (undelimit w))).length +
      2 * certInitBound cert p + 2 * cert.growth p (dropDelimited w) + 3
  growth_poly := polyBounded_assocGrowth dSID cert id ComputableInPolyTime.id'
    id ComputableInPolyTime.id'
  preserve := parFinLazyWord_preserve dSID cert

/-- Codec equation for `PPTCertificate.parFinLazyWord`. -/
@[simp] theorem PPTCertificate.parFinLazyWord_codec [DecidableEq SID] (dSID : Decoder encSID)
    (cert : PPTCertificate M WordInterface.empty iE) (κ : ℕ) (C : Finset (Fin n)) :
    (cert.parFinLazyWord dSID).codec κ C = assocTableCodec dSID (cert.codec κ C) := by
  dsimp only [PPTCertificate.parFinLazyWord]

/-- Lifting a `dynPartySpec` computation through `liftDynParty` preserves
`WordInterface.requestCost` bounds into `WordInterface.dynSession`. -/
theorem isCostBounded_liftDynParty (dSID : Decoder encSID) {α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    {prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α} {B : ℕ}
    (hp : OracleComp.IsCostBounded
      (WordInterface.net (WordPort.dynParty dSID subParty)).requestCost prog B) :
    OracleComp.IsCostBounded
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)).requestCost
      (liftDynParty (NQ := NQ) (NR := NR) prog) B := by
  induction hp with
  | pure a k => exact .pure a k
  | liftBind q cont k _ ih =>
    cases q with
    | inl m => exact OracleComp.IsCostBounded.liftBind (Sum.inl m) _ k ih
    | inr c =>
      exact OracleComp.IsCostBounded.liftBind
        (cost := (WordInterface.dynSession dSID
          (WordInterface.protocol subParty subNet)).requestCost)
        (Sum.inr (c.sid, Sum.inl (c.party, c.input))) _ k ih

/-- Transport a per-activation `WordInterface.requestCost` bound on a dynamic-SID hybrid machine `M`
through `dynHybridWrap` onto `WordInterface.dynSession` and `WordPort.dynNet`. -/
theorem isCostBounded_dynHybridWrap_handle {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (M : Machine (dynPartySpec SID n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (budget : ℕ)
    (req : (WordInterface.protocol party (WordPort.dynNet dSID net subNet)).Channel × List Bool)
    (s : M.State)
    (hinl : req.1 = .inl () → OracleComp.IsCostBounded
      (WordInterface.net (WordPort.dynParty dSID subParty)).requestCost
      ((M.handle (.inl (party.queryDecoder.decode req.2))).run s) budget)
    (houter : ∀ nq, req.1 = .inr () →
      (WordPort.dynNet dSID net subNet).queryDecoder.decode req.2 = .outer nq →
      OracleComp.IsCostBounded
        (WordInterface.net (WordPort.dynParty dSID subParty)).requestCost
        ((M.handle (.inr nq)).run s) budget)
    (hsub : ∀ sid sq, req.1 = .inr () →
      (WordPort.dynNet dSID net subNet).queryDecoder.decode req.2 = .sub sid sq →
      (encProd encSID encBits (sid, subNet.query sq)).length + 1 ≤ budget) :
    OracleComp.IsCostBounded
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)).requestCost
      (((dynHybridWrap (NQ := NQ) (NR := NR) M).handle
        ((WordInterface.protocol party (WordPort.dynNet dSID net subNet)).decodeQuery
          req.1 req.2)).run s)
      budget := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact isCostBounded_liftDynParty dSID subParty subNet (hinl rfl)
  · change OracleComp.IsCostBounded _
      (((dynHybridWrap (NQ := NQ) (NR := NR) M).handle
        (.inr ((WordPort.dynNet dSID net subNet).queryDecoder.decode w))).run s) budget
    cases hq : (WordPort.dynNet dSID net subNet).queryDecoder.decode w with
    | outer nq =>
      change OracleComp.IsCostBounded _
        (liftDynParty ((Sum.inl <$> M.handle (.inr nq)).run s)) _
      refine isCostBounded_liftDynParty dSID subParty subNet ?_
      rw [StateT.run_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (houter nq rfl hq)
    | sub sid sq =>
      change OracleComp.IsCostBounded _
        ((StateT.lift (Sum.inr <$> ProbOracleComp.query
          (spec := SSP.dynSessionSpec SID (protocolSpec n SubIn SubOut NQ NR))
          (sid, Sum.inr sq))).run s) _
      simp only [StateT.run_lift, bind_pure_comp, Functor.map_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query
          (cost := (WordInterface.dynSession dSID
            (WordInterface.protocol subParty subNet)).requestCost)
          (Sum.inr (sid, Sum.inr sq))).mono (hsub sid sq rfl hq))

private def dynWrapSubCost (dSID : Decoder encSID)
    (subNet : WordPort NQ NR) (w : List Bool) : ℕ :=
  (encProd encSID encBits
    (dSID.decode (undelimit w.tail),
      subNet.query (subNet.queryDecoder.decode (dropDelimited w.tail)))).length + 1

private theorem computable_dynWrapSubCost {SID : Type} {encSID : SID ↪ List Bool}
    (dSID : Decoder encSID) (subNet : WordPort NQ NR) :
    ComputableInPolyTime (dynWrapSubCost dSID subNet) encBits encUnary := by
  have hsid := dSID.computableInPolyTime
  have hsub := subNet.queryDecoder.computableInPolyTime.encoding_comp
  have hp : ComputableInPolyTime
      (fun w : List Bool =>
        (dSID.decode (undelimit w.tail),
          subNet.query (subNet.queryDecoder.decode (dropDelimited w.tail))))
      encBits (encProd encSID encBits) := by realize_ppt
  have hl := (ComputableInPolyTime.encoding_length (encProd encSID encBits)).comp hp
  unfold dynWrapSubCost
  realize_ppt

private theorem sends_dynHybridWrap (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (budget : PPTParam n → List Bool → ℕ)
    (sends : ∀ (p : PPTParam n) (req : (WordInterface.protocol party net).Channel × List Bool)
      (s : (ρ p.secParam p.corrupted).State),
      OracleComp.IsCostBounded
        (WordInterface.net (WordPort.dynParty dSID subParty)).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s)
        (budget p req.2))
    (p : PPTParam n)
    (req : (WordInterface.protocol party (WordPort.dynNet dSID net subNet)).Channel × List Bool)
    (s : (ρ p.secParam p.corrupted).State) :
    OracleComp.IsCostBounded
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)).requestCost
      (((dynHybridWrap (NQ := NQ) (NR := NR) (ρ p.secParam p.corrupted)).handle
        ((WordInterface.protocol party (WordPort.dynNet dSID net subNet)).decodeQuery
          req.1 req.2)).run s)
      (budget p req.2 + budget p req.2.tail + dynWrapSubCost dSID subNet req.2) := by
  refine isCostBounded_dynHybridWrap_handle dSID party net subParty subNet _ _ req s
    (fun _ => (sends p (.inl (), req.2) s).mono (by dsimp only; omega))
    (fun nq _ hq => ?_) (fun sid sq _ hq => ?_)
  · dsimp only [WordPort.dynNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
      Decoder.map, Decoder.sum, Equiv.coe_fn_symm_mk] at hq
    cases hh : req.2.headD false <;> simp only [hh, Bool.false_eq_true, ↓reduceIte,
      DynNetQ.outer.injEq, reduceCtorEq] at hq
    subst hq
    exact (sends p (.inr (), req.2.tail) s).mono (by dsimp only; omega)
  · dsimp only [WordPort.dynNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
      Decoder.map, Decoder.sum, Decoder.pair, Equiv.coe_fn_symm_mk] at hq
    cases hh : req.2.headD false <;> simp only [hh, Bool.false_eq_true, ↓reduceIte,
      DynNetQ.sub.injEq, reduceCtorEq] at hq
    rcases hq with ⟨rfl, rfl⟩
    dsimp only [dynWrapSubCost]
    omega

/-- Uniform strict-PPT certificate for `composeDynWord ρ σ` over a globally reply-bounded
strict-PPT subroutine `σ`, given a polynomially bounded per-activation `WordInterface.requestCost`
budget on `ρ`. Does not require `ρ`'s growth bound to be independent of `PPTParam.replyBound`. -/
theorem composeDynWord_isPPT_of_replyBounded [DecidableEq SID] (dSID : Decoder encSID)
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hσ : σ.IsPPT subParty nq)
    (hσR : Machine.IsReplyBounded σ WordInterface.empty (WordInterface.protocol subParty nq))
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits x).length)
      (fun x => budget x.1 x.2))
    (sends : ∀ (p : PPTParam n) (req : (WordInterface.protocol party net).Channel × List Bool)
      (s : (ρ p.secParam p.corrupted).State),
      OracleComp.IsCostBounded
        (WordInterface.net (WordPort.dynParty dSID subParty)).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s)
        (budget p req.2)) :
    (composeDynWord ρ σ).IsPPT party (WordPort.dynNet dSID net (WordPort.sum subParty nq)) := by
  obtain ⟨certρ⟩ := hρ
  obtain ⟨certσ⟩ := hσ
  let subNet := WordPort.sum subParty nq
  have htail : ComputableInPolyTime (fun x : PPTParam n × List Bool => (x.1, x.2.tail))
      (encParamReq n) (encParamReq n) := by realize_ppt
  have hsubB := (computable_dynWrapSubCost dSID subNet).polyBounded.comp
    (g := Prod.snd) (ComputableInPolyTime.snd (encPPTParam n) encBits).polyBounded_length
  have hB : PolyBounded (fun x : PPTParam n × List Bool => (encParamReq n x).length)
      (fun x => budget x.1 x.2 + budget x.1 x.2.tail + dynWrapSubCost dSID subNet x.2) :=
    (hbudget.add (hbudget.comp htail.polyBounded_length)).add hsubB
  have hrouterR : Machine.IsReplyBounded (fun κ C => dynSessionRouterWord (SID := SID) C (σ κ C))
      WordInterface.empty
      (WordInterface.dynSession dSID (WordInterface.protocol subParty subNet)) :=
    isReplyBounded_of_map_state (fun _ _ t sid => t.lookup sid)
      (fun κ C => parFinLazyWord_handle_map_state (corruptRouter C (σ κ C)))
      (isReplyBounded_parFinLazy dSID hσR.routeCorrupt)
  exact comp_of_replyBounded_cost
    ⟨certρ.dynHybridWrap dSID subNet⟩
    ⟨(certσ.routeCorrupt hsubParty).parFinLazyWord dSID⟩
    hrouterR (fun p w => budget p w + budget p w.tail + dynWrapSubCost dSID subNet w) hB
    (sends_dynHybridWrap dSID party net subParty subNet budget sends)

/-- Uniform strict-PPT certificate for `composeDynWord ρ σ` over a subroutine `σ` carrying a
`StepPolyBounded` certificate (covering ideal functionalities whose replies depend on stored state
and are not globally `Machine.IsReplyBounded`), when `ρ` has a steady certificate and a
polynomial-time computable per-activation `WordInterface.requestCost` budget. -/
theorem composeDynWord_isPPT_of_stepPolyBounded [DecidableEq SID] (dSID : Decoder encSID) {c d : ℕ}
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (certρ : PPTCertificate ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (steady : ∀ (p : PPTParam n) (b : ℕ) (w : List Bool),
      certρ.growth ⟨p.secParam, b, p.corrupted⟩ w ≤ certρ.growth p w)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary)
    (sends : ∀ (p : PPTParam n) (req : (WordInterface.protocol party net).Channel × List Bool)
      (s : (ρ p.secParam p.corrupted).State),
      OracleComp.IsCostBounded
        (WordInterface.net (WordPort.dynParty dSID subParty)).requestCost
        (((ρ p.secParam p.corrupted).handle
          ((WordInterface.protocol party net).decodeQuery req.1 req.2)).run s)
        (budget p req.2))
    {certσ : PPTCertificate σ WordInterface.empty (WordInterface.protocol subParty nq)}
    (hσ : StepPolyBounded certσ c d) :
    (composeDynWord ρ σ).IsPPT party (WordPort.dynNet dSID net (WordPort.sum subParty nq)) := by
  let subNet := WordPort.sum subParty nq
  let certR := certσ.routeCorrupt hsubParty
  let c' := c + (subParty.reply none).length + 1
  let d' := d + 1
  have hR : StepPolyBounded certR c' d' := fun p _ s _ hy =>
    have h' := hσ.mono (show c ≤ c' by omega) (Nat.le_succ d) p
    routeCorrupt_step_bounds (σ p.secParam p.corrupted) p.corrupted WordInterface.empty
      p.replyBound subParty nq
      (fun s => ((certσ.codec p.secParam p.corrupted).enc s).length)
      (fun L => c' * (L + 1) ^ d')
      (fun _ => Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d.succ_ne_zero) (by omega))
      (by simp only [Nat.zero_add, one_pow, mul_one, c']; omega) hy
      (fun i x _ r s' hr => h' (.inl (i, x)) s (r, s') hr)
      (fun bq _ r s' hr => h' (.inr bq) s (r, s') hr)
  let B (p : PPTParam n) (w : List Bool) : ℕ :=
    budget p w + budget p w.tail + dynWrapSubCost dSID subNet w
  have hB : ComputableInPolyTime (fun x : PPTParam n × List Bool => B x.1 x.2)
      (encParamReq n) encUnary := by
    have hsub := computable_dynWrapSubCost dSID subNet
    dsimp only [B]; realize_ppt
  let K (p : PPTParam n) (w : List Bool) : ℕ :=
    4 * B p w + 2 * certInitBound certR p + 2 * (c' * B p w ^ d') + 3
  have hK : ComputableInPolyTime (fun x : PPTParam n × List Bool => K x.1 x.2)
      (encParamReq n) encUnary := by
    have hinit := computable_certInitBound certR
    have hpow := (ComputableInPolyTime.unary_pow d').comp hB
    dsimp only [K]; realize_ppt
  refine (certρ.dynHybridWrap dSID subNet).isPPT_comp_of_steady_budget
    (certR.parFinLazyWord dSID)
    (fun p b w => by
      simp only [PPTCertificate.dynHybridWrap_growth]
      exact Nat.add_le_add (steady p b w) (steady p b w.tail))
    B K hB hK (sends_dynHybridWrap dSID party net subParty subNet budget sends)
    fun p w ⟨sid, e⟩ tbl y hfit hy => ?_
  let iR := WordInterface.protocol subParty subNet
  let sc := certR.codec p.secParam p.corrupted
  obtain ⟨st, r, st', hst, hr, rfl⟩ := mem_support_parFinLazyWord
    (corruptRouter p.corrupted (σ p.secParam p.corrupted)) p.replyBound sid e tbl hy
  obtain ⟨hrep, hsz⟩ := hR p e st (r, st') hr
  have hreq : (encProd encSID encBits (sid, iR.request e)).length + 1 ≤ B p w := hfit
  have hsidLe : (encSID sid).length ≤ B p w := by enc_len at hreq
  have hpowLe : c' * ((iR.request e).length + 1) ^ d' ≤ c' * B p w ^ d' :=
    Nat.mul_le_mul_left c' (Nat.pow_le_pow_left (by enc_len at hreq) d')
  have hsrc := hst.imp_right fun ⟨hn, hi⟩ => And.intro hn (certInitBound_le certR p hi)
  have hKmul : K p w ≤ K p w * ((encProd encSID encBits (sid, iR.request e)).length + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hstLe : (sc.enc st).length ≤
      ((assocTableCodec dSID sc).enc tbl).length + certInitBound certR p :=
    hsrc.elim
      (fun h => (length_le_encList_of_lookup_some encSID sc.enc h).trans (Nat.le_add_right _ _))
      (fun ⟨_, hi⟩ => hi.trans (Nat.le_add_left _ _))
  have hup := length_assocTableCodec_upsert_le dSID sc hsrc hsz
  rw [PPTCertificate.parFinLazyWord_codec]
  dsimp only [WordInterface.dynSession, iR, sc, subNet, K] at hrep hsz hpowLe hstLe hup hKmul ⊢
  exact ⟨by omega, hup.trans (Nat.add_le_add_left (by omega) _)⟩

end ComposeDynWord

/-! ### Word-state lazy parallel simulator `dynHybridSimWord` -/

section DynHybridSimWord

variable {SID : Type} {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {sub : WordPort (Fin n × SubIn) (Option SubOut)}
  {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}

/-- Association-list counterpart of `dynHybridSimMachine`: stores initialized per-session simulator
states in `List (SID × S.State)`, reads via `List.lookup`, and updates in place via
`Cslib.ForMathlib.List.upsertAssoc`. -/
@[expose] def dynHybridSimWordMachine [DecidableEq SID]
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁))) :
    Machine
      (netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)))
      (netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) where
  State := List (SID × S.State)
  init := pure []
  handle
    | .inl p => StateT.lift (outerReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inl p))
    | .inr (.outer q) => StateT.lift (outerReply <$> ProbOracleComp.query (spec := netSpec
        (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
        (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) (.inr (.outer q)))
    | .inr (.sub sid q) => fun tbl => do
        let st ← match tbl.lookup sid with
          | some st => pure st
          | none => ProbOracleComp.sample S.init
        liftDynSubNet sid
          ((fun x => (Sum.inr (Sum.inr x.1), upsertAssoc sid x.2 tbl)) <$> (S.handle q).run st)

/-- Association-list counterpart of `dynHybridSim`, admitting a `WordCodec` and `Adversary.IsPPT`
certificate over arbitrary (including infinite) `[DecidableEq SID]` with a total `Decoder`. -/
@[expose] def dynHybridSimWord [DecidableEq SID]
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)) :
    Adversary n
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂)) :=
  fun κ C => dynHybridSimWordMachine (S κ C)

private theorem liftDynSubNet_map
    {α β : Type} (sid : SID) (f : α → β)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid (f <$> prog) =
      f <$> liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid prog :=
  OracleComp.interpret_map _ f prog

private theorem dynHybridSimWordMachine_handle_map_state [DecidableEq SID]
    (S : Machine (netSpec (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
      (netSpec (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
    (q : RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
    (tbl : List (SID × S.State)) :
    ((dynHybridSimMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).handle q).run
        (fun sid => tbl.lookup sid) =
      Prod.map _root_.id (fun t : List (SID × S.State) => fun sid => t.lookup sid) <$>
        ((dynHybridSimWordMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          S).handle q).run tbl := by
  rcases q with p | oq | ⟨sid, sq⟩
  · simp only [dynHybridSimMachine, dynHybridSimWordMachine, StateT.run_lift, bind_pure_comp,
      Functor.map_map]
    rfl
  · simp only [dynHybridSimMachine, dynHybridSimWordMachine, StateT.run_lift, bind_pure_comp,
      Functor.map_map]
    rfl
  · dsimp only [dynHybridSimMachine, dynHybridSimWordMachine, StateT.run]
    cases tbl.lookup sid <;>
      (rw [map_bind]
       refine bind_congr fun st => ?_
       simp only [liftDynSubNet_map, Functor.map_map, Prod.map_apply, id_eq,
         lookup_upsertAssoc_eq_update])

/-- Exact program-level UC execution equality between `dynHybridSimWord S` and `dynHybridSim S`
against every protocol `φ`, static corruption set `C`, environment `Z`, security parameter `κ`, and
auxiliary word `z`. -/
theorem exec_dynHybridSimWord [DecidableEq SID]
    (φ : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂))
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ : ℕ) (z : List Bool) :
    exec φ (dynHybridSimWord S) C Z κ z = exec φ (dynHybridSim S) C Z κ z := by
  rw [exec_eq_exec_dummy φ (dynHybridSimWord S), exec_eq_exec_dummy φ (dynHybridSim S)]
  congr 1
  funext κ' z'
  dsimp only [absorbAdversary, Machine.link, liftAdversary, Machine.liftRight,
    dynHybridSimWord, dynHybridSim, dynHybridSimWordMachine, dynHybridSimMachine]
  simp only [ProbOracleComp.sample_pure, pure_bind]
  have hrun := Machine.runFrom_map_state
    (liftAdversary (In := In) (Out := Out)
      (dynHybridSimMachine (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (S κ' C)))
    (liftAdversary (In := In) (Out := Out)
      (dynHybridSimWordMachine (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (S κ' C)))
    (fun t sid => t.lookup sid)
    (fun q tbl => by
      rcases q with p | nq
      · rfl
      · exact (congrArg (Machine.liftRightProgram (partySpec n In Out))
          (dynHybridSimWordMachine_handle_map_state (S κ' C) nq tbl)).trans
            (Machine.liftRightProgram_map _ _ _))
    (Z κ' z') []
  exact ((congrArg (Prod.fst <$> ·) hrun).trans (Functor.map_map _ _ _)).symm

/-- Exact program-level UC execution equality for `compSim (dynHybridSimWord S) A` against
`compSim (dynHybridSim S) A`. -/
theorem exec_compSim_dynHybridSimWord [DecidableEq SID]
    (φ : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂))
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec φ (compSim (dynHybridSimWord S) A) C Z κ z =
      exec φ (compSim (dynHybridSim S) A) C Z κ z := by
  rw [exec_compSim, exec_compSim, exec_dynHybridSimWord]

/-- `dynHybridSimWord` preserves the exact polynomial call budget `2 * pS + 1` of
`dynHybridSim_polyBounded`. -/
theorem dynHybridSimWord_polyBounded [DecidableEq SID]
    {pS : Polynomial ℕ} (hS : S.PolyBounded pS) :
    (dynHybridSimWord (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S).PolyBounded (2 * pS + 1) := fun κ C =>
  isBounded_of_map_state (M₂ := dynHybridSim S κ C)
    (fun (t : List (SID × (S κ C).State)) sid => t.lookup sid) rfl
    (dynHybridSimWordMachine_handle_map_state (S κ C))
    (dynHybridSim_polyBounded hS κ C)

private def dynSubReplyWord
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then w.tail.tail
  else (WordPort.sum sub subNet).reply (.inl none)

private theorem dynSubReplyWord_length_le
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (b : ℕ) (w : List Bool) :
    (dynSubReplyWord sub subNet (List.take b w)).length ≤
      b + ((WordPort.sum sub subNet).reply (.inl none)).length := by
  dsimp only [dynSubReplyWord]
  split_ifs
  · have := List.length_take_le b w
    simp only [List.length_tail]
    omega
  · exact Nat.le_add_left _ _

private theorem decode_dynSubReplyWord (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) (w : List Bool) :
    (WordPort.sum sub subNet).replyDecoder.decode (dynSubReplyWord sub subNet w) =
      subReply ((dynOuterNetPort dSID party raw sub subNet).replyDecoder.decode w) :=
  (subNetPortMap party raw sub subNet).decodeReply_replyMap
    ((WordPort.sum sub subNet).queryDecoder.decode []) w

private noncomputable def dynSubNetPortMap (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) (sid : SID) :
    WordInterface.PortMap (WordInterface.net (WordPort.sum sub subNet))
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet)) where
  queryMap q := .inr (.sub sid q)
  replyBack _ r := subReply r
  channelMap _ := ()
  wordMap _ w := true :: true :: encProd encSID encBits (sid, w)
  replyMap _ := dynSubReplyWord sub subNet
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ w := decode_dynSubReplyWord dSID party raw sub subNet w
  wordMap_poly := by realize_ppt
  replyMap_poly := by dsimp only [dynSubReplyWord]; realize_ppt

private theorem liftDynSubNet_eq_adapt (dSID : Decoder encSID) {α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (sid : SID)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid prog =
      (dynSubNetPortMap dSID party raw sub subNet sid).adapt prog :=
  (OracleComp.substitute_eq_interpret _ prog).symm

private theorem support_lowerWith_liftDynSubNet (dSID : Decoder encSID) {α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (sid : SID) (b : ℕ)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet)) b
      (liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid prog)) ⊆
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (WordPort.sum sub subNet))
      (b + ((WordPort.sum sub subNet).reply (.inl none)).length) prog) := by
  rw [liftDynSubNet_eq_adapt dSID party raw sub subNet sid prog]
  exact support_lowerWith_portMap_subset (dynSubNetPortMap dSID party raw sub subNet sid)
    (fun _ w => dynSubReplyWord_length_le sub subNet b w) prog

private theorem dynSim_pass_reply_le (dSID : Decoder encSID) {σ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {bOut : PPTParam n → ℕ}
    (hleOut : ∀ (p : PPTParam n)
        (_ : RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))) w,
      ((dynOuterNetPort dSID party raw sub subNet₂).reply
        ((dynOuterNetPort dSID party raw sub subNet₂).replyDecoder.decode
          (List.take p.replyBound w))).length ≤ bOut p)
    {p : PPTParam n} {q₂ : RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))}
    {s : σ} {y : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) × σ}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂)) p.replyBound
      ((StateT.lift (outerReply <$> ProbOracleComp.query
        (spec := netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) q₂)).run s))) :
    ((dynOuterNetPort dSID party raw sub subNet₁).reply y.1).length ≤
      bOut p + ((party.reply none).length + 1) := by
  let net₂ := dynOuterNetPort dSID party raw sub subNet₂
  simp only [StateT.run_lift, bind_pure_comp, Functor.map_map, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map] at hy
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  obtain ⟨u, hu, rfl⟩ :=
    (WordInterface.net net₂).exists_word_of_mem_support_lowerWith_query p.replyBound q₂ hr
  have hle := hleOut p q₂ u
  rw [List.take_of_length_le hu] at hle
  dsimp only [WordInterface.net] at hle ⊢
  rcases hdec : net₂.replyDecoder.decode u with o | rm | _
  · rw [hdec] at hle
    exact hle.trans (Nat.le_add_right _ _)
  · rw [hdec] at hle
    exact hle.trans (Nat.le_add_right _ _)
  · exact Nat.le_add_left _ _

/-- `dynHybridSim` preserves `Machine.IsReplyBounded` over `dynOuterNetPort`. -/
theorem Machine.IsReplyBounded.dynHybridSim [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (hS : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    Machine.IsReplyBounded
      (UC.dynHybridSim (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂))
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₁)) := by
  let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
  obtain ⟨bS, hbS, hleS⟩ := hS
  obtain ⟨bOut, hbOut, hleOut⟩ := WordInterface.exists_polyBounded_reply_take (n := n)
    (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂))
  refine ⟨fun p => bS ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ + 2 +
      (bOut p + ((party.reply none).length + 1)), by growth_poly, fun p q s y hy => ?_⟩
  rcases q with qp | qm | ⟨sid, qs⟩
  · exact (dynSim_pass_reply_le dSID party raw sub subNet₁ subNet₂ hleOut hy).trans
      (Nat.le_add_left _ _)
  · exact (dynSim_pass_reply_le dSID party raw sub subNet₁ subNet₂ hleOut hy).trans
      (Nat.le_add_left _ _)
  · dsimp only [UC.dynHybridSim, dynHybridSimMachine, StateT.run] at hy
    obtain ⟨st, _, hrest⟩ := mem_support_lazyBind
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂)) p.replyBound (s sid)
      (S p.secParam p.corrupted).init
      (fun st => liftDynSubNet sid ((fun x => (Sum.inr (Sum.inr x.1),
        Function.update s sid (some x.2))) <$> (S p.secParam p.corrupted).handle qs st))
      (by cases h : s sid <;> (rw [h] at hy; exact hy))
    rw [liftDynSubNet_map, lowerWith_map] at hrest
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hrest
    have hz' := support_lowerWith_liftDynSubNet dSID party raw sub subNet₂ sid p.replyBound _ hz
    have hlen := hleS ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ qs st z hz'
    change ((WordPort.sum sub subNet₁).reply z.1).length ≤ _ at hlen
    change (true :: true :: (WordPort.sum sub subNet₁).reply z.1).length ≤ _
    simp only [List.length_cons]
    omega

/-- `dynHybridSimWord` preserves `Machine.IsReplyBounded` over `dynOuterNetPort`. -/
theorem Machine.IsReplyBounded.dynHybridSimWord [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (hS : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    Machine.IsReplyBounded
      (UC.dynHybridSimWord (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂))
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₁)) :=
  isReplyBounded_of_map_state (fun _ _ t sid => t.lookup sid)
    (fun κ C => dynHybridSimWordMachine_handle_map_state (S κ C))
    (hS.dynHybridSim dSID party raw)

private def dynPassQueryWord
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (w : List Bool) : List Bool :=
  if w.headD false then true :: false :: raw.query (raw.queryDecoder.decode w.tail.tail)
  else false :: party.query (party.queryDecoder.decode w.tail)

private def dynOuterReplyWord
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (u : List Bool) : List Bool :=
  if u.headD false then
    if u.tail.headD false then false :: party.reply none
    else true :: false :: raw.reply (raw.replyDecoder.decode u.tail.tail)
  else false :: party.reply (party.replyDecoder.decode u.tail)

private theorem dynOuterReplyWord_eq (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂) (u : List Bool) :
    dynOuterReplyWord party raw u =
      (dynOuterNetPort dSID party raw sub subNet₁).reply
        (outerReply ((dynOuterNetPort dSID party raw sub subNet₂).replyDecoder.decode u)) := by
  rcases u with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> rfl

private theorem dynHybridSimWord_pass_ppt (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    let iNet₂ := WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂)
    IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc (ch := Unit) n) (encProd encBits encBits)
      fun call =>
        let q₂ := iNet₂.decodeQuery () (dynPassQueryWord party raw call.request.payload)
        let sc := assocTableCodec dSID (cert.codec call.param.secParam call.param.corrupted)
        (fun repW => (dynOuterReplyWord party raw repW, sc.enc (sc.decode call.stateWord))) <$>
          (iNet₂.reply q₂ <$>
            ProbOracleComp.lowerWith iNet₂ call.param.replyBound (ProbOracleComp.query q₂)) := by
  intro iNet₂
  let eC := WordCodec.callEnc (ch := Unit) n
  have hparam := WordCodec.call_param_pt (n := n) (ch := Unit)
  have hpass : ComputableInPolyTime (dynPassQueryWord party raw) encBits encBits := by
    have := raw.queryDecoder.computableInPolyTime
    have := party.queryDecoder.computableInPolyTime
    unfold dynPassQueryWord
    realize_ppt
  have houter : ComputableInPolyTime (dynOuterReplyWord party raw) encBits encBits := by
    have := raw.replyDecoder.computableInPolyTime
    have := party.replyDecoder.computableInPolyTime
    unfold dynOuterReplyWord
    realize_ppt
  have hreq : ComputableInPolyTime
      (fun call : WordCodec.Call n Unit =>
        iNet₂.request (iNet₂.decodeQuery () (dynPassQueryWord party raw call.request.payload)))
      eC encBits :=
    (iNet₂.computable_requestNormalize.comp
      ((ComputableInPolyTime.const ()).prod (hpass.comp WordCodec.call_pay_pt))).of_enc_eq
      fun _ => (iNet₂.request_decodeQuery () _).2.symm
  have hq := iNet₂.isOraclePPTOn_lowerWith_query
    (ComputableInPolyTime.const (encIn := eC) (encOut := encFinite Unit) ()) hreq
    (by realize_ppt : ComputableInPolyTime
      (fun call : WordCodec.Call n Unit => call.param.replyBound) eC encUnary)
  have hst := (computable_assocTableCodec_normalize dSID cert.codec cert.normalize).comp
    ((hparam.comp (.fst eC encBits)).prod (WordCodec.call_sw_pt.comp (.fst eC encBits)))
  exact hq.map_with ((houter.comp (.snd eC encBits)).prod hst)

private def dynSubWordHandler (encSID : SID ↪ List Bool)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (sid : SID) (lim : ℕ) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  dynSubReplyWord sub subNet <$> (List.take lim <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), true :: true :: encProd encSID encBits (sid, req.2)))

private theorem simulate_map_query {ι₁ ι₂ α : Type} {I₁ : ι₁ → Type} {I₂ : ι₂ → Type}
    (h : (q : ι₁) → ProbOracleComp I₂ (I₁ q)) (q : ι₁) (f : I₁ q → α) :
    ProbOracleComp.simulate h (f <$> ProbOracleComp.query q) = f <$> h q :=
  (ProbOracleComp.simulate_map h f _).trans
    (congrArg (Functor.map f) (ProbOracleComp.simulate_query h q))

private theorem simulate_dynSubWordHandler_eq (dSID : Decoder encSID) {α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (sid : SID) (lim : ℕ)
    (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    ProbOracleComp.simulate (dynSubWordHandler encSID sub subNet sid lim)
      (ProbOracleComp.lowerWith (WordInterface.net (WordPort.sum sub subNet))
        (lim + ((WordPort.sum sub subNet).reply (.inl none)).length) prog) =
    ProbOracleComp.lowerWith (WordInterface.net (dynOuterNetPort dSID party raw sub subNet)) lim
      (liftDynSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) sid prog) := by
  rw [liftDynSubNet_eq_adapt dSID party raw sub subNet sid prog,
    ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, WordInterface.PortMap.adapt]
  refine (ProbOracleComp.simulate_simulate _ _ prog).trans
    (Eq.trans ?_ (ProbOracleComp.simulate_simulate _ _ prog).symm)
  refine congrArg (ProbOracleComp.simulate · prog) (funext fun j => ?_)
  simp only [WordInterface.lowerQuery, dynSubNetPortMap, Functor.map_map]
  refine (simulate_map_query _ _ _).trans (Eq.trans ?_ (simulate_map_query _ _ _).symm)
  simp only [dynSubWordHandler, Functor.map_map]
  exact congrArg (Functor.map · (ProbOracleComp.query
      (spec := fun _ : Unit × List Bool => List Bool)
      ((), true :: true :: encProd encSID encBits (sid, (WordPort.sum sub subNet).query j))))
    (funext fun w => (congrArg _ (List.take_of_length_le
      (dynSubReplyWord_length_le sub subNet lim w))).trans
      (decode_dynSubReplyWord dSID party raw sub subNet (List.take lim w)))

private theorem dynHybridSimWord_sub_ppt [DecidableEq SID] (dSID : Decoder encSID)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
    let subPort₁ := WordPort.sum sub subNet₁
    let subPort₂ := WordPort.sum sub subNet₂
    let runSession (call : WordCodec.Call n Unit) (stW : List Bool) :
        FunctionOracleComp Unit (List Bool × List Bool) :=
      (fun out : List Bool × List Bool => (true :: true :: out.1, out.2)) <$>
        ProbOracleComp.simulate
          (dynSubWordHandler encSID sub subNet₂
            (dSID.decode (undelimit call.request.payload.tail.tail)) call.param.replyBound)
          (wordHandle S (WordInterface.net subPort₂) (WordInterface.net subPort₁) cert.codec
            ⟨call.param.secParam, call.param.replyBound + c₀, call.param.corrupted⟩
            ((), dropDelimited call.request.payload.tail.tail) stW)
    IsOraclePPTOn (Operation := Unit) (WordCodec.callEnc (ch := Unit) n) (encProd encBits encBits)
      fun call =>
        let sid := dSID.decode (undelimit call.request.payload.tail.tail)
        (fun res =>
          (res.1, assocUpdateWord dSID (cert.codec call.param.secParam call.param.corrupted)
            call.stateWord sid res.2)) <$>
          (((rawAssocTable dSID call.stateWord).lookup sid).elim
            (ProbOracleComp.sample
              ((cert.codec call.param.secParam call.param.corrupted).enc <$>
                (S call.param.secParam call.param.corrupted).init))
            pure >>= runSession call) := by
  intro c₀ subPort₁ subPort₂ runSession
  let eC := WordCodec.callEnc (ch := Unit) n
  have hparam := WordCodec.call_param_pt (n := n) (ch := Unit)
  have hpay := WordCodec.call_pay_pt (n := n) (ch := Unit)
  have hsw := WordCodec.call_sw_pt (n := n) (ch := Unit)
  have hsid : ComputableInPolyTime
      (fun call : WordCodec.Call n Unit =>
        dSID.decode (undelimit call.request.payload.tail.tail)) eC encSID := by
    have := dSID.computableInPolyTime
    realize_ppt
  have hprep : ComputableInPolyTime
      (fun z : WordCodec.Call n Unit × List Bool =>
        ((⟨z.1.param.secParam, z.1.param.replyBound + c₀, z.1.param.corrupted⟩ : PPTParam n),
          ((), dropDelimited z.1.request.payload.tail.tail), z.2))
      (encProd eC encBits) (encHandlerCall (encPPTParam n) (encFinite Unit) encBits) := by
    unfold encHandlerCall; realize_ppt
  let hfn (z : WordCodec.Call n Unit × List Bool) (req : Unit × List Bool) :=
    dynSubWordHandler encSID sub subNet₂
      (dSID.decode (undelimit z.1.request.payload.tail.tail)) z.1.param.replyBound req
  have hhandler : IsOraclePPTOn (Operation := Unit)
      (encStatelessHandlerCall (encProd eC encBits) (encFinite Unit)) encBits
      (fun pair => hfn pair.1 pair.2) := by
    have hrep : ComputableInPolyTime (dynSubReplyWord sub subNet₂) encBits encBits := by
      unfold dynSubReplyWord
      realize_ppt
    unfold encStatelessHandlerCall hfn dynSubWordHandler
    realize_ppt
  have hsim := cert.handle.isOraclePPTOn_simulate (operationEncoding := encFinite Unit)
    (handler := hfn) hprep hhandler
  exact isOraclePPTOn_lazyTableStep (Op := Unit) dSID cert hparam hsw hsid
    (runSession := runSession) (hsim.map (by realize_ppt))

private theorem dynHybridSimWord_pass_eq [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (p : PPTParam n) (w sw : List Bool)
    {q₁ : RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))}
    {q₂ : RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))}
    (hqd : (dynOuterNetPort dSID party raw sub subNet₁).queryDecoder.decode w = q₁)
    (hqw : (dynOuterNetPort dSID party raw sub subNet₂).query q₂ = dynPassQueryWord party raw w)
    (hh : ((dynHybridSimWordMachine (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        (S p.secParam p.corrupted)).handle q₁).run
          ((assocTableCodec dSID (cert.codec p.secParam p.corrupted)).decode sw) =
      (StateT.lift (outerReply <$> ProbOracleComp.query
        (spec := netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) q₂)).run
          ((assocTableCodec dSID (cert.codec p.secParam p.corrupted)).decode sw)) :
    let iNet₁ := WordInterface.net (dynOuterNetPort dSID party raw sub subNet₁)
    let iNet₂ := WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂)
    let sc := assocTableCodec dSID (cert.codec p.secParam p.corrupted)
    (fun repW => (dynOuterReplyWord party raw repW, sc.enc (sc.decode sw))) <$>
        (iNet₂.reply (iNet₂.decodeQuery () (dynPassQueryWord party raw w)) <$>
          ProbOracleComp.lowerWith iNet₂ p.replyBound
            (ProbOracleComp.query (iNet₂.decodeQuery () (dynPassQueryWord party raw w)))) =
      wordHandle (dynHybridSimWord (SID := SID) (In := In) (Out := Out)
        (NetQ := NetQ) (NetR := NetR) S) iNet₂ iNet₁
        (fun κ C => assocTableCodec dSID (cert.codec κ C)) p ((), w) sw := by
  intro iNet₁ iNet₂ sc
  have hq₂ : iNet₂.decodeQuery () (dynPassQueryWord party raw w) = q₂ :=
    hqw ▸ (dynOuterNetPort dSID party raw sub subNet₂).queryDecoder.decode_enc q₂
  dsimp only [wordHandle, dynHybridSimWord]
  rw [hq₂, show iNet₁.decodeQuery () w = q₁ from hqd, hh]
  simp only [StateT.run_lift, bind_pure_comp, Functor.map_map]
  refine Eq.trans ?_ ((congrArg (Functor.map _) (lowerWith_map iNet₂ p.replyBound _ _)).trans
    (Functor.map_map _ _ _)).symm
  refine congrArg (fun f => f <$> ProbOracleComp.lowerWith iNet₂ p.replyBound
    (ProbOracleComp.query q₂)) (funext fun r => Prod.ext ?_ rfl)
  exact (dynOuterReplyWord_eq dSID party raw sub subNet₁ subNet₂ _).trans
    (congrArg (fun x => (dynOuterNetPort dSID party raw sub subNet₁).reply (outerReply x))
      ((dynOuterNetPort dSID party raw sub subNet₂).replyDecoder.decode_enc r))

private theorem decode_dynOuter_sub (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) (u : List Bool) :
    (WordInterface.net (dynOuterNetPort dSID party raw sub subNet)).decodeQuery ()
      (true :: true :: u) =
    .inr (.sub (dSID.decode (undelimit u))
      ((WordPort.sum sub subNet).queryDecoder.decode (dropDelimited u))) := rfl

private theorem dynHybridSimWord_handle_ppt [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    IsOraclePPTOn (encHandlerCall (encPPTParam n) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle
        (dynHybridSimWord (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
        (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂))
        (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₁))
        (fun κ C => assocTableCodec dSID (cert.codec κ C)) x.1 x.2.1 x.2.2) := by
  let eC := WordCodec.callEnc (ch := Unit) n
  have hpay := WordCodec.call_pay_pt (n := n) (ch := Unit)
  have hguard : ComputableInPolyTime
      (fun call : WordCodec.Call n Unit =>
        call.request.payload.headD false && call.request.payload.tail.headD false)
      eC encBool := by realize_ppt
  have hcond := IsOraclePPTOn.cond hguard
    (dynHybridSimWord_sub_ppt dSID sub subNet₁ subNet₂ cert)
    (dynHybridSimWord_pass_ppt dSID party raw sub subNet₁ subNet₂ cert)
  refine (hcond.preprocess (WordCodec.callEnc_of_handler n)).of_eq fun ⟨p, ⟨⟨⟩, w⟩, sw⟩ => ?_
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
  case cons.true.cons.true =>
    simp only [List.headD_cons, List.tail_cons, Bool.and_self, ↓reduceIte]
    let sid := dSID.decode (undelimit u)
    let sq := (WordPort.sum sub subNet₁).queryDecoder.decode (dropDelimited u)
    let iNet₂ := WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂)
    refine (lazyTableStep_eq iNet₂ p.replyBound dSID (cert.codec p.secParam p.corrupted)
      (S p.secParam p.corrupted).init sw sid
      (fun r => (dynOuterNetPort dSID party raw sub subNet₁).reply (.inr (.inr r)))
      (fun st => liftDynSubNet sid (((S p.secParam p.corrupted).handle sq).run st)) _
      fun stW => by
        dsimp only [wordHandle]
        refine (congrArg (Functor.map fun out : List Bool × List Bool =>
          (true :: true :: out.1, out.2)) (ProbOracleComp.simulate_map _ _ _)).trans ?_
        rw [Functor.map_map,
          simulate_dynSubWordHandler_eq dSID party raw sub subNet₂ sid p.replyBound]
        rfl).trans ?_
    dsimp only [wordHandle, dynHybridSimWord]
    rw [decode_dynOuter_sub]
    dsimp only [dynHybridSimWordMachine, StateT.run]
    cases ((assocTableCodec dSID (cert.codec p.secParam p.corrupted)).decode sw).lookup sid <;>
      · simp only [ProbOracleComp.lowerWith_bind, map_bind]
        refine bind_congr fun st => ?_
        simp only [liftDynSubNet_map, lowerWith_map, Functor.map_map]
        rfl
  all_goals
    simp only [List.headD, List.tail, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte]
    exact dynHybridSimWord_pass_eq dSID party raw sub subNet₁ subNet₂ cert p _ sw rfl rfl rfl

private theorem dynHybridSimWord_preserve [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (p : PPTParam n) (req : Unit × List Bool)
    (tbl : List (SID × (S p.secParam p.corrupted).State))
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle
      (dynHybridSimWord (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂))
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₁))
      (fun κ C => assocTableCodec dSID (cert.codec κ C)) p req
      ((assocTableCodec dSID (cert.codec p.secParam p.corrupted)).enc tbl))) :
    let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
    res.2.length ≤ ((assocTableCodec dSID (cert.codec p.secParam p.corrupted)).enc tbl).length +
      (4 * (encSID (dSID.decode (undelimit req.2.tail.tail))).length +
        2 * certInitBound cert p +
        2 * cert.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩
          (dropDelimited req.2.tail.tail) + 3) := by
  intro c₀
  let c := cert.codec p.secParam p.corrupted
  let iNet₂ := WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂)
  dsimp only [wordHandle] at hres
  rw [(assocTableCodec dSID c).decode_enc] at hres
  obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  rcases req with ⟨⟨⟩, w⟩
  have hpass : ∀ (q₂ : RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))) (g : ℕ),
      y ∈ OracleComp.support (ProbOracleComp.lowerWith iNet₂ p.replyBound
        ((StateT.lift (outerReply <$> ProbOracleComp.query
          (spec := netSpec (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
            (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) q₂)).run tbl)) →
      ((assocTableCodec dSID c).enc y.2).length ≤
        ((assocTableCodec dSID c).enc tbl).length + g := fun _ _ h => by
    simp only [StateT.run_lift, bind_pure_comp, Functor.map_map, lowerWith_map] at h
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    exact Nat.le_add_right _ _
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
  case cons.true.cons.true =>
    rw [decode_dynOuter_sub] at hy
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run] at hy
    let sid := dSID.decode (undelimit u)
    let sq := (WordPort.sum sub subNet₁).queryDecoder.decode (dropDelimited u)
    obtain ⟨st, hst, hrest⟩ := mem_support_lazyBind iNet₂ p.replyBound (tbl.lookup sid)
      (S p.secParam p.corrupted).init
      (fun st => liftDynSubNet sid ((fun x => (Sum.inr (Sum.inr x.1),
        upsertAssoc sid x.2 tbl)) <$> (S p.secParam p.corrupted).handle sq st))
      (by cases h : tbl.lookup sid <;> (change _ at hy; rw [show List.lookup
            (dSID.decode (undelimit u)) tbl = _ from h] at hy; exact hy))
    rw [liftDynSubNet_map, lowerWith_map] at hrest
    obtain ⟨z, hz, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hrest
    have hz' := support_lowerWith_liftDynSubNet dSID party raw sub subNet₂ sid p.replyBound _ hz
    have hstep := preserve_of_mem_lowerWith cert
      ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ ((), dropDelimited u) rfl hz'
    exact length_assocTableCodec_upsert_le dSID c
      (hst.imp_right fun ⟨hn, hi⟩ => ⟨hn, certInitBound_le cert p hi⟩) hstep
  all_goals exact hpass _ _ hy

/-- Library construction (no cited definition): lift a single-session simulator's `PPTCertificate`
through `dynHybridSimWord` onto `dynOuterNetPort` using `assocTableCodec`. -/
noncomputable def PPTCertificate.dynHybridSimWord [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    PPTCertificate
      (UC.dynHybridSimWord (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₂))
      (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₁)) :=
  let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
  { codec := fun κ C => assocTableCodec dSID (cert.codec κ C)
    init := isPPTOn_assocTableCodec_init dSID cert.codec
    handle := dynHybridSimWord_handle_ppt dSID party raw sub subNet₁ subNet₂ cert
    normalize := computable_assocTableCodec_normalize dSID cert.codec cert.normalize
    growth := fun p w =>
      4 * (encSID (dSID.decode (undelimit w.tail.tail))).length +
        2 * certInitBound cert p +
        2 * cert.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩
          (dropDelimited w.tail.tail) + 3
    growth_poly := polyBounded_assocGrowth dSID cert
      (fun p => ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩) (by realize_ppt)
      (fun w => w.tail.tail) (by realize_ppt)
    preserve := dynHybridSimWord_preserve dSID party raw sub subNet₁ subNet₂ cert }

/-- Codec equation for `PPTCertificate.dynHybridSimWord`. -/
@[simp] theorem PPTCertificate.dynHybridSimWord_codec [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (κ : ℕ) (C : Finset (Fin n)) :
    (cert.dynHybridSimWord dSID party raw).codec κ C =
      assocTableCodec dSID (cert.codec κ C) := by
  dsimp only [PPTCertificate.dynHybridSimWord]

/-- `dynHybridSimWord` preserves `Adversary.IsPPT` for any single-session simulator `S` and outer
word ports. -/
theorem Adversary.IsPPT.dynHybridSimWord [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (hS : S.IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁)) :
    (UC.dynHybridSimWord (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
      S).IsPPT
      (dynOuterNetPort dSID party raw sub subNet₂)
      (dynOuterNetPort dSID party raw sub subNet₁) :=
  let ⟨cert⟩ := hS
  ⟨cert.dynHybridSimWord dSID party raw⟩

/-- Uniform strict-PPT closure of `compSim (dynHybridSimWord S) A` for any reply-bounded strict-PPT
single-session simulator `S` and any strict-PPT adversary `A` whose per-activation
`WordInterface.requestCost` is polynomially bounded in `(p, req)` (without requiring `A`'s growth
bound to ignore `PPTParam.replyBound`). -/
theorem isPPT_compSim_dynHybridSimWord_of_cost [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (hA : A.IsPPT (dynOuterNetPort dSID party raw sub subNet₁) control)
    (budget : PPTParam n → List Bool → ℕ)
    (hbudget : PolyBounded (fun x : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits x).length)
      (fun x => budget x.1 x.2))
    (sends : ∀ (p : PPTParam n) (req : List Bool) (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded
        (WordInterface.net (dynOuterNetPort dSID party raw sub subNet₁)).requestCost
        (((A p.secParam p.corrupted).handle (control.queryDecoder.decode req)).run s)
        (budget p req)) :
    (compSim (dynHybridSimWord S) A).IsPPT
      (dynOuterNetPort dSID party raw sub subNet₂) control :=
  comp_of_replyBounded_cost hA (hS.dynHybridSimWord dSID party raw)
    (hSR.dynHybridSimWord dSID party raw) budget hbudget (fun p req s => sends p req.2 s)

/-- Uniform strict-PPT closure of `compSim (dynHybridSimWord S) A` for any reply-bounded strict-PPT
single-session simulator `S` and any `SteadyAdversaryAdmissible` adversary `A` (`#5293`). -/
theorem isPPT_compSim_dynHybridSimWord [DecidableEq SID] (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (hA : SteadyAdversaryAdmissible (dynOuterNetPort dSID party raw sub subNet₁) control A) :
    (compSim (dynHybridSimWord S) A).IsPPT
      (dynOuterNetPort dSID party raw sub subNet₂) control := by
  obtain ⟨certA, _⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  exact isPPT_compSim_dynHybridSimWord_of_cost dSID party raw hS hSR ⟨certA⟩ budget
    hbudget.polyBounded hsends

end DynHybridSimWord

end Cslib.Crypto.Protocols.UC
