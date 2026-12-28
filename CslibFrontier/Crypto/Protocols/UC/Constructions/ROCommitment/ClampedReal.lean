/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.SimStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Clamped Random-Oracle Proxy and Strict-PPT Certificate for `roCommitProtocol`

Defines `Cslib.Crypto.Protocols.UC.roCommitClamped`, a `2 ^ outBits κ`-output-clamped variant of
`Cslib.Crypto.Protocols.UC.roCommitProtocol` backed by `Cslib.Crypto.Protocols.UC.roFixedDyadic` and
`Cslib.Crypto.Protocols.UC.evalClampedRO`, along with its decoder-backed word encodings, single-step
`ProbComp` semantics (`Cslib.Crypto.Protocols.UC.clampedPartyStep`,
`Cslib.Crypto.Protocols.UC.clampedNetStep`), and uniform strict-PPT certificate
`Cslib.Crypto.Protocols.UC.roCommitClamped_isPPT`. This internal helper module is privately
imported by `CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.ExecCut` (#10521).

## Main definitions

* `Cslib.Crypto.Protocols.UC.RealSt`: real hybrid protocol state (`CommitterState`,
  `ROReceiverState`, and `RandomOracleState`).
* `Cslib.Crypto.Protocols.UC.evalClampedRO`: clamped random-oracle lookup step.
* `Cslib.Crypto.Protocols.UC.roFixedDyadic`: ideal clamped random-oracle functionality.
* `Cslib.Crypto.Protocols.UC.roCommitClamped`: clamped hybrid protocol over `roFixedDyadic`.
* `Cslib.Crypto.Protocols.UC.encROQuery`, `Cslib.Crypto.Protocols.UC.encComm`,
  `Cslib.Crypto.Protocols.UC.decComm`, `Cslib.Crypto.Protocols.UC.encRec`,
  `Cslib.Crypto.Protocols.UC.decRec`, `Cslib.Crypto.Protocols.UC.encRO`,
  `Cslib.Crypto.Protocols.UC.decRO`, `Cslib.Crypto.Protocols.UC.encRealSt`,
  `Cslib.Crypto.Protocols.UC.decRealSt`: binary word encodings and total decoders for `RealSt`.
* `Cslib.Crypto.Protocols.UC.clampedPartyStep`, `Cslib.Crypto.Protocols.UC.clampedNetStep`:
  single-step `ProbComp` semantics of `roCommitClamped` on party and full-network queries.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_evalClampedRO`: exact `PMF` formula for `evalClampedRO`.
* `Cslib.Crypto.Protocols.UC.isPPTOn_evalClampedRO`: strict-PPT certificate for `evalClampedRO`.
* `Cslib.Crypto.Protocols.UC.isPPTOn_clampedPartyStep`,
  `Cslib.Crypto.Protocols.UC.isPPTOn_clampedNetStep`: strict-PPT certificates for the party and
  network transitions of `roCommitClamped`.
* `Cslib.Crypto.Protocols.UC.roCommitClamped_preserve`,
  `Cslib.Crypto.Protocols.UC.roCommitClamped_init_isPPT`,
  `Cslib.Crypto.Protocols.UC.roCommitClamped_handle_isPPT`,
  `Cslib.Crypto.Protocols.UC.roCommitClamped_isPPT`: state-growth, initialization, handler, and
  uniform strict-PPT certificates for `roCommitClamped` on
  `(fcomPartyPort, roCommitFullNetPort)`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Clamped RO lookup step returning `0` on any pre-existing out-of-range cache entry. -/
@[expose] public noncomputable def evalClampedRO (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (s : RandomOracleState ROCommitQuery ℕ) :
    ProbComp (ℕ × RandomOracleState ROCommitQuery ℕ) :=
  match s.cache.lookup q with
  | some v => pure (if v < 2 ^ outBits κ then v else 0, s)
  | none => do
    let v ← dyadicSample outBits κ
    pure (v, { s with cache := (q, v) :: s.cache })

/-- Ideal clamped random-oracle subroutine whose lookup step uses `evalClampedRO`. -/
@[expose] public noncomputable def roFixedDyadic (outBits : ℕ → ℕ) :
    Protocol 2 ROCommitQuery ℕ ROCommitQuery ℕ :=
  fun κ _ =>
    { State := RandomOracleState ROCommitQuery ℕ
      init := pure { secParam := κ, cache := [] }
      handle := fun q s =>
        match q with
        | .inl (_, x) =>
          ProbOracleComp.sample ((fun (v, s') => (some v, s')) <$> evalClampedRO outBits κ x s)
        | .inr x => ProbOracleComp.sample (evalClampedRO outBits κ x s) }

/-- Real hybrid commitment protocol composed with the clamped random oracle `roFixedDyadic`. -/
@[expose] public noncomputable def roCommitClamped (saltBits outBits : ℕ → ℕ) :
    Protocol 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR :=
  compose (roCommitHybrid saltBits) (roFixedDyadic outBits)

/-- Combined real hybrid state of `roCommitClamped` across committer, receiver, and RO. -/
public abbrev RealSt :=
  (CommitterState ℕ ROCommitQuery × ROReceiverState) × RandomOracleState ROCommitQuery ℕ

private port_equiv commStateEquiv :
    CommitterState ℕ ROCommitQuery ≃ Option (Bool × (ℕ × ROCommitQuery)) where
  | .idle <=> none
  | .committed h o <=> some (false, (h, o))
  | .opened h o <=> some (true, (h, o))

private port_equiv recStateEquiv : ROReceiverState ≃ Option (Bool ⊕ ℕ) where
  | .waiting <=> none
  | .committed h <=> some (.inr h)
  | .opened b <=> some (.inl b)

private def roStateEquiv :
    RandomOracleState ROCommitQuery ℕ ≃ ℕ × List (ROCommitQuery × ℕ) where
  toFun s := (s.secParam, s.cache)
  invFun p := { secParam := p.1, cache := p.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Binary encoding of random-oracle commitment queries `(b, r) : Bool × ℕ`. -/
abbrev encROQuery : ROCommitQuery ↪ List Bool :=
  encProd encBool encNat

private def decROQuery : Decoder encROQuery :=
  Decoder.pair Decoder.bool Decoder.nat

/-- Binary encoding of `CommitterState ℕ ROCommitQuery`. -/
def encComm : CommitterState ℕ ROCommitQuery ↪ List Bool :=
  commStateEquiv.toEmbedding.trans
    (encSilentOption (encProd encBool (encProd encNat encROQuery)))

/-- Total polynomial-time decoder for `encComm`. -/
def decComm : Decoder encComm :=
  Decoder.mapEquiv
    (Decoder.option (Decoder.pair Decoder.bool (Decoder.pair Decoder.nat decROQuery)))
    commStateEquiv

/-- Binary encoding of `ROReceiverState`. -/
def encRec : ROReceiverState ↪ List Bool :=
  recStateEquiv.toEmbedding.trans (encSilentOption (encSum encBool encNat))

/-- Total polynomial-time decoder for `encRec`. -/
def decRec : Decoder encRec :=
  Decoder.mapEquiv (Decoder.option (Decoder.sum Decoder.bool Decoder.nat)) recStateEquiv

/-- Binary encoding of `RandomOracleState ROCommitQuery ℕ`. -/
def encRO : RandomOracleState ROCommitQuery ℕ ↪ List Bool :=
  roStateEquiv.toEmbedding.trans
    (encProd encNat (encList (encProd encROQuery encNat)))

/-- Total polynomial-time decoder for `encRO`. -/
def decRO : Decoder encRO :=
  Decoder.mapEquiv
    (Decoder.pair Decoder.nat (Decoder.list (Decoder.pair decROQuery Decoder.nat)))
    roStateEquiv

/-- Binary encoding of `RealSt`. -/
abbrev encRealSt : RealSt ↪ List Bool :=
  encProd (encProd encComm encRec) encRO

/-- Total polynomial-time decoder for `encRealSt`. -/
def decRealSt : Decoder encRealSt :=
  Decoder.pair (Decoder.pair decComm decRec) decRO

@[local fun_prop] private theorem cpt_toROState :
    ComputableInPolyTime roStateEquiv encRO
      (encProd encNat (encList (encProd encROQuery encNat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop] private theorem cpt_ofROState :
    ComputableInPolyTime roStateEquiv.symm
      (encProd encNat (encList (encProd encROQuery encNat))) encRO :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop] private theorem cpt_roSec {α : Type} {ea : α ↪ List Bool}
    {f : α → RandomOracleState ROCommitQuery ℕ} (hf : ComputableInPolyTime f ea encRO) :
    ComputableInPolyTime (fun x => (f x).secParam) ea encNat := by
  change ComputableInPolyTime (fun x => (roStateEquiv (f x)).1) ea encNat
  realize_ppt

@[local fun_prop] private theorem cpt_roCache {α : Type} {ea : α ↪ List Bool}
    {f : α → RandomOracleState ROCommitQuery ℕ} (hf : ComputableInPolyTime f ea encRO) :
    ComputableInPolyTime (fun x => (f x).cache) ea (encList (encProd encROQuery encNat)) := by
  change ComputableInPolyTime (fun x => (roStateEquiv (f x)).2) ea
    (encList (encProd encROQuery encNat))
  realize_ppt

@[local fun_prop] private theorem cpt_roMk {α : Type} {ea : α ↪ List Bool}
    {fs : α → ℕ} {fc : α → List (ROCommitQuery × ℕ)}
    (hs : ComputableInPolyTime fs ea encNat)
    (hc : ComputableInPolyTime fc ea (encList (encProd encROQuery encNat))) :
    ComputableInPolyTime (fun x => ({ secParam := fs x, cache := fc x } :
      RandomOracleState ROCommitQuery ℕ)) ea encRO :=
  cpt_ofROState.comp (hs.prod hc)

@[local fun_prop] private theorem cpt_toCommState :
    ComputableInPolyTime commStateEquiv encComm
      (encSilentOption (encProd encBool (encProd encNat encROQuery))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop] private theorem cpt_ofCommState {α : Type} {ea : α ↪ List Bool}
    {f : α → Option (Bool × (ℕ × ROCommitQuery))}
    (hf : ComputableInPolyTime f ea
      (encSilentOption (encProd encBool (encProd encNat encROQuery)))) :
    ComputableInPolyTime (fun x => commStateEquiv.symm (f x)) ea encComm :=
  (ComputableInPolyTime.of_eq (f := commStateEquiv.symm) (encIn := encSilentOption _)
    (encOut := encComm) fun x =>
      congrArg (encSilentOption (encProd encBool (encProd encNat encROQuery)))
        (commStateEquiv.apply_symm_apply x)).comp hf

@[local fun_prop] private theorem cpt_toRecState :
    ComputableInPolyTime recStateEquiv encRec (encSilentOption (encSum encBool encNat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

@[local fun_prop] private theorem cpt_ofRecState {α : Type} {ea : α ↪ List Bool}
    {f : α → Option (Bool ⊕ ℕ)}
    (hf : ComputableInPolyTime f ea (encSilentOption (encSum encBool encNat))) :
    ComputableInPolyTime (fun x => recStateEquiv.symm (f x)) ea encRec :=
  (ComputableInPolyTime.of_eq (f := recStateEquiv.symm) (encIn := encSilentOption _)
    (encOut := encRec) fun x =>
      congrArg (encSilentOption (encSum encBool encNat))
        (recStateEquiv.apply_symm_apply x)).comp hf

private theorem length_encComm_eq_opened (h : ℕ) (o : ROCommitQuery) :
    (encComm (.opened h o)).length = (encComm (.committed h o)).length := rfl

private theorem length_encComm_committed_le (h : ℕ) (b : Bool) (r sb ob : ℕ)
    (hh : h < 2 ^ ob) (hr : r < 2 ^ sb) :
    (encComm (.committed h (b, r))).length ≤ 2 * ob + sb + 8 := by
  have h1 := length_encNat_le_of_lt_two_pow hh
  have h2 := length_encNat_le_of_lt_two_pow hr
  change (encSilentOption (encProd encBool (encProd encNat encROQuery))
    (some (false, h, (b, r)))).length ≤ 2 * ob + sb + 8
  enc_len [encROQuery]

private theorem length_encRec_committed_le (h : ℕ) :
    (encRec (.committed h)).length ≤ (encNat h).length + 2 := by
  change (encSilentOption (encSum encBool encNat) (some (.inr h))).length ≤ (encNat h).length + 2
  enc_len

private theorem length_encRec_opened_le (b : Bool) :
    (encRec (.opened b)).length ≤ 6 := by
  change (encSilentOption (encSum encBool encNat) (some (.inl b))).length ≤ 6
  enc_len

private theorem length_encRO_cons_le (q : ROCommitQuery) (v : ℕ)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    (encRO { ro with cache := (q, v) :: ro.cache }).length ≤
      (encRO ro).length + 4 * (encROQuery q).length + 2 * (encNat v).length + 3 := by
  change (encProd encNat (encList (encProd encROQuery encNat))
    (ro.secParam, (q, v) :: ro.cache)).length ≤
      (encProd encNat (encList (encProd encROQuery encNat)) (ro.secParam, ro.cache)).length +
        4 * (encROQuery q).length + 2 * (encNat v).length + 3
  enc_len [encROQuery]

private theorem length_encRealSt (c : CommitterState ℕ ROCommitQuery) (r : ROReceiverState)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    (encRealSt ((c, r), ro)).length =
      4 * (encComm c).length + 2 * (encRec r).length + (encRO ro).length + 3 := by
  enc_len [encRealSt]

public theorem eval_evalClampedRO (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    (evalClampedRO outBits κ q ro).eval =
      match ro.cache.lookup q with
      | some v => PMF.pure (if v < 2 ^ outBits κ then v else 0, ro)
      | none =>
        (dyadicSample outBits κ).eval.map fun v =>
          (v, { ro with cache := (q, v) :: ro.cache }) := by
  cases h : ro.cache.lookup q with
  | some v => simp only [evalClampedRO, h, ProbComp.eval_pure]
  | none =>
    simp only [evalClampedRO, h, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def]

private theorem support_evalClampedRO (outBits : ℕ → ℕ) (κ : ℕ) (q : ROCommitQuery)
    (ro : RandomOracleState ROCommitQuery ℕ) {v : ℕ}
    {ro' : RandomOracleState ROCommitQuery ℕ}
    (hv : (v, ro') ∈ (evalClampedRO outBits κ q ro).eval.support) :
    v < 2 ^ outBits κ ∧ ro'.secParam = ro.secParam ∧
      (encRO ro').length ≤
        (encRO ro).length + 4 * (encROQuery q).length + 2 * outBits κ + 3 := by
  rw [eval_evalClampedRO] at hv
  cases hl : ro.cache.lookup q with
  | some u =>
    simp only [hl, PMF.mem_support_pure_iff, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨?_, rfl, by omega⟩
    split_ifs with hlt
    · exact hlt
    · exact Nat.two_pow_pos _
  | none =>
    simp only [hl, PMF.mem_support_map_iff, Prod.mk.injEq] at hv
    obtain ⟨w, hw, rfl, rfl⟩ := hv
    have hlt := ROCommitmentInternal.lt_two_pow_dyadic hw
    have hlen := length_encNat_le_of_lt_two_pow hlt
    have hro := length_encRO_cons_le q w ro
    exact ⟨hlt, rfl, by omega⟩

private theorem isPPTOn_dyadicSample_local {α : Type} {ea : α ↪ List Bool} {bits : ℕ → ℕ}
    {f : α → ℕ} (hb : ComputableInPolyTime bits encUnary encUnary)
    (hf : ComputableInPolyTime f ea encUnary) :
    IsPPTOn ea encNat fun a => dyadicSample bits (f a) :=
  (ComputableInPolyTime.sampleBinaryNat (hb.comp hf)).congr fun a =>
    (eval_dyadicSample_eq_sampleBinaryNat bits (f a)).symm

/-- Strict-PPT certificate for the clamped random-oracle step `evalClampedRO`. -/
public theorem isPPTOn_evalClampedRO {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd encUnary (encProd encROQuery encRO)) (encProd encNat encRO)
      fun x : ℕ × (ROCommitQuery × RandomOracleState ROCommitQuery ℕ) =>
        evalClampedRO ob x.1 x.2.1 x.2.2 := by
  let EIn := encProd encUnary (encProd encROQuery encRO)
  have _ := hp.outBits_poly
  have hlook := ComputableInPolyTime.listLookup_with
    (by realize_ppt : ComputableInPolyTime
      (fun x : ℕ × (ROCommitQuery × RandomOracleState ROCommitQuery ℕ) => x.2.2.cache)
      EIn (encList (encProd encROQuery encNat)))
    (by realize_ppt : ComputableInPolyTime
      (fun x : ℕ × (ROCommitQuery × RandomOracleState ROCommitQuery ℕ) => x.2.1) EIn encROQuery)
  have hhit : ComputableInPolyTime (fun x : _ => (x.2.2.cache.lookup x.2.1).isSome)
      EIn encBool :=
    (by realize_ppt : ComputableInPolyTime (fun o : Option ℕ => o.isSome)
      (encSilentOption encNat) encBool).comp hlook
  have hgetD := (by realize_ppt : ComputableInPolyTime (fun o : Option ℕ => o.getD 0)
    (encSilentOption encNat) encNat).comp hlook
  have _ : ComputableInPolyTime (fun n : ℕ => (encNat n).length) encNat encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.of_eq (f := encNat) fun _ => rfl)
  have hsome : ComputableInPolyTime (fun x : _ =>
      (if decide ((encNat ((x.2.2.cache.lookup x.2.1).getD 0)).length ≤ ob x.1) = true
        then (x.2.2.cache.lookup x.2.1).getD 0 else 0, x.2.2)) EIn (encProd encNat encRO) := by
    realize_ppt
  have hnone : IsPPTOn EIn (encProd encNat encRO) (fun x => do
      let v ← dyadicSample ob x.1
      pure (v, { x.2.2 with cache := (x.2.1, v) :: x.2.2.cache })) := by
    have hs := isPPTOn_dyadicSample_local hp.outBits_poly (by realize_ppt : ComputableInPolyTime
      (fun x : ℕ × (ROCommitQuery × RandomOracleState ROCommitQuery ℕ) => x.1) EIn encUnary)
    have hmap : ComputableInPolyTime
        (fun p : (ℕ × (ROCommitQuery × RandomOracleState ROCommitQuery ℕ)) × ℕ =>
          (p.2, { p.1.2.2 with cache := (p.1.2.1, p.2) :: p.1.2.2.cache }))
        (encProd EIn encNat) (encProd encNat encRO) := by realize_ppt
    refine (hs.map_with hmap).congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
  refine (IsPPTOn.cond hhit hsome.isPPTOn hnone).congr fun ⟨κ, q, ro⟩ => ?_
  cases hl : ro.cache.lookup q with
  | none =>
    simp only [evalClampedRO, hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure]
  | some v =>
    have hiff : ((encNat v).length ≤ ob κ) ↔ (v < 2 ^ ob κ) := by
      rw [length_encNat_eq_size]
      exact Nat.size_le
    simp only [evalClampedRO, hl, Option.isSome_some, Option.getD_some, decide_eq_true_eq,
      ↓reduceIte, ProbComp.eval_pure, hiff]

private theorem closeEval_runFrom_roFixedDyadic_query_bind {outBits : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) (rq : ROCommitQuery)
    {α : Type} (cont : Option ℕ → ProbOracleComp
      (protocolSpec 2 ROCommitQuery ℕ (RoutedNetQ 2 ROCommitQuery ROCommitQuery)
        (RoutedNetR ℕ ℕ)) α)
    (ro : RandomOracleState ROCommitQuery ℕ) :
    Machine.closeEval ((corruptRouter C (roFixedDyadic outBits κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery) (NetR := RoutedNetR ℕ ℕ)
          (ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ) (i, rq)) >>=
          cont) ro) =
      (evalClampedRO outBits κ rq ro).eval.bind fun (v, ro') =>
        Machine.closeEval
          ((corruptRouter C (roFixedDyadic outBits κ C)).runFrom (cont (some v)) ro') := by
  rw [liftParty_query, queryParty]
  erw [Machine.closeEval_runFrom_query_bind (corruptRouter C (roFixedDyadic outBits κ C)),
    corruptRouter_handle_inl_of_notMem _ _ hi]
  dsimp only [roFixedDyadic, StateT.run]
  erw [Machine.closeEval_sample, ProbComp.eval_map, PMF.bind_map]
  rfl

private theorem closeEval_runFrom_roFixedDyadic_pure {outBits : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {α β : Type} (x : α) (ro : RandomOracleState ROCommitQuery ℕ)
    (f : α × RandomOracleState ROCommitQuery ℕ → β) :
    PMF.map f (Machine.closeEval
        ((corruptRouter C (roFixedDyadic outBits κ C)).runFrom
          (liftParty (NetQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
            (NetR := RoutedNetR ℕ ℕ) (pure x)) ro)) =
      PMF.pure (f (x, ro)) := by
  erw [liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem closeEval_deliverOpen_ro {outBits : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (comm : CommitterState ℕ ROCommitQuery)
    (h : ℕ) (o : ROCommitQuery) (ro : RandomOracleState ROCommitQuery ℕ) :
    PMF.map (fun p : (ROCommitNetR × (CommitterState ℕ ROCommitQuery × ROReceiverState)) ×
        RandomOracleState ROCommitQuery ℕ =>
        let ((r, st), ro') := p
        ((Sum.inl r : ROCommitFullNetR), (st, ro')))
      (Machine.closeEval ((corruptRouter C (roFixedDyadic outBits κ C)).runFrom
        (liftParty (NetQ := RoutedNetQ 2 ROCommitQuery ROCommitQuery)
          (NetR := RoutedNetR ℕ ℕ)
          (ProbOracleComp.query (spec := partySpec 2 ROCommitQuery ℕ) (1, o)) >>= fun v =>
            pure (PlainNetR.ack, (comm, if v = some h then ROReceiverState.opened o.1
              else ROReceiverState.committed h))) ro)) =
      (evalClampedRO outBits κ o ro).eval.map fun (v, ro') =>
        ((.inl .ack : ROCommitFullNetR),
          ((comm, if v = h then ROReceiverState.opened o.1
            else ROReceiverState.committed h), ro')) := by
  rw [liftParty_query, queryParty]
  erw [closeEval_runFrom_roFixedDyadic_query_bind h1]
  dsimp only
  erw [PMF.map_bind, ← PMF.bind_pure_comp]
  congr 1
  funext x
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp only [Option.some.injEq]
  rfl

private theorem roCommitClamped_handle_inl_eq (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (x : CommitmentInput) (s : RealSt) :
    Machine.closeEval (((roCommitClamped saltBits outBits κ C).handle (.inl (i, x))).run s) =
      if i = 0 then
        if (0 : Fin 2) ∈ C then PMF.pure (none, s)
        else match x, s.1.1 with
          | .commit b, .idle =>
            (dyadicSample saltBits κ).eval.bind fun r =>
              (evalClampedRO outBits κ (b, r) s.2).eval.map fun (h, ro') =>
                (none, ((.committed h (b, r), s.1.2), ro'))
          | .openCom, .committed h o => PMF.pure (none, ((.opened h o, s.1.2), s.2))
          | _, _ => PMF.pure (none, s)
      else
        if (1 : Fin 2) ∈ C then PMF.pure (none, s)
        else match x, s.1.2 with
          | .query, .committed _ => PMF.pure (some .receipt, s)
          | .query, .opened b => PMF.pure (some (.opened b), s)
          | _, _ => PMF.pure (none, s) := by
  rcases s with ⟨⟨comm, rState⟩, ro⟩
  dsimp only [roCommitClamped, compose, Machine.comp]
  erw [Machine.closeEval_map, hybridWrap_handle_inl]
  by_cases hi0 : i = 0
  · subst hi0
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [roCommitHybrid, StateT.run, h0, ↓reduceIte]
      erw [closeEval_runFrom_roFixedDyadic_pure]
      rfl
    · cases x
      · cases comm
        · simp only [roCommitHybrid, StateT.run, ↓reduceIte, h0, liftParty_bind, liftParty_sample]
          erw [Machine.closeEval_runFrom_sample_bind]
          simp only [PMF.map_bind]
          congr 1
          funext r
          rw [liftParty_query, queryParty]
          erw [closeEval_runFrom_roFixedDyadic_query_bind h0]
          dsimp only
          erw [PMF.map_bind, ← PMF.bind_pure_comp]
          congr 1
          funext x
          erw [liftParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
          rfl
        all_goals
          simp only [roCommitHybrid, StateT.run, h0, ↓reduceIte]
          erw [closeEval_runFrom_roFixedDyadic_pure]
          rfl
      all_goals
        cases comm
        all_goals
          simp only [roCommitHybrid, StateT.run, h0, ↓reduceIte]
          erw [closeEval_runFrom_roFixedDyadic_pure]
          rfl
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [roCommitHybrid, StateT.run, hi0, h1, ↓reduceIte]
      erw [closeEval_runFrom_roFixedDyadic_pure]
      rfl
    · cases x
      all_goals cases rState
      all_goals
        simp only [roCommitHybrid, StateT.run, hi0, h1, ↓reduceIte]
        erw [closeEval_runFrom_roFixedDyadic_pure]
        rfl

private theorem roCommitClamped_handle_raw_eq (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (pq : ROCommitNetQ) (s : RealSt) :
    Machine.closeEval
        (((roCommitClamped saltBits outBits κ C).handle (.inr (.inl pq))).run s) =
      match pq with
      | .readCommit =>
        let c? := match s.1.1 with
          | .idle => none | .committed c _ => some c | .opened c _ => some c
        PMF.pure (.inl (.commitMsg c?), s)
      | .readOpen =>
        let o? := match s.1.1 with | .opened _ o => some o | _ => none
        PMF.pure (.inl (.openMsg o?), s)
      | .deliverCommit h =>
        if (1 : Fin 2) ∈ C then PMF.pure (.inl .ack, s)
        else match s.1.2 with
          | .waiting =>
            if (0 : Fin 2) ∈ C then PMF.pure (.inl .ack, ((s.1.1, .committed h), s.2))
            else match s.1.1 with
              | .committed h' _ | .opened h' _ =>
                PMF.pure (.inl .ack, ((s.1.1, if h = h' then .committed h else .waiting), s.2))
              | .idle => PMF.pure (.inl .ack, ((s.1.1, .waiting), s.2))
          | _ => PMF.pure (.inl .ack, s)
      | .deliverOpen o =>
        if (1 : Fin 2) ∈ C then PMF.pure (.inl .ack, s)
        else match s.1.2 with
          | .committed h =>
            let cond : Bool :=
              if (0 : Fin 2) ∈ C then true
              else match s.1.1 with | .opened _ o' => decide (o = o') | _ => false
            if cond then
              (evalClampedRO outBits κ o s.2).eval.map fun (v, ro') =>
                (.inl .ack, ((s.1.1, if v = h then .opened o.1 else .committed h), ro'))
            else PMF.pure (.inl .ack, ((s.1.1, .committed h), s.2))
          | _ => PMF.pure (.inl .ack, s) := by
  rcases s with ⟨⟨comm, rState⟩, ro⟩
  dsimp only [roCommitClamped, compose, Machine.comp]
  erw [Machine.closeEval_map, hybridWrap_handle_inr_inl, Machine.runFrom_map,
    Machine.closeEval_map, PMF.map_comp]
  cases pq with
  | readCommit | readOpen =>
    cases comm
    all_goals simp only [roCommitHybrid, StateT.run]
    all_goals erw [closeEval_runFrom_roFixedDyadic_pure]
    all_goals rfl
  | deliverCommit h =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [roCommitHybrid, StateT.run, h1, ↓reduceIte]
      erw [closeEval_runFrom_roFixedDyadic_pure]
      rfl
    · cases rState
      · by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [roCommitHybrid, StateT.run, h1, h0, ↓reduceIte]
          erw [closeEval_runFrom_roFixedDyadic_pure]
          rfl
        · cases comm
          all_goals simp only [roCommitHybrid, StateT.run, h1, h0, ↓reduceIte]
          all_goals erw [closeEval_runFrom_roFixedDyadic_pure]
          all_goals rfl
      all_goals
        simp only [roCommitHybrid, StateT.run, h1, ↓reduceIte]
        erw [closeEval_runFrom_roFixedDyadic_pure]
        rfl
  | deliverOpen o =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [roCommitHybrid, StateT.run, h1, ↓reduceIte]
      erw [closeEval_runFrom_roFixedDyadic_pure]
      rfl
    · cases rState with
      | waiting | opened =>
        simp only [roCommitHybrid, StateT.run, h1, ↓reduceIte]
        erw [closeEval_runFrom_roFixedDyadic_pure]
        rfl
      | committed h =>
        by_cases h0 : (0 : Fin 2) ∈ C
        · simp only [roCommitHybrid, StateT.run, h1, h0, ↓reduceIte, liftParty_bind,
            liftParty_pure]
          exact closeEval_deliverOpen_ro h1 comm h o ro
        · cases comm with
          | idle | committed _ _ =>
            simp only [roCommitHybrid, StateT.run, h1, h0, ↓reduceIte]
            erw [closeEval_runFrom_roFixedDyadic_pure]
            rfl
          | opened h' o' =>
            by_cases ho : o = o'
            · subst ho
              simp only [roCommitHybrid, StateT.run, h1, h0, decide_true, ↓reduceIte,
                liftParty_bind, liftParty_pure]
              exact closeEval_deliverOpen_ro h1 (.opened h' o) h o ro
            · simp only [roCommitHybrid, StateT.run, h1, h0, ho, decide_false, Bool.false_eq_true,
                ↓reduceIte]
              erw [closeEval_runFrom_roFixedDyadic_pure]
              rfl

private theorem roCommitClamped_handle_eq (saltBits outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × CommitmentInput) ⊕ ROCommitFullNetQ) (s : RealSt) :
    Machine.closeEval (((roCommitClamped saltBits outBits κ C).handle q).run s) =
      match q with
      | .inl (i, x) =>
        if i = 0 then
          if (0 : Fin 2) ∈ C then PMF.pure (none, s)
          else match x, s.1.1 with
            | .commit b, .idle =>
              (dyadicSample saltBits κ).eval.bind fun r =>
                (evalClampedRO outBits κ (b, r) s.2).eval.map fun (h, ro') =>
                  (none, ((.committed h (b, r), s.1.2), ro'))
            | .openCom, .committed h o => PMF.pure (none, ((.opened h o, s.1.2), s.2))
            | _, _ => PMF.pure (none, s)
        else
          if (1 : Fin 2) ∈ C then PMF.pure (none, s)
          else match x, s.1.2 with
            | .query, .committed _ => PMF.pure (some .receipt, s)
            | .query, .opened b => PMF.pure (some (.opened b), s)
            | _, _ => PMF.pure (none, s)
      | .inr (.inl pq) =>
        match pq with
        | .readCommit =>
          let c? := match s.1.1 with
            | .idle => none | .committed c _ => some c | .opened c _ => some c
          PMF.pure (.inl (.commitMsg c?), s)
        | .readOpen =>
          let o? := match s.1.1 with | .opened _ o => some o | _ => none
          PMF.pure (.inl (.openMsg o?), s)
        | .deliverCommit h =>
          if (1 : Fin 2) ∈ C then PMF.pure (.inl .ack, s)
          else match s.1.2 with
            | .waiting =>
              if (0 : Fin 2) ∈ C then PMF.pure (.inl .ack, ((s.1.1, .committed h), s.2))
              else match s.1.1 with
                | .committed h' _ | .opened h' _ =>
                  PMF.pure (.inl .ack,
                    ((s.1.1, if h = h' then .committed h else .waiting), s.2))
                | .idle => PMF.pure (.inl .ack, ((s.1.1, .waiting), s.2))
            | _ => PMF.pure (.inl .ack, s)
        | .deliverOpen o =>
          if (1 : Fin 2) ∈ C then PMF.pure (.inl .ack, s)
          else match s.1.2 with
            | .committed h =>
              let cond : Bool :=
                if (0 : Fin 2) ∈ C then true
                else match s.1.1 with | .opened _ o' => decide (o = o') | _ => false
              if cond then
                (evalClampedRO outBits κ o s.2).eval.map fun (v, ro') =>
                  (.inl .ack, ((s.1.1, if v = h then .opened o.1 else .committed h), ro'))
              else PMF.pure (.inl .ack, ((s.1.1, .committed h), s.2))
            | _ => PMF.pure (.inl .ack, s)
      | .inr (.inr (.inl (i, rq))) =>
        if i ∈ C then
          (evalClampedRO outBits κ rq s.2).eval.map fun (v, ro') =>
            (.inr (.inl (some v)), (s.1, ro'))
        else PMF.pure (.inr (.inl none), s)
      | .inr (.inr (.inr rq)) =>
        (evalClampedRO outBits κ rq s.2).eval.map fun (v, ro') =>
          (.inr (.inr v), (s.1, ro')) := by
  rcases q with ⟨i, x⟩ | (pq | (⟨i, rq⟩ | rq))
  · exact roCommitClamped_handle_inl_eq saltBits outBits κ C i x s
  · exact roCommitClamped_handle_raw_eq saltBits outBits κ C pq s
  · rcases s with ⟨⟨comm, rState⟩, ro⟩
    dsimp only [roCommitClamped, compose, Machine.comp]
    erw [Machine.closeEval_map, hybridWrap_handle_inr_inr, Machine.runFrom_map,
      Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp]
    by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem _ _ hi]
      erw [StateT.run_map, Machine.closeEval_map]
      dsimp only [roFixedDyadic, StateT.run]
      erw [Machine.closeEval_sample, ProbComp.eval_map, PMF.map_comp, PMF.map_comp]
      simp only [hi, ↓reduceIte]
      rfl
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      erw [StateT.run_pure, Machine.closeEval_pure, PMF.pure_map]
      simp only [hi, ↓reduceIte]
      rfl
  · rcases s with ⟨⟨comm, rState⟩, ro⟩
    dsimp only [roCommitClamped, compose, Machine.comp]
    erw [Machine.closeEval_map, hybridWrap_handle_inr_inr, Machine.runFrom_map,
      Machine.runFrom_query, Machine.closeEval_map, PMF.map_comp, corruptRouter_handle_inr_inr]
    erw [StateT.run_map, Machine.closeEval_map]
    dsimp only [roFixedDyadic, StateT.run]
    erw [Machine.closeEval_sample, PMF.map_comp]
    rfl

private theorem length_encROQuery_le_fullNet
    {q : (Fin 2 × CommitmentInput) ⊕ ROCommitFullNetQ} {n : ℕ} (h : (encNat n).length ≤
    ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length + 1)
    (b : Bool) : (encROQuery (b, n)).length ≤
    ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length + 4 := by
  enc_len [encROQuery]

private theorem preserve_evalClampedRO {sb ob : ℕ → ℕ} (p : PPTParam 2)
    (comm0 : CommitterState ℕ ROCommitQuery) (rec0 rec1 : ROReceiverState)
    (ro0 ro' : RandomOracleState ROCommitQuery ℕ)
    (rq : ROCommitQuery) (q : (Fin 2 × CommitmentInput) ⊕ ROCommitFullNetQ)
    (hro : (encROQuery rq).length ≤
      ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length + 4)
    (hrec : (encRec rec1).length ≤ (encRec rec0).length + 6)
    {v : ℕ} (hv : (v, ro') ∈ (evalClampedRO ob p.secParam rq ro0).eval.support) :
    (encRealSt ((comm0, rec1), ro')).length ≤ (encRealSt ((comm0, rec0), ro0)).length +
      4 * ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length +
      10 * (sb p.secParam + ob p.secParam) + 80 := by
  obtain ⟨_, _, hro_len⟩ := support_evalClampedRO ob p.secParam rq ro0 hv
  rw [length_encRealSt, length_encRealSt]
  omega

private theorem length_encRec_deliverOpen_le (v h : ℕ) (o : ROCommitQuery) :
    (encRec (if v = h then .opened o.1 else .committed h)).length ≤
      (encRec (.committed h)).length + 6 := by
  by_cases hvh : v = h <;> simp only [hvh, ↓reduceIte]
  · exact (length_encRec_opened_le o.1).trans (Nat.le_add_left _ _)
  · exact Nat.le_add_right _ _

private theorem preserve_of_pure {sb ob : ℕ → ℕ} (p : PPTParam 2)
    (q : (Fin 2 × CommitmentInput) ⊕ ROCommitFullNetQ) (s s' : RealSt) {α : Type}
    {r r₀ : α} (hmem : (r, s') ∈ (PMF.pure (r₀, s)).support) :
    (encRealSt s').length ≤ (encRealSt s).length +
      4 * ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length +
      10 * (sb p.secParam + ob p.secParam) + 80 := by
  obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)
  omega

private theorem preserve_deliverCommit {sb ob : ℕ → ℕ} (p : PPTParam 2)
    (comm0 : CommitterState ℕ ROCommitQuery) (rec1 : ROReceiverState)
    (ro0 : RandomOracleState ROCommitQuery ℕ) (h : ℕ)
    (hrec : (encRec rec1).length ≤ (encRec .waiting).length + ((encNat h).length + 2)) :
    (encRealSt ((comm0, rec1), ro0)).length ≤ (encRealSt ((comm0, .waiting), ro0)).length +
      4 * ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request
        (.inr (.inl (.deliverCommit h)))).length +
      10 * (sb p.secParam + ob p.secParam) + 80 := by
  have hreq := length_encNat_le_roCommitRealNetPort_deliverCommit h
  have hro : (roCommitRealNetPort.query (.inr (.inl (.deliverCommit h)))).length =
      ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request
        (.inr (.inl (.deliverCommit h)))).length + 1 := rfl
  rw [length_encRealSt, length_encRealSt]
  omega

private theorem preserve_commitStep {sb ob : ℕ → ℕ} (p : PPTParam 2) (i : Fin 2) (b : Bool)
    (rec0 : ROReceiverState) (ro0 ro' : RandomOracleState ROCommitQuery ℕ) (salt hval : ℕ)
    (hsalt : salt ∈ (dyadicSample sb p.secParam).eval.support)
    (hro' : (hval, ro') ∈ (evalClampedRO ob p.secParam (b, salt) ro0).eval.support) :
    (encRealSt ((.committed hval (b, salt), rec0), ro')).length ≤
      (encRealSt ((.idle, rec0), ro0)).length +
        4 * ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request
          (.inl (i, .commit b))).length +
        10 * (sb p.secParam + ob p.secParam) + 80 := by
  obtain ⟨hlt_h, -, hro_len⟩ := support_evalClampedRO ob p.secParam (b, salt) ro0 hro'
  have hlt_s := ROCommitmentInternal.lt_two_pow_dyadic hsalt
  have hcomm_len := length_encComm_committed_le hval b salt (sb p.secParam) (ob p.secParam)
    hlt_h hlt_s
  have hq_len : (encROQuery (b, salt)).length ≤ sb p.secParam + 3 := by
    have hs := length_encNat_le_of_lt_two_pow hlt_s
    enc_len [encROQuery]
  rw [length_encRealSt, length_encRealSt]
  omega

private theorem preserve_of_map_evalClampedRO {sb ob : ℕ → ℕ} (p : PPTParam 2)
    (comm0 : CommitterState ℕ ROCommitQuery) (rec0 : ROReceiverState)
    (recFn : ℕ → ROReceiverState) (ro0 : RandomOracleState ROCommitQuery ℕ)
    (rq : ROCommitQuery) (q : (Fin 2 × CommitmentInput) ⊕ ROCommitFullNetQ)
    {R : Type} (resp : ℕ → R) (r : R) (s' : RealSt)
    (hq : (encROQuery rq).length ≤
      ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length + 4)
    (hrec : ∀ v < 2 ^ ob p.secParam, (encRec (recFn v)).length ≤ (encRec rec0).length + 6)
    (hmem : (r, s') ∈ (PMF.map (fun x : ℕ × RandomOracleState ROCommitQuery ℕ =>
      (resp x.1, ((comm0, recFn x.1), x.2))) (evalClampedRO ob p.secParam rq ro0).eval).support) :
    (encRealSt s').length ≤ (encRealSt ((comm0, rec0), ro0)).length +
      4 * ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length +
      10 * (sb p.secParam + ob p.secParam) + 80 := by
  erw [PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨v, ro'⟩, hro', hmk⟩ := hmem
  obtain ⟨-, rfl⟩ := Prod.mk.inj hmk
  exact preserve_evalClampedRO p comm0 rec0 (recFn v) ro0 ro' rq q hq
    (hrec v (support_evalClampedRO ob p.secParam rq ro0 hro').1) hro'

private theorem roCommitClamped_preserve_inl {sb ob : ℕ → ℕ} (p : PPTParam 2)
    (i : Fin 2) (x : CommitmentInput) (comm0 : CommitterState ℕ ROCommitQuery)
    (rec0 : ROReceiverState) (ro0 : RandomOracleState ROCommitQuery ℕ) (s' : RealSt)
    (r : Option CommitmentOutput)
    (hmem : (r, s') ∈ (Machine.closeEval (((roCommitClamped sb ob p.secParam p.corrupted).handle
        (.inl (i, x))).run ((comm0, rec0), ro0))).support) :
    (encRealSt s').length ≤ (encRealSt ((comm0, rec0), ro0)).length +
      4 * ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request
        (.inl (i, x))).length +
      10 * (sb p.secParam + ob p.secParam) + 80 := by
  erw [roCommitClamped_handle_inl_eq] at hmem
  dsimp only at hmem
  by_cases hi0 : i = 0
  · subst hi0
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted
    · simp only [h0, ↓reduceIte] at hmem
      exact preserve_of_pure p _ _ _ hmem
    · simp only [h0, ↓reduceIte] at hmem
      cases x <;> cases comm0 <;> try exact preserve_of_pure p _ _ _ hmem
      · erw [PMF.mem_support_bind_iff] at hmem
        obtain ⟨salt, hsalt, hmap⟩ := hmem
        erw [PMF.mem_support_map_iff] at hmap
        obtain ⟨⟨hval, ro'⟩, hro', hmk⟩ := hmap
        obtain ⟨-, rfl⟩ := Prod.mk.inj hmk
        exact preserve_commitStep p 0 _ rec0 ro0 ro' salt hval hsalt hro'
      · obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)
        rw [length_encRealSt, length_encRealSt, length_encComm_eq_opened]
        omega
  · by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp only [hi0, h1, ↓reduceIte] at hmem
      exact preserve_of_pure p _ _ _ hmem
    · simp only [hi0, h1, ↓reduceIte] at hmem
      cases x <;> cases rec0 <;> exact preserve_of_pure p _ _ _ hmem

private theorem roCommitClamped_preserve_raw {sb ob : ℕ → ℕ} (p : PPTParam 2)
    (pq : ROCommitNetQ) (comm0 : CommitterState ℕ ROCommitQuery) (rec0 : ROReceiverState)
    (ro0 : RandomOracleState ROCommitQuery ℕ) (s' : RealSt) (r : ROCommitFullNetR)
    (hmem : (r, s') ∈ (Machine.closeEval (((roCommitClamped sb ob p.secParam p.corrupted).handle
        (.inr (.inl pq))).run ((comm0, rec0), ro0))).support) :
    (encRealSt s').length ≤ (encRealSt ((comm0, rec0), ro0)).length +
      4 * ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request
        (.inr (.inl pq))).length +
      10 * (sb p.secParam + ob p.secParam) + 80 := by
  erw [roCommitClamped_handle_raw_eq] at hmem
  cases pq with
  | readCommit | readOpen => exact preserve_of_pure p _ _ _ hmem
  | deliverCommit h =>
    dsimp only at hmem
    by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp only [h1, ↓reduceIte] at hmem
      exact preserve_of_pure p _ _ _ hmem
    · simp only [h1, ↓reduceIte] at hmem
      cases rec0 <;> try exact preserve_of_pure p _ _ _ hmem
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · simp only [h0, ↓reduceIte] at hmem
        obtain ⟨_, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)
        exact preserve_deliverCommit p comm0 (.committed h) ro0 h
          ((length_encRec_committed_le h).trans (Nat.le_add_left _ _))
      · simp only [h0, ↓reduceIte] at hmem
        cases comm0 <;> try exact preserve_of_pure p _ _ _ hmem
        all_goals obtain ⟨-, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hmem)
        all_goals split_ifs
        all_goals exact preserve_deliverCommit p _ _ ro0 h (by
          first | exact (length_encRec_committed_le h).trans (Nat.le_add_left _ _)
                | exact Nat.le_add_right _ _)
  | deliverOpen o =>
    dsimp only at hmem
    by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp only [h1, ↓reduceIte] at hmem
      exact preserve_of_pure p _ _ _ hmem
    · simp only [h1, ↓reduceIte] at hmem
      cases rec0 <;> try exact preserve_of_pure p _ _ _ hmem
      rename_i h
      have hopen : (r, s') ∈ (PMF.map (fun x : ℕ × RandomOracleState ROCommitQuery ℕ =>
          ((.inl .ack : ROCommitFullNetR), ((comm0,
            if x.1 = h then .opened o.1 else .committed h), x.2)))
          (evalClampedRO ob p.secParam o ro0).eval).support → _ := fun hm =>
        preserve_of_map_evalClampedRO (sb := sb) p comm0 (.committed h)
          (fun v => if v = h then .opened o.1 else .committed h) ro0 o
          (.inr (.inl (.deliverOpen o))) (fun (_ : ℕ) => (.inl .ack : ROCommitFullNetR)) r s'
          (length_encROQuery_le_fullNet (length_encNat_le_roCommitRealNetPort_deliverOpen o) o.1)
          (fun v _ => length_encRec_deliverOpen_le v h o) hm
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · simp only [h0, ↓reduceIte] at hmem
        exact hopen hmem
      · simp only [h0, ↓reduceIte] at hmem
        split_ifs at hmem
        · exact hopen hmem
        · exact preserve_of_pure p _ _ _ hmem

/-- Stepwise encoded-state length preservation bound for `roCommitClamped`. -/
public theorem roCommitClamped_preserve {sb ob : ℕ → ℕ}
    (p : PPTParam 2) (q : (Fin 2 × CommitmentInput) ⊕ ROCommitFullNetQ)
    (s s' : RealSt)
    (r : protocolSpec 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR q)
    (hmem : (r, s') ∈ (Machine.closeEval (((roCommitClamped sb ob p.secParam p.corrupted).handle
        q).run s)).support) :
    (encRealSt s').length ≤ (encRealSt s).length +
      4 * ((WordInterface.protocol fcomPartyPort roCommitFullNetPort).request q).length +
      10 * (sb p.secParam + ob p.secParam) + 80 := by
  rcases s with ⟨⟨comm0, rec0⟩, ro0⟩
  rcases q with ⟨i, x⟩ | (pq | (⟨i, rq⟩ | rq))
  · exact roCommitClamped_preserve_inl p i x comm0 rec0 ro0 s' r hmem
  · exact roCommitClamped_preserve_raw p pq comm0 rec0 ro0 s' r hmem
  · rw [roCommitClamped_handle_eq] at hmem
    dsimp only at hmem
    by_cases hi : i ∈ p.corrupted
    · simp only [hi, ↓reduceIte] at hmem
      exact preserve_of_map_evalClampedRO p comm0 rec0 (fun _ => rec0) ro0 rq
        (.inr (.inr (.inl (i, rq)))) (fun v => (.inr (.inl (some v)) : ROCommitFullNetR)) r s'
        (length_encROQuery_le_fullNet (length_encNat_le_roCommitRealNetPort_roParty i rq) rq.1)
        (fun _ _ => Nat.le_add_right _ _) hmem
    · simp only [hi, ↓reduceIte] at hmem
      exact preserve_of_pure p _ _ _ hmem
  · rw [roCommitClamped_handle_eq] at hmem
    dsimp only at hmem
    exact preserve_of_map_evalClampedRO p comm0 rec0 (fun _ => rec0) ro0 rq (.inr (.inr (.inr rq)))
      (fun v => (.inr (.inr v) : ROCommitFullNetR)) r s'
      (length_encROQuery_le_fullNet (length_encNat_le_roCommitRealNetPort_roBack rq) rq.1)
      (fun _ _ => Nat.le_add_right _ _) hmem

/-- Concrete per-step transition function of `roCommitClamped` on party queries. -/
public noncomputable def clampedPartyStep (sb ob : ℕ → ℕ) (p : PPTParam 2)
    (iq : Fin 2 × CommitmentInput) : RealSt → ProbComp (Option CommitmentOutput × RealSt)
  | ((comm, recS), ro) =>
    if iq.1 = 0 then
      if (0 : Fin 2) ∈ p.corrupted then pure (none, ((comm, recS), ro))
      else match iq.2, comm with
        | .commit b, .idle => do
          let r ← dyadicSample sb p.secParam
          let (h, ro') ← evalClampedRO ob p.secParam (b, r) ro
          pure (none, ((.committed h (b, r), recS), ro'))
        | .openCom, .committed h o => pure (none, ((.opened h o, recS), ro))
        | _, _ => pure (none, ((comm, recS), ro))
    else
      if (1 : Fin 2) ∈ p.corrupted then pure (none, ((comm, recS), ro))
      else match iq.2, recS with
        | .query, .committed _ => pure (some .receipt, ((comm, recS), ro))
        | .query, .opened b => pure (some (.opened b), ((comm, recS), ro))
        | _, _ => pure (none, ((comm, recS), ro))

/-- Concrete per-step transition function of `roCommitClamped` on network and RO queries. -/
public noncomputable def clampedNetStep (ob : ℕ → ℕ) (p : PPTParam 2)
    (q : ROCommitFullNetQ) : RealSt → ProbComp (ROCommitFullNetR × RealSt)
  | ((comm, recS), ro) =>
    match q with
    | .inl (.readCommit) =>
      let c? := match comm with | .idle => none | .committed c _ => some c | .opened c _ => some c
      pure (.inl (.commitMsg c?), ((comm, recS), ro))
    | .inl (.readOpen) =>
      let o? := match comm with | .opened _ o => some o | _ => none
      pure (.inl (.openMsg o?), ((comm, recS), ro))
    | .inl (.deliverCommit h) =>
      if (1 : Fin 2) ∈ p.corrupted then pure (.inl .ack, ((comm, recS), ro))
      else match recS with
        | .waiting =>
          if (0 : Fin 2) ∈ p.corrupted then pure (.inl .ack, ((comm, .committed h), ro))
          else match comm with
            | .committed h' _ | .opened h' _ =>
              pure (.inl .ack, ((comm, if h = h' then .committed h else .waiting), ro))
            | .idle => pure (.inl .ack, ((comm, .waiting), ro))
        | _ => pure (.inl .ack, ((comm, recS), ro))
    | .inl (.deliverOpen o) =>
      if (1 : Fin 2) ∈ p.corrupted then pure (.inl .ack, ((comm, recS), ro))
      else match recS with
        | .committed h =>
          let cond : Bool :=
            if (0 : Fin 2) ∈ p.corrupted then true
            else match comm with | .opened _ o' => decide (o = o') | _ => false
          if cond then do
            let (v, ro') ← evalClampedRO ob p.secParam o ro
            pure (.inl .ack, ((comm, if v = h then .opened o.1 else .committed h), ro'))
          else pure (.inl .ack, ((comm, .committed h), ro))
        | _ => pure (.inl .ack, ((comm, recS), ro))
    | .inr (.inl (i, rq)) =>
      if i ∈ p.corrupted then do
        let (v, ro') ← evalClampedRO ob p.secParam rq ro
        pure (.inr (.inl (some v)), ((comm, recS), ro'))
      else pure (.inr (.inl none), ((comm, recS), ro))
    | .inr (.inr rq) => do
      let (v, ro') ← evalClampedRO ob p.secParam rq ro
      pure (.inr (.inr v), ((comm, recS), ro'))

@[local fun_prop] private theorem cpt_pParts {α : Type} {ea : α ↪ List Bool}
    {f : α → PPTParam 2} (hf : ComputableInPolyTime f ea (encPPTParam 2)) :
    ComputableInPolyTime (fun x => ((f x).secParam, (f x).replyBound, (f x).corrupted)) ea
      (encProd encUnary (encProd encUnary (encFinite (Finset (Fin 2))))) :=
  ((ComputableInPolyTime.of_eq fun _ => rfl :
    ComputableInPolyTime (fun p : PPTParam 2 => (p.secParam, (p.replyBound, p.corrupted)))
      (encPPTParam 2)
      (encProd encUnary (encProd encUnary (encFinite (Finset (Fin 2))))))).comp hf

@[local fun_prop] private theorem cpt_pSec {α : Type} {ea : α ↪ List Bool}
    {f : α → PPTParam 2} (hf : ComputableInPolyTime f ea (encPPTParam 2)) :
    ComputableInPolyTime (fun x => (f x).secParam) ea encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp (cpt_pParts hf)

@[local fun_prop] private theorem cpt_pCorr {α : Type} {ea : α ↪ List Bool}
    {f : α → PPTParam 2} (hf : ComputableInPolyTime f ea (encPPTParam 2)) :
    ComputableInPolyTime (fun x => (f x).corrupted) ea (encFinite (Finset (Fin 2))) := by
  change ComputableInPolyTime
    (fun x => ((f x).secParam, (f x).replyBound, (f x).corrupted).2.2) ea
    (encFinite (Finset (Fin 2)))
  realize_ppt

@[local fun_prop] private theorem cpt_fin2_mem {α : Type} {ea : α ↪ List Bool}
    {f : α → Fin 2} {g : α → PPTParam 2}
    (hf : ComputableInPolyTime f ea (encFinite (Fin 2)))
    (hg : ComputableInPolyTime g ea (encPPTParam 2)) :
    ComputableInPolyTime (fun x => decide (f x ∈ (g x).corrupted)) ea encBool :=
  computable_finset_mem (cpt_pCorr hg) hf

@[local fun_prop] private theorem cpt_commCommitted {α : Type} {ea : α ↪ List Bool}
    {fh : α → ℕ} {fo : α → ROCommitQuery}
    (hh : ComputableInPolyTime fh ea encNat) (ho : ComputableInPolyTime fo ea encROQuery) :
    ComputableInPolyTime (fun x => CommitterState.committed (fh x) (fo x)) ea encComm := by
  change ComputableInPolyTime (fun x => commStateEquiv.symm (some (false, fh x, fo x))) ea encComm
  realize_ppt

@[local fun_prop] private theorem cpt_commOpened {α : Type} {ea : α ↪ List Bool}
    {fh : α → ℕ} {fo : α → ROCommitQuery}
    (hh : ComputableInPolyTime fh ea encNat) (ho : ComputableInPolyTime fo ea encROQuery) :
    ComputableInPolyTime (fun x => CommitterState.opened (fh x) (fo x)) ea encComm := by
  change ComputableInPolyTime (fun x => commStateEquiv.symm (some (true, fh x, fo x))) ea encComm
  realize_ppt

@[local fun_prop] private theorem cpt_recOpened {α : Type} {ea : α ↪ List Bool}
    {fb : α → Bool} (hb : ComputableInPolyTime fb ea encBool) :
    ComputableInPolyTime (fun x => ROReceiverState.opened (fb x)) ea encRec := by
  change ComputableInPolyTime (fun x => recStateEquiv.symm (some (.inl (fb x)))) ea encRec
  realize_ppt

@[local fun_prop] private theorem cpt_recCommitted {α : Type} {ea : α ↪ List Bool}
    {fh : α → ℕ} (hh : ComputableInPolyTime fh ea encNat) :
    ComputableInPolyTime (fun x => ROReceiverState.committed (fh x)) ea encRec := by
  change ComputableInPolyTime (fun x => recStateEquiv.symm (some (.inr (fh x)))) ea encRec
  realize_ppt

private def recTag (r : ROReceiverState) : Option Bool :=
  Option.elim (recStateEquiv r) none (Sum.elim some (fun _ => none))

@[local fun_prop] private theorem cpt_recTag {α : Type} {ea : α ↪ List Bool}
    {f : α → ROReceiverState} (hf : ComputableInPolyTime f ea encRec) :
    ComputableInPolyTime (fun x => recTag (f x)) ea (encFinite (Option Bool)) := by
  have : Finite (Option Bool) := inferInstance
  have _ : ComputableInPolyTime (some : Bool → Option Bool) encBool
      (encFinite (Option Bool)) := ComputableInPolyTime.of_finite _
  have h : ComputableInPolyTime (fun x =>
      Option.elim (recStateEquiv (f x)) (none : Option Bool)
        (fun s => Sum.elim some (fun _ => none) s))
      ea (encFinite (Option Bool)) := by realize_ppt
  exact h

private noncomputable def clampedPartyPure
    (x : PPTParam 2 × ((Fin 2 × CommitmentInput) × RealSt)) : Option CommitmentOutput × RealSt :=
  let isOpen := decide (x.2.1 = (0, .openCom)) && !decide ((0 : Fin 2) ∈ x.1.corrupted) &&
    Option.elim (commStateEquiv x.2.2.1.1) false fun t => !t.1
  let comm' := if isOpen then Option.elim (commStateEquiv x.2.2.1.1)
      x.2.2.1.1 fun t => CommitterState.opened t.2.1 t.2.2
    else x.2.2.1.1
  let out := if x.2.1.1 = 0 || decide ((1 : Fin 2) ∈ x.1.corrupted) then none
    else if decide (x.2.1.2 = .query) && (recStateEquiv x.2.2.1.2).isSome then
      match recTag x.2.2.1.2 with | some b => some (.opened b) | none => some .receipt
    else none
  (out, ((comm', x.2.2.1.2), x.2.2.2))

private theorem cpt_clampedPartyPure :
    ComputableInPolyTime clampedPartyPure
      (encProd (encPPTParam 2) (encProd fcomPartyPort.query encRealSt))
      (encProd fcomPartyPort.reply encRealSt) := by
  have : Finite CommitmentInput := finite_commitmentInput
  have : Finite CommitmentOutput := finite_commitmentOutput
  have : Finite (Fin 2 × CommitmentInput) := inferInstance
  have : Finite (Option Bool) := inferInstance
  have _ : ComputableInPolyTime (fun iq : Fin 2 × CommitmentInput =>
      decide (iq = (0, .openCom))) fcomPartyPort.query encBool := ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (fun t : (Fin 2 × CommitmentInput) × Bool × (Bool × Option Bool) =>
      if t.1.1 = 0 || t.2.1 then none else if decide (t.1.2 = .query) && t.2.2.1 then
        match t.2.2.2 with | some b => some (.opened b) | none => some .receipt
      else none)
      (encProd fcomPartyPort.query (encProd encBool (encProd encBool (encFinite (Option Bool)))))
      fcomPartyPort.reply := ComputableInPolyTime.of_finite _
  realize_ppt [clampedPartyPure]

private def commitBit (iq : Fin 2 × CommitmentInput) : Bool :=
  match iq.2 with | .commit b => b | _ => false

/-- Strict-PPT certificate for the party handler `clampedPartyStep`. -/
public theorem isPPTOn_clampedPartyStep {sb ob : ℕ → ℕ}
    (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd (encPPTParam 2) (encProd fcomPartyPort.query encRealSt))
      (encProd fcomPartyPort.reply encRealSt)
      fun x : PPTParam 2 × ((Fin 2 × CommitmentInput) × RealSt) =>
        clampedPartyStep sb ob x.1 x.2.1 x.2.2 := by
  let EIn := encProd (encPPTParam 2) (encProd fcomPartyPort.query encRealSt)
  let EOut := encProd fcomPartyPort.reply encRealSt
  have _ := hp.saltBits_poly
  have _ := hp.outBits_poly
  have : Finite CommitmentInput := finite_commitmentInput
  have : Finite (Fin 2 × CommitmentInput) := inferInstance
  have _ : ComputableInPolyTime (fun iq : Fin 2 × CommitmentInput =>
      decide (iq.1 = 0 && match iq.2 with | .commit _ => true | _ => false))
      fcomPartyPort.query encBool := ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime commitBit fcomPartyPort.query encBool :=
    ComputableInPolyTime.of_finite _
  have hcond : ComputableInPolyTime (fun x : PPTParam 2 × ((Fin 2 × CommitmentInput) × RealSt) =>
      decide (x.2.1.1 = 0 && match x.2.1.2 with | .commit _ => true | _ => false) &&
        !decide ((0 : Fin 2) ∈ x.1.corrupted) && (commStateEquiv x.2.2.1.1).isNone)
      EIn encBool := by realize_ppt
  have hsamp : IsPPTOn EIn encNat fun x => dyadicSample sb x.1.secParam :=
    isPPTOn_dyadicSample_local hp.saltBits_poly (by realize_ppt)
  have hprepRO : ComputableInPolyTime
      (fun p : (PPTParam 2 × ((Fin 2 × CommitmentInput) × RealSt)) × ℕ =>
        (p.1.1.secParam, ((commitBit p.1.2.1, p.2), p.1.2.2.2)))
      (encProd EIn encNat) (encProd encUnary (encProd encROQuery encRO)) := by realize_ppt
  have hmapRO : ComputableInPolyTime
      (fun p : ((PPTParam 2 × ((Fin 2 × CommitmentInput) × RealSt)) × ℕ) ×
        (ℕ × RandomOracleState ROCommitQuery ℕ) =>
        ((none : Option CommitmentOutput),
          ((.committed p.2.1 (commitBit p.1.1.2.1, p.1.2), p.1.1.2.2.1.2), p.2.2)))
      (encProd (encProd EIn encNat) (encProd encNat encRO)) EOut := by
    have _ : ComputableInPolyTime (fun _ : Unit => (none : Option CommitmentOutput))
        encUnit fcomPartyPort.reply := .const none
    realize_ppt
  have hroStep : IsPPTOn (encProd EIn encNat) EOut fun p =>
      (fun r => ((none : Option CommitmentOutput),
        ((.committed r.1 (commitBit p.1.2.1, p.2), p.1.2.2.1.2), r.2))) <$>
        evalClampedRO ob p.1.1.secParam (commitBit p.1.2.1, p.2) p.1.2.2.2 :=
    ((isPPTOn_evalClampedRO hp).preprocess hprepRO).map_with hmapRO
  have hbind : IsPPTOn EIn EOut fun x =>
      dyadicSample sb x.1.secParam >>= fun s =>
        (fun r => ((none : Option CommitmentOutput),
          ((.committed r.1 (commitBit x.2.1, s), x.2.2.1.2), r.2))) <$>
          evalClampedRO ob x.1.secParam (commitBit x.2.1, s) x.2.2.2 :=
    hsamp.bind_with hroStep
  refine (IsPPTOn.cond hcond hbind cpt_clampedPartyPure.isPPTOn).congr
    fun ⟨p, ⟨i, cmd⟩, ⟨⟨comm, recS⟩, ro⟩⟩ => ?_
  by_cases hi0 : i = 0
  · subst hi0
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted
    · simp [clampedPartyStep, clampedPartyPure, h0, ProbComp.eval_pure]
    · cases cmd <;> cases comm <;>
        simp [clampedPartyStep, clampedPartyPure, commStateEquiv, commitBit, h0, ProbComp.eval_pure]
  · by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp [clampedPartyStep, clampedPartyPure, hi0, h1, ProbComp.eval_pure]
    · cases cmd <;> cases recS <;>
        simp [clampedPartyStep, clampedPartyPure, recStateEquiv, recTag, hi0, h1,
          ProbComp.eval_pure]

@[local fun_prop] private theorem cpt_rawEnc {α : Type} {ea : α ↪ List Bool}
    {f : α → Option (Option ℕ ⊕ Option ROCommitQuery)}
    (hf : ComputableInPolyTime f ea
      (encSilentOption (encSum (encSilentOption encNat) (encSilentOption encROQuery)))) :
    ComputableInPolyTime (fun x =>
      Option.elim (f x) PlainNetR.ack (Sum.elim PlainNetR.commitMsg PlainNetR.openMsg))
      ea roCommitRawNetPort.reply :=
  ((ComputableInPolyTime.of_eq fun o => by rcases o with _ | (c | o) <;> rfl :
    ComputableInPolyTime
      (fun o => Option.elim o PlainNetR.ack (Sum.elim PlainNetR.commitMsg PlainNetR.openMsg))
      (encSilentOption (encSum (encSilentOption encNat) (encSilentOption encROQuery)))
      roCommitRawNetPort.reply)).comp hf

@[local fun_prop] private theorem cpt_rawAck {α : Type} {ea : α ↪ List Bool}
    {f : α → Unit} (hf : ComputableInPolyTime f ea encUnit) :
    ComputableInPolyTime (fun _ => (PlainNetR.ack : ROCommitNetR)) ea roCommitRawNetPort.reply :=
  (ComputableInPolyTime.const PlainNetR.ack).comp hf

@[local fun_prop] private theorem cpt_rawCommitMsg {α : Type} {ea : α ↪ List Bool}
    {f : α → Option ℕ} (hf : ComputableInPolyTime f ea (encSilentOption encNat)) :
    ComputableInPolyTime (fun x => (PlainNetR.commitMsg (f x) : ROCommitNetR))
      ea roCommitRawNetPort.reply := by
  change ComputableInPolyTime (fun x => Option.elim (some (.inl (f x))) PlainNetR.ack
    (Sum.elim PlainNetR.commitMsg PlainNetR.openMsg)) ea roCommitRawNetPort.reply
  realize_ppt

@[local fun_prop] private theorem cpt_rawOpenMsg {α : Type} {ea : α ↪ List Bool}
    {f : α → Option ROCommitQuery} (hf : ComputableInPolyTime f ea (encSilentOption encROQuery)) :
    ComputableInPolyTime (fun x => (PlainNetR.openMsg (f x) : ROCommitNetR))
      ea roCommitRawNetPort.reply := by
  change ComputableInPolyTime (fun x => Option.elim (some (.inr (f x))) PlainNetR.ack
    (Sum.elim PlainNetR.commitMsg PlainNetR.openMsg)) ea roCommitRawNetPort.reply
  realize_ppt

@[local fun_prop] private theorem cpt_fullInl {α : Type} {ea : α ↪ List Bool}
    {f : α → ROCommitNetR} (hf : ComputableInPolyTime f ea roCommitRawNetPort.reply) :
    ComputableInPolyTime (fun x => (Sum.inl (f x) : ROCommitFullNetR))
      ea roCommitFullNetPort.reply := by
  unfold roCommitFullNetPort WordPort.sum
  realize_ppt

@[local fun_prop] private theorem cpt_fullInrInl {α : Type} {ea : α ↪ List Bool}
    {f : α → Option ℕ} (hf : ComputableInPolyTime f ea (encSilentOption encNat)) :
    ComputableInPolyTime (fun x => (Sum.inr (.inl (f x)) : ROCommitFullNetR))
      ea roCommitFullNetPort.reply := by
  unfold roCommitFullNetPort WordPort.sum roIdealNetPort roPartyPort WordPort.party roQueryPort
  realize_ppt

@[local fun_prop] private theorem cpt_fullInrInr {α : Type} {ea : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f ea encNat) :
    ComputableInPolyTime (fun x => (Sum.inr (.inr (f x)) : ROCommitFullNetR))
      ea roCommitFullNetPort.reply := by
  unfold roCommitFullNetPort WordPort.sum roIdealNetPort roPartyPort WordPort.party roQueryPort
  realize_ppt

/-- Strict-PPT certificate for the `deliverOpen` branch of `clampedNetStep`. -/
public theorem isPPTOn_clampedDeliverOpen {sb ob : ℕ → ℕ}
    (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd (encProd (encPPTParam 2) encRealSt) encROQuery)
      (encProd roCommitFullNetPort.reply encRealSt)
      fun x : (PPTParam 2 × RealSt) × ROCommitQuery =>
        clampedNetStep ob x.1.1 (.inl (.deliverOpen x.2)) x.1.2 := by
  let EIn := encProd (encProd (encPPTParam 2) encRealSt) encROQuery
  let EOut := encProd roCommitFullNetPort.reply encRealSt
  have _ := hp.outBits_poly
  have hcond : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × ROCommitQuery =>
      !decide ((1 : Fin 2) ∈ x.1.1.corrupted) &&
        Option.elim (recStateEquiv x.1.2.1.2) false (Sum.elim (fun _ => false) (fun _ => true)) &&
        (decide ((0 : Fin 2) ∈ x.1.1.corrupted) || Option.elim (commStateEquiv x.1.2.1.1) false
          fun t => t.1 && decide (x.2 = t.2.2))) EIn encBool := by realize_ppt
  have hmapRO : ComputableInPolyTime (fun p : ((PPTParam 2 × RealSt) × ROCommitQuery) ×
      (ℕ × RandomOracleState ROCommitQuery ℕ) =>
      let h := Option.elim (recStateEquiv p.1.1.2.1.2) 0 (Sum.elim (fun _ => 0) id)
      ((.inl .ack : ROCommitFullNetR),
        ((p.1.1.2.1.1, if p.2.1 = h then .opened p.1.2.1 else .committed h), p.2.2)))
      (encProd EIn (encProd encNat encRO)) EOut := by realize_ppt
  have hprepRO : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × ROCommitQuery =>
      (x.1.1.secParam, (x.2, x.1.2.2))) EIn (encProd encUnary (encProd encROQuery encRO)) := by
    realize_ppt
  have hyes : IsPPTOn EIn EOut fun x : (PPTParam 2 × RealSt) × ROCommitQuery =>
      (fun r =>
        let h := Option.elim (recStateEquiv x.1.2.1.2) 0 (Sum.elim (fun _ => 0) id)
        ((.inl .ack : ROCommitFullNetR),
          ((x.1.2.1.1, if r.1 = h then .opened x.2.1 else .committed h), r.2))) <$>
        evalClampedRO ob x.1.1.secParam x.2 x.1.2.2 :=
    ((isPPTOn_evalClampedRO hp).preprocess hprepRO).map_with hmapRO
  refine (IsPPTOn.cond hcond hyes (by realize_ppt : ComputableInPolyTime
    (fun x : (PPTParam 2 × RealSt) × ROCommitQuery => ((.inl .ack : ROCommitFullNetR), x.1.2))
    EIn EOut).isPPTOn).congr fun ⟨⟨p, ⟨⟨comm, rs⟩, ro⟩⟩, o⟩ => ?_
  by_cases h1 : (1 : Fin 2) ∈ p.corrupted
  · simp only [clampedNetStep, h1, ↓reduceIte, ProbComp.eval_pure]
    rfl
  · cases rs with
    | waiting | opened _ =>
      simp only [clampedNetStep, recStateEquiv, Equiv.coe_fn_mk, h1, ↓reduceIte, decide_false,
        Bool.not_false, Option.elim_none, Option.elim_some, Sum.elim_inl, Bool.false_and,
        Bool.true_and, Bool.false_eq_true, ProbComp.eval_pure]
    | committed h =>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · simp only [clampedNetStep, recStateEquiv, Equiv.coe_fn_mk, h1, h0, ↓reduceIte, decide_false,
          Bool.not_false, decide_true, Option.elim_some, Sum.elim_inr, Bool.true_and, Bool.true_or,
          id_eq, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
          Function.comp_def]
        rfl
      · cases comm with
        | idle | committed _ _ =>
          simp only [clampedNetStep, recStateEquiv, commStateEquiv, Equiv.coe_fn_mk, h1, h0,
            ↓reduceIte, decide_false, Bool.not_false, Option.elim_none, Option.elim_some,
            Sum.elim_inr, Bool.true_and, Bool.false_or, Bool.false_and, Bool.false_eq_true,
            ProbComp.eval_pure]
        | opened h' o' =>
          by_cases ho : o = o'
          · simp only [clampedNetStep, recStateEquiv, commStateEquiv, Equiv.coe_fn_mk, h1, h0, ho,
              ↓reduceIte, decide_false, Bool.not_false, decide_true, Option.elim_some, Sum.elim_inr,
              Bool.true_and, Bool.false_or, id_eq, ProbComp.eval_map, ProbComp.eval_bind,
              ProbComp.eval_pure, PMF.map, Function.comp_def]
          · simp only [clampedNetStep, recStateEquiv, commStateEquiv, Equiv.coe_fn_mk, h1, h0, ho,
              ↓reduceIte, decide_false, Bool.not_false, Option.elim_some, Sum.elim_inr,
              Bool.true_and, Bool.false_or, Bool.false_eq_true, ProbComp.eval_pure]

/-- Strict-PPT certificate for the plain network query branch of `clampedNetStep`. -/
public theorem isPPTOn_clampedNetRawStep {sb ob : ℕ → ℕ}
    (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd (encProd (encPPTParam 2) encRealSt) roCommitRawNetPort.query)
      (encProd roCommitFullNetPort.reply encRealSt)
      fun x : (PPTParam 2 × RealSt) × ROCommitNetQ =>
        clampedNetStep ob x.1.1 (.inl x.2) x.1.2 := by
  let ECtx := encProd (encPPTParam 2) encRealSt
  let EOut := encProd roCommitFullNetPort.reply encRealSt
  have hreadC : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × Bool =>
      ((.inl (.commitMsg (Option.elim (commStateEquiv x.1.2.1.1) none
        fun t => some t.2.1)) : ROCommitFullNetR), x.1.2))
      (encProd ECtx encBool) EOut := by realize_ppt
  have hreadO : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × Bool =>
      ((.inl (.openMsg (Option.elim (commStateEquiv x.1.2.1.1) none
        fun t => if t.1 then some t.2.2 else none)) : ROCommitFullNetR), x.1.2))
      (encProd ECtx encBool) EOut := by realize_ppt
  have hread : IsPPTOn (encProd ECtx encBool) EOut fun x : (PPTParam 2 × RealSt) × Bool =>
      clampedNetStep ob x.1.1 (.inl (if x.2 then .readOpen else .readCommit)) x.1.2 :=
    (IsPPTOn.cond (.snd ECtx encBool) hreadO.isPPTOn hreadC.isPPTOn).congr
      fun ⟨⟨p, ⟨⟨comm, rs⟩, ro⟩⟩, b⟩ => by
        cases b <;> cases comm <;> simp [clampedNetStep, commStateEquiv, ProbComp.eval_pure]
  have hdelC : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × ℕ =>
      let rec' :=
        if decide ((1 : Fin 2) ∈ x.1.1.corrupted) = true then x.1.2.1.2
        else Option.elim (recStateEquiv x.1.2.1.2)
          (if decide ((0 : Fin 2) ∈ x.1.1.corrupted) = true then .committed x.2
          else Option.elim (commStateEquiv x.1.2.1.1) .waiting
            fun t => if decide (x.2 = t.2.1) = true then .committed x.2 else .waiting)
          fun _ => x.1.2.1.2
      ((.inl .ack : ROCommitFullNetR), ((x.1.2.1.1, rec'), x.1.2.2)))
      (encProd ECtx encNat) EOut := by
    have _ : ComputableInPolyTime (fun _ : Unit => ROReceiverState.waiting) encUnit encRec :=
      cpt_ofRecState (.const none)
    realize_ppt
  have hdelC' : IsPPTOn (encProd ECtx encNat) EOut fun x : (PPTParam 2 × RealSt) × ℕ =>
      clampedNetStep ob x.1.1 (.inl (.deliverCommit x.2)) x.1.2 :=
    hdelC.isPPTOn.congr fun ⟨⟨p, ⟨⟨comm, rs⟩, ro⟩⟩, c⟩ => by
      by_cases h1 : (1 : Fin 2) ∈ p.corrupted
      · simp [clampedNetStep, h1, ProbComp.eval_pure]
      · cases rs with
        | committed _ | opened _ => simp [clampedNetStep, recStateEquiv, h1, ProbComp.eval_pure]
        | waiting =>
          by_cases h0 : (0 : Fin 2) ∈ p.corrupted
          · simp [clampedNetStep, recStateEquiv, h1, h0, ProbComp.eval_pure]
          · cases comm <;>
              simp [clampedNetStep, recStateEquiv, commStateEquiv, h1, h0, ProbComp.eval_pure]
  have hrawSum : IsPPTOn (encProd ECtx (encSum encBool (encSum encNat encROQuery))) EOut
      fun x : (PPTParam 2 × RealSt) × (Bool ⊕ (ℕ ⊕ ROCommitQuery)) =>
        clampedNetStep ob x.1.1 (.inl (ROCommitNetQ.equivSum.symm x.2)) x.1.2 :=
    (IsPPTOn.sumElimSnd hread (IsPPTOn.sumElimSnd hdelC' (isPPTOn_clampedDeliverOpen hp))).congr
      fun ⟨_, q⟩ => by rcases q with _ | _ | _ <;> [cases ‹Bool› <;> rfl; rfl; rfl]
  refine (hrawSum.preprocess ((ComputableInPolyTime.fst ECtx roCommitRawNetPort.query).prod
    ((ComputableInPolyTime.of_eq (fun _ => rfl) : ComputableInPolyTime ROCommitNetQ.equivSum
      roCommitRawNetPort.query (encSum encBool (encSum encNat encROQuery))).comp
      (ComputableInPolyTime.snd ECtx roCommitRawNetPort.query)))).congr fun ⟨_, q⟩ => ?_
  cases q <;> rfl

/-- Strict-PPT certificate for the party-routed RO query branch of `clampedNetStep`. -/
public theorem isPPTOn_clampedNetROParty {sb ob : ℕ → ℕ}
    (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd (encProd (encPPTParam 2) encRealSt) roPartyPort.query)
      (encProd roCommitFullNetPort.reply encRealSt)
      fun x : (PPTParam 2 × RealSt) × (Fin 2 × ROCommitQuery) =>
        clampedNetStep ob x.1.1 (.inr (.inl x.2)) x.1.2 := by
  let ECtx := encProd (encPPTParam 2) encRealSt
  let EIn := encProd ECtx roPartyPort.query
  let EOut := encProd roCommitFullNetPort.reply encRealSt
  have _ : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × (Fin 2 × ROCommitQuery) =>
      x.2.1) EIn (encFinite (Fin 2)) :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 2))
      (encOut := encFinite (Fin 2)) id).comp
      ((ComputableInPolyTime.fst (encFinEnum (Fin 2)) encROQuery).comp (.snd ECtx _))
  have _ : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × (Fin 2 × ROCommitQuery) =>
      x.2.2) EIn encROQuery := by
    dsimp only [EIn, ECtx]
    unfold roPartyPort WordPort.party roQueryPort
    realize_ppt
  have hmem : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × (Fin 2 × ROCommitQuery) =>
      decide (x.2.1 ∈ x.1.1.corrupted)) EIn encBool := by realize_ppt
  have hmap : ComputableInPolyTime (fun p : ((PPTParam 2 × RealSt) × (Fin 2 × ROCommitQuery)) ×
      (ℕ × RandomOracleState ROCommitQuery ℕ) =>
      ((.inr (.inl (some p.2.1)) : ROCommitFullNetR), (p.1.1.2.1, p.2.2)))
      (encProd EIn (encProd encNat encRO)) EOut := by
    have _ : ComputableInPolyTime some encNat (encSilentOption encNat) :=
      ComputableInPolyTime.optionSome encNat
    realize_ppt
  have hprep : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × (Fin 2 × ROCommitQuery) =>
      (x.1.1.secParam, (x.2.2, x.1.2.2))) EIn (encProd encUnary (encProd encROQuery encRO)) := by
    realize_ppt
  have hyes : IsPPTOn EIn EOut fun x : (PPTParam 2 × RealSt) × (Fin 2 × ROCommitQuery) =>
      (fun r => ((.inr (.inl (some r.1)) : ROCommitFullNetR), (x.1.2.1, r.2))) <$>
        evalClampedRO ob x.1.1.secParam x.2.2 x.1.2.2 :=
    ((isPPTOn_evalClampedRO hp).preprocess hprep).map_with hmap
  have hno : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × (Fin 2 × ROCommitQuery) =>
      ((.inr (.inl none) : ROCommitFullNetR), x.1.2)) EIn EOut := by
    have _ : ComputableInPolyTime (fun _ : Unit => (none : Option ℕ))
        encUnit (encSilentOption encNat) := .const none
    realize_ppt
  refine (IsPPTOn.cond hmem hyes hno.isPPTOn).congr fun ⟨⟨p, ⟨⟨comm, recS⟩, ro⟩⟩, ⟨i, rq⟩⟩ => ?_
  by_cases hi : i ∈ p.corrupted
  · simp only [clampedNetStep, hi, decide_true, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, Function.comp_def]
  · simp only [clampedNetStep, hi, decide_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- Strict-PPT certificate for the routed RO branch of `clampedNetStep`. -/
public theorem isPPTOn_clampedNetROStep {sb ob : ℕ → ℕ}
    (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd (encProd (encPPTParam 2) encRealSt) roIdealNetPort.query)
      (encProd roCommitFullNetPort.reply encRealSt)
      fun x : (PPTParam 2 × RealSt) × RoutedNetQ 2 ROCommitQuery ROCommitQuery =>
        clampedNetStep ob x.1.1 (.inr x.2) x.1.2 := by
  let ECtx := encProd (encPPTParam 2) encRealSt
  let EOut := encProd roCommitFullNetPort.reply encRealSt
  have hmap : ComputableInPolyTime (fun p : ((PPTParam 2 × RealSt) × ROCommitQuery) ×
      (ℕ × RandomOracleState ROCommitQuery ℕ) =>
      ((.inr (.inr p.2.1) : ROCommitFullNetR), (p.1.1.2.1, p.2.2)))
      (encProd (encProd ECtx encROQuery) (encProd encNat encRO)) EOut := by realize_ppt
  have hprep : ComputableInPolyTime (fun x : (PPTParam 2 × RealSt) × ROCommitQuery =>
      (x.1.1.secParam, (x.2, x.1.2.2))) (encProd ECtx encROQuery)
      (encProd encUnary (encProd encROQuery encRO)) := by realize_ppt
  have hroStep : IsPPTOn (encProd ECtx encROQuery) EOut
      fun x : (PPTParam 2 × RealSt) × ROCommitQuery =>
        (fun r => ((.inr (.inr r.1) : ROCommitFullNetR), (x.1.2.1, r.2))) <$>
          evalClampedRO ob x.1.1.secParam x.2 x.1.2.2 :=
    ((isPPTOn_evalClampedRO hp).preprocess hprep).map_with hmap
  have hroBack : IsPPTOn (encProd ECtx encROQuery) EOut
      fun x : (PPTParam 2 × RealSt) × ROCommitQuery =>
        clampedNetStep ob x.1.1 (.inr (.inr x.2)) x.1.2 :=
    hroStep.congr fun ⟨⟨p, ⟨⟨comm, recS⟩, ro⟩⟩, rq⟩ => by
      simp only [clampedNetStep, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, Function.comp_def]
  exact (IsPPTOn.sumElimSnd (isPPTOn_clampedNetROParty hp) hroBack).congr
    fun ⟨_, q⟩ => by cases q <;> rfl

/-- Strict-PPT certificate for the full network/RO handler `clampedNetStep`. -/
public theorem isPPTOn_clampedNetStep {sb ob : ℕ → ℕ}
    (hp : ROCommitParamsEfficient sb ob) :
    IsPPTOn (encProd (encPPTParam 2) (encProd roCommitFullNetPort.query encRealSt))
      (encProd roCommitFullNetPort.reply encRealSt)
      fun x : PPTParam 2 × (ROCommitFullNetQ × RealSt) =>
        clampedNetStep ob x.1 x.2.1 x.2.2 := by
  let ECtx := encProd (encPPTParam 2) encRealSt
  have hsum : IsPPTOn (encProd ECtx roCommitFullNetPort.query)
      (encProd roCommitFullNetPort.reply encRealSt)
      (fun x : (PPTParam 2 × RealSt) × ROCommitFullNetQ =>
        clampedNetStep ob x.1.1 x.2 x.1.2) :=
    (IsPPTOn.sumElimSnd (isPPTOn_clampedNetRawStep hp)
      (isPPTOn_clampedNetROStep hp)).congr fun ⟨⟨_, _⟩, q⟩ => by cases q <;> rfl
  have hprep : ComputableInPolyTime (fun x : PPTParam 2 × (ROCommitFullNetQ × RealSt) =>
      ((x.1, x.2.2), x.2.1))
      (encProd (encPPTParam 2) (encProd roCommitFullNetPort.query encRealSt))
      (encProd ECtx roCommitFullNetPort.query) := by realize_ppt
  exact (hsum.preprocess hprep).congr fun ⟨_, _, _⟩ => rfl

private theorem mem_support_closeEval_of_mem_support {α : Type}
    {p : ProbOracleComp OracleSpec.empty α} {x : α} (hx : x ∈ OracleComp.support p) :
    x ∈ (Machine.closeEval p).support := by
  induction p using OracleComp.induction with
  | pure a =>
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hx
    rw [Machine.closeEval_pure, PMF.mem_support_pure_iff]
  | query_bind q cont ih =>
    cases q with
    | inr e => exact e.elim
    | inl k =>
      rw [OracleComp.mem_supportWith_freeMBind_iff] at hx
      obtain ⟨a, -, ha⟩ := hx
      have heq : PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
      rw [heq, Machine.closeEval_bind, Machine.closeEval_sample, PMF.mem_support_bind_iff]
      exact ⟨a, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin k a, ih a ha⟩

/-- Semantic bridge equating `roCommitClamped`'s party handler with `clampedPartyStep`. -/
public theorem closeEval_roCommitClamped_inl {saltBits outBits : ℕ → ℕ}
    (p : PPTParam 2) (req state : List Bool) :
    Machine.closeEval (((roCommitClamped saltBits outBits p.secParam p.corrupted).handle
      (.inl (fcomPartyPort.queryDecoder.decode req))).run (decRealSt.decode state)) =
      (clampedPartyStep saltBits outBits p
        (fcomPartyPort.queryDecoder.decode req) (decRealSt.decode state)).eval := by
  rcases fcomPartyPort.queryDecoder.decode req with ⟨i, cmd⟩
  rcases decRealSt.decode state with ⟨⟨comm, recS⟩, ro⟩
  rw [roCommitClamped_handle_inl_eq]
  dsimp only
  by_cases hi0 : i = 0
  · subst hi0
    by_cases h0 : (0 : Fin 2) ∈ p.corrupted
    · simp only [clampedPartyStep, h0, ↓reduceIte, ProbComp.eval_pure]
      rfl
    · cases cmd with
      | commit b =>
        cases comm
        · simp only [clampedPartyStep, h0, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.map, Function.comp_def]
          rfl
        all_goals simp only [clampedPartyStep, h0, ↓reduceIte, ProbComp.eval_pure]
        all_goals rfl
      | _ =>
        cases comm
        all_goals simp only [clampedPartyStep, h0, ↓reduceIte, ProbComp.eval_pure]
        all_goals rfl
  · by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp only [clampedPartyStep, hi0, h1, ↓reduceIte, ProbComp.eval_pure]
      rfl
    · cases cmd <;> cases recS <;>
        simp only [clampedPartyStep, hi0, h1, ↓reduceIte, ProbComp.eval_pure]
      all_goals rfl

/-- Semantic bridge equating `roCommitClamped`'s network/RO handler with `clampedNetStep`. -/
public theorem closeEval_roCommitClamped_inr {saltBits outBits : ℕ → ℕ}
    (p : PPTParam 2) (req state : List Bool) :
    Machine.closeEval (((roCommitClamped saltBits outBits p.secParam p.corrupted).handle
      (.inr (roCommitFullNetPort.queryDecoder.decode req))).run (decRealSt.decode state)) =
      (clampedNetStep outBits p
        (roCommitFullNetPort.queryDecoder.decode req) (decRealSt.decode state)).eval := by
  rcases decRealSt.decode state with ⟨⟨comm, recS⟩, ro⟩
  rcases roCommitFullNetPort.queryDecoder.decode req with (pq | (⟨i, rq⟩ | rq))
  · rw [roCommitClamped_handle_raw_eq]
    cases pq with
    | readCommit | readOpen =>
      simp only [clampedNetStep, ProbComp.eval_pure]
      rfl
    | deliverCommit h =>
      by_cases h1 : (1 : Fin 2) ∈ p.corrupted
      · simp only [clampedNetStep, h1, ↓reduceIte, ProbComp.eval_pure]
        rfl
      · cases recS with
        | committed _ | opened _ =>
          simp only [clampedNetStep, h1, ↓reduceIte, ProbComp.eval_pure]
          rfl
        | waiting =>
          by_cases h0 : (0 : Fin 2) ∈ p.corrupted
          · simp only [clampedNetStep, h1, h0, ↓reduceIte, ProbComp.eval_pure]
            rfl
          · cases comm <;> simp only [clampedNetStep, h1, h0, ↓reduceIte, ProbComp.eval_pure]
            all_goals rfl
    | deliverOpen o =>
      by_cases h1 : (1 : Fin 2) ∈ p.corrupted
      · simp only [clampedNetStep, h1, ↓reduceIte, ProbComp.eval_pure]
        rfl
      · cases recS with
        | waiting | opened _ =>
          simp only [clampedNetStep, h1, ↓reduceIte, ProbComp.eval_pure]
          rfl
        | committed h =>
          by_cases h0 : (0 : Fin 2) ∈ p.corrupted
          · simp only [clampedNetStep, h1, h0, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.map, Function.comp_def]
            rfl
          · dsimp only [clampedNetStep]
            simp only [h1, h0, ↓reduceIte]
            split_ifs
            · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
              rfl
            · simp only [ProbComp.eval_pure]
              rfl
  · rw [roCommitClamped_handle_eq]
    by_cases hi : i ∈ p.corrupted
    · simp only [clampedNetStep, hi, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        Function.comp_def]
      rfl
    · simp only [clampedNetStep, hi, ↓reduceIte, ProbComp.eval_pure]
      rfl
  · rw [roCommitClamped_handle_eq]
    simp only [clampedNetStep, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      Function.comp_def]
    rfl

private noncomputable def roClampedGrowth (saltBits outBits : ℕ → ℕ)
    (p : PPTParam 2) (w : List Bool) : ℕ :=
  4 * (fcomPartyPort.query (fcomPartyPort.queryDecoder.decode w)).length +
    4 * (roCommitFullNetPort.query (roCommitFullNetPort.queryDecoder.decode w)).length +
    10 * (saltBits p.secParam + outBits p.secParam) + 80

private theorem roCommitClamped_growth_poly {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    PolyBounded (fun x : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits x).length)
      fun x => roClampedGrowth saltBits outBits x.1 x.2 := by
  have _ := hp.saltBits_poly
  have _ := hp.outBits_poly
  have hs_len : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      fun p => saltBits p.secParam := by
    simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      (by realize_ppt : ComputableInPolyTime (fun p : PPTParam 2 => saltBits p.secParam)
        (encPPTParam 2) encUnary).polyBounded_length
  have ho_len : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      fun p => outBits p.secParam := by
    simpa only [encUnary_apply, List.length_replicate, Function.comp_def] using
      (by realize_ppt : ComputableInPolyTime (fun p : PPTParam 2 => outBits p.secParam)
        (encPPTParam 2) encUnary).polyBounded_length
  have _ := fcomPartyPort.queryDecoder.computableInPolyTime.encoding_comp
  have _ := roCommitFullNetPort.queryDecoder.computableInPolyTime.encoding_comp
  have hw1 := (by realize_ppt : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      fcomPartyPort.query (fcomPartyPort.queryDecoder.decode x.2))
      (encProd (encPPTParam 2) encBits) encBits).polyBounded_length
  have hw2 := (by realize_ppt : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      roCommitFullNetPort.query (roCommitFullNetPort.queryDecoder.decode x.2))
      (encProd (encPPTParam 2) encBits) encBits).polyBounded_length
  dsimp only [roClampedGrowth]
  growth_poly [hs_len, ho_len, hw1, hw2]

/-- Strict-PPT certificate for the initial state distribution of `roCommitClamped`. -/
public theorem roCommitClamped_init_isPPT (saltBits outBits : ℕ → ℕ) :
    IsPPTOn (encPPTParam 2) encBits fun p =>
      (WordCodec.ofDecoder decRealSt).enc <$>
        (roCommitClamped saltBits outBits p.secParam p.corrupted).init := by
  have _ : ComputableInPolyTime
      (fun p : PPTParam 2 =>
        (((.idle, .waiting), { secParam := p.secParam, cache := [] }) : RealSt))
      (encPPTParam 2) encRealSt := by
    have _ : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary
    have _ : ComputableInPolyTime (fun _ : Unit => CommitterState.idle) encUnit encComm :=
      cpt_ofCommState (.const none)
    have _ : ComputableInPolyTime (fun _ : Unit => ROReceiverState.waiting) encUnit encRec :=
      cpt_ofRecState (.const none)
    realize_ppt
  exact (by assumption : ComputableInPolyTime _ (encPPTParam 2) encRealSt).encoding_comp.isPPTOn

/-- Strict-PPT certificate for the oracle-bound word handler of `roCommitClamped`. -/
public theorem roCommitClamped_handle_isPPT {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    let iP := WordInterface.protocol fcomPartyPort roCommitFullNetPort
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (roCommitClamped saltBits outBits) WordInterface.empty iP
        (fun _ _ => WordCodec.ofDecoder decRealSt) x.1 x.2.1 x.2.2) := by
  let iP := WordInterface.protocol fcomPartyPort roCommitFullNetPort
  let ECall := encHandlerCall (encPPTParam 2) (encFinite iP.Channel) encBits
  have _ := fcomPartyPort.queryDecoder.computableInPolyTime
  have _ := roCommitFullNetPort.queryDecoder.computableInPolyTime
  have _ := decRealSt.computableInPolyTime
  have hprepP : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool =>
        (x.1, (fcomPartyPort.queryDecoder.decode x.2.1.2, decRealSt.decode x.2.2)))
      ECall (encProd (encPPTParam 2) (encProd fcomPartyPort.query encRealSt)) := by realize_ppt
  have hparty : IsPPTOn ECall (encProd encBits encBits)
      (fun x => (fun res => (fcomPartyPort.reply res.1, encRealSt res.2)) <$>
        clampedPartyStep saltBits outBits x.1 (fcomPartyPort.queryDecoder.decode x.2.1.2)
          (decRealSt.decode x.2.2)) :=
    ((isPPTOn_clampedPartyStep hp).preprocess hprepP).map
      (ComputableInPolyTime.of_eq fun _ => rfl)
  have hprepN : ComputableInPolyTime
      (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool =>
        (x.1, (roCommitFullNetPort.queryDecoder.decode x.2.1.2, decRealSt.decode x.2.2)))
      ECall (encProd (encPPTParam 2) (encProd roCommitFullNetPort.query encRealSt)) := by
    realize_ppt
  have hnet : IsPPTOn ECall (encProd encBits encBits)
      (fun x => (fun res => (roCommitFullNetPort.reply res.1, encRealSt res.2)) <$>
        clampedNetStep outBits x.1 (roCommitFullNetPort.queryDecoder.decode x.2.1.2)
          (decRealSt.decode x.2.2)) :=
    ((isPPTOn_clampedNetStep hp).preprocess hprepN).map
      (ComputableInPolyTime.of_eq fun _ => rfl)
  have hch : ComputableInPolyTime (fun x : PPTParam 2 × (iP.Channel × List Bool) × List Bool =>
      match x.2.1.1 with | .inl () => true | .inr () => false) ECall encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinite iP.Channel) (encOut := encBool)
      fun c : Unit ⊕ Unit => match c with | .inl () => true | .inr () => false).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))
  refine ((IsPPTOn.cond hch hparty hnet).isOraclePPTOn).congr fun x _ _ _ => ?_
  rcases x with ⟨p, ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, req⟩, state⟩
  · rw [ProbOracleComp.runWith_sample]
    dsimp only [wordHandle, WordCodec.ofDecoder]
    have hq : iP.decodeQuery (.inl PUnit.unit) req =
        .inl (fcomPartyPort.queryDecoder.decode req) := rfl
    simp only [↓reduceIte]
    rw [ProbOracleComp.runWith_map, runWith_lowerWith_empty, hq, ProbComp.eval_map,
      PMF.map_comp, PMF.map_comp, closeEval_roCommitClamped_inl]
    rfl
  · rw [ProbOracleComp.runWith_sample]
    dsimp only [wordHandle, WordCodec.ofDecoder]
    have hq : iP.decodeQuery (.inr PUnit.unit) req =
        .inr (roCommitFullNetPort.queryDecoder.decode req) := rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ProbOracleComp.runWith_map, runWith_lowerWith_empty, hq, ProbComp.eval_map,
      PMF.map_comp, PMF.map_comp, closeEval_roCommitClamped_inr]
    rfl

public theorem roCommitClamped_isPPT {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    (roCommitClamped saltBits outBits).IsPPT fcomPartyPort roCommitFullNetPort := by
  let iP := WordInterface.protocol fcomPartyPort roCommitFullNetPort
  refine ⟨{
    codec := fun _ _ => WordCodec.ofDecoder decRealSt
    init := roCommitClamped_init_isPPT saltBits outBits
    handle := roCommitClamped_handle_isPPT hp
    normalize := WordCodec.computable_normalize_ofDecoder decRealSt
    growth := roClampedGrowth saltBits outBits
    growth_poly := roCommitClamped_growth_poly hp
    preserve := fun p req s res hres => ?_ }⟩
  dsimp only [wordHandle, WordCodec.ofDecoder] at hres
  rw [OracleComp.mem_supportWith_map_iff] at hres
  obtain ⟨⟨r, s'⟩, hrs, rfl⟩ := hres
  erw [decRealSt.decode_enc] at hrs
  have hle := roCommitClamped_preserve p (iP.decodeQuery req.1 req.2) s s' r
    (mem_support_closeEval_of_mem_support
      (ProbOracleComp.support_lowerWith_subset WordInterface.empty p.replyBound _ hrs))
  rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
  · have hq : (iP.request (iP.decodeQuery (.inl PUnit.unit) w)).length =
        (fcomPartyPort.query (fcomPartyPort.queryDecoder.decode w)).length := rfl
    dsimp only [roClampedGrowth]
    rw [hq] at hle
    omega
  · have hq : (iP.request (iP.decodeQuery (.inr PUnit.unit) w)).length =
        (roCommitFullNetPort.query (roCommitFullNetPort.queryDecoder.decode w)).length := rfl
    dsimp only [roClampedGrowth]
    rw [hq] at hle
    omega

end Cslib.Crypto.Protocols.UC
