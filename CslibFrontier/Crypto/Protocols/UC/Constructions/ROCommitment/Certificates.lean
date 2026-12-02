/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.SimStep
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Tactic.EncLen

/-!
# Strict-PPT Certificates for UC Random-Oracle Commitment

Certifies uniform strict PPT for `roCommitSim` and `compSim (roCommitSim saltBits outBits) A`
over admissible adversaries `A` (unconditionally admitting `dummyAdversary`) in the
static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]).

Framing `simCommit`/`recState` at weight `4` (`simOpen = none`) vs. `2` (`simOpen = some o`) with
unframed `cache` cancels the `2 * (encNat h).length` cache-insertion copy cost on all decoded
states. Because off-invariant `readCommit` echoes arbitrary `simCommit`, `roCommitSim` is not
universally `Machine.IsReplyBounded`, so simulator composition uses
`PPTCertificate.isPPT_comp_of_steady` under `ROCommitAdversaryAdmissible`. Protocol-side
strict-PPT certification (`roCommitProtocol.IsPPT` and `froDyadic.IsPPT`) is not certified here
(tracked in #5293); `Computational.EmulatesOn` does not require it.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ROCommitParamsEfficient`: unary-polytime efficiency hypotheses on
  `saltBits` and `outBits`.
* `Cslib.Crypto.Protocols.UC.ROCommitAdversaryAdmissible`: structural admissibility predicate on
  real-world `roCommitProtocol` adversaries supplying the caller premises of
  `PPTCertificate.isPPT_comp_of_steady`.

## Main results

* `Cslib.Crypto.Protocols.UC.roCommitParamsEfficient_id`: default efficiency witness for
  `saltBits := id`, `outBits := id`.
* `Cslib.Crypto.Protocols.UC.isPPT_roCommitSim`: uniform strict-PPT certificate for `roCommitSim`.
* `Cslib.Crypto.Protocols.UC.roCommitAdversaryAdmissible_dummy`: `dummyAdversary` satisfies
  `ROCommitAdversaryAdmissible` unconditionally.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_roCommitSim`: uniform strict-PPT certificate for
  `compSim (roCommitSim saltBits outBits) A` over any admissible adversary `A`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime (fst snd const id' sumInl sumInr sumElim optionSome optionGetD
  optionIsSome of_finite bool_and' decide_eq')
open ROCommitmentInternal (lt_two_pow_dyadic roCommitSim_step_cases)

/-- Uniform strict-PPT length-parameter hypotheses: `saltBits` and `outBits` are unary polytime. -/
structure ROCommitParamsEfficient (saltBits outBits : ℕ → ℕ) : Prop where
  /-- Salt bit-width `saltBits κ` is computable in polynomial time from unary `κ` to unary. -/
  saltBits_poly : ComputableInPolyTime saltBits encUnary encUnary
  /-- Digest bit-width `outBits κ` is computable in polynomial time from unary `κ` to unary. -/
  outBits_poly : ComputableInPolyTime outBits encUnary encUnary

/-- Default parameter witness with `κ`-bit salts and `κ`-bit digests (`id`). -/
theorem roCommitParamsEfficient_id : ROCommitParamsEfficient id id := ⟨id', id'⟩

private abbrev CPT := @ComputableInPolyTime

private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2

private abbrev encQ := encROCommitQuery

private abbrev encN := encOption encNat

private abbrev encO := encOption encQ

private abbrev encB := encOption encBool

private abbrev encC := encMemoCache encQ encNat

private abbrev idealIf := WordInterface.net comIdealNetPort

private abbrev IdProg := ProbOracleComp (netSpec ComIdealNetQ ComIdealNetR)

private abbrev OPPT {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → WordOracleComp Unit β) := IsOraclePPTOn ea eb f

private abbrev low {α : Type} (b : ℕ) (p : IdProg α) : WordOracleComp Unit α :=
  ProbOracleComp.lowerWith idealIf b p

private abbrev rlen (r : ROCommitRoutedR) := (roCommitRealNetPort.reply r).length

private abbrev qlen (q : ROCommitRoutedQ) := (roCommitRealNetPort.query q).length

private abbrev mkS := ROCommitSimState.mk

private abbrev ackR : ROCommitRoutedR := .inr (.inl .ack)

section PrivateCerts

variable {α β γ δ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
  {ed : δ ↪ List Bool}

private theorem eval_dyadicSample_eq_sampleBinaryNat (bits : ℕ → ℕ) (κ : ℕ) :
    (dyadicSample bits κ).eval = (ProbComp.sampleBinaryNat (bits κ)).eval := by
  ext y
  rw [eval_dyadicSample_apply, ProbComp.eval_sampleBinaryNat, PMF.map_apply]
  split_ifs with hy
  · rw [tsum_eq_single (⟨y, hy⟩ : Fin (2 ^ bits κ))]
    · simp [PMF.uniformOfFintype_apply]
    · intro x hx
      simp [show y ≠ x.val from fun h => hx (Fin.ext h.symm)]
  · symm
    rw [tsum_fintype]
    exact Finset.sum_eq_zero fun x _ => by simp [show y ≠ x.val by omega]

private theorem isPPTOn_dyadicSample {bits : ℕ → ℕ} {f : α → ℕ}
    (hb : CPT bits encUnary encUnary) (hf : CPT f ea encUnary) :
    IsPPTOn ea encNat fun a => dyadicSample bits (f a) :=
  (ComputableInPolyTime.sampleBinaryNat (hb.comp hf)).congr fun a =>
    (eval_dyadicSample_eq_sampleBinaryNat bits (f a)).symm

private theorem poly_eq [DecidableEq β] {f g : α → β} (hf : CPT f ea eb) (hg : CPT g ea eb) :
    CPT (fun x => decide (f x = g x)) ea encBool :=
  (decide_eq' hf.encoding_comp hg.encoding_comp).of_enc_eq fun _ =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by simp [eb.injective.eq_iff]))

private theorem oppt_eq {f g : α → WordOracleComp Unit β} (h : ∀ x, f x = g x)
    (hf : OPPT ea eb f) : OPPT ea eb g :=
  hf.congr fun x _ o t => congrArg (fun p => ProbOracleComp.runWith o p t) (h x)

private theorem oppt_pure {lim : α → ℕ} {f : α → β} (hf : CPT f ea eb) :
    OPPT ea eb fun x => low (lim x) (pure (f x)) := hf.isPPTOn.isOraclePPTOn

private theorem oppt_sample {b : α → ℕ} {p : α → ProbComp β} (hp : IsPPTOn ea eb p) :
    OPPT ea eb fun x => low (b x) (ProbOracleComp.sample (p x)) :=
  (hp.isOraclePPTOn (Operation := Unit)).congr fun _ _ _ _ => by
    simp only [low, ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample]
    rfl

private theorem oppt_bind {lim : α → ℕ} {p : α → IdProg β} {k : α → β → IdProg γ}
    (hp : OPPT ea eb fun x => low (lim x) (p x))
    (hk : OPPT (encProd ea eb) ec fun z => low (lim z.1) (k z.1 z.2)) :
    OPPT ea ec fun x => low (lim x) (p x >>= k x) :=
  (hp.bind_with (second := fun x b => low (lim x) (k x b)) hk).congr fun _ _ _ _ => by
    simp only [low, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
    rfl

private theorem oppt_net {lim : α → ℕ} {q : α → ComIdealNetQ} {k : α → ComIdealNetR → IdProg γ}
    (hlim : CPT lim ea encUnary) (hq : CPT q ea comIdealNetPort.query)
    (hk : ∀ r, OPPT ea ec fun x => low (lim x) (k x r)) :
    OPPT ea ec fun x => low (lim x) (queryNet (q x) >>= k x) := by
  have : Finite CommitmentOutput := finite_commitmentOutput
  exact oppt_bind (((IsOraclePPTOn.query_take () hq.encoding_comp hlim).map
      comIdealNetPort.replyDecoder.computableInPolyTime).congr fun _ _ _ _ => rfl) <|
    IsOraclePPTOn.finite_cases (tagEncoding := comIdealNetPort.reply) (snd ea _)
      fun r => (hk r).preprocess (fst ea _)

private theorem oppt_onCom {lim : α → ℕ} {onD onC : α → IdProg γ} (hlim : CPT lim ea encUnary)
    (hD : OPPT ea ec fun x => low (lim x) (onD x))
    (hC : OPPT ea ec fun x => low (lim x) (onC x)) :
    OPPT ea ec fun x => low (lim x) (queryNet (.inr .query) >>= fun r =>
      match r with | .inr (some _) => onC x | _ => onD x) :=
  oppt_net hlim (const (Sum.inr CommitmentBackdoor.query : ComIdealNetQ)) fun
    | .inr (some _) => hC | .inl _ | .inr none => hD

private theorem oppt_onOpen {lim : α → ℕ} {onD : α → IdProg γ} {onO : Bool → α → IdProg γ}
    (hlim : CPT lim ea encUnary) (hD : OPPT ea ec fun x => low (lim x) (onD x))
    (hO : ∀ b, OPPT ea ec fun x => low (lim x) (onO b x)) :
    OPPT ea ec fun x => low (lim x) (queryNet (.inr .query) >>= fun r =>
      match r with | .inr (some (.opened b)) => onO b x | _ => onD x) :=
  oppt_net hlim (const (Sum.inr CommitmentBackdoor.query : ComIdealNetQ)) fun
    | .inr (some (.opened b)) => hO b | .inl _ | .inr none | .inr (some .receipt) => hD

private theorem oppt_opt (dflt : β) {opt : α → Option β} (hopt : CPT opt ea (encOption eb))
    {onN : α → WordOracleComp Unit γ} {onS : α → β → WordOracleComp Unit γ}
    (hN : OPPT ea ec onN) (hS : OPPT (encProd ea eb) ec fun z => onS z.1 z.2) :
    OPPT ea ec fun x => match opt x with | none => onN x | some b => onS x b :=
  oppt_eq (fun x => by dsimp only [Function.comp_apply]; cases opt x <;> simp) <|
    IsOraclePPTOn.cond (optionIsSome hopt)
      (hS.preprocess (id'.prod ((optionGetD eb).comp (hopt.prod (const dflt))))) hN

private theorem oppt_sumSnd (db : β) (dc : γ)
    {fL : α × β → WordOracleComp Unit δ} {fR : α × γ → WordOracleComp Unit δ}
    (hL : OPPT (encProd ea eb) ed fL) (hR : OPPT (encProd ea ec) ed fR) :
    OPPT (encProd ea (encSum eb ec)) ed fun z =>
      z.2.elim (fun b => fL (z.1, b)) (fun c => fR (z.1, c)) :=
  oppt_eq (fun ⟨_, v⟩ => by cases v <;> rfl) <|
    IsOraclePPTOn.cond ((sumElim (const true) (const false)).comp (snd ea (encSum eb ec)))
      (hL.preprocess ((fst ea _).prod ((sumElim id' (const db)).comp (snd ea _))))
      (hR.preprocess ((fst ea _).prod ((sumElim (const dc) id').comp (snd ea _))))

private theorem oppt_ite_q {lim : α → ℕ} {cond : α → Prop} [∀ x, Decidable (cond x)]
    (bq : ComIdealNetQ) {a b : α → γ} (hlim : CPT lim ea encUnary)
    (hcond : CPT (fun x => decide (cond x)) ea encBool) (ha : CPT a ea ec) (hb : CPT b ea ec) :
    OPPT ea ec fun x => low (lim x)
      (if cond x then queryNet bq >>= fun _ => pure (a x) else pure (b x)) :=
  oppt_eq (fun x => by by_cases h : cond x <;> simp only [h, ↓reduceIte]) <| IsOraclePPTOn.ite hcond
      (oppt_net hlim (const bq) fun _ => oppt_pure (lim := lim) ha) (oppt_pure (lim := lim) hb)

private def simRecEquiv : ROCommitSimRec ≃ Option (Option ℕ) :=
  ⟨fun | .waiting => none | .opened => some none | .committed h => some (some h),
   fun | none => .waiting | some none => .opened | some (some h) => .committed h,
   by rintro (_ | _ | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩

private abbrev encR : ROCommitSimRec ↪ List Bool := simRecEquiv.toEmbedding.trans (encOption encN)

private abbrev NoneRep := (Option ℕ × (ROCommitSimRec × Option Bool)) × List (ROCommitQuery × ℕ)

private abbrev SomeRep :=
  ROCommitQuery × (Option ℕ × (ROCommitSimRec × (Option Bool × List (ROCommitQuery × ℕ))))

private def simStateEquiv : ROCommitSimState ≃ NoneRep ⊕ SomeRep :=
  ⟨fun s => match s.simOpen with
    | none => .inl ((s.simCommit, (s.recState, s.extracted)), s.cache)
    | some o => .inr (o, (s.simCommit, (s.recState, (s.extracted, s.cache)))),
   fun | .inl ((sc, (rs, ex)), ca) => ⟨ca, sc, none, rs, ex⟩
       | .inr (o, (sc, (rs, (ex, ca)))) => ⟨ca, sc, some o, rs, ex⟩,
   by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl, by rintro (⟨⟨_, _, _⟩, _⟩ | ⟨_, _, _, _, _⟩) <;> rfl⟩

private abbrev encNone : NoneRep ↪ List Bool := encProd (encProd encN (encProd encR encB)) encC

private abbrev encSome : SomeRep ↪ List Bool :=
  encProd encQ (encProd encN (encProd encR (encProd encB encC)))

private abbrev encS : ROCommitSimState ↪ List Bool :=
  simStateEquiv.toEmbedding.trans (encSum encNone encSome)

private abbrev slen (s : ROCommitSimState) := (encS s).length

private def decSimState : Decoder encS :=
  let dR : Decoder encR := (Decoder.option (Decoder.option Decoder.nat)).mapEquiv simRecEquiv
  let dQ : Decoder encQ := Decoder.pair Decoder.bool Decoder.nat
  let dC : Decoder encC := Decoder.list (Decoder.pair dQ Decoder.nat)
  (Decoder.sum (Decoder.pair (Decoder.pair (Decoder.option Decoder.nat)
      (Decoder.pair dR (Decoder.option Decoder.bool))) dC)
    (Decoder.pair dQ (Decoder.pair (Decoder.option Decoder.nat)
      (Decoder.pair dR (Decoder.pair (Decoder.option Decoder.bool) dC))))).mapEquiv simStateEquiv

private def simCodec : WordCodec ROCommitSimState :=
  ⟨encS, decSimState.decode, decSimState.decode_enc⟩

private theorem len_simNone {s : ROCommitSimState} (h : s.simOpen = none) :
    slen s = 4 * (encN s.simCommit).length + 4 * (encR s.recState).length +
      2 * (encB s.extracted).length + (encC s.cache).length + 6 := by
  have heq : encS s = false :: encNone ((s.simCommit, (s.recState, s.extracted)), s.cache) := by
    simp [encS, simStateEquiv, h]
  change (encS s).length = _
  rw [heq]
  enc_len [encNone]

private theorem len_simSome {s : ROCommitSimState} {o : ROCommitQuery} (h : s.simOpen = some o) :
    slen s = 2 * (encQ o).length + 2 * (encN s.simCommit).length + 2 * (encR s.recState).length +
      2 * (encB s.extracted).length + (encC s.cache).length + 5 := by
  have heq : encS s = true :: encSome (o, (s.simCommit, (s.recState, (s.extracted, s.cache)))) := by
    simp [encS, simStateEquiv, h]
  change (encS s).length = _
  rw [heq]
  enc_len [encSome]

private theorem poly_simRep : CPT simStateEquiv encS (encSum encNone encSome) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem poly_simField {f : α → ROCommitSimState} {g : ROCommitSimState → β}
    {hL : NoneRep → β} {hR : SomeRep → β} (hf : CPT f ea encS) (h1 : CPT hL encNone eb)
    (h2 : CPT hR encSome eb) (he : ∀ s, g s = Sum.elim hL hR (simStateEquiv s)) :
    CPT (fun x => g (f x)) ea eb :=
  (((sumElim h1 h2).comp poly_simRep).of_enc_eq fun s => congrArg eb (he s)).comp hf

@[local fun_prop] private theorem poly_simCache {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).cache) ea encC :=
  poly_simField hf (snd _ _) (snd _ _).snd'.snd'.snd' (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simCommit {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).simCommit) ea encN :=
  poly_simField hf (fst _ _).fst' (snd _ _).fst' (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simOpen {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).simOpen) ea encO :=
  poly_simField hf (const none) ((optionSome encQ).comp (fst _ _))
    (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simRec {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).recState) ea encR :=
  poly_simField hf (fst _ _).snd'.fst' (snd _ _).snd'.fst' (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simEx {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).extracted) ea encB :=
  poly_simField hf (fst _ _).snd'.snd' (snd _ _).snd'.snd'.fst'
    (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simMk {ca : α → List (ROCommitQuery × ℕ)} {sc : α → Option ℕ}
    {so : α → Option ROCommitQuery} {rs : α → ROCommitSimRec} {ex : α → Option Bool}
    (hca : CPT ca ea encC) (hsc : CPT sc ea encN) (hso : CPT so ea encO) (hrs : CPT rs ea encR)
    (hex : CPT ex ea encB) : CPT (fun x => mkS (ca x) (sc x) (so x) (rs x) (ex x)) ea encS :=
  (hso.optionElimWithInput
    (body := fun x o => (Sum.inr (o, (sc x, (rs x, (ex x, ca x)))) : NoneRep ⊕ SomeRep))
    (show CPT (fun x => (Sum.inl ((sc x, (rs x, ex x)), ca x) : NoneRep ⊕ SomeRep))
      ea (encSum encNone encSome) by fun_prop)
    (show CPT (fun z : α × ROCommitQuery =>
      (Sum.inr (z.2, (sc z.1, (rs z.1, (ex z.1, ca z.1)))) : NoneRep ⊕ SomeRep))
      (encProd ea encQ) (encSum encNone encSome) by fun_prop)).of_enc_eq fun x => by
    dsimp only [encS, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    cases so x <;> rfl

@[local fun_prop] private theorem poly_simRecC {f : α → ℕ} (hf : CPT f ea encNat) :
    CPT (fun x => ROCommitSimRec.committed (f x)) ea encR :=
  (((optionSome encN).comp (optionSome encNat)).of_enc_eq (fun _ => rfl) :
    CPT ROCommitSimRec.committed encNat encR).comp hf

@[local fun_prop] private theorem poly_commitMsg {f : α → Option ℕ} (hf : CPT f ea encN) :
    CPT (fun x => (PlainNetR.commitMsg (f x) : ROCommitNetR)) ea roCommitRawNetPort.reply :=
  (((optionSome _).comp (sumInl encN encO)).of_enc_eq (fun _ => rfl) :
    CPT PlainNetR.commitMsg encN roCommitRawNetPort.reply).comp hf

@[local fun_prop] private theorem poly_openMsg {f : α → Option ROCommitQuery} (hf : CPT f ea encO) :
    CPT (fun x => (PlainNetR.openMsg (f x) : ROCommitNetR)) ea roCommitRawNetPort.reply :=
  (((optionSome _).comp (sumInr encN encO)).of_enc_eq (fun _ => rfl) :
    CPT PlainNetR.openMsg encO roCommitRawNetPort.reply).comp hf

@[local fun_prop] private theorem poly_findPreimageBit {ca : α → List (ROCommitQuery × ℕ)}
    {h : α → ℕ} (hca : CPT ca ea encC) (hh : CPT h ea encNat) :
    CPT (fun x => findPreimageBit (ca x) (h x)) ea encB := by
  let EP := encProd (encProd encC encNat) (encProd encQ encNat)
  have htest : CPT (fun z : (List (ROCommitQuery × ℕ) × ℕ) × (ROCommitQuery × ℕ) => z.2.2 == z.1.2)
      EP encBool := (poly_eq (snd _ _).snd' (fst _ _).snd').of_enc_eq fun _ =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by simp))
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : List (ROCommitQuery × ℕ) × ℕ) (e : ROCommitQuery × ℕ) => e.2 == p.2)
    (fst encC encNat) htest
  have hbase : CPT (fun p : List (ROCommitQuery × ℕ) × ℕ => findPreimageBit p.1 p.2)
      (encProd encC encNat) encB :=
    (hfind.optionElimWithInput (body := fun _ e => some e.1.1) (const none)
      (show CPT (fun z : (List (ROCommitQuery × ℕ) × ℕ) × (ROCommitQuery × ℕ) => some z.2.1.1)
        EP encB by fun_prop)).of_enc_eq fun ⟨l, n⟩ => by
      dsimp only [findPreimageBit]
      cases l.find? (fun e => e.2 == n) <;> rfl
  exact hbase.comp (hca.prod hh)

private theorem poly_lim {f : α → PPTParam 2} (hf : CPT f ea encP) :
    CPT (fun x => (f x).replyBound) ea encUnary := by
  unfold encP at hf
  fun_prop

private theorem poly_sec {f : α → PPTParam 2} (hf : CPT f ea encP) :
    CPT (fun x => (f x).secParam) ea encUnary := by
  unfold encP at hf
  fun_prop

private theorem oppt_simROEval {ob : ℕ → ℕ} (hout : CPT ob encUnary encUnary)
    {p : α → PPTParam 2} {q : α → ROCommitQuery} {s : α → ROCommitSimState}
    (hp : CPT p ea encP) (hq : CPT q ea encQ) (hs : CPT s ea encS) :
    OPPT ea (encProd encNat encS) fun x =>
      low (p x).replyBound ((simROEval ob (p x).secParam (q x)).run (s x)) :=
  oppt_bind (oppt_sample (IsPPTOn.memoize (isPPTOn_dyadicSample hout (poly_sec hp)) hq
    (poly_simCache hs))) (oppt_pure (by fun_prop))

/-! ### Branch-level strict-PPT certificates for `roCommitSim` -/

private abbrev SimCtx := PPTParam 2 × ROCommitSimState

private abbrev OpenW := (SimCtx × ROCommitQuery) × ℕ

private abbrev OpenU := OpenW × ℕ × ROCommitSimState

private noncomputable abbrev encCtx : SimCtx ↪ List Bool := encProd encP encS

private abbrev encOut := encProd roCommitRealNetPort.reply encS

private abbrev hStep (sb ob : ℕ → ℕ) (C : Finset (Fin 2)) (x : SimCtx) (q : ROCommitRoutedQ) :
    WordOracleComp Unit (ROCommitRoutedR × ROCommitSimState) :=
  low x.1.replyBound (((roCommitSim sb ob x.1.secParam C).handle q).run x.2)

private theorem oppt_rawOut {lim : α → ℕ} {f : α → ROCommitRoutedR × ROCommitSimState}
    (hf : CPT f ea encOut) : OPPT ea encOut fun x => low (lim x) (pure (f x)) := oppt_pure hf

private theorem oppt_ctxConst (r : ROCommitRoutedR) :
    OPPT encCtx encOut fun x => low x.1.replyBound (pure (r, x.2)) :=
  oppt_pure ((const r).prod (snd _ _))

private theorem oppt_ifMem0 {C : Finset (Fin 2)} {q : ROCommitRoutedQ} {r : ROCommitRoutedR}
    {sb ob : ℕ → ℕ}
    (hmem : (0 : Fin 2) ∈ C → ∀ x, hStep sb ob C x q = low x.1.replyBound (pure (r, x.2)))
    (hnot : (0 : Fin 2) ∉ C → OPPT encCtx encOut fun x => hStep sb ob C x q) :
    OPPT encCtx encOut fun x => hStep sb ob C x q := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact oppt_eq (fun x => (hmem h0 x).symm) (oppt_ctxConst r)
  · exact hnot h0

private theorem poly_pairLim (eb : β ↪ List Bool) :
    CPT (fun z : SimCtx × β => z.1.1.replyBound) (encProd encCtx eb) encUnary :=
  poly_lim ((fst encP encS).comp (fst encCtx eb))

private theorem poly_pairState (eb : β ↪ List Bool) :
    CPT (fun z : SimCtx × β => z.1.2) (encProd encCtx eb) encS :=
  (snd encP encS).comp (fst encCtx eb)

private theorem oppt_simReadCommit {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT encCtx encOut fun x => hStep sb ob C x (.inr (.inl .readCommit)) :=
  oppt_ifMem0 (r := .inr (.inl (.commitMsg none)))
    (fun h0 _ => by simp only [hStep, roCommitSim, StateT.run, h0, ↓reduceIte])
    fun h0 => oppt_eq (fun x => by
        dsimp only [hStep, roCommitSim, StateT.run]
        simp only [h0, ↓reduceIte]
        cases x.2.simCommit <;> rfl) <|
      oppt_opt 0 (poly_simCommit (snd _ _))
        (oppt_onCom (poly_lim (fst _ _)) (oppt_ctxConst (.inr (.inl (.commitMsg none))))
          (oppt_bind (oppt_sample (isPPTOn_dyadicSample hp.outBits_poly (poly_sec (fst _ _)))) <|
            oppt_pure (ea := encProd encCtx encNat) (eb := encOut)
              (f := fun z => ((.inr (.inl (.commitMsg (some z.2))) : ROCommitRoutedR),
                { z.1.2 with simCommit := some z.2 }))
              (by unfold encOut roCommitRealNetPort roCommitFullNetPort WordPort.sum; fun_prop)))
        (oppt_pure (ea := encProd encCtx encNat) (eb := encOut) (lim := fun z => z.1.1.replyBound)
          (f := fun z => ((.inr (.inl (.commitMsg (some z.2))) : ROCommitRoutedR), z.1.2))
          (by unfold encOut roCommitRealNetPort roCommitFullNetPort WordPort.sum; fun_prop))

private theorem oppt_simReadOpen {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT encCtx encOut fun x => hStep sb ob C x (.inr (.inl .readOpen)) :=
  oppt_ifMem0 (r := .inr (.inl (.openMsg none)))
    (fun h0 _ => by simp only [hStep, roCommitSim, StateT.run, h0, ↓reduceIte])
    fun h0 => by
      have hgetH : OPPT encCtx encNat fun x => low x.1.replyBound (match x.2.simCommit with
          | some h => pure h | none => ProbOracleComp.sample (dyadicSample ob x.1.secParam)) :=
        oppt_eq (fun x => by cases x.2.simCommit <;> rfl) <| oppt_opt 0 (poly_simCommit (snd _ _))
          (oppt_sample (isPPTOn_dyadicSample hp.outBits_poly (poly_sec (fst _ _))))
          (oppt_pure (lim := fun z : SimCtx × ℕ => z.1.1.replyBound) (snd _ _))
      let cont (b : Bool) (x : SimCtx) (h : ℕ) : IdProg (ROCommitRoutedR × ROCommitSimState) :=
        ProbOracleComp.sample (dyadicSample sb x.1.secParam) >>= fun rv =>
          pure ((.inr (.inl (.openMsg (some (b, rv)))) : ROCommitRoutedR),
            mkS (((b, rv), h) :: x.2.cache) (some h) (some (b, rv)) x.2.recState x.2.extracted)
      exact oppt_eq (fun x => by
          dsimp only [hStep, roCommitSim, StateT.run]
          simp only [h0, ↓reduceIte]
          cases x.2.simOpen <;> rfl) <|
        oppt_opt (false, 0) (poly_simOpen (snd _ _))
          (oppt_onOpen (poly_lim (fst _ _)) (oppt_ctxConst (.inr (.inl (.openMsg none)))) fun b =>
            oppt_eq (fun x => by cases x.2.simCommit <;> rfl) <| oppt_bind (k := cont b) hgetH <|
              oppt_bind (oppt_sample (isPPTOn_dyadicSample hp.saltBits_poly
                (poly_sec ((fst _ _).comp (fst encCtx encNat))))) <|
                oppt_rawOut (ea := encProd (encProd encCtx encNat) encNat)
                  (f := fun w => ((.inr (.inl (.openMsg (some (b, w.2)))) : ROCommitRoutedR),
                    mkS (((b, w.2), w.1.2) :: w.1.1.2.cache) (some w.1.2)
                      (some (b, w.2)) w.1.1.2.recState w.1.1.2.extracted))
                  (by unfold encOut roCommitRealNetPort roCommitFullNetPort WordPort.sum; fun_prop))
          (oppt_rawOut (ea := encProd encCtx encQ) (lim := fun z => z.1.1.replyBound)
            (f := fun z => ((.inr (.inl (.openMsg (some z.2))) : ROCommitRoutedR), z.1.2))
            (by unfold encOut roCommitRealNetPort roCommitFullNetPort WordPort.sum; fun_prop))

private theorem oppt_simDeliverCommit_wait {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) :
    OPPT (encProd encCtx encNat) encOut fun z =>
      hStep sb ob C (z.1.1, { z.1.2 with recState := .waiting })
        (.inr (.inl (.deliverCommit z.2))) := by
  let E := encProd encCtx encNat
  have hlim := poly_pairLim encNat
  have hs := poly_pairState encNat
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hq0 : CPT (fun z : SimCtx × ℕ => (Sum.inl ((0 : Fin 2),
        ValComInput.commit ((findPreimageBit z.1.2.cache z.2).getD false)) : ComIdealNetQ))
        E comIdealNetPort.query := (sumInl comPartyPort.query comBackPort.query).comp
        ((const (encOut := encFinEnum (Fin 2)) (0 : Fin 2)).prod
          (((sumInl encBool encBool).comp ((optionGetD encBool).comp
            ((poly_findPreimageBit (poly_simCache hs) (snd _ _)).prod (const false)))).of_enc_eq
            fun _ => rfl))
    exact oppt_eq (fun _ => by
        simp only [hStep, roCommitSim, StateT.run, h1, h0, ↓reduceIte, ackR]) <|
      oppt_net hlim hq0 fun _ => oppt_net hlim (const (.inr .deliverCommit)) fun _ =>
        oppt_pure (f := fun z : SimCtx × ℕ => (ackR, mkS z.1.2.cache z.1.2.simCommit
          z.1.2.simOpen (.committed z.2) (findPreimageBit z.1.2.cache z.2))) (by fun_prop)
  · let hlimW := hlim.comp (fst E encNat)
    let onS (z : SimCtx × ℕ) (h : ℕ) : IdProg (ROCommitRoutedR × ROCommitSimState) :=
      if z.2 = h then queryNet (.inr .deliverCommit) >>= fun _ =>
        pure (ackR, { z.1.2 with recState := .committed z.2 })
      else pure (ackR, { z.1.2 with recState := .waiting })
    let onN (z : SimCtx × ℕ) (h : ℕ) : IdProg (ROCommitRoutedR × ROCommitSimState) :=
      if z.2 = h then queryNet (.inr .deliverCommit) >>= fun _ =>
        pure (ackR, mkS z.1.2.cache (some h) z.1.2.simOpen (.committed z.2) z.1.2.extracted)
      else pure (ackR, mkS z.1.2.cache (some h) z.1.2.simOpen .waiting z.1.2.extracted)
    exact oppt_eq (fun ⟨⟨_, ⟨_, sc, _, _, _⟩⟩, _⟩ => by
        dsimp only [hStep, roCommitSim, StateT.run, onS, onN]
        simp only [h1, h0, ↓reduceIte]
        cases sc <;> rfl) <|
      oppt_opt (onS := fun z h => low z.1.1.replyBound (onS z h)) 0 (poly_simCommit hs)
        (oppt_onCom hlim
          (oppt_pure (f := fun z : SimCtx × ℕ => (ackR, mkS z.1.2.cache none
            z.1.2.simOpen .waiting z.1.2.extracted)) (by fun_prop))
          (oppt_bind (k := onN) (oppt_sample (isPPTOn_dyadicSample hp.outBits_poly
              (poly_sec ((fst _ _).comp (fst _ _)))))
            (oppt_ite_q (lim := fun w : (SimCtx × ℕ) × ℕ => w.1.1.1.replyBound)
              (cond := fun w : (SimCtx × ℕ) × ℕ => w.1.2 = w.2) (.inr .deliverCommit) hlimW
              (poly_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))))
        (oppt_ite_q (lim := fun w : (SimCtx × ℕ) × ℕ => w.1.1.1.replyBound)
          (cond := fun w : (SimCtx × ℕ) × ℕ => w.1.2 = w.2) (.inr .deliverCommit) hlimW
          (poly_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

private theorem oppt_simDeliverCommit {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT (encProd encCtx encNat) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inl (.deliverCommit z.2))) := by
  have hs := poly_pairState encNat
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact oppt_eq (fun _ => by
      simp only [hStep, roCommitSim, StateT.run, h1, ↓reduceIte, ackR]
      rfl) (oppt_pure ((const ackR).prod hs))
  have hrec : CPT (fun z : SimCtx × ℕ => simRecEquiv z.1.2.recState)
      (encProd encCtx encNat) (encOption encN) :=
    (ComputableInPolyTime.of_eq (fun _ => rfl) : CPT simRecEquiv encR _).comp (poly_simRec hs)
  exact oppt_eq (fun ⟨⟨_, ⟨_, _, _, rs, _⟩⟩, _⟩ => by
      dsimp only [hStep, roCommitSim, StateT.run, simRecEquiv, Equiv.coe_fn_mk, Function.comp_apply]
      simp only [h1, ↓reduceIte]
      cases rs <;> rfl) <|
    oppt_opt (onS := fun z _ => low z.1.1.replyBound (pure (ackR, z.1.2))) none hrec
      (oppt_simDeliverCommit_wait hp h1)
      (oppt_rawOut (ea := encProd (encProd encCtx encNat) encN) (lim := fun w => w.1.1.1.replyBound)
        ((const ackR).prod (hs.comp (fst _ _))))

private theorem oppt_simDeliverOpen_h0 {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∉ C) :
    OPPT (encProd (encProd encCtx encQ) encNat) encOut fun w =>
      hStep sb ob C (w.1.1.1, { w.1.1.2 with recState := .committed w.2 })
        (.inr (.inl (.deliverOpen w.1.2))) := by
  let E := encProd encCtx encQ
  have hlim := (poly_pairLim encQ).comp (fst E encNat)
  have hs := (poly_pairState encQ).comp (fst E encNat)
  let onS (w : OpenW) (o' : ROCommitQuery) : IdProg (ROCommitRoutedR × ROCommitSimState) :=
    if w.1.2 = o' then queryNet (.inr .deliverOpen) >>= fun _ =>
      pure (ackR, { w.1.1.2 with recState := .opened })
    else pure (ackR, { w.1.1.2 with recState := .committed w.2 })
  let onN (b : Bool) (w : OpenW) (rv : ℕ) : IdProg (ROCommitRoutedR × ROCommitSimState) :=
    if w.1.2 = (b, rv) then queryNet (.inr .deliverOpen) >>= fun _ =>
      pure (ackR, mkS (((b, rv), w.2) :: w.1.1.2.cache)
        w.1.1.2.simCommit (some (b, rv)) .opened w.1.1.2.extracted)
    else pure (ackR, mkS (((b, rv), w.2) :: w.1.1.2.cache)
      w.1.1.2.simCommit (some (b, rv)) (.committed w.2) w.1.1.2.extracted)
  exact oppt_eq (fun ⟨⟨⟨_, ⟨_, _, so, _, _⟩⟩, _⟩, _⟩ => by
      dsimp only [hStep, roCommitSim, StateT.run, onS, onN]
      simp only [h1, h0, ↓reduceIte]
      cases so <;> rfl) <|
    oppt_opt (onS := fun w o' => low w.1.1.1.replyBound (onS w o')) (false, 0) (poly_simOpen hs)
      (oppt_onOpen hlim
        (oppt_pure (f := fun w : OpenW => (ackR, mkS w.1.1.2.cache w.1.1.2.simCommit
          none (.committed w.2) w.1.1.2.extracted)) (by fun_prop))
        fun b => oppt_bind (k := onN b)
          (oppt_sample (isPPTOn_dyadicSample hp.saltBits_poly
            (poly_sec (((fst _ _).comp (fst _ _)).comp (fst E encNat)))))
          (oppt_ite_q (lim := fun u : OpenW × ℕ => u.1.1.1.1.replyBound)
            (cond := fun u : OpenW × ℕ => u.1.1.2 = (b, u.2)) (.inr .deliverOpen)
            (hlim.comp (fst _ _)) (poly_eq (by fun_prop) (by fun_prop))
            (by fun_prop) (by fun_prop)))
      (oppt_ite_q (lim := fun u : OpenW × ROCommitQuery => u.1.1.1.1.replyBound)
        (cond := fun u : OpenW × ROCommitQuery => u.1.1.2 = u.2) (.inr .deliverOpen)
        (hlim.comp (fst _ _)) (poly_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

private theorem oppt_simDeliverOpen_c0 {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∈ C) :
    OPPT (encProd (encProd encCtx encQ) encNat) encOut fun w =>
      hStep sb ob C (w.1.1.1, { w.1.1.2 with recState := .committed w.2 })
        (.inr (.inl (.deliverOpen w.1.2))) := by
  let E := encProd encCtx encQ
  let E2 := encProd (encProd E encNat) (encProd encNat encS)
  have hcond : CPT (fun u : OpenU =>
      decide (u.2.1 = u.1.2 ∧ u.1.1.1.2.extracted = some u.1.1.2.1)) E2 encBool :=
    (bool_and' (poly_eq (f := fun u : OpenU => u.2.1) (g := fun u => u.1.2)
        (by unfold E2 E encCtx; fun_prop) (by unfold E2 E encCtx; fun_prop))
      (poly_eq (f := fun u : OpenU => u.1.1.1.2.extracted) (g := fun u => some u.1.1.2.1)
        (by unfold E2 E encCtx; fun_prop) (by unfold E2 E encCtx; fun_prop))).of_enc_eq
      fun _ => congrArg encBool (by simp)
  have hlimU : CPT (fun u : OpenU => u.1.1.1.1.replyBound) E2 encUnary :=
    ((poly_pairLim encQ).comp (fst E encNat)).comp (fst _ _)
  let br (u : OpenU) : IdProg (ROCommitRoutedR × ROCommitSimState) :=
    if u.2.1 = u.1.2 ∧ u.1.1.1.2.extracted = some u.1.1.2.1 then
      queryNet (.inl (0, .openCom)) >>= fun _ => queryNet (.inr .deliverOpen) >>= fun _ =>
        pure (ackR, { u.2.2 with recState := .opened })
    else pure (ackR, u.2.2)
  exact oppt_eq (fun _ => by
      simp only [hStep, roCommitSim, StateT.run, h1, h0, ↓reduceIte, br]
      rfl) <|
    oppt_bind (k := fun w p => br (w, p))
      (oppt_simROEval hp.outBits_poly (by fun_prop) (by fun_prop)
        (s := fun w : OpenW => { w.1.1.2 with recState := .committed w.2 }) (by fun_prop))
      (oppt_eq (fun u => by
          dsimp only [br]
          by_cases h : u.2.1 = u.1.2 ∧ u.1.1.1.2.extracted = some u.1.1.2.1 <;>
            (simp only [h, ↓reduceIte]; rfl)) <|
        IsOraclePPTOn.ite hcond
          (oppt_net hlimU (const (.inl (0, .openCom))) fun _ =>
            oppt_net hlimU (const (.inr .deliverOpen)) fun _ =>
              oppt_pure (f := fun u : OpenU => (ackR, { u.2.2 with recState := .opened }))
                (by fun_prop))
          (oppt_pure (f := fun u : OpenU => (ackR, u.2.2)) (by fun_prop)))

private theorem oppt_simDeliverOpen {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT (encProd encCtx encQ) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inl (.deliverOpen z.2))) := by
  have hs := poly_pairState encQ
  have ha : OPPT (encProd encCtx encQ) encOut fun z =>
      low z.1.1.replyBound (pure (ackR, z.1.2)) := oppt_pure ((const ackR).prod hs)
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact oppt_eq (fun _ => by simp only [hStep, roCommitSim, StateT.run, h1, ↓reduceIte, ackR]) ha
  have hrecH : CPT (fun z : SimCtx × ROCommitQuery =>
      match z.1.2.recState with | .committed h => some h | _ => none)
      (encProd encCtx encQ) encN :=
    (((ComputableInPolyTime.of_eq fun _ => rfl : CPT simRecEquiv encR _).comp
      (poly_simRec hs)).optionElimWithInput (body := fun _ x => x) (const none) (snd _ _)).of_enc_eq
      fun z => by dsimp only [Function.comp_apply]; cases z.1.2.recState <;> rfl
  have hComm : OPPT (encProd (encProd encCtx encQ) encNat) encOut fun w =>
      hStep sb ob C (w.1.1.1, { w.1.1.2 with recState := .committed w.2 })
        (.inr (.inl (.deliverOpen w.1.2))) :=
    if h0 : (0 : Fin 2) ∈ C then oppt_simDeliverOpen_c0 hp h1 h0
    else oppt_simDeliverOpen_h0 hp h1 h0
  exact oppt_eq (fun ⟨⟨_, ⟨_, _, _, rs, _⟩⟩, _⟩ => by
      cases rs with
      | waiting | opened => simp only [hStep, roCommitSim, StateT.run, h1, ↓reduceIte, ackR]
      | committed _ => rfl) <|
    oppt_opt (onS := fun z hRec =>
      hStep sb ob C (z.1.1, { z.1.2 with recState := .committed hRec })
        (.inr (.inl (.deliverOpen z.2)))) 0 hrecH ha hComm

private theorem oppt_simROStep {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT (encProd encCtx roIdealNetPort.query) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inr z.2)) := by
  have hmapP : CPT (fun z : ℕ × ROCommitSimState =>
      ((.inr (.inr (.inl (some z.1))) : ROCommitRoutedR), z.2)) (encProd encNat encS) encOut := by
    unfold encOut roCommitRealNetPort roCommitFullNetPort roIdealNetPort roPartyPort
      WordPort.sum WordPort.party roQueryPort
    fun_prop
  have hroP : OPPT (encProd encCtx roPartyPort.query) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inr (.inl z.2))) :=
    oppt_eq (fun z => by
        dsimp only [hStep, roCommitSim, StateT.run, Function.comp_apply]
        by_cases hi : z.2.1 ∈ C <;> (simp only [hi, ↓reduceIte]; rfl)) <|
      IsOraclePPTOn.ite
        ((of_finite (encIn := encFinEnum (Fin 2)) (encOut := encBool) (· ∈ C)).comp
          (snd encCtx _).fst')
        (oppt_bind (oppt_simROEval hp.outBits_poly ((fst encP _).comp (fst _ _)) (snd _ _).snd'
          ((snd encP _).comp (fst _ _))) (oppt_pure (hmapP.comp (snd _ _))))
        (oppt_pure ((const (.inr (.inr (.inl none)))).prod ((snd encP _).comp (fst _ _))))
  have hmapB : CPT (fun z : ℕ × ROCommitSimState =>
      ((.inr (.inr (.inr z.1)) : ROCommitRoutedR), z.2)) (encProd encNat encS) encOut := by
    unfold encOut roCommitRealNetPort roCommitFullNetPort roIdealNetPort WordPort.sum roQueryPort
    fun_prop
  have hroB : OPPT (encProd encCtx encQ) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inr (.inr z.2))) :=
    oppt_bind (oppt_simROEval hp.outBits_poly ((fst encP _).comp (fst _ _)) (snd _ _)
      ((snd encP _).comp (fst _ _))) (oppt_pure (hmapB.comp (snd _ _)))
  exact oppt_eq (fun ⟨_, v⟩ => by cases v <;> rfl) <|
    oppt_sumSnd (0, (false, 0)) (false, 0) hroP hroB

private theorem oppt_roCommitSim_step {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT (encProd encCtx roCommitRealNetPort.query) encOut fun z => hStep sb ob C z.1 z.2 := by
  have hread : OPPT (encProd encCtx encBool) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inl (if z.2 then .readOpen else .readCommit))) :=
    oppt_eq (fun z => by cases z.2 <;> rfl) <| IsOraclePPTOn.cond (snd encCtx encBool)
      ((oppt_simReadOpen hp C).preprocess (fst encCtx encBool))
      ((oppt_simReadCommit hp C).preprocess (fst encCtx encBool))
  have hraw : OPPT (encProd encCtx roCommitRawNetPort.query) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inl z.2)) :=
    oppt_eq (fun ⟨_, q⟩ => by cases q <;> rfl) <|
      (oppt_sumSnd false (.inl 0) hread
        (oppt_sumSnd 0 (false, 0) (oppt_simDeliverCommit hp C)
          (oppt_simDeliverOpen hp C))).preprocess
        ((fst encCtx roCommitRawNetPort.query).prod
          ((ComputableInPolyTime.of_eq (fun _ => rfl) : CPT ROCommitNetQ.equivSum
            roCommitRawNetPort.query _).comp (snd encCtx roCommitRawNetPort.query)))
  have hfull : OPPT (encProd encCtx roCommitFullNetPort.query) encOut fun z =>
      hStep sb ob C z.1 (.inr z.2) :=
    oppt_eq (fun ⟨_, v⟩ => by cases v <;> rfl) <|
      oppt_sumSnd .readCommit (.inr (false, 0)) hraw (oppt_simROStep hp C)
  have hinl : OPPT (encProd encCtx comPartyPort.query) encOut fun z =>
      low z.1.1.replyBound (pure ((.inl none : ROCommitRoutedR), z.1.2)) :=
    oppt_pure ((const (.inl none : ROCommitRoutedR)).prod ((snd encP _).comp (fst _ _)))
  exact oppt_eq (fun ⟨_, v⟩ => by cases v <;> rfl) <|
    oppt_sumSnd ((0 : Fin 2), ValComInput.query) (Sum.inl PlainNetQ.readCommit : ROCommitFullNetQ)
      hinl hfull

private theorem oppt_roCommitSim_handle {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    OPPT (encHandlerCall encP (encFinite Unit) encBits) (encProd encBits encBits) fun x =>
      wordHandle (roCommitSim sb ob) idealIf (WordInterface.net roCommitRealNetPort)
        (fun _ _ => simCodec) x.1 x.2.1 x.2.2 := by
  let eX := encHandlerCall encP (encFinite Unit) encBits
  have hC : CPT (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.corrupted)
      eX (encFinite (Finset (Fin 2))) := by
    unfold eX encHandlerCall encP
    fun_prop
  have harg : CPT (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      ((x.1, decSimState.decode x.2.2), roCommitRealNetPort.queryDecoder.decode x.2.1.2))
      eX (encProd encCtx roCommitRealNetPort.query) :=
    ((fst encP _).prod (decSimState.computableInPolyTime.comp (snd encP _).snd')).prod
      (roCommitRealNetPort.queryDecoder.computableInPolyTime.comp (snd encP _).fst'.snd')
  exact ((IsOraclePPTOn.finite_cases hC fun C => (oppt_roCommitSim_step hp C).preprocess harg).map
    ((fst _ _).encoding_comp.prod (snd _ _).encoding_comp)).congr fun _ _ _ _ => rfl

end PrivateCerts

private def simRate (sb ob : ℕ → ℕ) (p : PPTParam 2) : ℕ :=
  6 * sb p.secParam + 4 * ob p.secParam + 25

private theorem mem_support_of_lowerWith {ι : Type} {E : ι → Type} {α : Type}
    (I : WordInterface E) (b : ℕ) {p : ProbOracleComp E α} {a : α}
    (h : a ∈ OracleComp.support (ProbOracleComp.lowerWith I b p)) : a ∈ OracleComp.support p := by
  induction p with
  | pure _ =>
    rw [OracleComp.eq_of_mem_supportWith_pure h]
    exact Set.mem_singleton _
  | liftBind op cont ih =>
    cases op with
    | inl k =>
      change a ∈ OracleComp.support
        ((ProbOracleComp.sample (ProbComp.unifFin k) >>= cont).lowerWith I b) at h
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at h
      obtain ⟨u, hu, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h
      change a ∈ OracleComp.support (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
      exact OracleComp.mem_supportWith_bind_iff.mpr ⟨u, hu, ih u h2⟩
    | inr q =>
      change a ∈ OracleComp.support ((ProbOracleComp.query q >>= cont).lowerWith I b) at h
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at h
      obtain ⟨r, -, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h
      change a ∈ OracleComp.support (ProbOracleComp.query q >>= cont)
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨r, by rw [ProbOracleComp.supportWith_query]; exact Set.mem_univ _, ih r h2⟩

private theorem len_sim_sameOpen {s s' : ROCommitSimState} {dc dr de dca : ℕ}
    (ho : s'.simOpen = s.simOpen)
    (hsc : (encN s'.simCommit).length ≤ (encN s.simCommit).length + dc)
    (hrs : (encR s'.recState).length ≤ (encR s.recState).length + dr)
    (hex : (encB s'.extracted).length ≤ (encB s.extracted).length + de)
    (hca : (encC s'.cache).length ≤ (encC s.cache).length + dca) :
    slen s' ≤ slen s + 4 * dc + 4 * dr + 2 * de + dca := by
  cases h : s.simOpen with
  | none =>
    rw [len_simNone h, len_simNone (ho.trans h)]
    omega
  | some _ =>
    rw [len_simSome h, len_simSome (ho.trans h)]
    omega

private theorem len_rec_opened_le (h : ℕ) : (encR .opened).length ≤ (encR (.committed h)).length :=
  by
    change [true].length ≤ (true :: true :: encNat h).length
    simp only [List.length_cons, List.length_nil]
    omega

private theorem len_of_lookup {cache : List (ROCommitQuery × ℕ)} {q : ROCommitQuery} {v : ℕ}
    (h : cache.lookup q = some v) : (encNat v).length ≤ (encC cache).length := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  clear h
  induction l₁ with
  | nil =>
    rw [List.nil_append]
    enc_len [encC, encMemoCache]
  | cons hd tl ih =>
    rw [List.cons_append]
    have htl : (encC (tl ++ (q, v) :: l₂)).length ≤ (encC (hd :: (tl ++ (q, v) :: l₂))).length := by
      enc_len [encC, encMemoCache]
    exact ih.trans htl

private theorem simState_growth_newOpen (sb ob : ℕ → ℕ) (p : PPTParam 2) {q : ROCommitRoutedQ}
    {s : ROCommitSimState} {b : Bool} {rv h : ℕ} (hso : s.simOpen = none)
    (hrv : rv < 2 ^ sb p.secParam)
    (hh : s.simCommit = some h ∨ s.simCommit = none ∧ h < 2 ^ ob p.secParam) :
    rlen (.inr (.inl (.openMsg (some (b, rv))))) ≤ slen s + simRate sb ob p ∧
      slen ⟨((b, rv), h) :: s.cache, some h, some (b, rv), s.recState, s.extracted⟩ ≤
        slen s + 4 * qlen q + simRate sb ob p := by
  have hrate : simRate sb ob p = 6 * sb p.secParam + 4 * ob p.secParam + 25 := rfl
  have := length_encNat_le_of_lt_two_pow hrv
  have hbrL : (encQ (b, rv)).length = (encNat rv).length + 3 := length_encROCommitQuery (b, rv)
  refine ⟨by
    change (true :: false :: true :: true :: true :: encQ (b, rv)).length ≤ _
    simp only [List.length_cons]
    omega, ?_⟩
  rw [len_simNone hso, len_simSome rfl]
  rcases hh with hsc | ⟨hsc, hlt⟩
  · rw [hsc]
    enc_len [encC, encMemoCache, hbrL, hrate]
  · have := length_encNat_le_of_lt_two_pow hlt
    rw [hsc]
    enc_len [encC, encMemoCache, hbrL, hrate]

private theorem simState_growth_delOpenReveal (sb ob : ℕ → ℕ) (p : PPTParam 2)
    {q : ROCommitRoutedQ} {s : ROCommitSimState} {b : Bool} {rv hRec : ℕ} {rs' : ROCommitSimRec}
    (hrec : s.recState = .committed hRec) (hso : s.simOpen = none)
    (hrv : rv < 2 ^ sb p.secParam) (hrs : rs' = .committed hRec ∨ rs' = .opened) :
    rlen ackR ≤ slen s + simRate sb ob p ∧
      slen ⟨((b, rv), hRec) :: s.cache, s.simCommit, some (b, rv), rs', s.extracted⟩ ≤
        slen s + 4 * qlen q + simRate sb ob p := by
  have hrate : simRate sb ob p = 6 * sb p.secParam + 4 * ob p.secParam + 25 := rfl
  have := length_encNat_le_of_lt_two_pow hrv
  have hbrL : (encQ (b, rv)).length = (encNat rv).length + 3 := length_encROCommitQuery (b, rv)
  have hrcL : (encR (.committed hRec)).length = (encNat hRec).length + 2 := by
    change (true :: true :: encNat hRec).length = _
    simp only [List.length_cons]
  have hrsL : (encR rs').length ≤ (encNat hRec).length + 2 :=
    hrs.elim (by rintro rfl; omega) (by rintro rfl; exact (len_rec_opened_le hRec).trans hrcL.le)
  refine ⟨by change 2 ≤ _; omega, ?_⟩
  rw [len_simNone hso, len_simSome rfl]
  simp only [hrec, hrcL]
  enc_len [encC, encMemoCache, hbrL, hrate]

private theorem simState_growth_ro (sb ob : ℕ → ℕ) (p : PPTParam 2) {q : ROCommitRoutedQ}
    {s : ROCommitSimState} {rq : ROCommitQuery} {v : ℕ} {ca' : List (ROCommitQuery × ℕ)}
    {rs' : ROCommitSimRec} {r : ROCommitRoutedR} (hqL : (encNat rq.2).length ≤ qlen q)
    (hm : (v, ca') ∈ (memoize (fun _ => (dyadicSample ob p.secParam).eval) rq s.cache).support)
    (hrs : rs' = s.recState ∨ (∃ hRec, s.recState = .committed hRec) ∧ rs' = .opened)
    (hr : r = .inr (.inl .ack) ∨ r = .inr (.inr (.inl (some v))) ∨ r = .inr (.inr (.inr v))) :
    rlen r ≤ slen s + simRate sb ob p ∧ slen ⟨ca', s.simCommit, s.simOpen, rs', s.extracted⟩ ≤
        slen s + 4 * qlen q + simRate sb ob p := by
  have hrate : simRate sb ob p = 6 * sb p.secParam + 4 * ob p.secParam + 25 := rfl
  have hcaLe : (encC s.cache).length ≤ slen s := by
    cases ho : s.simOpen with
    | none =>
      rw [len_simNone ho]
      omega
    | some _ =>
      rw [len_simSome ho]
      omega
  have hmem : (encNat v).length ≤ (encC s.cache).length + ob p.secParam ∧ (encC ca').length ≤
        (encC s.cache).length + 4 * (encNat rq.2).length + 2 * ob p.secParam + 15 := by
    rcases (RandomOracle.mem_support_memoize_iff _ rq s.cache (v, ca')).mp hm with
      ⟨hl, he⟩ | ⟨-, hv, he⟩
    · dsimp only at hl he
      rw [he]
      have := len_of_lookup hl
      omega
    · dsimp only at hv he
      rw [he]
      have := length_encNat_le_of_lt_two_pow (lt_two_pow_dyadic hv)
      have := length_encROCommitQuery rq
      exact ⟨by omega, by enc_len [encC, encMemoCache]⟩
  have hdrs : (encR rs').length ≤ (encR s.recState).length + 0 :=
    hrs.elim (· ▸ le_rfl) fun ⟨⟨h, he⟩, e⟩ => by
      rw [e, he, Nat.add_zero]
      exact len_rec_opened_le h
  have := len_sim_sameOpen (s := s) (s' := ⟨ca', s.simCommit, s.simOpen, rs', s.extracted⟩)
    (dc := 0) (dr := 0) (de := 0) (dca := 4 * (encNat rq.2).length + 2 * ob p.secParam + 15)
    rfl le_rfl hdrs le_rfl (by dsimp only; omega)
  refine ⟨?_, by omega⟩
  rcases hr with rfl | rfl | rfl
  · change 2 ≤ _
    omega
  · change (true :: true :: false :: true :: encNat v).length ≤ _
    simp only [List.length_cons]
    omega
  · change (true :: true :: true :: encNat v).length ≤ _
    simp only [List.length_cons]
    omega

private theorem simState_growth_delCommit (sb ob : ℕ → ℕ) (p : PPTParam 2) {c : ℕ}
    {s : ROCommitSimState} {sc' : Option ℕ} {rs' : ROCommitSimRec} {ex' : Option Bool}
    (hwait : s.recState = .waiting)
    (hsc : sc' = s.simCommit ∨ s.simCommit = none ∧ ∃ h < 2 ^ ob p.secParam, sc' = some h)
    (hrs : rs' = .waiting ∨ rs' = .committed c ∧ ((0 : Fin 2) ∈ p.corrupted ∨ sc' = some c)) :
    rlen ackR ≤ slen s + simRate sb ob p ∧ slen ⟨s.cache, sc', s.simOpen, rs', ex'⟩ ≤
        slen s + 4 * qlen (.inr (.inl (.deliverCommit c))) + simRate sb ob p := by
  have hrate : simRate sb ob p = 6 * sb p.secParam + 4 * ob p.secParam + 25 := rfl
  have hcL : (encNat c).length ≤ qlen (.inr (.inl (.deliverCommit c))) :=
    length_encNat_le_roCommitRealNetPort_deliverCommit c
  have hdsc : (encN sc').length ≤ (encN s.simCommit).length + (ob p.secParam + 1) :=
    hsc.elim (fun e => e ▸ Nat.le_add_right _ _) fun ⟨hs0, h, hlt, e⟩ => by
      have := length_encNat_le_of_lt_two_pow hlt
      simp only [e, hs0, encN, encOption_none, encOption_some, List.length_nil, List.length_cons]
      omega
  have hdrs : (encR rs').length ≤ (encR s.recState).length + ((encNat c).length + 2) :=
    hrs.elim (fun e => by rw [e, hwait]; exact Nat.le_add_right _ _) fun ⟨e, _⟩ => by
      rw [e]
      change (true :: true :: encNat c).length ≤ _
      simp only [List.length_cons]
      omega
  have hdex : (encB ex').length ≤ (encB s.extracted).length + 2 := by
    cases ex' <;> simp only [encB, encOption_none, encOption_some, List.length_nil,
      List.length_cons, encBool_apply] <;> omega
  have := len_sim_sameOpen (s := s) (s' := ⟨s.cache, sc', s.simOpen, rs', ex'⟩)
    (dca := 0) rfl hdsc hdrs hdex le_rfl
  change 2 ≤ _ ∧ _
  omega

private theorem simState_growth_raw (sb ob : ℕ → ℕ) (p : PPTParam 2) (q : ROCommitRoutedQ)
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (((roCommitSim sb ob p.secParam p.corrupted).handle q).run s))) :
    rlen y.1 ≤ slen s + simRate sb ob p ∧ slen y.2 ≤ slen s + 4 * qlen q + simRate sb ob p := by
  have hrate : simRate sb ob p = 6 * sb p.secParam + 4 * ob p.secParam + 25 := rfl
  rcases roCommitSim_step_cases sb ob p.secParam p.corrupted q s
      (mem_support_of_lowerWith idealIf p.replyBound hy) with
    ⟨hr, hs⟩ | ⟨h, hsc, hr, hs⟩ | ⟨h, hsc, hh, hr, hs⟩ | ⟨o, hso, hr, hs⟩ |
    ⟨_, _, _, hso, hrv, hh, hr, hs⟩ | ⟨_, rfl, hwait, _, _, _, hsc, hrs, hr, hs⟩ |
    ⟨_, _, _, _, hrec, hso, hrv, _, hrs, hr, hs⟩ | ⟨hRec, hrec, hr, hs⟩ |
    ⟨_, _, _, _, hqL, hm, hrs, hr, hs⟩
  · have hr' : rlen y.1 ≤ 4 := hr
    rw [hs]
    omega
  · have hscL : (encN (some h)).length ≤ slen s := by
      cases ho : s.simOpen with
      | none =>
        rw [len_simNone ho, hsc]
        omega
      | some _ =>
        rw [len_simSome ho, hsc]
        omega
    rw [hr, hs]
    change (true :: false :: true :: false :: true :: encNat h).length ≤ _ ∧ _
    enc_len at hscL ⊢
  · have := length_encNat_le_of_lt_two_pow hh
    have := len_sim_sameOpen (s := s) (s' := { s with simCommit := some h })
      (dc := ob p.secParam + 1) (dr := 0) (de := 0) (dca := 0) rfl
      (by simp only [hsc, encN, encOption_none, encOption_some, List.length_nil, List.length_cons]
          omega) le_rfl le_rfl le_rfl
    rw [hr, hs]
    change (true :: false :: true :: false :: true :: encNat h).length ≤ _ ∧ _
    simp only [List.length_cons]
    omega
  · have := len_simSome hso
    rw [hr, hs]
    change (true :: false :: true :: true :: true :: encQ o).length ≤ _ ∧ _
    simp only [List.length_cons]
    omega
  · rw [hr, hs]
    exact simState_growth_newOpen sb ob p hso hrv hh
  · rw [hr, hs]
    exact simState_growth_delCommit sb ob p hwait hsc hrs
  · rw [hr, hs]
    exact simState_growth_delOpenReveal sb ob p hrec hso hrv hrs
  · have := len_sim_sameOpen (s := s) (s' := { s with recState := .opened })
      (dc := 0) (dr := 0) (de := 0) (dca := 0) rfl le_rfl
      (by rw [hrec, Nat.add_zero]; exact len_rec_opened_le hRec) le_rfl le_rfl
    rw [hr, hs]
    change 2 ≤ _ ∧ _
    omega
  · rw [hs]
    exact simState_growth_ro sb ob p hqL hm hrs hr

private theorem poly_rate {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    CPT (simRate sb ob) encP encUnary :=
  (((const 6).unary_mul' (hp.saltBits_poly.comp (poly_sec id'))).unary_add'
    ((const 4).unary_mul' (hp.outBits_poly.comp (poly_sec id')))).unary_add' (const 25)

private def roCommitSimCert {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    PPTCertificate (roCommitSim sb ob) idealIf (WordInterface.net roCommitRealNetPort) := by
  let g (p : PPTParam 2) (w : List Bool) :=
    4 * qlen (roCommitRealNetPort.queryDecoder.decode w) + simRate sb ob p
  have hg : CPT (fun z : PPTParam 2 × List Bool => g z.1 z.2) (encProd encP encBits) encUnary :=
    ((const 4).unary_mul' (ComputableInPolyTime.length_bits.comp
      (roCommitRealNetPort.queryDecoder.computableInPolyTime.encoding_comp.comp
        (snd encP encBits)))).unary_add' ((poly_rate hp).comp (fst encP encBits))
  exact ⟨fun _ _ => simCodec, (const (encIn := encP) (encOut := encBits) (simCodec.enc {})).isPPTOn,
    oppt_roCommitSim_handle hp,
    decSimState.computableInPolyTime.encoding_comp.comp (snd encP encBits),
    g, hg.polyBounded_length.mono fun _ => by simp, fun p req s _ hr => by
      simp only [wordHandle, simCodec] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      let s₀ : ROCommitSimState := s
      change y ∈ OracleComp.support (low p.replyBound
        (((roCommitSim sb ob p.secParam p.corrupted).handle
          (roCommitRealNetPort.queryDecoder.decode req.2)).run
            (decSimState.decode (encS s₀)))) at hy
      rw [decSimState.decode_enc] at hy
      dsimp only [g, simCodec]
      rw [← Nat.add_assoc]
      exact (simState_growth_raw sb ob p (roCommitRealNetPort.queryDecoder.decode req.2) s₀ hy).2⟩

/-- `roCommitSim saltBits outBits` is uniform strict PPT over `comIdealNetPort` and
`roCommitRealNetPort` whenever `saltBits`, `outBits` are unary polytime (#8377 / #5293;
not ITM UC [Canetti2020]). -/
theorem isPPT_roCommitSim {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    (roCommitSim saltBits outBits).IsPPT comIdealNetPort roCommitRealNetPort := ⟨roCommitSimCert hp⟩

/-- Structural admissibility predicate for a real-world `roCommitProtocol` adversary `A` relative
to `roCommitRealNetPort` and `control` (#8377 / #5293).

This instantiates the caller premises of `PPTCertificate.isPPT_comp_of_steady` on
`roCommitRealNetPort`, mirroring `DhAdversaryAdmissible` and sibling admissible-adversary
predicates (factoring a single generic structure into
`CslibFrontier.Crypto.Protocols.UC.PPT.Composition` is deferred to a dedicated follow-up).

**Scope and excluded adversaries:**
* `steady` (per-activation additive state growth independent of `PPTParam.replyBound`) excludes
  stateful adversaries that store replies across activations (e.g. caching a commitment digest or
  opening salt returned by the network).
* `sends` (`IsCostBounded requestCost` on the unlowered handler quantified over all states `s` and
  all untruncated oracle replies) excludes even stateless adversaries whose request length depends
  on a reply — for example, an adversary that reads `readOpen = some (b, r)` and then queries the
  random oracle at `(b, r)`.

`dummyAdversary` satisfies both fields unconditionally (`roCommitAdversaryAdmissible_dummy`), so
`roCommit_dummy_witness` and `roCommitSource_tests_dummy` in `Realize.lean` cover every strict-PPT
environment and sampler unconditionally against `dummyAdversary`. Removing this admissibility
restriction for general adversaries is tracked in #5293. -/
structure ROCommitAdversaryAdmissible {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR) : Prop where
  /-- `A` admits a strict-PPT certificate whose additive growth ignores `PPTParam.replyBound`. -/
  steady : ∃ cert : PPTCertificate A (WordInterface.net roCommitRealNetPort)
      (WordInterface.net control), ∀ (p : PPTParam 2) (b : ℕ) (req : List Bool),
      cert.growth ⟨p.secParam, b, p.corrupted⟩ req ≤ cert.growth p req
  /-- Per-activation `WordInterface.requestCost` of `A` is bounded by a uniform polytime unary
  function of `(p, req)`. -/
  sends : ∃ budget : PPTParam 2 → List Bool → ℕ,
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary ∧
    ∀ (p : PPTParam 2) (req : List Bool) (s : (A p.secParam p.corrupted).State),
      OracleComp.IsCostBounded (WordInterface.net roCommitRealNetPort).requestCost
        (((A p.secParam p.corrupted).handle (control.queryDecoder.decode req)).run s)
        (budget p req)

/-- `dummyAdversary` satisfies `ROCommitAdversaryAdmissible` unconditionally. -/
theorem roCommitAdversaryAdmissible_dummy :
    ROCommitAdversaryAdmissible roCommitRealNetPort
      (dummyAdversary 2 ROCommitRoutedQ ROCommitRoutedR) where
  steady := by
    obtain ⟨c⟩ := Adversary.isPPT_dummyAdversary 2 roCommitRealNetPort
    exact c.exists_steady_of_subsingleton fun _ _ => inferInstanceAs (Subsingleton PUnit)
  sends := ⟨fun _ req => qlen (roCommitRealNetPort.queryDecoder.decode req) + 1,
    (ComputableInPolyTime.length_bits.comp
      (roCommitRealNetPort.queryDecoder.computableInPolyTime.encoding_comp.comp
        (snd encP encBits))).unary_add' (const 1),
    fun _ req _ => ((OracleComp.IsCostBounded.query (cost :=
        (WordInterface.net roCommitRealNetPort).requestCost)
      (Sum.inr (roCommitRealNetPort.queryDecoder.decode req))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp [WordInterface.net])⟩

/-- Composing `roCommitSim saltBits outBits` with any `ROCommitAdversaryAdmissible` adversary `A`
yields a uniform strict-PPT ideal adversary (#8377 / #5293; not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_roCommitSim {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : ROCommitAdversaryAdmissible control A) :
    (compSim (roCommitSim saltBits outBits) A).IsPPT comIdealNetPort control := by
  obtain ⟨a, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  refine a.isPPT_comp_of_steady (roCommitSimCert hp) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) (simRate saltBits outBits) (poly_rate hp)
    fun p q s y hy => ?_
  obtain ⟨hr, hs⟩ := simState_growth_raw saltBits outBits p q s hy
  have hmul := Nat.mul_le_mul_right (qlen q)
    (show 4 ≤ simRate saltBits outBits p by unfold simRate; omega)
  change rlen y.1 ≤ slen s + simRate saltBits outBits p * (qlen q + 1) ∧
    slen y.2 ≤ slen s + simRate saltBits outBits p * (qlen q + 1)
  rw [Nat.mul_add, Nat.mul_one]
  omega

end Cslib.Crypto.Protocols.UC

end
