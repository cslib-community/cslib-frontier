/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
public import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSession
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Certificates
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.CleanPPT
import CslibFrontier.Crypto.Protocols.UC.PPT.HetMultiSessionSim
import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Composed Diffie–Hellman and one-time-pad channel: definitions and strict-PPT certificates

Instantiates `PadScheme.group` over a deterministic `desc : ℕ → F.Desc` (constant `desc` fails DDH;
polytime `desc` for PPT), adapts `fkeGroup` to `fke` via `keGroupAdapter`, composes `padProtocol`
with `dhReal` (slot `0`) and `fauth` (slot `1`), and certifies fair-coin `dhOtpSim` (via
`sampleGroupKey` / `F.sampleExp`) and slot-`0` `dhOtpHopEnv` as uniform strict PPT (using
`CleanPPT`, `ProtocolPPT`). Fixed `Fin 2` static-corruption pull model; `isPPT_dhOtpHopEnv` assumes
`Computational.AdversaryCap` at `C = ∅`. Original; no ITM UC equivalence [Canetti2020] is claimed.

## Main definitions and results

* `PadScheme.group`, `sampleGroupKey`, `keGroupAdapter`, `keGroupAdapterSim`, `dhOtpSubNetQ`,
  `dhOtpSubNetR`, `DhOtpNetQ`, `DhOtpNetR`, `DhOtpRealQ`, `DhOtpRealR`, `dhOtpSubProtocols`,
  `dhOtpProtocol`, `dhOtpSubSim`, `dhOtpSim`, `dhOtpHopEnv`, `dhOtpRealPort`.
* `isPPT_keGroupAdapter`, `isReplyBounded_keGroupAdapter`, `isPPT_keGroupAdapterSim`,
  `isReplyBounded_keGroupAdapterSim`, `isPPT_dhOtpSim`, `isPPT_dhOtpHopEnv`: uniform strict-PPT and
  reply-bound witnesses for the adapters, simulator, and reduction environment.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, v0.6][BonehShoup2023], §10.5.
* [R. Canetti, *Universally Composable Security*][Canetti2020], §4 (context only).
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002 (context only).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

private theorem enc_of_isElem {F : DecodablePrimeOrderGroupFamily} {d : F.Desc} {w : List Bool}
    (hw : F.isElem (d, w) = true) : ∃ x : F.Carrier d, w = F.encode d x :=
  (Option.isSome_iff_exists.mp hw).imp fun _ => F.encode_eq_of_decode_eq_some

private theorem isElem_of_mem_uniformKey (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {w : List Bool} (hw : w ∈ (uniformKey F d).eval.support) : F.isElem (d, w) = true := by
  supp_cases hw [uniformKey] with ⟨_, -, rfl⟩
  exact F.isElem_encode d _

private theorem groupPad_secrecy (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : List Bool}
    (hm : F.isElem (d, m) = true) :
    (uniformKey F d).eval.map (fun k => (k, F.add (d, k, m))) =
      (uniformKey F d).eval.map (fun c => (F.toPrimeOrderGroupFamily.wordSub d c m, c)) := by
  obtain ⟨x, rfl⟩ := enc_of_isElem hm
  simp only [uniformKey, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.map_bind, PMF.pure_map, F.add_encode, F.toPrimeOrderGroupFamily.wordSub_encode]
  simpa only [add_sub_cancel_right] using F.toPrimeOrderGroupFamily.uniform_smul_generator_add d x
      (fun y => PMF.pure (F.encode d (y - x), F.encode d y))

/-- Additive one-time pad over `F.Carrier (desc κ)` (`F.isElem`, `F.add`, `wordSub`). -/
@[expose] noncomputable def PadScheme.group (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) : PadScheme where
  keyDom κ w := F.isElem (desc κ, w)
  msgDom κ w := F.isElem (desc κ, w)
  ctDom κ w := F.isElem (desc κ, w)
  mask κ k m := F.add (desc κ, k, m)
  unmask κ k c := F.toPrimeOrderGroupFamily.wordSub (desc κ) c k
  unkey κ c m := F.toPrimeOrderGroupFamily.wordSub (desc κ) c m
  keyGen κ := uniformKey F (desc κ)
  ctGen κ := uniformKey F (desc κ)
  mask_dom _ _ _ hk hm := by
    rcases enc_of_isElem hk, enc_of_isElem hm with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    simpa only [F.add_encode] using F.isElem_encode _ (a + b)
  unmask_dom _ _ _ hk hc := by
    rcases enc_of_isElem hk, enc_of_isElem hc with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    simpa only [F.toPrimeOrderGroupFamily.wordSub_encode] using F.isElem_encode _ (b - a)
  unmask_mask _ _ _ hk hm := by
    rcases enc_of_isElem hk, enc_of_isElem hm with ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    rw [F.add_encode, F.toPrimeOrderGroupFamily.wordSub_encode, add_sub_cancel_left]
  unkey_dom _ _ _ hc hm := by
    rcases enc_of_isElem hc, enc_of_isElem hm with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    simpa only [F.toPrimeOrderGroupFamily.wordSub_encode] using F.isElem_encode _ (a - b)
  mask_unkey _ _ _ hc hm := by
    rcases enc_of_isElem hc, enc_of_isElem hm with ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    rw [F.toPrimeOrderGroupFamily.wordSub_encode, F.add_encode, sub_add_cancel]
  keyGen_dom κ _ hk := by exact isElem_of_mem_uniformKey F (desc κ) hk
  ctGen_dom κ _ hc := by exact isElem_of_mem_uniformKey F (desc κ) hc
  secrecy κ _ hm := by exact groupPad_secrecy F (desc κ) hm

/-- Fair-coin approximate uniform group-element sampler (`1 / 2 ^ κ`-close to `uniformKey`). -/
@[expose] noncomputable def sampleGroupKey (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) (κ : ℕ) : ProbComp (List Bool) :=
  shareWord F (desc κ) <$> F.sampleExp κ (desc κ)

/-- Stateless adapter exposing `fke` over `fkeGroup` via `.key` polls and `Sum.inr` projection. -/
@[expose] def keGroupAdapter (F : DecodablePrimeOrderGroupFamily) :
    HybridProtocol 2 Unit (List Bool) Unit Unit KeGroupInput (F.Desc ⊕ List Bool) := fun _ C =>
    { State := Unit, init := pure ()
      handle
        | .inl (i, ()) => fun () => if i ∈ C then pure ((none : Option (List Bool)), ())
            else (fun r => (r.bind Sum.getRight?, ())) <$>
              ProbOracleComp.query (spec := partySpec 2 KeGroupInput (F.Desc ⊕ List Bool)) (i, .key)
        | .inr () => fun () => pure ((), ()) }

/-- Stateless simulator for `keGroupAdapter` over `fkeGroup` against `fke`, answering corrupted
`.params` with `desc κ` and attaching `desc κ` to backdoor status replies. -/
@[expose] def keGroupAdapterSim (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) :
    Adversary 2 (RoutedNetQ 2 Unit (Unit ⊕ KeGroupNetQ))
      (RoutedNetR (List Bool) (Unit ⊕ KeGroupNetR F))
      (RoutedNetQ 2 Unit KeBackdoor) (RoutedNetR (List Bool) (Bool × Bool)) := fun κ C =>
    { State := Unit, init := pure ()
      handle
        | .inl _ => fun () => pure (.inl none, ())
        | .inr (.inl ()) => fun () => pure (.inr (.inl ()), ())
        | .inr (.inr (.inl (i, .params))) => fun () =>
            pure (.inr (.inr (.inl (if i ∈ C then some (.inl (desc κ)) else none))), ())
        | .inr (.inr (.inl (i, .key))) => fun () => (fun r => (match r with
            | .inl o => .inr (.inr (.inl (Sum.inr <$> o)))
            | .inr _ => .inr (.inr (.inl none)), ())) <$> queryNet (.inl (i, ()))
        | .inr (.inr (.inr b)) => fun () => (fun r => (match r with
            | .inr st => .inr (.inr (.inr { desc := desc κ, req0 := st.1, req1 := st.2 }))
            | .inl _ => .inr (.inr (.inl none)), ())) <$> queryNet (.inr b) }

/-- Unrouted network query types of the two subroutines of `dhOtpProtocol`. -/
abbrev dhOtpSubNetQ : Fin 2 → Type | 0 => Unit ⊕ DhRealQ | 1 => AuthBackdoor

/-- Unrouted network reply types of the two subroutines of `dhOtpProtocol`. -/
abbrev dhOtpSubNetR (F : DecodablePrimeOrderGroupFamily) : Fin 2 → Type
  | 0 => Unit ⊕ DhRealR F | 1 => Option (List Bool)

/-- Unrouted network query type of `dhOtpProtocol`. -/
abbrev DhOtpNetQ : Type := HetMultiNetQ 2 Unit fun j => RoutedNetQ 2 (padSubIn j) (dhOtpSubNetQ j)

/-- Unrouted network reply type of `dhOtpProtocol`. -/
abbrev DhOtpNetR (F : DecodablePrimeOrderGroupFamily) : Type :=
  Unit ⊕ ((j : Fin 2) × RoutedNetR (padSubOut j) (dhOtpSubNetR F j))

/-- Corruption-routed network query type of `dhOtpProtocol`. -/
abbrev DhOtpRealQ : Type := RoutedNetQ 2 SmtInput DhOtpNetQ

/-- Corruption-routed network reply type of `dhOtpProtocol`. -/
abbrev DhOtpRealR (F : DecodablePrimeOrderGroupFamily) := RoutedNetR (List Bool) (DhOtpNetR F)

/-- Subroutine family of `dhOtpProtocol`: adapted `dhReal` at slot `0` and `fauth` at slot `1`. -/
@[expose] noncomputable def dhOtpSubProtocols (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) :
    (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (dhOtpSubNetQ j) (dhOtpSubNetR F j)
  | 0 => compose (keGroupAdapter F) (dhReal F (fun κ => pure (desc κ)))
  | 1 => (fauth (PadScheme.group F desc).ctDom).toProtocol

/-- Composed DHKE and additive OTP channel protocol for deterministic group schedule `desc`. -/
@[expose] noncomputable def dhOtpProtocol (F : DecodablePrimeOrderGroupFamily)
    (desc : ℕ → F.Desc) : Protocol 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) :=
  composeHetFamily (padProtocol (PadScheme.group F desc)) (dhOtpSubProtocols F desc)

/-- Subroutine simulator family for `dhOtpSubProtocols` against `padSubProtocols`. -/
@[expose] noncomputable def dhOtpSubSim (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) :
    (j : Fin 2) → Adversary 2 (RoutedNetQ 2 (padSubIn j) (dhOtpSubNetQ j))
      (RoutedNetR (padSubOut j) (dhOtpSubNetR F j))
      (RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (RoutedNetR (padSubOut j) (padSubBackR j))
  | 0 => compSim (keGroupAdapterSim F desc) (hybridSim (dhSim F))
  | 1 => dummyAdversary 2 PadNetQ PadNetR

/-- Fair-coin composed simulator for `dhOtpProtocol F desc` against `fsmt`. -/
@[expose] noncomputable def dhOtpSim (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc) :
    Adversary 2 DhOtpRealQ (DhOtpRealR F)
      (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus) :=
  compSim (padSimCleanWith (PadScheme.group F desc) (sampleGroupKey F desc))
    (hetMultiHybridSim (dhOtpSubSim F desc))

/-- Single-session DHKE reduction environment induced by `(A, Z)` at `C = ∅` on slot `0`. -/
@[expose] noncomputable def dhOtpHopEnv (F : DecodablePrimeOrderGroupFamily) (desc : ℕ → F.Desc)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) AdvQ AdvR)
    (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR) :
    Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) :=
  absorbHybrid ∅ (keGroupAdapter F)
    (hetSessionHopEnv ∅ (padProtocol (PadScheme.group F desc)) (dhOtpSubProtocols F desc)
      (padSubProtocols (PadScheme.group F desc)) (dhOtpSubSim F desc) (absorbAdversary ∅ A Z) 0)

/-- Certified corruption-routed binary `WordPort` for `dhOtpProtocol` via `WordPort.hetMultiNet`. -/
@[expose] noncomputable def dhOtpRealPort (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : WordPort DhOtpRealQ (DhOtpRealR F) :=
  WordPort.sum smtParty (WordPort.hetMultiNet (WordPort.ofDecoder .unit .unit) fun j =>
    WordPort.sum (match j with | 0 => keParty | 1 => authPartyPort) (match j with
      | 0 => WordPort.sum (WordPort.ofDecoder .unit .unit) (dhRealNetPort F descDecoder)
      | 1 => authBack))

section PPT

variable (F : DecodablePrimeOrderGroupFamily) (descDecoder : Decoder F.encDesc)

private abbrev unitPort : WordPort Unit Unit := WordPort.ofDecoder Decoder.unit Decoder.unit
private abbrev padSubBackPort : (j : Fin 2) → WordPort (padSubBackQ j) (padSubBackR j)
  | 0 => keBack | 1 => authBack
private abbrev dhOtpSubBackPort : (j : Fin 2) → WordPort (dhOtpSubNetQ j) (dhOtpSubNetR F j)
  | 0 => WordPort.sum unitPort (dhRealNetPort F descDecoder) | 1 => authBack
private abbrev keAdaptNetPort :=
  WordPort.sum keParty (WordPort.sum unitPort (dhIdealNetPort F descDecoder))
private noncomputable abbrev dhOtpSubClean (desc : ℕ → F.Desc) :
    (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (dhOtpSubNetQ j) (dhOtpSubNetR F j)
  | 0 => dhOtpSubProtocols F desc 0 | 1 => fauthClean (PadScheme.group F desc).ctDom

private theorem dhOtpRealPort_eq :
    dhOtpRealPort F descDecoder = WordPort.sum smtParty (WordPort.hetMultiNet unitPort fun j =>
      WordPort.sum (padSubPartyPort j) (dhOtpSubBackPort F descDecoder j)) := rfl

private theorem ptime_of_bits {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : α → β} {g : List Bool → List Bool} (hg : ComputableInPolyTime g encBits encBits)
    (h : ∀ a, eB (f a) = g (eA a)) : ComputableInPolyTime f eA eB :=
  (hg.comp (ComputableInPolyTime.id' (encIn := eA)).encoding_comp).of_enc_eq h

private theorem mem_lowerWith_map {ι α β : Type} {E : ι → Type} (I : WordInterface E)
    {lim : ℕ} {f : α → β} {p : ProbOracleComp E α} {y : β}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (f <$> p))) :
    ∃ a ∈ OracleComp.support (ProbOracleComp.lowerWith I lim p), f a = y :=
  OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.lowerWith_map I lim f p ▸ hy)

private theorem isPPTFamily_unit {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    (handle : ℕ → Finset (Fin 2) → (q : ιE) → StateT Unit (ProbOracleComp I) (E q))
    (hh : IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun ⟨p, q, sw⟩ =>
        wordHandle (fun κ C => ⟨Unit, pure (), handle κ C⟩)
          iI iE (fun _ _ => WordCodec.ofDecoder Decoder.unit) p q sw) :
    Machine.IsPPTFamily (fun κ C => ⟨Unit, pure (), handle κ C⟩) iI iE :=
  ⟨{ codec := fun _ _ => .ofDecoder .unit, normalize := WordCodec.computable_normalize_ofDecoder _
     init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits) []).isPPTOn
     handle := hh, growth := fun _ _ => 0, growth_poly := PolyBounded.const 0
     preserve := fun _ _ _ _ hres => by
       obtain ⟨⟨_, ⟨⟩⟩, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
       exact Nat.le_add_right _ _ }⟩

private theorem groupPad_efficient {desc : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    (PadScheme.group F desc).Efficient (sampleGroupKey F desc) := by
  have hdom : ComputableInPolyTime (fun p : ℕ × List Bool => F.isElem (desc p.1, p.2))
      (encProd encUnary encBits) encBool := by realize_ppt
  have hshare : ComputableInPolyTime (fun p : ℕ × ℕ => shareWord F (desc p.1) p.2)
      (encProd encUnary encNat) encBits := by realize_ppt [shareWord]
  refine ⟨hdom, hdom, by realize_ppt [PadScheme.group], by realize_ppt [PadScheme.group], ?_,
    (F.toPrimeOrderGroupFamily.isPPTOn_sampleExp .id' hdesc).map_with hshare⟩
  obtain ⟨ce, ke, hce⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  obtain ⟨cd, kd, hcd⟩ := hdesc.polyBounded_length.exists_le
  refine ⟨.C ce * (.C cd * (.X + 1) ^ kd + 1) ^ ke, fun κ w hw => ?_⟩
  obtain ⟨x, rfl⟩ := enc_of_isElem (hw.elim id id)
  have hd : (F.encDesc (desc κ)).length ≤ cd * (κ + 1) ^ kd := by
    simpa only [show (encUnary κ).length = κ from List.length_replicate] using hcd κ
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one] using (hce (desc κ) x).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) ke))

/-- Uniform strict-PPT certificate for `keGroupAdapterSim F desc` when `desc` is polytime. -/
theorem isPPT_keGroupAdapterSim {desc : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    (keGroupAdapterSim F desc).IsPPT keNet
      (WordPort.sum keParty (WordPort.sum (WordPort.ofDecoder .unit .unit)
        (dhIdealNetPort F descDecoder))) := by
  let R := RoutedNetR (List Bool) (Unit ⊕ KeGroupNetR F)
  let eB := encProd (encProd (encPPTParam 2) encUnit) (keBackdoorPort F descDecoder).query
  have : Finite KeGroupInput := Finite.of_surjective (fun b => if b then .key else .params)
    fun | .key => ⟨true, rfl⟩ | .params => ⟨false, rfl⟩
  have hbackInr : ComputableInPolyTime (Sum.inr : KeBackdoor → RoutedNetQ 2 Unit KeBackdoor)
      (keBackdoorPort F descDecoder).query keNet.query := ptime_of_bits (g := fun u =>
    if u.headD false then true :: u else [true]) (by realize_ppt) fun b => by cases b <;> rfl
  have hkeyMap : ComputableInPolyTime (fun r : RoutedNetR (List Bool) (Bool × Bool) =>
      ((match r with | .inl o => .inr (.inr (.inl (Sum.inr <$> o)))
                     | .inr _ => .inr (.inr (.inl none)) : R), ()))
      keNet.reply (encProd (keAdaptNetPort F descDecoder).reply encUnit) :=
    (ptime_of_bits (g := fun u => if !u.headD false && !u.tail.isEmpty then
        true :: true :: false :: true :: true :: u.tail.tail else [true, true, false])
      (by realize_ppt) fun | .inl none | .inl (some _) | .inr _ => rfl).prod (.const ())
  refine isPPTFamily_unit (fun κ C => (keGroupAdapterSim F desc κ C).handle)
    ((PPTCertificate.ofDecoder_branch Decoder.unit (keAdaptNetPort F descDecoder)
      (f := fun ⟨⟨p, s⟩, q⟩ => ProbOracleComp.lowerWith (WordInterface.net keNet) p.replyBound
        (((keGroupAdapterSim F desc p.secParam p.corrupted).handle q).run s))
      (IsOraclePPTOn.of_sum_snd (keNet.lowerWith_pure (.const ((.inl none : R), ())))
        (IsOraclePPTOn.of_sum_snd (keNet.lowerWith_pure (.const ((.inr (.inl ()) : R), ())))
          (IsOraclePPTOn.of_sum_snd ?_ ?_)))).congr fun _ _ _ _ => rfl)
  · refine IsOraclePPTOn.finite_cases (tagEncoding := (keGroupPartyPort F descDecoder).query)
      (tag := Prod.snd) (branch := fun q (⟨⟨p, s⟩, _⟩ : (PPTParam 2 × Unit) × _) =>
        ProbOracleComp.lowerWith (α := R × Unit) (WordInterface.net keNet) p.replyBound
          (((keGroupAdapterSim F desc p.secParam p.corrupted).handle
            (.inr (.inr (.inl q)))).run s)) (.snd _ _) fun ⟨i, inp⟩ => ?_
    cases inp
    · exact keNet.lowerWith_pure (((by realize_ppt : ComputableInPolyTime (fun p : PPTParam 2 =>
        if decide (i ∈ p.corrupted) then true :: true :: false :: true :: false ::
          F.encDesc (desc p.secParam) else [true, true, false]) (encPPTParam 2) encBits).comp
        ((ComputableInPolyTime.fst _ _).comp (.fst _ _)) |>.of_enc_eq fun ⟨⟨p, _⟩, _⟩ => by
          by_cases hi : i ∈ p.corrupted <;> simp [hi] <;> rfl).prod (.const ()))
    · exact ((keNet.isOraclePPTOn_netCall (.const (.inl (i, ()))) (by realize_ppt)).map
        hkeyMap).of_eq fun _ => (ProbOracleComp.lowerWith_map _ _ _ _).symm
  · have hbm : ComputableInPolyTime (fun ⟨⟨⟨p, _⟩, _⟩, r⟩ => ((match r with
        | .inr st => .inr (.inr (.inr ⟨desc p.secParam, st.1, st.2⟩))
        | .inl _ => .inr (.inr (.inl none)) : R), ())) (encProd eB keNet.reply)
        (encProd (keAdaptNetPort F descDecoder).reply encUnit) :=
      (((by realize_ppt : ComputableInPolyTime (fun w : List Bool × List Bool =>
        if w.2.headD false then true :: true :: true :: encProd encBits encBits (w.1, w.2.tail)
        else [true, true, false]) (encProd encBits encBits) encBits).comp
        ((by realize_ppt : ComputableInPolyTime (fun x : ((PPTParam 2 × Unit) × _) × _ =>
          match x with | ⟨⟨⟨p, _⟩, _⟩, _⟩ => F.encDesc (desc p.secParam)) _ encBits).prod
          (ComputableInPolyTime.snd eB keNet.reply).encoding_comp) |>.of_enc_eq
        fun ⟨_, r⟩ => by rcases r with _ | ⟨_, _⟩ <;> rfl).prod (.const ()))
    exact ((keNet.isOraclePPTOn_netCall (hbackInr.comp (.snd _ _)) (by realize_ppt)).map_with
      hbm).of_eq fun _ => (ProbOracleComp.lowerWith_map _ _ _ _).symm

/-- Every reply of `keGroupAdapterSim F desc` is polynomially bounded when `desc` is polytime. -/
theorem isReplyBounded_keGroupAdapterSim {desc : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    Machine.IsReplyBounded (keGroupAdapterSim F desc) (WordInterface.net keNet)
      (WordInterface.net (WordPort.sum keParty (WordPort.sum (WordPort.ofDecoder .unit .unit)
        (dhIdealNetPort F descDecoder)))) := by
  obtain ⟨cR, dR, hcR⟩ := keNet.exists_decodeReply_length_bound
  have hs : ComputableInPolyTime PPTParam.secParam (encPPTParam 2) encUnary := by realize_ppt
  refine ⟨fun p => 2 * (F.encDesc (desc p.secParam)).length + cR * (p.replyBound + 1) ^ dR + 8,
    by growth_poly [hdesc.polyBounded_length.comp (g := PPTParam.secParam) hs.polyBounded_length],
    fun p q ⟨⟩ y hy => ?_⟩
  rcases q with _ | ⟨⟩ | ⟨i, _ | _⟩ | _
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.le_add_left_of_le (by decide : 1 ≤ 8)
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.le_add_left_of_le (by decide : 2 ≤ 8)
  · obtain rfl := WordInterface.eq_of_mem_lowerWith_pure hy
    by_cases hi : i ∈ p.corrupted <;> simp only [hi, ↓reduceIte]
    · exact show (F.encDesc (desc p.secParam)).length + 5 ≤ _ by omega
    · exact Nat.le_add_left_of_le (by decide : 3 ≤ 8)
  · obtain ⟨(_ | k) | _, hr, rfl⟩ := mem_lowerWith_map (WordInterface.net keNet) hy
    all_goals try exact Nat.le_add_left_of_le (by decide : 3 ≤ 8)
    obtain ⟨u, hu, hdec⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query _ _ _ hr
    have : k.length + 2 ≤ _ := show (keNet.reply (.inl (some k))).length ≤ _ from
      (show keNet.replyDecoder.decode u = _ from hdec) ▸ hcR _ u hu
    exact show k.length + 5 ≤ _ + cR * (p.replyBound + 1) ^ dR + 8 by omega
  · obtain ⟨_ | ⟨b0, b1⟩, -, rfl⟩ := mem_lowerWith_map (WordInterface.net keNet) hy
    · exact Nat.le_add_left_of_le (by decide : 3 ≤ 8)
    · change (encKeGroupStatus F ⟨desc p.secParam, b0, b1⟩).length + 3 ≤ _
      enc_len [encKeGroupStatus_apply, encKeGroupStatusFields]

/-- **Uniform strict-PPT certificate for `dhOtpSim`** for polytime `desc`. -/
theorem isPPT_dhOtpSim {desc : ℕ → F.Desc} (hdesc : ComputableInPolyTime desc encUnary F.encDesc) :
    (dhOtpSim F desc).IsPPT smtNet (dhOtpRealPort F descDecoder) := by
  have hsub : ∀ j, (dhOtpSubSim F desc j).IsPPT ((padSubPartyPort j).sum (padSubBackPort j))
      ((padSubPartyPort j).sum (dhOtpSubBackPort F descDecoder j)) := fun j => by
    fin_cases j
    · exact ((isPPT_dhSim F descDecoder).hybridSim keParty unitPort)
        |>.comp_of_replyBounded_subsingleton (isPPT_keGroupAdapterSim F descDecoder hdesc)
          (isReplyBounded_keGroupAdapterSim F descDecoder hdesc)
          (fun _ _ => inferInstanceAs (Subsingleton Unit))
    · exact Adversary.isPPT_dummyAdversary 2 authIdealNetPort
  have hp : smtParty.sum (WordPort.hetMultiNet unitPort fun j =>
      (padSubPartyPort j).sum (padSubBackPort j)) = padHetRealPort :=
    congrArg (smtParty.sum ∘ WordPort.hetMultiNet unitPort) (funext fun j => by fin_cases j <;> rfl)
  rw [dhOtpRealPort_eq]
  exact isPPT_compSim_padSimCleanWith_het _ (groupPad_efficient F hdesc) (hp ▸
    Adversary.IsPPT.hetMultiHybridSim smtParty unitPort padSubPartyPort
      (dhOtpSubBackPort F descDecoder) padSubBackPort hsub)

/-- Uniform strict-PPT certificate for `keGroupAdapter F`. -/
theorem isPPT_keGroupAdapter :
    (keGroupAdapter F).IsPPT keParty (WordPort.ofDecoder .unit .unit)
      (keGroupPartyPort F descDecoder) := by
  let sub := keGroupPartyPort F descDecoder
  have hproj : ComputableInPolyTime (fun r : Option (F.Desc ⊕ List Bool) =>
      (r.bind Sum.getRight?, ())) sub.reply (encProd keParty.reply encUnit) := (ptime_of_bits
    (g := fun u => if u.tail.headD false then true :: u.tail.tail else []) (by realize_ppt)
    fun | none | some (.inl _) | some (.inr _) => rfl).prod (.const ())
  exact isPPTFamily_unit (fun κ C => (keGroupAdapter F κ C).handle) (IsOraclePPTOn.finite_cases
    (tagEncoding := encFinite (WordInterface.protocol keParty unitPort).Channel)
    (tag := fun ⟨_, ⟨c, _⟩, _⟩ => c) (branch := fun c ⟨p, ⟨_, w⟩, sw⟩ =>
      wordHandle (keGroupAdapter F) (WordInterface.net sub) (WordInterface.protocol keParty
        unitPort) (fun _ _ => .ofDecoder .unit) p (c, w) sw)
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))) fun
    | .inl () => (PPTCertificate.ofDecoder_branch .unit keParty (f := fun ⟨⟨p, s⟩, q⟩ =>
        ProbOracleComp.lowerWith (WordInterface.net sub) p.replyBound (((keGroupAdapter F p.secParam
          p.corrupted).handle (.inl q)).run s)) (sub.lowerWith_ite (computable_finset_mem
        (by realize_ppt) ((ComputableInPolyTime.fst _ _).comp (.snd _ _))) (sub.lowerWith_pure
        (.const (none, ()))) (((sub.isOraclePPTOn_netCall (((ComputableInPolyTime.fst _ _).comp
        (.snd _ _)).prod (.const .key)) (by realize_ppt)).map hproj).of_eq fun _ =>
        (ProbOracleComp.lowerWith_map _ _ _ _).symm))).congr fun _ _ _ _ => rfl
    | .inr () => (PPTCertificate.ofDecoder_branch .unit unitPort (sub.lowerWith_pure
        (lim := fun ⟨⟨p, _⟩, _⟩ => p.replyBound) (.const ((), ())))).congr fun _ _ _ _ => rfl)

/-- Every reply of `keGroupAdapter F` is polynomially bounded. -/
theorem isReplyBounded_keGroupAdapter :
    Machine.IsReplyBounded (keGroupAdapter F) (WordInterface.net (keGroupPartyPort F descDecoder))
      (WordInterface.protocol keParty (WordPort.ofDecoder .unit .unit)) := by
  let sub := keGroupPartyPort F descDecoder
  obtain ⟨cR, dR, hcR⟩ := sub.exists_decodeReply_length_bound
  refine ⟨fun p => cR * (p.replyBound + 1) ^ dR, by growth_poly, fun p q ⟨⟩ y hy => ?_⟩
  rcases q with ⟨_, ⟨⟩⟩ | ⟨⟩
  · rcases WordInterface.mem_lowerWith_ite hy with ⟨_, h⟩ | ⟨_, h⟩
    · exact WordInterface.eq_of_mem_lowerWith_pure h ▸ Nat.zero_le _
    · obtain ⟨_ | (_ | k), hr, rfl⟩ := mem_lowerWith_map (WordInterface.net sub) h
      all_goals try exact Nat.zero_le _
      obtain ⟨u, hu, hd⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query _ _ _ hr
      exact (Nat.le_succ _).trans (show (sub.reply (some (.inr k))).length ≤ _ from hd ▸ hcR _ u hu)
  · exact WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.zero_le _

private theorem hetSessionHopEnv_fauthClean_eq (desc : ℕ → F.Desc) (κ : ℕ) (z : List Bool)
    (Z' : Environment 2 SmtInput (List Bool) DhOtpRealQ (DhOtpRealR F)) :
    hetSessionHopEnv ∅ (padProtocol (PadScheme.group F desc)) (dhOtpSubProtocols F desc)
        (padSubProtocols (PadScheme.group F desc)) (dhOtpSubSim F desc) Z' 0 κ z =
      hetSessionHopEnv ∅ (padProtocol (PadScheme.group F desc)) (dhOtpSubClean F desc)
        (padSubProtocols (PadScheme.group F desc)) (dhOtpSubSim F desc) Z' 0 κ z := by
  simp only [hetSessionHopEnv_apply, SSP.hybridDistinguisherDep, Fin.val_zero,
    Game.hybridFamily_zero]
  let R := SSP.hybridReductionDep (E := fun j : Fin 2 => protocolSpec 2 (padSubIn j) (padSubOut j)
    (RoutedNetQ 2 (padSubIn j) (dhOtpSubNetQ j)) (RoutedNetR (padSubOut j) (dhOtpSubNetR F j)))
    (0 : Fin 2)
  have hlk {α} G (r : (R G).State) (hG : (G ⟨1, one_ne_zero⟩).init = pure (r 1 one_ne_zero))
      (p : ProbOracleComp _ α) : (R G).link p = (R G).runFrom p r >>= (pure ·.1) := by
    have hi : (R G).init = pure r := (congrArg OracleComp.pi (funext fun j => by
      fin_cases j
      · exact congrArg pure (funext fun h => absurd rfl h)
      · exact (congrArg ((fun s (_ : (1 : Fin 2) ≠ 0) => s) <$> ·) hG).trans (map_pure _ _))).trans
        (OracleComp.pi_pure r)
    rw [Machine.link, hi, ProbOracleComp.sample_pure, pure_bind, bind_pure_comp]
  rw [hlk _ (fun | 1, _ => ({ secParam := κ } : AuthState)) rfl,
    hlk _ (fun | 1, _ => ({ secParam := κ } : AuthState)) rfl]
  refine Machine.runFrom_intertwine (R _) (R _) (fun _ => True) (fun r₁ r₂ =>
      (r₁ 1 one_ne_zero : AuthState) = r₂ 1 one_ne_zero ∧ (r₁ 1 one_ne_zero : AuthState).clean
        (PadScheme.group F desc).ctDom κ = r₁ 1 one_ne_zero) _
    (.of_forall (fun q => by cases q <;> trivial) _) _ _ ⟨rfl, rfl⟩ _ _ (fun _ _ _ _ => rfl) ?_
  rintro ⟨j, e⟩ r₁ r₂ k₁ k₂ - ⟨heq, hcl⟩ hcont
  fin_cases j
  · exact (bind_map_left _ _ k₁).trans ((bind_congr fun a => hcont a r₁ r₂ ⟨heq, hcl⟩).trans
      (bind_map_left _ _ k₂).symm)
  · obtain ⟨rep, s', h1, h2, hcl'⟩ := fauthClean_routed_step_empty _ κ e hcl
    have hrun G (r : (R G).State) s'' (k : _ → ProbOracleComp _ Bool)
        (h : ((G ⟨1, one_ne_zero⟩).handle e).run (r 1 one_ne_zero) = pure (rep, s'')) :
        (((R G).handle ⟨1, e⟩).run r >>= k) = k (rep, Function.update r 1 fun _ => s'') := by
      refine (congrArg (fun m => ((fun x : _ × _ => (x.1, Function.update r 1 fun _ => x.2)) <$>
        ProbOracleComp.sample (Machine.closeProgram m)) >>= k) h).trans ?_
      simp only [Machine.closeProgram_pure, ProbOracleComp.sample_pure, map_pure]
      exact pure_bind _ _
    exact (hrun _ r₁ s' k₁ h1).trans ((hcont rep _ _ ⟨rfl, hcl'⟩).trans
      (hrun _ r₂ s' k₂ (heq ▸ h2)).symm)

/-- **Uniform strict-PPT reduction witness for `dhOtpHopEnv`** under `AdversaryCap` at `C = ∅`. -/
theorem isPPT_dhOtpHopEnv {desc : ℕ → F.Desc} (hdesc : ComputableInPolyTime desc encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    {A : ExecAdversary 2 SmtInput (List Bool) DhOtpNetQ (DhOtpNetR F) AdvQ AdvR}
    {Z : Environment 2 SmtInput (List Bool) AdvQ AdvR}
    (hA : A.IsPPT (dhOtpRealPort F descDecoder) control) (hZ : Z.IsPPT smtParty control)
    (hcap : Computational.AdversaryCap smtParty (dhOtpRealPort F descDecoder) control A ∅ Z) :
    (dhOtpHopEnv F desc A Z).IsPPT (keGroupPartyPort F descDecoder)
      (dhRealNetPort F descDecoder) := by
  have heff := groupPad_efficient F hdesc
  obtain ⟨ℓ, hℓ⟩ := heff.dom_length
  have hgt {Q : Fin 2 → Prop} (h : Q 1) : ∀ j, 0 < j → Q j
    | 0, hj => absurd hj (lt_irrefl 0) | 1, _ => h
  have hhop := Environment.IsPPT.hetSessionHopEnv (π := dhOtpSubClean F desc)
    (φ := padSubProtocols (PadScheme.group F desc)) (S := dhOtpSubSim F desc) ∅ 0
    (WordPort.computable_partyIndex smtIn) (hgt (WordPort.computable_partyIndex authIn))
    (dhOtpRealPort_eq F descDecoder ▸ hZ.absorbAdversary_of_reachable hA ∅ hcap)
    (isPPT_padProtocol _ heff.keyDom_poly heff.mask_poly heff.unmask_poly)
    (padProtocol_isReplyBounded _ heff.unmask_poly)
    (hgt (isPPT_fauthClean heff.ctDom_poly fun κ w hw => hℓ κ w (.inr hw)))
    (hgt (fauthClean_isReplyBounded fun κ w hw => hℓ κ w (.inr hw)))
    (fun _ hj => absurd hj (Fin.not_lt_zero _)) (fun _ hj => absurd hj (Fin.not_lt_zero _))
  exact Environment.IsPPT.absorbHybrid (WordPort.computable_partyIndex keIn) (hhop.of_eq fun e =>
      congrArg (ProbOracleComp.lowerWith _ e.replyBound)
        (hetSessionHopEnv_fauthClean_eq F desc e.secParam e.aux _).symm)
    (isPPT_keGroupAdapter F descDecoder) (isReplyBounded_keGroupAdapter F descDecoder) ∅

end PPT

end Cslib.Crypto.Protocols.UC
