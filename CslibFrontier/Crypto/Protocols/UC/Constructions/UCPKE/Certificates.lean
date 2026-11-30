/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Defs
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Strict-PPT and Reply-Bounded Certificates for the UC PKE Simulator

This module certifies uniform strict polynomial time and reply-boundedness for the canonical
black-box UC public-key encryption simulator `pkeSim E` (Canetti 2001, Section 6.1;
[Canetti2020], Section 7.2) and lifts that certificate to every composed simulator
`compSim (pkeSim E) A` for an arbitrary strict-PPT adversary `A`.

Because `pkeSim E` stores at most a single key pair drawn from `E.keyGen κ`, its encoded state
has a public polynomial capacity independent of the activation count. Combining its explicit
`PPTCertificate` with `pkeSim_isReplyBounded` via
`PPTCertificate.isPPT_comp_of_replyBounded_boundedState` yields `(compSim (pkeSim E) A).IsPPT`
with no extra state-growth assumption on `A`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pkeSimCertificate`: explicit `PPTCertificate` for `pkeSim E` from
  `WordInterface.net pkeIdealNetPort` to `WordInterface.net pkeRealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.pkeSim_isReplyBounded`: `pkeSim E` is globally reply-bounded across
  `pkeIdealNetPort` and `pkeRealNetPort`.
* `Cslib.Crypto.Protocols.UC.pkeSim_isPPT`: `pkeSim E` is strict PPT whenever `E.IsPPT`.
* `Cslib.Crypto.Protocols.UC.compSim_pkeSim_isPPT`: `compSim (pkeSim E) A` is strict PPT for
  every strict-PPT adversary `A` whenever `E.IsPPT`.

## References

* Ran Canetti, *Universally Composable Security: A New Paradigm for Cryptographic Protocols*,
  FOCS 2001, Section 6.1 ($\mathcal{F}_{\mathrm{pke}}$ simulator).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Private encoding and support helpers -/

private abbrev pkeSimStateCodec : WordCodec (Option (List Bool × List Bool)) :=
  ⟨encOption (encPair encBits encBits),
    (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode,
    (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode_enc⟩

private theorem equiv_poly_to {α β : Type} {enc : β ↪ List Bool} (e : α ≃ β) :
    ComputableInPolyTime e (e.toEmbedding.trans enc) enc :=
  ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id' (encIn := e.toEmbedding.trans enc))
    fun _ => rfl

private theorem equiv_poly_symm {α β : Type} {enc : β ↪ List Bool} (e : α ≃ β) :
    ComputableInPolyTime e.symm enc (e.toEmbedding.trans enc) :=
  ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id' (encIn := enc)) fun x => by simp

private theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.congr_fn
    {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, f a = g a) :
    ComputableInPolyTime g encIn encOut :=
  (funext h) ▸ hf

private theorem optionElimWithInput' {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {value : α → Option β} {fallback : α → γ} {body : α × β → γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hfallback : ComputableInPolyTime fallback encA encC)
    (hbody : ComputableInPolyTime body (encPair encA encB) encC) :
    ComputableInPolyTime (fun a => (value a).elim (fallback a) (fun b => body (a, b)))
      encA encC :=
  ComputableInPolyTime.optionElimWithInput (body := fun a b => body (a, b))
    hvalue hfallback hbody

private theorem polyBounded_of_le {α : Type*} {size u : α → ℕ} {g : ℕ → ℕ}
    (hg : Cslib.PolynomiallyBounded g) (hle : ∀ x, u x ≤ g (size x)) :
    PolyBounded size u :=
  (PolyBounded.of_polynomiallyBounded_comp hg PolyBounded.self).mono hle

private theorem mem_support_lowerWith_queryNet (p : PPTParam 2)
    (q : RoutedNetQ 2 PKEInput PKEBackQ) (r : RoutedNetR PKEOutput PKEBackR)
    (hr : r ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort)
      p.replyBound (queryNet q))) :
    ∃ w : List Bool, pkeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) = r := by
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
    WordInterface.net, OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
    Set.mem_univ, true_and] at hr
  rcases hr with ⟨_, ⟨w, rfl⟩, rfl⟩
  exact ⟨w, rfl⟩

private theorem pkeSim_lowerWith_mem (E : WordPKEScheme) (p : PPTParam 2)
    (q : RoutedNetQ 2 PKEInput PKENetQ) (s : Option (List Bool × List Bool))
    (y : RoutedNetR PKEOutput Unit × Option (List Bool × List Bool))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort)
      p.replyBound (((pkeSim E p.secParam p.corrupted).handle q).run s))) :
    ((∃ w o?, pkeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) = .inl o? ∧
        y.1 = .inl o?) ∨ y.1 = .inl none ∨ y.1 = .inr ()) ∧
    (y.2 = s ∨ ∃ keys ∈ (E.keyGen p.secParam).eval.support, y.2 = some keys) := by
  rcases q with ⟨i, x⟩ | (_ | _)
  · simp only [pkeSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hy
    obtain ⟨r, hr, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain ⟨w, rfl⟩ := mem_support_lowerWith_queryNet p (.inl (i, x)) r hr
    cases hdec : pkeIdealNetPort.replyDecoder.decode (List.take p.replyBound w) with
    | inl o? =>
      simp only [hdec, ProbOracleComp.simulate_pure, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hrest
      subst hrest
      exact ⟨Or.inl ⟨w, o?, hdec, rfl⟩, Or.inl rfl⟩
    | inr _ =>
      simp only [hdec, ProbOracleComp.simulate_pure, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hrest
      subst hrest
      exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  · simp only [pkeSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hy
    obtain ⟨r, _, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    rcases r with _ | ((_ | (_ | c | _)) | _ | _) <;>
      try (simp only [ProbOracleComp.simulate_pure, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hrest; subst hrest; exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
    · simp only [queryNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_pure] at hrest
      obtain ⟨keys, hkeys, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
      rw [← OracleComp.support, ProbOracleComp.support_sample] at hkeys
      obtain ⟨_, _, hEq⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
      rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hEq
      subst hEq
      exact ⟨Or.inr (Or.inr rfl), Or.inr ⟨keys, hkeys, rfl⟩⟩
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] at hrest
      obtain ⟨_, _, hEq⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
      rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hEq
      subst hEq
      exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
    · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure] at hrest
      obtain ⟨_, _, hEq⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
      rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hEq
      subst hEq
      exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
  · simp only [pkeSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind] at hy
    obtain ⟨r, _, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    rcases r with _ | (_ | (_ | ⟨pk', m'⟩) | _) <;>
      try (simp only [ProbOracleComp.simulate_pure, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hrest; subst hrest; exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
    simp only [queryNet, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.simulate_pure] at hrest
    obtain ⟨_, _, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
    obtain ⟨_, _, hEq⟩ := OracleComp.mem_supportWith_bind_iff.mp hrest
    rw [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hEq
    subst hEq
    exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩

private theorem pkeSim_boundedState {E : WordPKEScheme} {cK dK : ℕ}
    (hK : ∀ κ keys, keys ∈ (E.keyGen κ).eval.support →
      (encPair encBits encBits keys).length ≤ cK * ((encUnary κ).length + 1) ^ dK)
    (p : PPTParam 2) (q : RoutedNetQ 2 PKEInput PKENetQ)
    (s : Option (List Bool × List Bool))
    (y : RoutedNetR PKEOutput Unit × Option (List Bool × List Bool))
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort)
      p.replyBound (((pkeSim E p.secParam p.corrupted).handle q).run s))) :
    (pkeSimStateCodec.enc y.2).length ≤
      max (cK * (p.secParam + 1) ^ dK + 1) (pkeSimStateCodec.enc s).length := by
  rcases (pkeSim_lowerWith_mem E p q s y hy).2 with hEq | ⟨keys, hkeys, hEq⟩
  · rw [hEq]
    exact le_max_right _ _
  · rw [hEq]
    have hklen : (encPair encBits encBits keys).length ≤ cK * (p.secParam + 1) ^ dK := by
      simpa [encUnary_apply, List.length_replicate] using hK p.secParam keys hkeys
    exact le_trans (by simp only [encOption_some, List.length_cons]; omega)
      (le_max_left _ _)

/-! ### Reply-boundedness and strict-PPT certificates for `pkeSim` -/

/-- The canonical simulator `pkeSim E` is globally reply-bounded from `pkeIdealNetPort` to
`pkeRealNetPort`. -/
theorem pkeSim_isReplyBounded (E : WordPKEScheme) :
    Machine.IsReplyBounded (pkeSim E)
      (WordInterface.net pkeIdealNetPort) (WordInterface.net pkeRealNetPort) := by
  obtain ⟨cR, dR, hR⟩ :=
    pkePartyPort.replyDecoder.computableInPolyTime.encoding_comp.polyBounded_length.exists_le
  let bound (p : PPTParam 2) : ℕ := cR * (p.replyBound + 1) ^ dR + 4
  have hbound : PolyBounded (fun p => (encPPTParam 2 p).length) bound := by
    have hrb : ∀ p : PPTParam 2, p.replyBound ≤ (encPPTParam 2 p).length := fun p => by
      simp only [encPPTParam_apply, encPPTParamFields, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    refine polyBounded_of_le (g := fun n => cR * (n + 1) ^ dR + 4) (by fun_prop) fun p => ?_
    have := hrb p
    dsimp only [bound]
    gcongr
  refine ⟨bound, hbound, fun p q s r hr => ?_⟩
  rcases (pkeSim_lowerWith_mem E p q s r hr).1 with ⟨w, o?, hdec, hEq⟩ | hEq | hEq
  · have hlen : (pkePartyPort.reply o?).length ≤ cR * (p.replyBound + 1) ^ dR := by
      have htake : (List.take p.replyBound w).length ≤ p.replyBound := List.length_take_le _ _
      cases hw : List.take p.replyBound w with
      | nil =>
        simp only [hw, pkeIdealNetPort, WordPort.sum, Decoder.sum] at hdec
        cases hdec
        have h0 := hR []
        simp only [encBits_apply, List.length_nil] at h0
        exact h0.trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
      | cons b rest =>
        simp only [hw, pkeIdealNetPort, WordPort.sum, Decoder.sum] at hdec
        cases b with
        | true => cases hdec
        | false =>
          cases hdec
          have hrest_le : rest.length ≤ p.replyBound := by
            have : (false :: rest).length ≤ p.replyBound := hw ▸ htake
            simp only [List.length_cons] at this
            omega
          have h1 := hR rest
          simp only [encBits_apply] at h1
          exact h1.trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
    rw [hEq]
    simp only [WordInterface.net, pkeRealNetPort, WordPort.sum, encSum_inl, List.length_cons,
      bound]
    omega
  · rw [hEq]
    simp only [WordInterface.net, pkeRealNetPort, WordPort.sum, pkePartyPort, WordPort.party,
      encSum_inl, encOption_none, List.length_cons, List.length_nil, bound]
    omega
  · rw [hEq]
    simp only [WordInterface.net, pkeRealNetPort, WordPort.sum, pkeNetPort, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, bound]
    omega

private theorem pkeSim_wordHandle_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encPair encBits encBits)
      (fun x => wordHandle (pkeSim E) (WordInterface.net pkeIdealNetPort)
        (WordInterface.net pkeRealNetPort) (fun _ _ => pkeSimStateCodec) x.1 x.2.1 x.2.2) := by
  let T := PPTParam 2 × (Unit × List Bool) × List Bool
  let EIn := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let Out := encPair encBits encBits
  let decS := Decoder.option (Decoder.pair Decoder.bits Decoder.bits)
  have hSec : ComputableInPolyTime (fun x : T => x.1.secParam) EIn encUnary := by
    unfold EIn T encHandlerCall; fun_prop
  have hRb : ComputableInPolyTime (fun x : T => x.1.replyBound) EIn encUnary := by
    unfold EIn T encHandlerCall; fun_prop
  have hReq : ComputableInPolyTime (fun x : T => x.2.1.2) EIn encBits := by
    unfold EIn T encHandlerCall; fun_prop
  have hQ : ComputableInPolyTime (fun x : T => pkeRealNetPort.queryDecoder.decode x.2.1.2)
      EIn pkeRealNetPort.query := pkeRealNetPort.queryDecoder.computableInPolyTime.comp hReq
  have hSt : ComputableInPolyTime (fun x : T => decS.decode x.2.2) EIn
      (encOption (encPair encBits encBits)) :=
    decS.computableInPolyTime.comp (by unfold EIn T encHandlerCall; fun_prop)
  let ask {α : Type} (q : α → RoutedNetQ 2 PKEInput PKEBackQ)
      (rb : α → ℕ) (a : α) : WordOracleComp Unit (RoutedNetR PKEOutput PKEBackR) :=
    pkeIdealNetPort.replyDecoder.decode <$> (List.take (rb a) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), pkeIdealNetPort.query (q a)))
  have hask : ∀ {α : Type} {encA : α ↪ List Bool}
      {q : α → RoutedNetQ 2 PKEInput PKEBackQ} {rb : α → ℕ},
      ComputableInPolyTime q encA pkeIdealNetPort.query →
      ComputableInPolyTime rb encA encUnary →
      IsOraclePPTOn encA pkeIdealNetPort.reply (ask q rb) := fun hq hrb =>
    (IsOraclePPTOn.query_take () hq.encoding_comp hrb).map
      pkeIdealNetPort.replyDecoder.computableInPolyTime
  let topTag : T → Fin 3 := fun x =>
    match pkeRealNetPort.queryDecoder.decode x.2.1.2 with
    | .inl _ => 0 | .inr .deliver0 => 1 | .inr .deliver1 => 2
  have hTopTag : ComputableInPolyTime topTag EIn (encFinite (Fin 3)) := by
    have hNet : ComputableInPolyTime
        (fun q : PKENetQ => match q with | .deliver0 => (1 : Fin 3) | .deliver1 => 2)
        pkeNetPort.query (encFinite (Fin 3)) :=
      ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encFinite (Fin 3))
        (fun b => if b then (2 : Fin 3) else 1)).comp (equiv_poly_to pkeNetQEquiv)).congr_fn
        fun q => by cases q <;> rfl
    refine ((ComputableInPolyTime.sumElim
      (ComputableInPolyTime.const (encIn := pkePartyPort.query) (0 : Fin 3)) hNet).comp hQ).congr_fn
      fun x => by
        rcases h : pkeRealNetPort.queryDecoder.decode x.2.1.2 with _ | (_ | _) <;>
          simp [topTag, h]
  have hBr0 : IsOraclePPTOn EIn Out (fun x =>
      let q0 := match pkeRealNetPort.queryDecoder.decode x.2.1.2 with
                | .inl ix => Sum.inl ix | .inr _ => Sum.inr .readPending0
      (fun r => (pkeRealNetPort.reply (match r with | .inl o? => .inl o? | .inr _ => .inl none),
        pkeSimStateCodec.enc (decS.decode x.2.2))) <$> ask (fun _ => q0)
        (fun _ => x.1.replyBound) x) := by
    have hq0 : ComputableInPolyTime
        (fun x : T => match pkeRealNetPort.queryDecoder.decode x.2.1.2 with
          | .inl ix => (Sum.inl ix : RoutedNetQ 2 PKEInput PKEBackQ)
          | .inr _ => Sum.inr .readPending0) EIn pkeIdealNetPort.query :=
      ((ComputableInPolyTime.sumElim
        (ComputableInPolyTime.sumInl pkePartyPort.query pkeBackPort.query)
        (ComputableInPolyTime.const (encIn := pkeNetPort.query)
          (Sum.inr PKEBackQ.readPending0))).comp hQ).congr_fn fun x => by
        cases h : pkeRealNetPort.queryDecoder.decode x.2.1.2 <;> simp [h]
    have hreply : ComputableInPolyTime
        (fun r : RoutedNetR PKEOutput PKEBackR =>
          pkeRealNetPort.reply (match r with | .inl o? => .inl o? | .inr _ => .inl none))
        pkeIdealNetPort.reply encBits :=
      ((ComputableInPolyTime.sumElim
        (ComputableInPolyTime.sumInl pkePartyPort.reply pkeNetPort.reply)
        (ComputableInPolyTime.const (encIn := pkeBackPort.reply)
          (Sum.inl (none : Option PKEOutput)))).encoding_comp).congr_fn fun r => by
        cases r <;> rfl
    exact (hask hq0 hRb).map_with
      ((hreply.comp (ComputableInPolyTime.snd EIn pkeIdealNetPort.reply)).prod
        ((hSt.encoding_comp).comp (ComputableInPolyTime.fst EIn pkeIdealNetPort.reply)))
  have hBr1 : IsOraclePPTOn EIn Out (fun x => do
      let r ← ask (fun _ => Sum.inr .readPending0) (fun y => y.1.replyBound) x
      match r with
      | .inr (.pending0 (some .keyGen)) => do
        let keys ← ProbOracleComp.sample (E.keyGen x.1.secParam)
        let _ ← ask (fun _ => Sum.inr (.deliverKeyGen keys.1))
          (fun _ => x.1.replyBound) x
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (some keys))
      | .inr (.pending0 (some .decryptRecorded)) => do
        let _ ← ask (fun _ => Sum.inr (.deliverDecrypt none)) (fun _ => x.1.replyBound) x
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))
      | .inr (.pending0 (some (.decrypt c))) =>
        let m? := match decS.decode x.2.2 with
                  | some (_, sk) => E.decrypt x.1.secParam sk c | none => none
        do
          let _ ← ask (fun _ => Sum.inr (.deliverDecrypt m?)) (fun _ => x.1.replyBound) x
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))
      | _ => pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))) := by
    have hAsk0 := hask (ComputableInPolyTime.const (Sum.inr PKEBackQ.readPending0)) hRb
    let E1 := encPair EIn pkeIdealNetPort.reply
    let encP0 := pkeBackPending0Equiv.toEmbedding.trans (encSum encUnit (encSum encBits encUnit))
    let rTag : T × RoutedNetR PKEOutput PKEBackR → Fin 4 := fun p =>
      match p.2 with
      | .inr (.pending0 (some .keyGen)) => 0
      | .inr (.pending0 (some .decryptRecorded)) => 1
      | .inr (.pending0 (some (.decrypt _))) => 2
      | _ => 3
    have hRTag : ComputableInPolyTime rTag E1 (encFinite (Fin 4)) := by
      have hbp0 : ComputableInPolyTime
          (fun b : PKEBackPending0 => match b with
            | .keyGen => (0 : Fin 4) | .decrypt _ => 2 | .decryptRecorded => 1)
          encP0 (encFinite (Fin 4)) := by
        have h2 := ComputableInPolyTime.sumElim
          (ComputableInPolyTime.const (encIn := encBits) (encOut := encFinite (Fin 4)) (2 : Fin 4))
          (ComputableInPolyTime.const (encIn := encUnit) (encOut := encFinite (Fin 4)) (1 : Fin 4))
        have h1 := ComputableInPolyTime.sumElim
          (ComputableInPolyTime.const (encIn := encUnit) (encOut := encFinite (Fin 4)) (0 : Fin 4))
          h2
        exact (h1.comp (equiv_poly_to pkeBackPending0Equiv)).congr_fn fun b => by cases b <;> rfl
      have hop0 : ComputableInPolyTime
          (fun o : Option PKEBackPending0 => match o with
            | none => (3 : Fin 4) | some .keyGen => 0
            | some .decryptRecorded => 1 | some (.decrypt _) => 2)
          (encOption encP0) (encFinite (Fin 4)) :=
        (optionElimWithInput' ComputableInPolyTime.id' (.const (3 : Fin 4))
          (hbp0.comp (ComputableInPolyTime.snd _ _))).congr_fn fun o => by
          rcases o with _ | (_ | _ | _) <;> rfl
      have hbr : ComputableInPolyTime
          (fun br : PKEBackR => match br with
            | .pending0 (some .keyGen) => (0 : Fin 4)
            | .pending0 (some .decryptRecorded) => 1
            | .pending0 (some (.decrypt _)) => 2
            | _ => 3) pkeBackPort.reply (encFinite (Fin 4)) := by
        have hR := ComputableInPolyTime.sumElim
          (ComputableInPolyTime.const (encIn := encOption (encPair encBits encBits))
            (encOut := encFinite (Fin 4)) (3 : Fin 4))
          (ComputableInPolyTime.const (encIn := encUnit) (encOut := encFinite (Fin 4)) (3 : Fin 4))
        exact ((ComputableInPolyTime.sumElim hop0 hR).comp (equiv_poly_to pkeBackREquiv)).congr_fn
          fun br => by rcases br with (_ | (_ | _ | _)) | _ | _ <;> rfl
      exact ((ComputableInPolyTime.sumElim
        (ComputableInPolyTime.const (encIn := pkePartyPort.reply) (3 : Fin 4)) hbr).comp
        (ComputableInPolyTime.snd EIn pkeIdealNetPort.reply)).congr_fn fun p => by
        rcases p with ⟨_, r⟩; rcases r with _ | ((_ | (_ | _ | _)) | _ | _) <;> rfl
    have hGetC : ComputableInPolyTime
        (fun p : T × RoutedNetR PKEOutput PKEBackR => match p.2 with
          | .inr (.pending0 (some (.decrypt c))) => c | _ => []) E1 encBits := by
      have hbp0 : ComputableInPolyTime
          (fun b : PKEBackPending0 => match b with | .decrypt c => c | _ => [])
          encP0 encBits := by
        have h2 := ComputableInPolyTime.sumElim (ComputableInPolyTime.id' (encIn := encBits))
          (ComputableInPolyTime.const (encIn := encUnit) ([] : List Bool))
        have h1 := ComputableInPolyTime.sumElim
          (ComputableInPolyTime.const (encIn := encUnit) ([] : List Bool)) h2
        exact (h1.comp (equiv_poly_to pkeBackPending0Equiv)).congr_fn fun b => by cases b <;> rfl
      have hop0 := optionElimWithInput' ComputableInPolyTime.id'
        (.const ([] : List Bool)) (hbp0.comp (ComputableInPolyTime.snd _ _))
      have hbr := (ComputableInPolyTime.sumElim hop0
        (ComputableInPolyTime.const (encIn := encSum (encOption (encPair encBits encBits)) encUnit)
          ([] : List Bool))).comp (equiv_poly_to pkeBackREquiv)
      exact ((ComputableInPolyTime.sumElim
        (ComputableInPolyTime.const (encIn := pkePartyPort.reply) ([] : List Bool)) hbr).comp
        (ComputableInPolyTime.snd EIn pkeIdealNetPort.reply)).congr_fn fun p => by
        rcases p with ⟨_, r⟩; rcases r with _ | ((_ | (_ | _ | _)) | _ | _) <;> rfl
    have hSec1 := hSec.comp (ComputableInPolyTime.fst EIn pkeIdealNetPort.reply)
    have hRb1 := hRb.comp (ComputableInPolyTime.fst EIn pkeIdealNetPort.reply)
    have hSt1 := hSt.comp (ComputableInPolyTime.fst EIn pkeIdealNetPort.reply)
    have hSub0 : IsOraclePPTOn E1 Out (fun p => do
        let keys ← ProbOracleComp.sample (E.keyGen p.1.1.secParam)
        let _ ← ask (fun _ => Sum.inr (.deliverKeyGen keys.1))
          (fun _ => p.1.1.replyBound) p
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (some keys))) := by
      have hkg : IsOraclePPTOn E1 (encPair encBits encBits)
          (fun p => ProbOracleComp.sample (E.keyGen p.1.1.secParam)) :=
        (hE.keyGen.preprocess hSec1).isOraclePPTOn (Operation := Unit)
      have hcont : IsOraclePPTOn (encPair E1 (encPair encBits encBits)) Out (fun q =>
          (fun _ => (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (some q.2))) <$>
            ask (fun y => Sum.inr (.deliverKeyGen y.2.1))
              (fun y => y.1.1.1.replyBound) q) := by
        have hqkg : ComputableInPolyTime
            (fun q : (T × RoutedNetR PKEOutput PKEBackR) × (List Bool × List Bool) =>
              (Sum.inr (PKEBackQ.deliverKeyGen q.2.1) : RoutedNetQ 2 PKEInput PKEBackQ))
            (encPair E1 (encPair encBits encBits)) pkeIdealNetPort.query :=
          (ComputableInPolyTime.sumInr pkePartyPort.query pkeBackPort.query).comp
            ((equiv_poly_symm pkeBackQEquiv).comp
              ((ComputableInPolyTime.sumInr encUnit _).comp
                ((ComputableInPolyTime.sumInr encUnit _).comp
                  ((ComputableInPolyTime.sumInl encBits _).comp
                    ((ComputableInPolyTime.fst encBits encBits).comp
                      (ComputableInPolyTime.snd E1 (encPair encBits encBits)))))))
        have hrb2 := hRb1.comp (ComputableInPolyTime.fst E1 (encPair encBits encBits))
        have hret : ComputableInPolyTime
            (fun q : ((T × RoutedNetR PKEOutput PKEBackR) × (List Bool × List Bool)) ×
                RoutedNetR PKEOutput PKEBackR =>
              (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (some q.1.2)))
            (encPair (encPair E1 (encPair encBits encBits)) pkeIdealNetPort.reply) Out :=
          (ComputableInPolyTime.const (encOut := encBits) (pkeRealNetPort.reply (.inr ()))).prod
            (((ComputableInPolyTime.optionSome _).comp
              ((ComputableInPolyTime.snd E1 (encPair encBits encBits)).comp
                (ComputableInPolyTime.fst _ pkeIdealNetPort.reply))).encoding_comp)
        exact (hask hqkg hrb2).map_with hret
      exact (hkg.bind_with hcont).congr fun p _ _ _ => by simp only [ask, map_eq_pure_bind]; rfl
    have hSub1 : IsOraclePPTOn E1 Out (fun p => do
        let _ ← ask (fun _ => Sum.inr (.deliverDecrypt none))
          (fun _ => p.1.1.replyBound) p
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))) :=
      ((hask (ComputableInPolyTime.const (Sum.inr (.deliverDecrypt none))) hRb1).map_with
        ((ComputableInPolyTime.const (encOut := encBits) (pkeRealNetPort.reply (.inr ()))).prod
          (hSt1.encoding_comp.comp (ComputableInPolyTime.fst E1 pkeIdealNetPort.reply)))).congr
        fun p _ _ _ => by simp only [ask, map_eq_pure_bind]; rfl
    have hSub2 : IsOraclePPTOn E1 Out (fun p =>
        let c := match p.2 with | .inr (.pending0 (some (.decrypt c))) => c | _ => []
        let m? := match decS.decode p.1.2.2 with
                  | some (_, sk) => E.decrypt p.1.1.secParam sk c | none => none
        do
          let _ ← ask (fun _ => Sum.inr (.deliverDecrypt m?))
            (fun _ => p.1.1.replyBound) p
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))) := by
      have hm? : ComputableInPolyTime
          (fun p : T × RoutedNetR PKEOutput PKEBackR =>
            let c := match p.2 with | .inr (.pending0 (some (.decrypt c))) => c | _ => []
            match decS.decode p.1.2.2 with
            | some (_, sk) => E.decrypt p.1.1.secParam sk c | none => none)
          E1 (encOption encBits) := by
        have hbody : ComputableInPolyTime
            (fun q : (T × RoutedNetR PKEOutput PKEBackR) × (List Bool × List Bool) =>
              E.decrypt q.1.1.1.secParam q.2.2
                (match q.1.2 with | .inr (.pending0 (some (.decrypt c))) => c | _ => []))
            (encPair E1 (encPair encBits encBits)) (encOption encBits) :=
          hE.decrypt.comp
            ((hSec1.comp (ComputableInPolyTime.fst _ _)).prod
              (((ComputableInPolyTime.snd encBits encBits).comp
                  (ComputableInPolyTime.snd _ _)).prod
                (hGetC.comp (ComputableInPolyTime.fst _ _))))
        exact (optionElimWithInput' hSt1 (.const none) hbody).congr_fn fun p => by
          cases h : decS.decode p.1.2.2 <;> simp [h]
      have hqdec : ComputableInPolyTime
          (fun p : T × RoutedNetR PKEOutput PKEBackR =>
            let c := match p.2 with | .inr (.pending0 (some (.decrypt c))) => c | _ => []
            let m? := match decS.decode p.1.2.2 with
                      | some (_, sk) => E.decrypt p.1.1.secParam sk c | none => none
            (Sum.inr (.deliverDecrypt m?) : RoutedNetQ 2 PKEInput PKEBackQ))
          E1 pkeIdealNetPort.query :=
        (ComputableInPolyTime.sumInr pkePartyPort.query pkeBackPort.query).comp
          ((equiv_poly_symm pkeBackQEquiv).comp
            ((ComputableInPolyTime.sumInr encUnit _).comp
              ((ComputableInPolyTime.sumInr encUnit _).comp
                ((ComputableInPolyTime.sumInr encBits _).comp
                  ((ComputableInPolyTime.sumInr encBits (encOption encBits)).comp hm?)))))
      exact ((hask hqdec hRb1).map_with
        ((ComputableInPolyTime.const (encOut := encBits) (pkeRealNetPort.reply (.inr ()))).prod
          (hSt1.encoding_comp.comp (ComputableInPolyTime.fst E1 pkeIdealNetPort.reply)))).congr
        fun p _ _ _ => by simp only [ask, map_eq_pure_bind]; rfl
    have hSub3 : IsOraclePPTOn E1 Out (fun p =>
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))) :=
      ((ComputableInPolyTime.const (encOut := encBits) (pkeRealNetPort.reply (.inr ()))).prod
        hSt1.encoding_comp).isOraclePPTOn (Operation := Unit)
    have hCont : IsOraclePPTOn E1 Out (fun p =>
        match p.2 with
        | .inr (.pending0 (some .keyGen)) => do
          let keys ← ProbOracleComp.sample (E.keyGen p.1.1.secParam)
          let _ ← ask (fun _ => Sum.inr (.deliverKeyGen keys.1))
            (fun _ => p.1.1.replyBound) p
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (some keys))
        | .inr (.pending0 (some .decryptRecorded)) => do
          let _ ← ask (fun _ => Sum.inr (.deliverDecrypt none))
            (fun _ => p.1.1.replyBound) p
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))
        | .inr (.pending0 (some (.decrypt c))) =>
          let m? := match decS.decode p.1.2.2 with
                    | some (_, sk) => E.decrypt p.1.1.secParam sk c | none => none
          do
            let _ ← ask (fun _ => Sum.inr (.deliverDecrypt m?))
              (fun _ => p.1.1.replyBound) p
            pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))
        | _ => pure (pkeRealNetPort.reply (.inr ()),
          pkeSimStateCodec.enc (decS.decode p.1.2.2))) := by
      let br : Fin 4 → (T × RoutedNetR PKEOutput PKEBackR) →
          WordOracleComp Unit (List Bool × List Bool)
        | 0 => fun p => do
          let keys ← ProbOracleComp.sample (E.keyGen p.1.1.secParam)
          let _ ← ask (fun _ => Sum.inr (.deliverKeyGen keys.1))
            (fun _ => p.1.1.replyBound) p
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (some keys))
        | 1 => fun p => do
          let _ ← ask (fun _ => Sum.inr (.deliverDecrypt none))
            (fun _ => p.1.1.replyBound) p
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))
        | 2 => fun p =>
          let c := match p.2 with | .inr (.pending0 (some (.decrypt c))) => c | _ => []
          let m? := match decS.decode p.1.2.2 with
                    | some (_, sk) => E.decrypt p.1.1.secParam sk c | none => none
          do
            let _ ← ask (fun _ => Sum.inr (.deliverDecrypt m?))
              (fun _ => p.1.1.replyBound) p
            pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))
        | 3 => fun p =>
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))
      have hCases : IsOraclePPTOn E1 Out (fun p => br (rTag p) p) := by
        refine IsOraclePPTOn.finite_cases hRTag ?_
        intro t; fin_cases t
        · exact hSub0
        · exact hSub1
        · exact hSub2
        · exact hSub3
      refine hCases.congr fun p _ _ _ => ?_
      rcases p with ⟨x, r⟩
      rcases r with _ | ((_ | (_ | c | _)) | _ | _) <;> rfl
    exact hAsk0.bind_with hCont
  have hBr2 : IsOraclePPTOn EIn Out (fun x => do
      let r ← ask (fun _ => Sum.inr .readPending1) (fun y => y.1.replyBound) x
      match r with
      | .inr (.pending1 (some (pk', m'))) => do
        let c ← ProbOracleComp.sample (E.encrypt x.1.secParam pk' m')
        let _ ← ask (fun _ => Sum.inr (.deliverEncrypt c)) (fun _ => x.1.replyBound) x
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))
      | _ => pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))) := by
    have hAsk1 := hask (ComputableInPolyTime.const (Sum.inr PKEBackQ.readPending1)) hRb
    let E1 := encPair EIn pkeIdealNetPort.reply
    have hSec1 := hSec.comp (ComputableInPolyTime.fst EIn pkeIdealNetPort.reply)
    have hRb1 := hRb.comp (ComputableInPolyTime.fst EIn pkeIdealNetPort.reply)
    have hSt1 := hSt.comp (ComputableInPolyTime.fst EIn pkeIdealNetPort.reply)
    have hGetP1 : ComputableInPolyTime
        (fun p : T × RoutedNetR PKEOutput PKEBackR =>
          match p.2 with | .inr (.pending1 o) => o | _ => none)
        E1 (encOption (encPair encBits encBits)) := by
      have hR := ComputableInPolyTime.sumElim
        (ComputableInPolyTime.id' (encIn := encOption (encPair encBits encBits)))
        (ComputableInPolyTime.const (encIn := encUnit) (none : Option (List Bool × List Bool)))
      let encP0 : PKEBackPending0 ↪ List Bool :=
        pkeBackPending0Equiv.toEmbedding.trans (encSum encUnit (encSum encBits encUnit))
      have hbr := (ComputableInPolyTime.sumElim
        (ComputableInPolyTime.const (encIn := encOption encP0)
          (none : Option (List Bool × List Bool))) hR).comp (equiv_poly_to pkeBackREquiv)
      exact ((ComputableInPolyTime.sumElim
        (ComputableInPolyTime.const (encIn := pkePartyPort.reply)
          (none : Option (List Bool × List Bool)))
        hbr).comp (ComputableInPolyTime.snd EIn pkeIdealNetPort.reply)).congr_fn fun p => by
        rcases p with ⟨_, r⟩; rcases r with _ | (_ | _ | _) <;> rfl
    have hHasP1 : ComputableInPolyTime
        (fun p : T × RoutedNetR PKEOutput PKEBackR =>
          decide ((match p.2 with | .inr (.pending1 o) => o | _ => none).isSome = true))
        E1 encBool :=
      hGetP1.optionIsSome.congr_fn fun _ => by simp
    have hP1Val := hGetP1.optionGetDWithInput
      (ComputableInPolyTime.const (encOut := encPair encBits encBits)
        (([], []) : List Bool × List Bool))
    have hThen : IsOraclePPTOn E1 Out (fun p => do
        let pm := (match p.2 with | .inr (.pending1 o) => o | _ => none).getD ([], [])
        let c ← ProbOracleComp.sample (E.encrypt p.1.1.secParam pm.1 pm.2)
        let _ ← ask (fun _ => Sum.inr (.deliverEncrypt c)) (fun _ => p.1.1.replyBound) p
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))) := by
      have henc : IsOraclePPTOn E1 encBits (fun p =>
          let pm := (match p.2 with | .inr (.pending1 o) => o | _ => none).getD ([], [])
          ProbOracleComp.sample (E.encrypt p.1.1.secParam pm.1 pm.2)) :=
        (hE.encrypt.preprocess (hSec1.prod hP1Val)).isOraclePPTOn (Operation := Unit)
      have hcont : IsOraclePPTOn (encPair E1 encBits) Out (fun q =>
          (fun _ => (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode q.1.1.2.2)))
            <$> ask (fun y => Sum.inr (.deliverEncrypt y.2))
              (fun y => y.1.1.1.replyBound) q) := by
        have hqenc : ComputableInPolyTime
            (fun q : (T × RoutedNetR PKEOutput PKEBackR) × List Bool =>
              (Sum.inr (.deliverEncrypt q.2) : RoutedNetQ 2 PKEInput PKEBackQ))
            (encPair E1 encBits) pkeIdealNetPort.query :=
          (ComputableInPolyTime.sumInr pkePartyPort.query pkeBackPort.query).comp
            ((equiv_poly_symm pkeBackQEquiv).comp
              ((ComputableInPolyTime.sumInr encUnit _).comp
                ((ComputableInPolyTime.sumInr encUnit _).comp
                  ((ComputableInPolyTime.sumInr encBits _).comp
                    ((ComputableInPolyTime.sumInl encBits (encOption encBits)).comp
                      (ComputableInPolyTime.snd E1 encBits))))))
        exact (hask hqenc (hRb1.comp (ComputableInPolyTime.fst E1 encBits))).map_with
          ((ComputableInPolyTime.const (encOut := encBits) (pkeRealNetPort.reply (.inr ()))).prod
            ((hSt1.encoding_comp.comp (ComputableInPolyTime.fst E1 encBits)).comp
              (ComputableInPolyTime.fst _ pkeIdealNetPort.reply)))
      exact (henc.bind_with hcont).congr fun p _ _ _ => by simp only [ask, map_eq_pure_bind]; rfl
    have hElse : IsOraclePPTOn E1 Out (fun p =>
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))) :=
      ((ComputableInPolyTime.const (encOut := encBits) (pkeRealNetPort.reply (.inr ()))).prod
        hSt1.encoding_comp).isOraclePPTOn (Operation := Unit)
    have hCont : IsOraclePPTOn E1 Out (fun p =>
        match p.2 with
        | .inr (.pending1 (some (pk', m'))) => do
          let c ← ProbOracleComp.sample (E.encrypt p.1.1.secParam pk' m')
          let _ ← ask (fun _ => Sum.inr (.deliverEncrypt c))
            (fun _ => p.1.1.replyBound) p
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode p.1.2.2))
        | _ => pure (pkeRealNetPort.reply (.inr ()),
          pkeSimStateCodec.enc (decS.decode p.1.2.2))) := by
      refine (IsOraclePPTOn.ite hHasP1 hThen hElse).congr fun p _ _ _ => ?_
      rcases p with ⟨x, r⟩
      rcases r with _ | (_ | (_ | ⟨pk', m'⟩) | _) <;> simp
    exact hAsk1.bind_with hCont
  let topBr : Fin 3 → T → WordOracleComp Unit (List Bool × List Bool)
    | 0 => fun x =>
      let q0 := match pkeRealNetPort.queryDecoder.decode x.2.1.2 with
                | .inl ix => Sum.inl ix | .inr _ => Sum.inr .readPending0
      (fun r => (pkeRealNetPort.reply (match r with | .inl o? => .inl o? | .inr _ => .inl none),
        pkeSimStateCodec.enc (decS.decode x.2.2))) <$> ask (fun _ => q0)
        (fun _ => x.1.replyBound) x
    | 1 => fun x => do
      let r ← ask (fun _ => Sum.inr .readPending0) (fun y => y.1.replyBound) x
      match r with
      | .inr (.pending0 (some .keyGen)) => do
        let keys ← ProbOracleComp.sample (E.keyGen x.1.secParam)
        let _ ← ask (fun _ => Sum.inr (.deliverKeyGen keys.1))
          (fun _ => x.1.replyBound) x
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (some keys))
      | .inr (.pending0 (some .decryptRecorded)) => do
        let _ ← ask (fun _ => Sum.inr (.deliverDecrypt none)) (fun _ => x.1.replyBound) x
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))
      | .inr (.pending0 (some (.decrypt c))) =>
        let m? := match decS.decode x.2.2 with
                  | some (_, sk) => E.decrypt x.1.secParam sk c | none => none
        do
          let _ ← ask (fun _ => Sum.inr (.deliverDecrypt m?)) (fun _ => x.1.replyBound) x
          pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))
      | _ => pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))
    | 2 => fun x => do
      let r ← ask (fun _ => Sum.inr .readPending1) (fun y => y.1.replyBound) x
      match r with
      | .inr (.pending1 (some (pk', m'))) => do
        let c ← ProbOracleComp.sample (E.encrypt x.1.secParam pk' m')
        let _ ← ask (fun _ => Sum.inr (.deliverEncrypt c)) (fun _ => x.1.replyBound) x
        pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))
      | _ => pure (pkeRealNetPort.reply (.inr ()), pkeSimStateCodec.enc (decS.decode x.2.2))
  have hHandle : IsOraclePPTOn EIn Out (fun x => topBr (topTag x) x) := by
    refine IsOraclePPTOn.finite_cases hTopTag ?_
    intro t; fin_cases t
    · exact hBr0
    · exact hBr1
    · exact hBr2
  refine hHandle.congr fun x State oracle t => ?_
  rcases x with ⟨p, ⟨⟨⟩, req⟩, st⟩
  have hAsk (q : RoutedNetQ 2 PKEInput PKEBackQ) (s : State) :
      ProbOracleComp.runWith oracle
          (ask (fun _ => q) (fun _ => p.replyBound) (p, ((), req), st)) s =
        ProbOracleComp.runWith oracle
          ((WordInterface.net pkeIdealNetPort).lowerQuery p.replyBound q) s := rfl
  dsimp only [wordHandle, WordInterface.net] at hAsk ⊢
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_simulate, topTag, topBr, pkeSim, StateT.run, queryNet]
  generalize hq : pkeRealNetPort.queryDecoder.decode req = q
  rcases q with ⟨i, x⟩ | (_ | _)
  · simp only [hq, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, PMF.map_bind]
    rw [hAsk, PMF.map]
    refine congrArg (PMF.bind _) (funext fun ⟨r, t'⟩ => ?_)
    cases r <;>
      (simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Function.comp_def, Prod.map_apply,
        id_eq]; rfl)
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    rw [hAsk]
    refine congrArg (PMF.bind _) (funext fun ⟨r, t'⟩ => ?_)
    cases r with
    | inl _ =>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq]; rfl
    | inr br => cases br with
      | pending0 p0 => cases p0 with
        | none =>
          simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq]; rfl
        | some x0 => cases x0 with
          | keyGen =>
            simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind,
              PMF.pure_map, Prod.map_apply, id_eq]
            rfl
          | decryptRecorded =>
            simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
            rfl
          | decrypt c =>
            simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
            rfl
      | pending1 _ | ack =>
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq]; rfl
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    rw [hAsk]
    refine congrArg (PMF.bind _) (funext fun ⟨r, t'⟩ => ?_)
    cases r with
    | inl _ =>
      simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq]; rfl
    | inr br => cases br with
      | pending1 p1 => cases p1 with
        | none =>
          simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq]; rfl
        | some pm =>
          rcases pm with ⟨pk', m'⟩
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind,
            PMF.pure_map, Prod.map_apply, id_eq]
          rfl
      | pending0 _ | ack =>
        simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map_apply, id_eq]; rfl

/-- Explicit strict-PPT certificate for `pkeSim E` from `WordInterface.net pkeIdealNetPort` to
`WordInterface.net pkeRealNetPort`. -/
noncomputable def pkeSimCertificate {E : WordPKEScheme} (hE : E.IsPPT) :
    PPTCertificate (pkeSim E) (WordInterface.net pkeIdealNetPort)
      (WordInterface.net pkeRealNetPort) where
  codec := fun _ _ => pkeSimStateCodec
  init := (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
    (pkeSimStateCodec.enc none)).isPPTOn
  handle := pkeSim_wordHandle_isOraclePPTOn hE
  normalize := (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime
    |>.encoding_comp.comp (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  growth p _ := hE.keyGen.length_le.choose *
    (p.secParam + 1) ^ hE.keyGen.length_le.choose_spec.choose + 1
  growth_poly := by
    have hSecLen : ∀ x : PPTParam 2 × List Bool,
        x.1.secParam ≤ (encPair (encPPTParam 2) encBits x).length := fun ⟨p, _⟩ => by
      simp only [length_encPair, encPPTParam_apply, encPPTParamFields, encUnary_apply,
        List.length_replicate, encBits_apply]
      omega
    refine polyBounded_of_le
      (g := fun n => hE.keyGen.length_le.choose *
        (n + 1) ^ hE.keyGen.length_le.choose_spec.choose + 1) (by fun_prop) fun x => ?_
    have := hSecLen x
    gcongr
  preserve := by
    intro p req s r hr
    simp only [wordHandle] at hr
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    have hdec : (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode
        (encOption (encPair encBits encBits) s) = s :=
      (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode_enc s
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort)
      p.replyBound (((pkeSim E p.secParam p.corrupted).handle
        (pkeRealNetPort.queryDecoder.decode req.2)).run
          ((Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode
            (encOption (encPair encBits encBits) s)))) at hy
    rw [hdec] at hy
    have hbd := pkeSim_boundedState hE.keyGen.length_le.choose_spec.choose_spec p
      (pkeRealNetPort.queryDecoder.decode req.2) s y hy
    change (pkeSimStateCodec.enc y.2).length ≤ _
    omega

/-- The canonical simulator `pkeSim E` is strict PPT whenever `E.IsPPT`. -/
theorem pkeSim_isPPT {E : WordPKEScheme} (hE : E.IsPPT) :
    (pkeSim E).IsPPT pkeIdealNetPort pkeRealNetPort :=
  ⟨pkeSimCertificate hE⟩

/-- Composing any strict-PPT adversary `A` with `pkeSim E` produces a strict-PPT ideal-world
simulator `compSim (pkeSim E) A` without requiring any extra state-growth assumption on `A`. -/
theorem compSim_pkeSim_isPPT {Q R : Type} {control : WordPort Q R}
    {E : WordPKEScheme} (hE : E.IsPPT)
    {A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R}
    (hA : A.IsPPT pkeRealNetPort control) :
    (compSim (pkeSim E) A).IsPPT pkeIdealNetPort control := by
  obtain ⟨a⟩ := hA
  obtain ⟨cK, dK, hK⟩ := hE.keyGen.length_le
  let B (p : PPTParam 2) : ℕ := cK * (p.secParam + 1) ^ dK + 1
  have hB : PolyBounded (fun p => (encPPTParam 2 p).length) B := by
    have hSec : ∀ p : PPTParam 2, p.secParam ≤ (encPPTParam 2 p).length := fun p => by
      simp only [encPPTParam_apply, encPPTParamFields, length_encPair, encUnary_apply,
        List.length_replicate]
      omega
    refine polyBounded_of_le (g := fun n => cK * (n + 1) ^ dK + 1) (by fun_prop) fun p => ?_
    have := hSec p
    dsimp only [B]
    gcongr
  refine a.isPPT_comp_of_replyBounded_boundedState (pkeSimCertificate hE) (pkeSim_isReplyBounded E)
    B hB fun p q s y hy => ?_
  exact pkeSim_boundedState hK p q s y hy

end Cslib.Crypto.Protocols.UC
