/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Defs
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT and Reply-Bounded Certificates for the UC PKE Simulator

This module certifies uniform strict polynomial time for `pkeSim E`—the canonical black-box
simulator for `fpke`, the `cslib-frontier` single-session, pull-port variant of plain
$\mathcal{F}_{\mathrm{pke}}$ (see `CslibFrontier.Crypto.Protocols.UC.Functionality.PKE` for the
observable differences from Canetti–Herzog, Appendix B.2, Figure 14: first-write-wins ciphertext
collisions, recording only honest-owner encryptions matching the current registered key, and
per-request backdoor delivery where `pkeSim E` answers unrecorded decryption misses with its saved
secret key)—together with global reply-boundedness for `pkeSim E` only and a strict-PPT lift to
`compSim (pkeSim E) A` for every strict-PPT adversary `A`.

Each activation of `pkeSim E` leaves its typed state `Option (List Bool × List Bool)` unchanged or
replaces it with a newly sampled key pair from `E.keyGen κ`. Hence arbitrary (possibly unreachable)
states preserve `max(old_len, keyGen_cap(κ))`, while all *reachable* states starting from initial
`none` satisfy a `κ`-only polynomial length cap independent of the activation count. Combining
`pkeSimCertificate` with `pkeSim_isReplyBounded` via
`PPTCertificate.isPPT_comp_of_replyBounded_boundedState` yields `(compSim (pkeSim E) A).IsPPT`
with no extra state-growth assumption on `A`. Note that `pkeSim_isReplyBounded` holds for any
`WordPKEScheme` (without `E.IsPPT`) and bounds exported replies of `pkeSim E` only—it does not
bound arbitrary traffic on `fpke`, and `compSim_pkeSim_isPPT` proves strict PPT (not a global reply
bound) for `compSim (pkeSim E) A`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.pkeSimCertificate`: explicit `PPTCertificate` for `pkeSim E` from
  `WordInterface.net pkeIdealNetPort` to `WordInterface.net pkeRealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.pkeSim_isReplyBounded`: `pkeSim E` is globally reply-bounded across
  `pkeIdealNetPort` and `pkeRealNetPort` (for `pkeSim E` only, without `E.IsPPT`).
* `Cslib.Crypto.Protocols.UC.pkeSim_isPPT`: `pkeSim E` is strict PPT whenever `E.IsPPT`.
* `Cslib.Crypto.Protocols.UC.compSim_pkeSim_isPPT`: `compSim (pkeSim E) A` is strict PPT for
  every strict-PPT adversary `A` whenever `E.IsPPT`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74), for the UC
  framework and delayed-output conventions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14), for the plain
  $\mathcal{F}_{\mathrm{pke}}$ comparison.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Private encoding and support helpers -/

private abbrev pkeSimStateCodec : WordCodec (Option (List Bool × List Bool)) :=
  ⟨encSilentOption (encProd encBits encBits),
    (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode,
    (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode_enc⟩

private theorem polyBounded_of_le {α : Type*} {size u : α → ℕ} {g : ℕ → ℕ}
    (hg : Cslib.PolynomiallyBounded g) (hle : ∀ x, u x ≤ g (size x)) :
    PolyBounded size u :=
  (PolyBounded.of_polynomiallyBounded_comp hg PolyBounded.self).mono hle

/-- The cap `c * (κ + 1) ^ d + 1` on encoded key pairs is polynomially bounded in every size that
dominates the length of the encoded parameter. -/
private theorem polyBounded_keyGenCap {α : Type*} {size : α → ℕ} (param : α → PPTParam 2)
    (hsize : ∀ x, (encPPTParam 2 (param x)).length ≤ size x) (c d : ℕ) :
    PolyBounded size (fun x => c * ((param x).secParam + 1) ^ d + 1) := by
  refine polyBounded_of_le (g := fun n => c * (n + 1) ^ d + 1) (by fun_prop) fun x => ?_
  have hsec : (param x).secParam ≤ (encPPTParam 2 (param x)).length := by
    simp only [encPPTParam_apply, encPPTParamFields, length_encProd, encUnary_apply,
      List.length_replicate]
    omega
  have := hsec.trans (hsize x)
  gcongr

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
      (encProd encBits encBits keys).length ≤ cK * ((encUnary κ).length + 1) ^ dK)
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
    have hklen : (encProd encBits encBits keys).length ≤ cK * (p.secParam + 1) ^ dK := by
      simpa [encUnary_apply, List.length_replicate] using hK p.secParam keys hkeys
    exact le_trans (by simp only [encSilentOption_some, List.length_cons]; omega)
      (le_max_left _ _)

/-! ### Reply-boundedness of `pkeSim` -/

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
      simp only [encPPTParam_apply, encPPTParamFields, length_encProd, encUnary_apply,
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
      encSum_inl, encSilentOption_none, List.length_cons, List.length_nil, bound]
    omega
  · rw [hEq]
    simp only [WordInterface.net, pkeRealNetPort, WordPort.sum, pkeNetPort, encSum_inr,
      encUnit_apply, List.length_cons, List.length_nil, bound]
    omega

/-! ### Strict-PPT activation certificate for `pkeSim` -/

private abbrev pkeSimDecS : Decoder (encSilentOption (encProd encBits encBits)) :=
  Decoder.option (Decoder.pair Decoder.bits Decoder.bits)

private noncomputable abbrev encPKESimCtx :
    (PPTParam 2 × Option (List Bool × List Bool)) ↪ List Bool :=
  encProd (encPPTParam 2) (encSilentOption (encProd encBits encBits))

private abbrev encPKEOut :
    (RoutedNetR PKEOutput Unit × Option (List Bool × List Bool)) ↪ List Bool :=
  encProd pkeRealNetPort.reply (encSilentOption (encProd encBits encBits))

private abbrev pkeStep (E : WordPKEScheme) (x : PPTParam 2 × Option (List Bool × List Bool))
    (q : RoutedNetQ 2 PKEInput PKENetQ) :
    WordOracleComp Unit (RoutedNetR PKEOutput Unit × Option (List Bool × List Bool)) :=
  ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) x.1.replyBound
    (((pkeSim E x.1.secParam x.1.corrupted).handle q).run x.2)

private theorem pke_oppt_stay {α : Type} {ea : α ↪ List Bool}
    (s : α → Option (List Bool × List Bool))
    (hs : ComputableInPolyTime s ea (encSilentOption (encProd encBits encBits)))
    (lim : α → ℕ) :
    IsOraclePPTOn ea encPKEOut fun x =>
      ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) (lim x)
        (pure ((.inr () : RoutedNetR PKEOutput Unit), s x)) :=
  pkeIdealNetPort.lowerWith_pure (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)

private theorem pkeSim_inl_isOraclePPTOn (E : WordPKEScheme) :
    IsOraclePPTOn (encProd encPKESimCtx pkePartyPort.query) encPKEOut
      fun x => pkeStep E x.1 (.inl x.2) := by
  refine (pkeIdealNetPort.lowerWith_bind
    (WordPort.isOraclePPTOn_netCall pkeIdealNetPort
      (ComputableInPolyTime.sumInl _ _ |>.comp (ComputableInPolyTime.snd _ _))
      (by realize_ppt))
    ((pkeIdealNetPort.lowerWith_pure
      (lim := fun z : ((PPTParam 2 × Option (List Bool × List Bool)) × (Fin 2 × PKEInput)) ×
          RoutedNetR PKEOutput PKEBackR => z.1.1.1.replyBound)
      (f := fun z : ((PPTParam 2 × Option (List Bool × List Bool)) × (Fin 2 × PKEInput)) ×
          RoutedNetR PKEOutput PKEBackR =>
        (match z.2 with | .inl o? => (.inl o? : RoutedNetR PKEOutput Unit) | .inr _ => .inl none,
          z.1.1.2))
      (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)).of_eq
      fun z => by cases z.2 <;> rfl)).of_eq fun _ => rfl

private noncomputable def pkeDeliver0Back (E : WordPKEScheme)
    (c : (PPTParam 2 × Option (List Bool × List Bool)) × PKEBackR) (p : PKEBackPending0) :
    WordOracleComp (WordInterface.net pkeIdealNetPort).Channel
      (RoutedNetR PKEOutput Unit × Option (List Bool × List Bool)) :=
  ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) c.1.1.replyBound (do
    match p with
    | .keyGen =>
      let keys ← ProbOracleComp.sample (E.keyGen c.1.1.secParam)
      let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
        (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverKeyGen keys.1))
      pure ((.inr () : RoutedNetR PKEOutput Unit), some keys)
    | .decrypt ciph =>
      let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
        (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverDecrypt
          (match c.1.2 with
            | some (_, sk) => E.decrypt c.1.1.secParam sk ciph
            | none => none)))
      pure ((.inr () : RoutedNetR PKEOutput Unit), c.1.2)
    | .decryptRecorded =>
      let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
        (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverDecrypt none))
      pure ((.inr () : RoutedNetR PKEOutput Unit), c.1.2))

private theorem pkeSim_deliver0_req_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn (encProd (encProd encPKESimCtx pkeBackPort.reply) encPKEBackPending0) encPKEOut
      fun z => pkeDeliver0Back E z.1 z.2 := by
  have hk := hE.keyGen
  have hd := hE.decrypt
  let Ectx := encProd encPKESimCtx pkeBackPort.reply
  have hKey : IsOraclePPTOn (encProd Ectx encUnit) encPKEOut fun z =>
      ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) z.1.1.1.replyBound (do
        let keys ← ProbOracleComp.sample (E.keyGen z.1.1.1.secParam)
        let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverKeyGen keys.1))
        pure ((.inr () : RoutedNetR PKEOutput Unit), some keys)) :=
    pkeIdealNetPort.lowerWith_bind (pkeIdealNetPort.lowerWith_sample (by realize_ppt))
      (pkeIdealNetPort.lowerWith_queryPure (by realize_ppt)
        (by unfold pkeIdealNetPort WordPort.sum pkeBackPort WordPort.ofDecoder; realize_ppt)
        (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt))
  have hDec : IsOraclePPTOn (encProd Ectx encBits) encPKEOut fun z =>
      ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) z.1.1.1.replyBound
        (queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverDecrypt
            (match z.1.1.2 with
              | some (_, sk) => E.decrypt z.1.1.1.secParam sk z.2
              | none => none))) >>= fun _ =>
          pure ((.inr () : RoutedNetR PKEOutput Unit), z.1.1.2)) :=
    pkeIdealNetPort.lowerWith_queryPure (by realize_ppt)
      (by unfold pkeIdealNetPort WordPort.sum pkeBackPort WordPort.ofDecoder; realize_ppt)
      (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)
  have hRec : IsOraclePPTOn (encProd Ectx encUnit) encPKEOut fun z =>
      ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) z.1.1.1.replyBound
        (queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
          (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverDecrypt none)) >>= fun _ =>
          pure ((.inr () : RoutedNetR PKEOutput Unit), z.1.1.2)) :=
    pkeIdealNetPort.lowerWith_queryPure (by realize_ppt)
      (by unfold pkeIdealNetPort WordPort.sum pkeBackPort WordPort.ofDecoder; realize_ppt)
      (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt)
  have hP0 : ComputableInPolyTime pkeBackPending0Equiv encPKEBackPending0
      (encSum encUnit (encSum encBits encUnit)) := ComputableInPolyTime.of_eq fun _ => rfl
  have hArg0 : ComputableInPolyTime
      (fun z : ((PPTParam 2 × Option (List Bool × List Bool)) × PKEBackR) × PKEBackPending0 =>
        (z.1, pkeBackPending0Equiv z.2))
      (encProd Ectx encPKEBackPending0)
      (encProd Ectx (encSum encUnit (encSum encBits encUnit))) := by realize_ppt
  exact ((IsOraclePPTOn.sumElimSnd hKey (IsOraclePPTOn.sumElimSnd hDec hRec)).preprocess
    hArg0).of_eq fun ⟨_, v⟩ => by cases v <;> rfl

private theorem pkeSim_deliver0_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn encPKESimCtx encPKEOut
      fun x => pkeStep E x (.inr .deliver0) := by
  let Ectx := encProd encPKESimCtx pkeBackPort.reply
  have hOpt := IsOraclePPTOn.optionElim
    (input := Ectx) (payload := encPKEBackPending0)
    (opt := fun z : (PPTParam 2 × Option (List Bool × List Bool)) × PKEBackR =>
      match pkeBackREquiv z.2 with | .inl opt => opt | .inr _ => none)
    (onSome := pkeDeliver0Back E)
    (by
      have hBR : ComputableInPolyTime pkeBackREquiv pkeBackPort.reply
          (encSum (encSilentOption encPKEBackPending0)
            (encSum (encSilentOption (encProd encBits encBits)) encUnit)) :=
        ComputableInPolyTime.of_eq fun _ => rfl
      realize_ppt)
    (pke_oppt_stay (fun z => z.1.2) (by realize_ppt) (fun z => z.1.1.replyBound))
    (pkeSim_deliver0_req_isOraclePPTOn hE)
  refine ((WordPort.isOraclePPTOn_netCall pkeIdealNetPort
    (q := fun _ : PPTParam 2 × Option (List Bool × List Bool) => .inr .readPending0)
    (limit := fun z : PPTParam 2 × Option (List Bool × List Bool) => z.1.replyBound)
    (ComputableInPolyTime.const _) (by realize_ppt)).bind_with
    (second := fun z r => Sum.elim
      (fun _ => ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) z.1.replyBound
        (pure ((.inr () : RoutedNetR PKEOutput Unit), z.2)))
      (fun br => (match pkeBackREquiv br with | .inl opt => opt | .inr _ => none).elim
        (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) z.1.replyBound
          (pure ((.inr () : RoutedNetR PKEOutput Unit), z.2)))
        (pkeDeliver0Back E (z, br))) r)
    (IsOraclePPTOn.sumElimSnd (ea := encPKESimCtx)
      (pke_oppt_stay
        (fun z : (PPTParam 2 × Option (List Bool × List Bool)) × Option PKEOutput => z.1.2)
        (by realize_ppt) (fun z => z.1.1.replyBound))
      hOpt)).of_eq fun _ => ?_
  dsimp only [pkeStep, pkeSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  refine bind_congr fun r => ?_
  rcases r with _ | ((_ | (_ | c | _)) | _ | _) <;>
    simp only [ProbOracleComp.simulate_pure] <;> rfl

private noncomputable def pkeDeliver1Back (E : WordPKEScheme)
    (c : (PPTParam 2 × Option (List Bool × List Bool)) × PKEBackR) (msg : List Bool × List Bool) :
    WordOracleComp (WordInterface.net pkeIdealNetPort).Channel
      (RoutedNetR PKEOutput Unit × Option (List Bool × List Bool)) :=
  ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) c.1.1.replyBound (do
    let c_1 ← ProbOracleComp.sample (E.encrypt c.1.1.secParam msg.1 msg.2)
    let _ ← queryNet (NetQ := RoutedNetQ 2 PKEInput PKEBackQ)
      (NetR := RoutedNetR PKEOutput PKEBackR) (.inr (.deliverEncrypt c_1))
    pure ((.inr () : RoutedNetR PKEOutput Unit), c.1.2))

private theorem pkeSim_deliver1_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn encPKESimCtx encPKEOut
      fun x => pkeStep E x (.inr .deliver1) := by
  have he := hE.encrypt
  have hEnc : IsOraclePPTOn (encProd (encProd encPKESimCtx pkeBackPort.reply)
      (encProd encBits encBits)) encPKEOut fun z => pkeDeliver1Back E z.1 z.2 :=
    pkeIdealNetPort.lowerWith_bind (pkeIdealNetPort.lowerWith_sample (by realize_ppt))
      (pkeIdealNetPort.lowerWith_queryPure (by realize_ppt)
        (by unfold pkeIdealNetPort WordPort.sum pkeBackPort WordPort.ofDecoder; realize_ppt)
        (by unfold encPKEOut pkeRealNetPort WordPort.sum; realize_ppt))
  have hOpt := IsOraclePPTOn.optionElim
    (input := encProd encPKESimCtx pkeBackPort.reply) (payload := encProd encBits encBits)
    (opt := fun z : (PPTParam 2 × Option (List Bool × List Bool)) × PKEBackR =>
      match pkeBackREquiv z.2 with | .inr (.inl opt) => opt | _ => none)
    (onSome := pkeDeliver1Back E)
    (by
      have hBR : ComputableInPolyTime pkeBackREquiv pkeBackPort.reply
          (encSum (encSilentOption encPKEBackPending0)
            (encSum (encSilentOption (encProd encBits encBits)) encUnit)) :=
        ComputableInPolyTime.of_eq fun _ => rfl
      realize_ppt)
    (pke_oppt_stay (fun z => z.1.2) (by realize_ppt) (fun z => z.1.1.replyBound)) hEnc
  refine ((WordPort.isOraclePPTOn_netCall pkeIdealNetPort
    (q := fun _ : PPTParam 2 × Option (List Bool × List Bool) => .inr .readPending1)
    (limit := fun z : PPTParam 2 × Option (List Bool × List Bool) => z.1.replyBound)
    (ComputableInPolyTime.const _) (by realize_ppt)).bind_with
    (second := fun z r => Sum.elim
      (fun _ => ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) z.1.replyBound
        (pure ((.inr () : RoutedNetR PKEOutput Unit), z.2)))
      (fun br => (match pkeBackREquiv br with | .inr (.inl opt) => opt | _ => none).elim
        (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) z.1.replyBound
          (pure ((.inr () : RoutedNetR PKEOutput Unit), z.2)))
        (pkeDeliver1Back E (z, br))) r)
    (IsOraclePPTOn.sumElimSnd (ea := encPKESimCtx)
      (pke_oppt_stay
        (fun z : (PPTParam 2 × Option (List Bool × List Bool)) × Option PKEOutput => z.1.2)
        (by realize_ppt) (fun z => z.1.1.replyBound))
      hOpt)).of_eq fun _ => ?_
  dsimp only [pkeStep, pkeSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  refine bind_congr fun r => ?_
  rcases r with _ | (_ | (_ | ⟨pk', m'⟩) | _) <;>
    simp only [ProbOracleComp.simulate_pure] <;> rfl

/-- The word activation of `pkeSim E` under `pkeSimStateCodec` is strict oracle polynomial time:
it decodes the parameter, the request word and the state word of the call and runs the lowered
simulator handler. -/
private theorem pkeSim_wordHandle_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (pkeSim E) (WordInterface.net pkeIdealNetPort)
        (WordInterface.net pkeRealNetPort) (fun _ _ => pkeSimStateCodec) x.1 x.2.1 x.2.2) := by
  have hNet : IsOraclePPTOn (encProd encPKESimCtx pkeNetPort.query) encPKEOut
      fun z => pkeStep E z.1 (.inr z.2) :=
    (IsOraclePPTOn.cond
      ((ComputableInPolyTime.of_eq (fun _ => rfl) :
        ComputableInPolyTime pkeNetQEquiv pkeNetPort.query encBool).comp
        (ComputableInPolyTime.snd encPKESimCtx pkeNetPort.query))
      ((pkeSim_deliver1_isOraclePPTOn hE).preprocess (ComputableInPolyTime.fst _ _))
      ((pkeSim_deliver0_isOraclePPTOn hE).preprocess (ComputableInPolyTime.fst _ _))).of_eq
      fun ⟨_, q⟩ => by dsimp only [Function.comp_apply]; cases q <;> rfl
  have hQ : IsOraclePPTOn (encProd encPKESimCtx pkeRealNetPort.query) encPKEOut
      fun z => pkeStep E z.1 z.2 :=
    (IsOraclePPTOn.sumElimSnd (ea := encPKESimCtx) (pkeSim_inl_isOraclePPTOn E) hNet).of_eq
      fun ⟨_, q⟩ => by cases q <;> rfl
  have hdec := pkeSimDecS.computableInPolyTime
  have hq := pkeRealNetPort.queryDecoder.computableInPolyTime
  have harg : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        ((x.1, pkeSimDecS.decode x.2.2), pkeRealNetPort.queryDecoder.decode x.2.1.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encPKESimCtx pkeRealNetPort.query) := by
    realize_ppt
  exact ((hQ.preprocess harg).map
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod
      (ComputableInPolyTime.snd _ _).encoding_comp)).congr fun _ _ _ _ => rfl

/-! ### The strict-PPT certificate -/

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
  growth_poly := polyBounded_keyGenCap Prod.fst (fun ⟨p, w⟩ => by
    simp only [length_encProd]
    omega) _ _
  preserve := by
    intro p req s r hr
    simp only [wordHandle] at hr
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    have hdec : (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode
        (encSilentOption (encProd encBits encBits) s) = s :=
      (Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode_enc s
    change y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort)
      p.replyBound (((pkeSim E p.secParam p.corrupted).handle
        (pkeRealNetPort.queryDecoder.decode req.2)).run
          ((Decoder.option (Decoder.pair Decoder.bits Decoder.bits)).decode
            (encSilentOption (encProd encBits encBits) s)))) at hy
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
  have hB : PolyBounded (fun p => (encPPTParam 2 p).length) B :=
    polyBounded_keyGenCap id (fun _ => le_rfl) cK dK
  refine a.isPPT_comp_of_replyBounded_boundedState (pkeSimCertificate hE) (pkeSim_isReplyBounded E)
    B hB fun p q s y hy => ?_
  exact pkeSim_boundedState hK p q s y hy

end Cslib.Crypto.Protocols.UC
