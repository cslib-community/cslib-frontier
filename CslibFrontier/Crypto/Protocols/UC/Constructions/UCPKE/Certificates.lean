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

private abbrev PKEIdealQ : Type := RoutedNetQ 2 PKEInput PKEBackQ
private abbrev PKEIdealR : Type := RoutedNetR PKEOutput PKEBackR
private abbrev PKERealQ : Type := RoutedNetQ 2 PKEInput PKENetQ
private abbrev PKERealR : Type := RoutedNetR PKEOutput Unit
private abbrev PKESimState : Type := Option (List Bool × List Bool)

/-- The encoding of `PKEBackPending0` inside `pkeBackPort.reply`. -/
private abbrev encPending0 : PKEBackPending0 ↪ List Bool :=
  pkeBackPending0Equiv.toEmbedding.trans (encSum encUnit (encSum encBits encUnit))

private theorem computable_pkeNetQEquiv :
    ComputableInPolyTime (pkeNetQEquiv : PKENetQ → Bool) pkeNetPort.query encBool :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computable_pkeBackPending0Equiv :
    ComputableInPolyTime (pkeBackPending0Equiv : PKEBackPending0 → _) encPending0
      (encSum encUnit (encSum encBits encUnit)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computable_pkeBackREquiv :
    ComputableInPolyTime (pkeBackREquiv : PKEBackR → _) pkeBackPort.reply
      (encSum (encSilentOption encPending0)
        (encSum (encSilentOption (encProd encBits encBits)) encUnit)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computable_pkeBackQEquiv_symm :
    ComputableInPolyTime (pkeBackQEquiv.symm : _ → PKEBackQ)
      (encSum encUnit (encSum encUnit (encSum encBits (encSum encBits (encSilentOption encBits)))))
      pkeBackPort.query :=
  ComputableInPolyTime.of_eq fun a => by simp [pkeBackPort]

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

/-! ### The activation of `pkeSim` at the word level -/

/-- One call to the network port of `fpke`, lowered to words with the reply cut at `limit`
bits. -/
private abbrev pkeSimCall (limit : ℕ) (q : PKEIdealQ) : WordOracleComp Unit PKEIdealR :=
  (WordInterface.net pkeIdealNetPort).lowerQuery limit q

/-- The reply of `pkeSim` to an input of a corrupted party, from the reply of `fpke`. -/
private def pkeSimPartyReply : PKEIdealR → PKERealR
  | .inl out => .inl out
  | .inr _ => .inl none

/-- The query that `pkeSim` sends on an input of a corrupted party; the value on a scheduling
query is not used. -/
private def pkeSimForward : PKERealQ → PKEIdealQ :=
  Sum.elim Sum.inl fun _ => Sum.inr PKEBackQ.readPending0

/-- The kind of an activation of `pkeSim`: an input of a corrupted party, or one of the two
scheduling queries, `false` for `deliver0` and `true` for `deliver1`. -/
private def pkeSimTag : PKERealQ → Unit ⊕ Bool :=
  Sum.elim (fun _ => Sum.inl ()) fun t => Sum.inr (pkeNetQEquiv t)

/-- The pending request of the decryptor that `fpke` reports, if the reply is such a report. -/
private def pending0Report : PKEIdealR → Option PKEBackPending0
  | .inr (.pending0 request) => request
  | _ => none

/-- The pending encryption request that `fpke` reports, if the reply is such a report. -/
private def pending1Report : PKEIdealR → Option (List Bool × List Bool)
  | .inr (.pending1 request) => request
  | _ => none

/-- Whether the reply of `fpke` reports a pending key generation. -/
private def keyGenPending : PKEIdealR → Bool
  | .inr (.pending0 (some .keyGen)) => true
  | _ => false

/-- The ciphertext of the pending decryption request in a reply of `fpke`, if `fpke` has no
record of that ciphertext. -/
private def pendingCipher : PKEIdealR → Option (List Bool)
  | .inr (.pending0 (some (.decrypt c))) => some c
  | _ => none

/-- The public key and the message of the pending encryption request in a reply of `fpke`,
defaulting to empty words. -/
private def pendingPair (r : PKEIdealR) : List Bool × List Bool :=
  (pending1Report r).getD ([], [])

/-- The plaintext that `pkeSim E` in the state `s` delivers for the pending decryption request in
the reply `r` of `fpke`: the decryption under its saved secret key of a ciphertext that `fpke` has
no record of, and `none` in every other case. -/
private def decryptAnswer (E : WordPKEScheme) (κ : ℕ) (s : PKESimState) (r : PKEIdealR) :
    Option (List Bool) :=
  (pendingCipher r).elim none fun c => s.elim none fun keys => E.decrypt κ keys.2 c

/-- The key generation of `pkeSim E` at the word level: it samples a key pair, delivers the
public key and returns the pair as the new state. -/
private def pkeSimKeyGen (E : WordPKEScheme) (κ limit : ℕ) : WordOracleComp Unit PKESimState := do
  let keys ← ProbOracleComp.sample (E.keyGen κ)
  (fun _ => some keys) <$> pkeSimCall limit (Sum.inr (.deliverKeyGen keys.1))

/-- The scheduling activation `deliver0` of `pkeSim E` in the state `s` at the word level, with
replies cut at `limit` bits: it serves the pending request of the decryptor and returns the new
state. -/
private def pkeSimDeliver0 (E : WordPKEScheme) (κ limit : ℕ) (s : PKESimState) :
    WordOracleComp Unit PKESimState := do
  let r ← pkeSimCall limit (Sum.inr .readPending0)
  if keyGenPending r then pkeSimKeyGen E κ limit
  else if (pending0Report r).isSome then
    (fun _ => s) <$> pkeSimCall limit (Sum.inr (.deliverDecrypt (decryptAnswer E κ s r)))
  else pure s

/-- The scheduling activation `deliver1` of `pkeSim E` at the word level, with replies cut at
`limit` bits: it serves the pending encryption request. -/
private def pkeSimDeliver1 (E : WordPKEScheme) (κ limit : ℕ) : WordOracleComp Unit Unit := do
  let r ← pkeSimCall limit (Sum.inr .readPending1)
  if (pending1Report r).isSome then do
    let c ← ProbOracleComp.sample (E.encrypt κ (pendingPair r).1 (pendingPair r).2)
    (fun _ => ()) <$> pkeSimCall limit (Sum.inr (.deliverEncrypt c))
  else pure ()

/-- The reply and the new state of an activation of `pkeSim E` in the state `s` at the word
level, with replies cut at `limit` bits. -/
private def pkeSimWord (E : WordPKEScheme) (κ limit : ℕ) (s : PKESimState) :
    PKERealQ → WordOracleComp Unit (PKERealR × PKESimState)
  | .inl ix => (fun r => (pkeSimPartyReply r, s)) <$> pkeSimCall limit (Sum.inl ix)
  | .inr .deliver0 => (fun s' => (Sum.inr (), s')) <$> pkeSimDeliver0 E κ limit s
  | .inr .deliver1 => (fun _ => (Sum.inr (), s)) <$> pkeSimDeliver1 E κ limit

/-- The reply word and the state word of an activation of `pkeSim`, from its reply and its new
state. -/
private def pkeSimOut (result : PKERealR × PKESimState) : List Bool × List Bool :=
  (pkeRealNetPort.reply result.1, pkeSimStateCodec.enc result.2)

/-- An activation of `pkeSim E`, lowered to words, is its word-level program. -/
private theorem lowerWith_pkeSim_handle (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (q : PKERealQ) (s : PKESimState) :
    ProbOracleComp.lowerWith (WordInterface.net pkeIdealNetPort) limit
        (((pkeSim E κ C).handle q).run s) =
      pkeSimWord E κ limit s q := by
  rcases q with ⟨i, x⟩ | (_ | _)
  · simp only [pkeSim, pkeSimWord, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, map_eq_bind_pure_comp,
      Function.comp_def]
    refine bind_congr fun r => ?_
    rcases r with _ | _ <;> rfl
  · -- With the state split, the simulator's `match` on the saved key pair reduces.
    obtain _ | ⟨pk, sk⟩ := s
    all_goals
      simp only [pkeSim, pkeSimWord, pkeSimDeliver0, pkeSimKeyGen, StateT.run,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
      refine bind_congr fun r => ?_
      rcases r with _ | ((_ | (_ | c | _)) | _ | _) <;>
        simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query, keyGenPending,
          pending0Report, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
          ↓reduceIte, bind_assoc, pure_bind] <;> rfl
  · simp only [pkeSim, pkeSimWord, pkeSimDeliver1, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_def]
    refine bind_congr fun r => ?_
    rcases r with _ | (_ | (_ | ⟨pk', m'⟩) | _) <;>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_query, pending1Report,
        Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, bind_assoc,
        pure_bind] <;> rfl

/-! ### Polynomial-time pieces -/

private theorem computable_pkeSimPartyReply :
    ComputableInPolyTime pkeSimPartyReply pkeIdealNetPort.reply pkeRealNetPort.reply :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.sumInl pkePartyPort.reply pkeNetPort.reply)
    (ComputableInPolyTime.const (encIn := pkeBackPort.reply)
      (Sum.inl (none : Option PKEOutput)))).of_enc_eq fun r => by rcases r with _ | _ <;> rfl

private theorem computable_pkeSimOut :
    ComputableInPolyTime pkeSimOut
      (encProd pkeRealNetPort.reply (encSilentOption (encProd encBits encBits)))
      (encProd encBits encBits) :=
  (ComputableInPolyTime.fst pkeRealNetPort.reply
      (encSilentOption (encProd encBits encBits))).encoding_comp.prod
    (ComputableInPolyTime.snd pkeRealNetPort.reply
      (encSilentOption (encProd encBits encBits))).encoding_comp

private theorem computable_pkeSimForward :
    ComputableInPolyTime pkeSimForward pkeRealNetPort.query pkeIdealNetPort.query :=
  ComputableInPolyTime.sumElim (ComputableInPolyTime.sumInl pkePartyPort.query pkeBackPort.query)
    (ComputableInPolyTime.const (encIn := pkeNetPort.query) (Sum.inr PKEBackQ.readPending0))

private theorem computable_pkeSimTag :
    ComputableInPolyTime pkeSimTag pkeRealNetPort.query (encSum encUnit encBool) :=
  ComputableInPolyTime.sumElim
    (ComputableInPolyTime.const (encIn := pkePartyPort.query) (Sum.inl ()))
    ((ComputableInPolyTime.sumInr encUnit encBool).comp computable_pkeNetQEquiv)

private theorem computable_pending0Report :
    ComputableInPolyTime pending0Report pkeIdealNetPort.reply (encSilentOption encPending0) :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.const (encIn := pkePartyPort.reply) (encOut :=
      encSilentOption encPending0)
      none)
    ((ComputableInPolyTime.sumElim ComputableInPolyTime.id' (ComputableInPolyTime.const none)).comp
      computable_pkeBackREquiv)).of_enc_eq fun r => by rcases r with _ | (_ | _ | _) <;> rfl

private theorem computable_pending1Report :
    ComputableInPolyTime pending1Report pkeIdealNetPort.reply
      (encSilentOption (encProd encBits encBits)) :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.const (encIn := pkePartyPort.reply)
      (encOut := encSilentOption (encProd encBits encBits)) none)
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none)
      (ComputableInPolyTime.sumElim ComputableInPolyTime.id'
        (ComputableInPolyTime.const none))).comp
      computable_pkeBackREquiv)).of_enc_eq fun r => by rcases r with _ | (_ | _ | _) <;> rfl

/-- A value read off the decryptor's pending request in a reply of `fpke` is computable in
polynomial time when it is so on the sum that codes the request; `default` is the value for a
reply that reports no request. -/
private theorem computable_ofPending0 {γ : Type} {encC : γ ↪ List Bool} (default : γ)
    {f : Unit ⊕ List Bool ⊕ Unit → γ}
    (hf : ComputableInPolyTime f (encSum encUnit (encSum encBits encUnit)) encC) :
    ComputableInPolyTime
      (fun r : PKEIdealR => (pending0Report r).elim default fun b => f (pkeBackPending0Equiv b))
      pkeIdealNetPort.reply encC :=
  ComputableInPolyTime.optionElimWithInput (body := fun _ b => f (pkeBackPending0Equiv b))
    computable_pending0Report (ComputableInPolyTime.const default)
    ((hf.comp computable_pkeBackPending0Equiv).comp (ComputableInPolyTime.snd _ _))

private theorem computable_keyGenPending :
    ComputableInPolyTime keyGenPending pkeIdealNetPort.reply encBool :=
  (computable_ofPending0 (encC := encBool) false (.sumElim (.const true) (.const false))).of_enc_eq
    fun r => by rcases r with _ | ((_ | (_ | _ | _)) | _ | _) <;> rfl

private theorem computable_pendingCipher :
    ComputableInPolyTime pendingCipher pkeIdealNetPort.reply (encSilentOption encBits) :=
  (computable_ofPending0 (encC := encSilentOption encBits) none
    (.sumElim (.const none) (.sumElim (.optionSome encBits) (.const none)))).of_enc_eq
    fun r => by rcases r with _ | ((_ | (_ | _ | _)) | _ | _) <;> rfl

private theorem computable_deliverKeyGen :
    ComputableInPolyTime (fun pk : List Bool => (Sum.inr (PKEBackQ.deliverKeyGen pk) : PKEIdealQ))
      encBits pkeIdealNetPort.query :=
  (ComputableInPolyTime.sumInr pkePartyPort.query pkeBackPort.query).comp
    (computable_pkeBackQEquiv_symm.comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        (ComputableInPolyTime.sumInl _ _))))

private theorem computable_deliverEncrypt :
    ComputableInPolyTime (fun c : List Bool => (Sum.inr (PKEBackQ.deliverEncrypt c) : PKEIdealQ))
      encBits pkeIdealNetPort.query :=
  (ComputableInPolyTime.sumInr pkePartyPort.query pkeBackPort.query).comp
    (computable_pkeBackQEquiv_symm.comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInl _ _)))))

private theorem computable_deliverDecrypt :
    ComputableInPolyTime
      (fun m : Option (List Bool) => (Sum.inr (PKEBackQ.deliverDecrypt m) : PKEIdealQ))
      (encSilentOption encBits) pkeIdealNetPort.query :=
  (ComputableInPolyTime.sumInr pkePartyPort.query pkeBackPort.query).comp
    (computable_pkeBackQEquiv_symm.comp
      ((ComputableInPolyTime.sumInr _ _).comp ((ComputableInPolyTime.sumInr _ _).comp
        ((ComputableInPolyTime.sumInr _ _).comp (ComputableInPolyTime.sumInr _ _)))))

/-- The plaintext that `pkeSim E` delivers is computed in polynomial time from the security
parameter, the state and the reply of `fpke`. -/
private theorem computable_decryptAnswer {E : WordPKEScheme} (hE : E.IsPPT) {α : Type}
    {input : α ↪ List Bool} {sec : α → ℕ} {state : α → PKESimState} {reply : α → PKEIdealR}
    (hsec : ComputableInPolyTime sec input encUnary)
    (hstate : ComputableInPolyTime state input (encSilentOption (encProd encBits encBits)))
    (hreply : ComputableInPolyTime reply input pkeIdealNetPort.reply) :
    ComputableInPolyTime (fun a => decryptAnswer E (sec a) (state a) (reply a)) input
      (encSilentOption encBits) :=
  ComputableInPolyTime.optionElimWithInput
    (body := fun a c => (state a).elim none fun keys => E.decrypt (sec a) keys.2 c)
    (computable_pendingCipher.comp hreply) (ComputableInPolyTime.const none)
    (ComputableInPolyTime.optionElimWithInput
      (body := fun (p : α × List Bool) (keys : List Bool × List Bool) =>
        E.decrypt (sec p.1) keys.2 p.2)
      (hstate.comp (ComputableInPolyTime.fst input encBits)) (ComputableInPolyTime.const none)
      (hE.decrypt.comp
        (((hsec.comp (ComputableInPolyTime.fst input encBits)).comp
            (ComputableInPolyTime.fst (encProd input encBits) (encProd encBits encBits))).prod
          (((ComputableInPolyTime.snd encBits encBits).comp
              (ComputableInPolyTime.snd (encProd input encBits) (encProd encBits encBits))).prod
            ((ComputableInPolyTime.snd input encBits).comp
              (ComputableInPolyTime.fst (encProd input encBits) (encProd encBits encBits)))))))

/-- One lowered call to the network port of `fpke` is strict oracle polynomial time when its
query and its reply limit are computed in polynomial time. -/
private theorem isOraclePPTOn_pkeSimCall {α : Type} {input : α ↪ List Bool} {q : α → PKEIdealQ}
    {limit : α → ℕ} (hq : ComputableInPolyTime q input pkeIdealNetPort.query)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input pkeIdealNetPort.reply (fun a => pkeSimCall (limit a) (q a)) :=
  (IsOraclePPTOn.query_take () hq.encoding_comp hlimit).map
    pkeIdealNetPort.replyDecoder.computableInPolyTime

/-- The reply of `pkeSim` to an input of a corrupted party, beside the unchanged state, is strict
oracle polynomial time when the reply limit, the query and the state are computed in polynomial
time. -/
private theorem isOraclePPTOn_pkeSimParty {α : Type} {input : α ↪ List Bool} {limit : α → ℕ}
    {q : α → PKERealQ} {state : α → PKESimState}
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hq : ComputableInPolyTime q input pkeRealNetPort.query)
    (hstate : ComputableInPolyTime state input (encSilentOption (encProd encBits encBits))) :
    IsOraclePPTOn input (encProd pkeRealNetPort.reply (encSilentOption (encProd encBits encBits)))
      (fun a => (fun r => (pkeSimPartyReply r, state a)) <$>
        pkeSimCall (limit a) (pkeSimForward (q a))) :=
  (isOraclePPTOn_pkeSimCall (computable_pkeSimForward.comp hq) hlimit).map_with
    (f := fun a r => (pkeSimPartyReply r, state a))
    ((computable_pkeSimPartyReply.comp
        (ComputableInPolyTime.snd input pkeIdealNetPort.reply)).prod
      (hstate.comp (ComputableInPolyTime.fst input pkeIdealNetPort.reply)))

/-- The key generation of `pkeSim E` is strict oracle polynomial time when the security parameter
and the reply limit are computed in polynomial time. -/
private theorem isOraclePPTOn_pkeSimKeyGen {E : WordPKEScheme} (hE : E.IsPPT) {α : Type}
    {input : α ↪ List Bool} {sec limit : α → ℕ}
    (hsec : ComputableInPolyTime sec input encUnary)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input (encSilentOption (encProd encBits encBits))
      (fun a => pkeSimKeyGen E (sec a) (limit a)) :=
  IsOraclePPTOn.bind_with ((hE.keyGen.preprocess hsec).isOraclePPTOn (Operation := Unit))
    ((isOraclePPTOn_pkeSimCall
      (computable_deliverKeyGen.comp ((ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd input (encProd encBits encBits))))
      (hlimit.comp (ComputableInPolyTime.fst input (encProd encBits encBits)))).map_with
      (f := fun (pair : α × (List Bool × List Bool)) _ => some pair.2)
      ((ComputableInPolyTime.optionSome (encProd encBits encBits)).comp
        ((ComputableInPolyTime.snd input (encProd encBits encBits)).comp
          (ComputableInPolyTime.fst (encProd input (encProd encBits encBits))
            pkeIdealNetPort.reply))))

/-- The activation `deliver0` of `pkeSim E` is strict oracle polynomial time when the security
parameter, the reply limit and the state are computed in polynomial time. -/
private theorem isOraclePPTOn_pkeSimDeliver0 {E : WordPKEScheme} (hE : E.IsPPT) {α : Type}
    {input : α ↪ List Bool} {sec limit : α → ℕ} {state : α → PKESimState}
    (hsec : ComputableInPolyTime sec input encUnary)
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hstate : ComputableInPolyTime state input (encSilentOption (encProd encBits encBits))) :
    IsOraclePPTOn input (encSilentOption (encProd encBits encBits))
      (fun a => pkeSimDeliver0 E (sec a) (limit a) (state a)) := by
  let rE := pkeIdealNetPort.reply
  have hfst := ComputableInPolyTime.fst input rE
  have hsnd := ComputableInPolyTime.snd input rE
  have hdecrypt : IsOraclePPTOn (encProd input rE) (encSilentOption (encProd encBits encBits))
      (fun a : α × PKEIdealR => (fun _ => state a.1) <$> pkeSimCall (limit a.1)
        (Sum.inr (.deliverDecrypt (decryptAnswer E (sec a.1) (state a.1) a.2)))) :=
    (isOraclePPTOn_pkeSimCall
      (computable_deliverDecrypt.comp
        (computable_decryptAnswer hE (hsec.comp hfst) (hstate.comp hfst) hsnd))
      (hlimit.comp hfst)).map_with (f := fun (a : α × PKEIdealR) _ => state a.1)
      ((hstate.comp hfst).comp (ComputableInPolyTime.fst (encProd input rE) rE))
  exact IsOraclePPTOn.bind_with
    (isOraclePPTOn_pkeSimCall (ComputableInPolyTime.const (Sum.inr PKEBackQ.readPending0)) hlimit)
    (IsOraclePPTOn.cond (computable_keyGenPending.comp hsnd)
      (isOraclePPTOn_pkeSimKeyGen hE (hsec.comp hfst) (hlimit.comp hfst))
      (IsOraclePPTOn.cond (computable_pending0Report.comp hsnd).optionIsSome hdecrypt
        (hstate.comp hfst).isOraclePPTOn))

/-- The activation `deliver1` of `pkeSim E` is strict oracle polynomial time when the security
parameter and the reply limit are computed in polynomial time. -/
private theorem isOraclePPTOn_pkeSimDeliver1 {E : WordPKEScheme} (hE : E.IsPPT) {α : Type}
    {input : α ↪ List Bool} {sec limit : α → ℕ}
    (hsec : ComputableInPolyTime sec input encUnary)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input encUnit (fun a => pkeSimDeliver1 E (sec a) (limit a)) := by
  let rE := pkeIdealNetPort.reply
  have hreport := computable_pending1Report.comp (ComputableInPolyTime.snd input rE)
  have hparam : ComputableInPolyTime
      (fun a : α × PKEIdealR => (sec a.1, pendingPair a.2)) (encProd input rE)
      (encProd encUnary (encProd encBits encBits)) :=
    (hsec.comp (ComputableInPolyTime.fst input rE)).prod (hreport.optionGetDWithInput
      (ComputableInPolyTime.const (encOut := encProd encBits encBits) ([], [])))
  have hdeliver : IsOraclePPTOn (encProd (encProd input rE) encBits) encUnit
      (fun a : (α × PKEIdealR) × List Bool =>
        (fun _ => ()) <$> pkeSimCall (limit a.1.1) (Sum.inr (.deliverEncrypt a.2))) :=
    (isOraclePPTOn_pkeSimCall
      (computable_deliverEncrypt.comp (ComputableInPolyTime.snd (encProd input rE) encBits))
      (hlimit.comp ((ComputableInPolyTime.fst input rE).comp
        (ComputableInPolyTime.fst (encProd input rE) encBits)))).map
      (ComputableInPolyTime.const (encIn := rE) (encOut := encUnit) ())
  exact IsOraclePPTOn.bind_with
    (isOraclePPTOn_pkeSimCall (ComputableInPolyTime.const (Sum.inr PKEBackQ.readPending1)) hlimit)
    (IsOraclePPTOn.cond hreport.optionIsSome
      (IsOraclePPTOn.bind_with
        ((hE.encrypt.preprocess hparam).isOraclePPTOn (Operation := Unit)) hdeliver)
      (ComputableInPolyTime.const (encOut := encUnit) ()).isOraclePPTOn)

/-- The word-level activation of `pkeSim E`, with the reply and the new state re-encoded, is
strict oracle polynomial time when the security parameter, the reply limit, the state and the
query are computed in polynomial time. -/
private theorem isOraclePPTOn_pkeSimWord {E : WordPKEScheme} (hE : E.IsPPT) {α : Type}
    {input : α ↪ List Bool} {sec limit : α → ℕ} {state : α → PKESimState} {q : α → PKERealQ}
    (hsec : ComputableInPolyTime sec input encUnary)
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hstate : ComputableInPolyTime state input (encSilentOption (encProd encBits encBits)))
    (hq : ComputableInPolyTime q input pkeRealNetPort.query) :
    IsOraclePPTOn input (encProd encBits encBits)
      (fun a => pkeSimOut <$> pkeSimWord E (sec a) (limit a) (state a) (q a)) := by
  let branch : Unit ⊕ Bool → α → WordOracleComp Unit (List Bool × List Bool)
    | .inl _ => fun a => pkeSimOut <$> (fun r => (pkeSimPartyReply r, state a)) <$>
        pkeSimCall (limit a) (pkeSimForward (q a))
    | .inr false => fun a =>
        pkeSimOut <$> pkeSimWord E (sec a) (limit a) (state a) (Sum.inr .deliver0)
    | .inr true => fun a =>
        pkeSimOut <$> pkeSimWord E (sec a) (limit a) (state a) (Sum.inr .deliver1)
  have impl := IsOraclePPTOn.finite_cases (branch := branch) (computable_pkeSimTag.comp hq) (by
    rintro (_ | _ | _)
    · exact (isOraclePPTOn_pkeSimParty hlimit hq hstate).map computable_pkeSimOut
    · exact ((isOraclePPTOn_pkeSimDeliver0 hE hsec hlimit hstate).map
        ((ComputableInPolyTime.const (encOut := pkeRealNetPort.reply) (Sum.inr ())).prod
          ComputableInPolyTime.id')).map computable_pkeSimOut
    · exact ((isOraclePPTOn_pkeSimDeliver1 hE hsec hlimit).map_with
        (f := fun a _ => (Sum.inr (), state a))
        ((ComputableInPolyTime.const (encOut := pkeRealNetPort.reply) (Sum.inr ())).prod
          (hstate.comp (ComputableInPolyTime.fst input encUnit)))).map computable_pkeSimOut)
  refine impl.congr fun a _ o t => ?_
  apply congrArg (fun prog => ProbOracleComp.runWith o prog t)
  change branch (pkeSimTag (q a)) a = pkeSimOut <$> pkeSimWord E (sec a) (limit a) (state a) (q a)
  rcases hqa : q a with ix | (_ | _)
  · change pkeSimOut <$> (fun r => (pkeSimPartyReply r, state a)) <$>
      pkeSimCall (limit a) (pkeSimForward (q a)) = _
    rw [hqa]
    rfl
  all_goals rfl

private abbrev pkeSimDecS : Decoder (encSilentOption (encProd encBits encBits)) :=
  Decoder.option (Decoder.pair Decoder.bits Decoder.bits)

/-- A word activation of `pkeSim E` under `pkeSimStateCodec` is its word-level program, with the
reply and the new state re-encoded. -/
private theorem wordHandle_pkeSim (E : WordPKEScheme) (p : PPTParam 2)
    (request : Unit × List Bool) (state : List Bool) :
    wordHandle (pkeSim E) (WordInterface.net pkeIdealNetPort) (WordInterface.net pkeRealNetPort)
        (fun _ _ => pkeSimStateCodec) p request state =
      pkeSimOut <$> pkeSimWord E p.secParam p.replyBound (pkeSimDecS.decode state)
        (pkeRealNetPort.queryDecoder.decode request.2) :=
  congrArg (Functor.map pkeSimOut)
    (lowerWith_pkeSim_handle E p.secParam p.corrupted p.replyBound
      (pkeRealNetPort.queryDecoder.decode request.2) (pkeSimDecS.decode state))

/-- The word activation of `pkeSim E` under `pkeSimStateCodec` is strict oracle polynomial time:
it decodes the parameter, the request word and the state word of the call and runs the
word-level program. -/
private theorem pkeSim_wordHandle_isOraclePPTOn {E : WordPKEScheme} (hE : E.IsPPT) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (pkeSim E) (WordInterface.net pkeIdealNetPort)
        (WordInterface.net pkeRealNetPort) (fun _ _ => pkeSimStateCodec) x.1 x.2.1 x.2.2) := by
  let T := PPTParam 2 × (Unit × List Bool) × List Bool
  let EIn := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hsec : ComputableInPolyTime (fun x : T => x.1.secParam) EIn encUnary := by
    unfold EIn T encHandlerCall; fun_prop
  have hlimit : ComputableInPolyTime (fun x : T => x.1.replyBound) EIn encUnary := by
    unfold EIn T encHandlerCall; fun_prop
  have hstate : ComputableInPolyTime (fun x : T => pkeSimDecS.decode x.2.2) EIn
      (encSilentOption (encProd encBits encBits)) :=
    pkeSimDecS.computableInPolyTime.comp (by unfold EIn T encHandlerCall; fun_prop)
  have hq : ComputableInPolyTime (fun x : T => pkeRealNetPort.queryDecoder.decode x.2.1.2) EIn
      pkeRealNetPort.query :=
    pkeRealNetPort.queryDecoder.computableInPolyTime.comp
      (by unfold EIn T encHandlerCall; fun_prop)
  exact (isOraclePPTOn_pkeSimWord hE hsec hlimit hstate hq).congr fun x _ o t =>
    congrArg (fun prog => ProbOracleComp.runWith o prog t)
      (wordHandle_pkeSim E x.1 x.2.1 x.2.2).symm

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
