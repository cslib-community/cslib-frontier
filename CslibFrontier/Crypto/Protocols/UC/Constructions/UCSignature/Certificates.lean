/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Ports
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Composition

/-!
# Polynomial-time certificate of the signature simulator

For a signature scheme `S` over bit strings, the simulator `sigSim S` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature.lean` generates a key pair, forwards
the inputs of corrupted parties to the functionality `fsig`, and answers the three scheduling
queries of the signature protocol by calls to the backdoor of `fsig`, signing and verifying with
its own keys. This module certifies that `sigSim S` is a strict polynomial-time machine at the
word ports of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCSignature/Ports.lean`, in the
sense of `Cslib.Crypto.Protocols.UC.PPTCertificate`, and that so is its composition with every
strict polynomial-time adversary. It also fixes the profiles
(`Cslib.Crypto.Protocols.UC.Computational.Profile`) of the signature protocol and of `fsig`.

The certificate holds for every scheme, because a scheme carries the polynomial-time
certificates of its three algorithms as fields. The state of the simulator is its key pair,
which no activation changes, and each reply is the reply of `fsig`, read up to the reply bound
of the parameter, or `()`.

This is the word-interface and certificate layer that a computational realization statement
needs. The statement that the signature protocol realizes `fsig` for an unforgeable scheme, in
the sense of `Cslib.Crypto.Protocols.UC.Computational.EmulatesOn` between `sigSource` and
`sigTarget`, and its converse are not proved here; they are tracked in #6043, #5293 and #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.sigSimCertificate`: the strict polynomial-time certificate of
  `sigSim S`.
* `Cslib.Crypto.Protocols.UC.SigReplyFit`: a computable cap on the replies of the signature
  protocol to one environment.
* `Cslib.Crypto.Protocols.UC.sigSource`, `Cslib.Crypto.Protocols.UC.sigTarget`: the profiles of
  the signature protocol and of `fsig`.

## Main results

* `Cslib.Crypto.Protocols.UC.sigSim_isReplyBounded`: the replies of the simulator are polynomially
  bounded.
* `Cslib.Crypto.Protocols.UC.compSim_sigSim_isPPT`: the simulator composed with a strict
  polynomial-time adversary is a strict polynomial-time adversary for `fsig`.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239, August 15 revision), Sections 2.2 and 2.3: the
  signature functionality and its CMA equivalence.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2: polynomial time in
  the UC framework. The word model, the certificates and the profiles are constructions of this
  library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### The simulator at the word level -/

/-- The state codec of `sigSim`: a key pair `(pk, sk)` as the framed public key followed by the
secret key. -/
private abbrev sigKeyCodec : WordCodec (List Bool × List Bool) :=
  WordCodec.ofDecoder (Decoder.bits.pair Decoder.bits)

private abbrev SigRealQ : Type := RoutedNetQ 2 SigInput SigNetQ
private abbrev SigRealR : Type := RoutedNetR SigOutput Unit
private abbrev SigIdealQ : Type := RoutedNetQ 2 SigInput SigBackQ
private abbrev SigIdealR : Type := RoutedNetR SigOutput SigBackR

/-- One call to the network port of `fsig`, lowered to words with the reply cut at `limit`
bits. -/
private abbrev simCall (limit : ℕ) (q : SigIdealQ) : WordOracleComp Unit SigIdealR :=
  ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort) limit (queryNet q)

/-- The reply of `sigSim` to an input of a corrupted party, from the reply of `fsig`. -/
private def simPartyReply : SigIdealR → SigRealR
  | .inl out => .inl out
  | .inr _ => .inl none

/-- The calls of a scheduling activation of `sigSim S` with the key pair `keys`, at the word
level, with replies cut at `limit` bits. -/
private def simTick (S : WordSignatureScheme) (limit : ℕ) (keys : List Bool × List Bool) :
    SigNetQ → WordOracleComp Unit Unit
  | .tickKeyGen => (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverKeyGen keys.1))
  | .tickSign => do
    let r ← simCall limit (Sum.inr SigBackQ.pollSign)
    (signRequest r).elim (pure ()) fun msg => do
      let sig ← ProbOracleComp.sample (S.sign keys.2 msg)
      (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverSign sig))
  | .tickVerify => do
    let r ← simCall limit (Sum.inr SigBackQ.pollVerify)
    (verifyRequest r).elim (pure ()) fun ⟨pk, msg, sig⟩ =>
      (fun _ => ()) <$> simCall limit (Sum.inr (SigBackQ.deliverVerify (S.verify pk msg sig)))

/-- The reply of an activation of `sigSim S` with the key pair `keys`, at the word level, with
replies cut at `limit` bits. -/
private def simWord (S : WordSignatureScheme) (limit : ℕ) (keys : List Bool × List Bool) :
    SigRealQ → WordOracleComp Unit SigRealR
  | .inl p => simPartyReply <$> simCall limit (Sum.inl p)
  | .inr t => (fun _ => Sum.inr ()) <$> simTick S limit keys t

/-- An activation of `sigSim S`, lowered to words, is its word-level reply with the key pair
unchanged. -/
private theorem lowerWith_sigSim_handle (S : WordSignatureScheme) (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (q : SigRealQ) (keys : List Bool × List Bool) :
    ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort) limit
        (((sigSim S κ C).handle q).run keys) =
      (fun r => (r, keys)) <$> simWord S limit keys q := by
  obtain ⟨pk, sk⟩ := keys
  rcases q with p | (_ | _ | _)
  · simp only [sigSim, simWord, simCall, StateT.run, ProbOracleComp.lowerWith, WordInterface.net,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun r => ?_
    rcases r with _ | _ <;> rfl
  · simp only [sigSim, simWord, simTick, simCall, StateT.run, ProbOracleComp.lowerWith,
      WordInterface.net, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · simp only [sigSim, simWord, simTick, simCall, StateT.run, ProbOracleComp.lowerWith,
      WordInterface.net, ProbOracleComp.simulate_bind, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    refine bind_congr fun r => ?_
    rcases r with o | (b | (_ | msg) | v | _) <;>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map,
        signRequest, Option.elim_none, Option.elim_some, bind_pure_comp, map_pure, map_bind,
        Functor.map_map]
  · simp only [sigSim, simWord, simTick, simCall, StateT.run, ProbOracleComp.lowerWith,
      WordInterface.net, ProbOracleComp.simulate_bind, map_eq_bind_pure_comp, bind_assoc,
      pure_bind, Function.comp_def]
    refine bind_congr fun r => ?_
    rcases r with o | (b | m | (_ | ⟨pk', msg, sig⟩) | _) <;>
      simp only [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_map,
        verifyRequest, Option.elim_none, Option.elim_some, bind_pure_comp, map_pure,
        Functor.map_map]

/-! ### Polynomial-time pieces -/

@[local fun_prop]
private theorem computable_simPartyReply :
    ComputableInPolyTime simPartyReply sigIdealNetPort.reply sigRealNetPort.reply :=
  (ComputableInPolyTime.sumElim
    (ComputableInPolyTime.sumInl sigPartyPort.reply sigTickPort.reply)
    (ComputableInPolyTime.const (encIn := sigBackPort.reply) (Sum.inl none))).of_enc_eq
      fun r => by rcases r with _ | _ <;> rfl

open ComputableInPolyTime (fst snd const sumInl sumInr) in
/-- The word-level activation of `sigSim S`, with the reply and the key pair re-encoded, is strict
oracle polynomial time in the parameter, the request word and the state word. -/
private theorem isOraclePPTOn_simWord (S : WordSignatureScheme) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits)
      (encProd encBits encBits)
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        (fun r => (sigRealNetPort.reply r, sigKeyCodec.enc (sigKeyCodec.decode x.2.2))) <$>
          simWord S x.1.replyBound (sigKeyCodec.decode x.2.2)
            (sigRealNetPort.queryDecoder.decode x.2.1.2)) := by
  let T := PPTParam 2 × (Unit × List Bool) × List Bool
  let E := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  let rE := sigIdealNetPort.reply
  let req := fun x : T => sigRealNetPort.queryDecoder.decode x.2.1.2
  let keys := fun x : T => sigKeyCodec.decode x.2.2
  let lim := fun x : T => x.1.replyBound
  let out := fun (x : T) (r : SigRealR) => (sigRealNetPort.reply r, sigKeyCodec.enc (keys x))
  have hreq : ComputableInPolyTime req E (encSum sigPartyPort.query sigTickPort.query) := by
    change ComputableInPolyTime req E sigRealNetPort.query
    unfold req E T encHandlerCall; fun_prop
  have hkeys : ComputableInPolyTime keys E (encProd encBits encBits) := by
    unfold keys E T encHandlerCall sigKeyCodec; fun_prop
  have hlim : ComputableInPolyTime lim E encUnary := by unfold lim E T encHandlerCall; fun_prop
  have hout : ComputableInPolyTime (fun x : T => out x (Sum.inr ())) E (encProd encBits encBits) :=
    (const (sigRealNetPort.reply (Sum.inr ()))).prod hkeys.encoding_comp
  have hparty : IsOraclePPTOn (encProd E sigPartyPort.query) (encProd encBits encBits)
      (fun z : T × (Fin 2 × SigInput) =>
        (fun r => out z.1 (simPartyReply r)) <$> simCall (lim z.1) (Sum.inl z.2)) :=
    let E' := encProd E sigPartyPort.query
    (sigIdealNetPort.isOraclePPTOn_netCall
      ((sumInl sigPartyPort.query sigBackPort.query).comp (snd E sigPartyPort.query))
      (hlim.comp (fst E sigPartyPort.query))).map_with
      (f := fun (z : T × (Fin 2 × SigInput)) (r : SigIdealR) => out z.1 (simPartyReply r))
      ((computable_simPartyReply.comp (snd E' rE)).encoding_comp.prod
        (hkeys.encoding_comp.comp ((fst E sigPartyPort.query).comp (fst E' rE))))
  have hkeyGen : IsOraclePPTOn E (encProd encBits encBits)
      (fun x : T => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickKeyGen) :=
    ((sigIdealNetPort.isOraclePPTOn_netCall
      (q := fun x : T => (Sum.inr (SigBackQ.deliverKeyGen (keys x).1) : SigIdealQ))
      ((sumInr sigPartyPort.query sigBackPort.query).comp
        (encSigBackQ_deliverKeyGen_polyTime hkeys.fst')) hlim).map_discard
      (const (encOut := encUnit) ())).map_discard hout
  have hpoll (poll : SigIdealQ) {β : Type} {eb : β ↪ List Bool} (d : β)
      {ext : SigIdealR → Option β} (hext : ComputableInPolyTime ext rE (encOption eb))
      {yes : T × β → WordOracleComp Unit Unit}
      (hyes : IsOraclePPTOn (encProd E eb) encUnit yes) :
      IsOraclePPTOn E (encProd encBits encBits)
        (fun x : T => (fun _ => out x (Sum.inr ())) <$> (simCall (lim x) poll >>= fun r =>
          (ext r).elim (pure ()) fun b => yes (x, b))) :=
    ((sigIdealNetPort.isOraclePPTOn_netCall (const poll) hlim).bind_with
      (second := fun x r => (ext r).elim (pure ()) fun b => yes (x, b))
      (IsOraclePPTOn.optionElim d (hext.comp (snd E rE))
        (const (encOut := encUnit) ()).isOraclePPTOn
        (hyes.preprocess (((fst E rE).comp (fst (encProd E rE) eb)).prod
          (snd (encProd E rE) eb))))).map_discard hout
  have hsign : IsOraclePPTOn E (encProd encBits encBits)
      (fun x : T => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickSign) :=
    hpoll (Sum.inr SigBackQ.pollSign) [] computable_signRequest
      (yes := fun p => ProbOracleComp.sample (S.sign (keys p.1).2 p.2) >>= fun sig =>
        (fun _ => ()) <$> simCall (lim p.1) (Sum.inr (SigBackQ.deliverSign sig)))
      ((S.isPPTOn_sign_comp (hkeys.comp (fst E encBits)).snd'
        (snd E encBits)).isOraclePPTOn.bind_with
        (second := fun p sig =>
          (fun _ => ()) <$> simCall (lim p.1) (Sum.inr (SigBackQ.deliverSign sig)))
        ((sigIdealNetPort.isOraclePPTOn_netCall
          (q := fun p : (T × List Bool) × List Bool =>
            (Sum.inr (SigBackQ.deliverSign p.2) : SigIdealQ))
          ((sumInr sigPartyPort.query sigBackPort.query).comp
            (encSigBackQ_deliverSign_polyTime (snd (encProd E encBits) encBits)))
          (hlim.comp ((fst E encBits).comp (fst (encProd E encBits) encBits)))).map_discard
          (const ())))
  have hverify : IsOraclePPTOn E (encProd encBits encBits)
      (fun x : T => (fun _ => out x (Sum.inr ())) <$>
        simTick S (lim x) (keys x) SigNetQ.tickVerify) := by
    have ht := snd E encSigVerifyTriple
    exact hpoll (Sum.inr SigBackQ.pollVerify) ([], [], []) computable_verifyRequest
      (yes := fun p => (fun _ => ()) <$> simCall (lim p.1)
        (Sum.inr (SigBackQ.deliverVerify (S.verify p.2.1 p.2.2.1 p.2.2.2))))
      ((sigIdealNetPort.isOraclePPTOn_netCall
        (q := fun p : T × (List Bool × List Bool × List Bool) =>
          (Sum.inr (SigBackQ.deliverVerify (S.verify p.2.1 p.2.2.1 p.2.2.2)) : SigIdealQ))
        ((sumInr sigPartyPort.query sigBackPort.query).comp
          (encSigBackQ_deliverVerify_polyTime
            (S.computableInPolyTime_verify_comp ht.fst' ht.snd'.fst' ht.snd'.snd')))
        (hlim.comp (fst E encSigVerifyTriple))).map_discard (const ()))
  have : Finite SigNetQ := Finite.of_equiv _ sigNetQEquiv.symm
  have htick : IsOraclePPTOn (encProd E sigTickPort.query) (encProd encBits encBits)
      (fun z : T × SigNetQ =>
        (fun _ => out z.1 (Sum.inr ())) <$> simTick S (lim z.1) (keys z.1) z.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := sigTickPort.query)
      (branch := fun t (z : T × SigNetQ) =>
        (fun _ => out z.1 (Sum.inr ())) <$> simTick S (lim z.1) (keys z.1) t)
      (snd E sigTickPort.query) fun t => by
        cases t
        · exact hkeyGen.preprocess (fst E sigTickPort.query)
        · exact hsign.preprocess (fst E sigTickPort.query)
        · exact hverify.preprocess (fst E sigTickPort.query)
  refine (IsOraclePPTOn.sumElim ((0 : Fin 2), SigInput.keyGen) SigNetQ.tickKeyGen hreq
    hparty htick).of_eq fun x => ?_
  change (req x).elim _ _ = (fun r => out x r) <$> simWord S (lim x) (keys x) (req x)
  rcases req x with p | t
  · exact (Functor.map_map simPartyReply (fun r => out x r) _).symm
  · exact (Functor.map_map (fun _ : Unit => (Sum.inr () : SigRealR)) (fun r => out x r) _).symm

/-- A word activation of `sigSim S` under `sigKeyCodec` is its word-level reply, with the reply
and the unchanged key pair re-encoded. -/
private theorem wordHandle_sigSim (S : WordSignatureScheme) (p : PPTParam 2)
    (request : Unit × List Bool) (state : List Bool) :
    wordHandle (sigSim S) (WordInterface.net sigIdealNetPort) (WordInterface.net sigRealNetPort)
        (fun _ _ => sigKeyCodec) p request state =
      (fun r => (sigRealNetPort.reply r, sigKeyCodec.enc (sigKeyCodec.decode state))) <$>
        simWord S p.replyBound (sigKeyCodec.decode state)
          (sigRealNetPort.queryDecoder.decode request.2) :=
  (congrArg (Functor.map fun result : SigRealR × (List Bool × List Bool) =>
      (sigRealNetPort.reply result.1, sigKeyCodec.enc result.2))
    (lowerWith_sigSim_handle S p.secParam p.corrupted p.replyBound
      (sigRealNetPort.queryDecoder.decode request.2) (sigKeyCodec.decode state))).trans
    (Functor.map_map _ _ _)

/-- Every supported lowered activation of `sigSim S` leaves its key pair unchanged. -/
private theorem sigSim_lowerWith_snd_eq (S : WordSignatureScheme) (κ : ℕ)
    (C : Finset (Fin 2)) (limit : ℕ) (q : SigRealQ) (s : (sigSim S κ C).State)
    {y : SigRealR × (sigSim S κ C).State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
      limit (((sigSim S κ C).handle q).run s))) :
    y.2 = s := by
  have hmem := (congrArg (fun prog => y ∈ OracleComp.support prog)
    (lowerWith_sigSim_handle S κ C limit q s)).mp hy
  obtain ⟨r, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
  rfl

/-! ### The certificate -/

/-- Library construction (no cited definition): the strict polynomial-time certificate of the
simulator `sigSim S`, importing the network port of `fsig` behind static-corruption routing and
exporting that of `sigProtocol S`. The state is the key pair of the simulator, which no
activation changes, so the growth bound is `0`. The polynomial-time fields of `S` certify the
initial key generation, the signing call and the verification call. -/
def sigSimCertificate (S : WordSignatureScheme) :
    PPTCertificate (sigSim S) (WordInterface.net sigIdealNetPort)
      (WordInterface.net sigRealNetPort) where
  codec _ _ := sigKeyCodec
  init := IsPPTOn.map
    (S.isPPTOn_keyGen_comp (encIn := encPPTParam 2) (n := fun p => p.secParam) (by fun_prop))
    (ComputableInPolyTime.of_eq fun _ => rfl)
  handle := (isOraclePPTOn_simWord S).of_eq fun x => (wordHandle_sigSim S x.1 x.2.1 x.2.2).symm
  normalize := WordCodec.computable_normalize_ofDecoder (Decoder.bits.pair Decoder.bits)
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve := fun p request s result hresult => by
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have hy2 := sigSim_lowerWith_snd_eq S p.secParam p.corrupted p.replyBound _ _ hy
    exact le_of_eq (congrArg (fun k : List Bool × List Bool => (sigKeyCodec.enc k).length)
      (hy2.trans (sigKeyCodec.decode_enc s)))

/-- Library infrastructure (no cited result): every reply of `sigSim S` has length bounded by a
polynomial in the encoded parameter alone. The reply to an input of a corrupted party is the
reply of `fsig`, of which at most `p.replyBound` bits are read; the reply to a scheduling query
is `()`. -/
theorem sigSim_isReplyBounded (S : WordSignatureScheme) :
    Machine.IsReplyBounded (sigSim S) (WordInterface.net sigIdealNetPort)
      (WordInterface.net sigRealNetPort) := by
  obtain ⟨bound, hbound, hfit⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net sigIdealNetPort)
  refine ⟨fun p => bound p + 1, hbound.add (PolyBounded.const 1), fun p q s x hx => ?_⟩
  have hmem := (congrArg (fun prog => x ∈ OracleComp.support prog)
    (lowerWith_sigSim_handle S p.secParam p.corrupted p.replyBound q s)).mp hx
  obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hmem
  rcases q with i | t
  · simp only [simWord, simCall, queryNet, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_query] at hr
    obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    obtain ⟨_, hw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ha
    obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    refine le_trans ?_ (Nat.add_le_add_right (hfit p (Sum.inl i) w) 1)
    generalize (WordInterface.net sigIdealNetPort).decodeReply (Sum.inl i)
      (List.take p.replyBound w) = a
    rcases a with o | b
    · exact Nat.le_succ _
    · exact Nat.le_add_left 1 _
  · obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact Nat.le_add_left 1 _

/-- No activation of `sigSim S` changes its key pair, so the encoded state stays within capacity
`0` for `PPTCertificate.isPPT_comp_of_replyBounded_boundedState`. -/
private theorem sigSim_boundedState (S : WordSignatureScheme) (p : PPTParam 2)
    (q : RoutedNetQ 2 SigInput SigNetQ) (s : (sigSim S p.secParam p.corrupted).State)
    (y : RoutedNetR SigOutput Unit × (sigSim S p.secParam p.corrupted).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net sigIdealNetPort)
      p.replyBound (((sigSim S p.secParam p.corrupted).handle q).run s))) :
    (((sigSimCertificate S).codec p.secParam p.corrupted).enc y.2).length ≤
      max 0 (((sigSimCertificate S).codec p.secParam p.corrupted).enc s).length := by
  rw [sigSim_lowerWith_snd_eq S p.secParam p.corrupted p.replyBound q s hy]
  exact le_max_right _ _

/-- Library infrastructure (no cited result): the simulator `sigSim S` composed with a strict
polynomial-time adversary for the signature protocol is a strict polynomial-time adversary for
`fsig`. -/
theorem compSim_sigSim_isPPT (S : WordSignatureScheme) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 SigInput SigOutput SigNetQ Unit Q R}
    (hA : A.IsPPT sigRealNetPort control) :
    (compSim (sigSim S) A).IsPPT sigIdealNetPort control := by
  obtain ⟨a⟩ := hA
  exact a.isPPT_comp_of_replyBounded_boundedState (sigSimCertificate S)
    (sigSim_isReplyBounded S) (fun _ => 0) (PolyBounded.const 0) (sigSim_boundedState S)

/-! ### Endpoint profiles -/

/-- Library construction (no cited definition): a polynomial-time computable cap, in the sense
of `Computational.ReplyCap`, on the encoded replies that the corruption-routed signature protocol
gives to the environment `Z` on its reachable activations. The capped machine is the protocol
together with its private resource, so it imports nothing, and the cap covers the keys and the
signatures that the resource computes. The certificates of `S` bound the length of a signature
by a polynomial in the lengths of the key and of the message, so such a cap is a condition on
`S` and `Z` together. -/
@[expose] def SigReplyFit (S : WordSignatureScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ)
      (RoutedNetR SigOutput Unit)) : Prop :=
  Computational.ReplyCap (fun κ set => corruptRouter set (sigProtocol S κ set))
    WordInterface.empty sigPartyPort sigRealNetPort C Z

/-- Library construction (no cited definition): the profile of the signature protocol of `S` at
the control port `ctl`. Adversaries are encoded at `sigRealNetPort`. A test is admitted when the
replies of the adversary to the environment are capped and the replies of the protocol to the
environment that runs the adversary internally are capped (`SigReplyFit`). -/
@[expose] def sigSource (S : WordSignatureScheme) {Q R : Type} (ctl : WordPort Q R) :
    Computational.Profile 2 SigInput SigOutput SigNetQ Unit Q R where
  network := sigRealNetPort
  adversary _ := True
  tester A C Z := Computational.AdversaryCap sigPartyPort sigRealNetPort ctl A C Z ∧
    SigReplyFit S C (absorbAdversary C A Z)

/-- Library construction (no cited definition): the profile of the functionality `fsig`.
Adversaries are encoded at `sigIdealNetPort`, with no further condition on them or on tests. -/
@[expose] def sigTarget (Q R : Type) :
    Computational.Profile 2 SigInput SigOutput SigBackQ SigBackR Q R where
  network := sigIdealNetPort
  adversary _ := True
  tester _ _ _ := True

end Cslib.Crypto.Protocols.UC
