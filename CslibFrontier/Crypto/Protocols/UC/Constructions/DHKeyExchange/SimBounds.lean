/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.SimStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Languages.Probabilistic.Oracle.Support

/-!
# Per-activation length and state-growth bounds for `dhSim`

Internal building blocks for
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/Certificates.lean`: extracts uniform
polynomial reply/order/share bounds from `descDecoder`, `F.computableInPolyTime_order`, and
`F.toPrimeOrderGroupFamily.exists_length_encode_le`, defines the transitive step invariant
`DhSimRel`, and proves the single-step bound `dhSim_step_bounds` shared by both `dhSimCertificate`
and `isPPT_compSim_dhSim` (#8377 / #5293).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhSimBounds`, `Cslib.Crypto.Protocols.UC.mkDhSimBounds`: polynomial
  parameters bounding decoded `KeGroupStatus` descriptors, `F.order`, and encoded group elements.
* `Cslib.Crypto.Protocols.UC.DhSimRel`: transitive state relation across arbitrarily many lowered
  calls to `dhSim F`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encDhSimState_of_rel`: additive encoded-state growth implied by
  `DhSimRel`.
* `Cslib.Crypto.Protocols.UC.dhSim_step_bounds`: single-step state relation and reply-length bound
  for any lowered activation of `dhSim F`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-- Polynomial constants bounding decoded backdoor replies, group-order bit-lengths, and encoded
group-element lengths for `F` and `descDecoder`. -/
structure DhSimBounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : Type where
  /-- Leading coefficient of the backdoor reply-decoder output-length bound. -/
  cd : ℕ
  /-- Degree of the backdoor reply-decoder output-length bound. -/
  kd : ℕ
  /-- Decoded and re-encoded `dhIdealNetPort` reply length bound. -/
  hd : ∀ w : List Bool,
    ((dhIdealNetPort F descDecoder).reply
      ((dhIdealNetPort F descDecoder).replyDecoder.decode w)).length ≤ cd * (w.length + 1) ^ kd
  /-- Leading coefficient of the `F.order` bit-length bound. -/
  co : ℕ
  /-- Degree of the `F.order` bit-length bound. -/
  ko : ℕ
  /-- Binary length bound on `F.order d` in terms of `(F.encDesc d).length`. -/
  ho : ∀ d : F.Desc, (encNat (F.order d)).length ≤ co * ((F.encDesc d).length + 1) ^ ko
  /-- Leading coefficient of the group-element encoding-length bound. -/
  ce : ℕ
  /-- Degree of the group-element encoding-length bound. -/
  ke : ℕ
  /-- Length bound on `F.encode d x` in terms of `(F.encDesc d).length`. -/
  he : ∀ (d : F.Desc) (x : F.Carrier d),
    (F.encode d x).length ≤ ce * ((F.encDesc d).length + 1) ^ ke

/-- Extract a `DhSimBounds` record from the polynomial-time certificates of `descDecoder` and
`F`. -/
noncomputable def mkDhSimBounds (F : DecodablePrimeOrderGroupFamily)
    (descDecoder : Decoder F.encDesc) : DhSimBounds F descDecoder :=
  have hd := (dhIdealNetPort F descDecoder).replyDecoder.computableInPolyTime
    |>.polyBounded_length.exists_le
  have ho := F.computableInPolyTime_order.polyBounded_length.exists_le
  have he := F.toPrimeOrderGroupFamily.exists_length_encode_le
  { cd := hd.choose
    kd := hd.choose_spec.choose
    hd := hd.choose_spec.choose_spec
    co := ho.choose
    ko := ho.choose_spec.choose
    ho := ho.choose_spec.choose_spec
    ce := he.choose
    ke := he.choose_spec.choose
    he := he.choose_spec.choose_spec }

/-- Upper bound on `(F.encDesc st.desc).length` after decoding a `b`-bit truncated reply. -/
@[expose] def DhSimBounds.descCap {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (b : ℕ) : ℕ :=
  B.cd * (b + 1) ^ B.kd

/-- Upper bound on `(encNat (F.order st.desc)).length` after decoding a `b`-bit truncated reply. -/
@[expose] def DhSimBounds.orderCap {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (b : ℕ) : ℕ :=
  B.co * (B.descCap b + 1) ^ B.ko

/-- Upper bound on `(shareWord F st.desc e).length` after decoding a `b`-bit truncated reply. -/
@[expose] def DhSimBounds.shareCap {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (b : ℕ) : ℕ :=
  B.ce * (B.descCap b + 1) ^ B.ke

/-- Bit length of an optional word (`0` for `none`). -/
@[expose] def optWordLen : Option (List Bool) → ℕ
  | none => 0
  | some w => w.length

private theorem length_encOption_none {α : Type} (e : α ↪ List Bool) :
    (encOption e none).length = 0 :=
  rfl

private theorem length_encOption_some {α : Type} (e : α ↪ List Bool) (a : α) :
    (encOption e (some a)).length = (e a).length + 1 :=
  rfl

private theorem length_encOption_bits (o : Option (List Bool)) :
    (encOption encBits o).length ≤ optWordLen o + 1 := by
  cases o with
  | none => simp [optWordLen]
  | some w => simp [optWordLen]

private theorem length_encAuthSlot (t : AuthSlot) :
    (encAuthSlot t).length = 3 + (encOption encBits t.msg).length := by
  change (encPair encBool (encOption encBits) (t.released, t.msg)).length = _
  rw [length_encPair]
  simp only [encBool_apply, List.length_singleton]

/-- Every slot payload stored in `s` is no longer than `(encDhSimState s).length`. -/
theorem optWordLen_le_encDhSimState (s : DhSimState) (i : Fin 2) :
    optWordLen (s.auth.get i).msg ≤ (encDhSimState s).length := by
  change optWordLen (s.auth.get i).msg ≤
    (encPair (encOption encDhExps) encDuplexState (s.exps, s.auth)).length
  have h1 := length_le_encPair_right (encOption encDhExps) encDuplexState (s.exps, s.auth)
  have h2 : (encPair encAuthSlot encAuthSlot (s.auth.slot0, s.auth.slot1)).length ≤
      (encDuplexState s.auth).length :=
    length_le_encPair_right encNat (encPair encAuthSlot encAuthSlot)
      (s.auth.secParam, s.auth.slot0, s.auth.slot1)
  have h3 : (encAuthSlot (s.auth.get i)).length ≤
      (encPair encAuthSlot encAuthSlot (s.auth.slot0, s.auth.slot1)).length := by
    fin_cases i
    · exact length_le_encPair_left encAuthSlot encAuthSlot (s.auth.slot0, s.auth.slot1)
    · exact length_le_encPair_right encAuthSlot encAuthSlot (s.auth.slot0, s.auth.slot1)
  have h4 : optWordLen (s.auth.get i).msg ≤ (encAuthSlot (s.auth.get i)).length := by
    rw [length_encAuthSlot]
    cases (s.auth.get i).msg with
    | none => simp [optWordLen]
    | some w =>
      rw [length_encOption_some, encBits_apply]
      dsimp only [optWordLen]
      omega
  exact h4.trans (h3.trans (h2.trans h1))

/-- Transitive relation preserved across arbitrarily many lowered `dhSim` activations with send
payload bound `mw`: every field either stays equal to the starting state `s0` or fits inside the
uniform cap determined by `p` and `mw`. -/
@[expose] def DhSimRel {F : DecodablePrimeOrderGroupFamily} {descDecoder : Decoder F.encDesc}
    (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (s0 s : DhSimState) : Prop :=
  (s.exps = s0.exps ∨
    ∃ e, s.exps = some e ∧
      (encNat e.exp0).length ≤ B.orderCap p.replyBound ∧
      (encNat e.exp1).length ≤ B.orderCap p.replyBound) ∧
  (s.auth.secParam = s0.auth.secParam ∨ s.auth.secParam = p.secParam) ∧
  ∀ i : Fin 2, (s.auth.get i).msg = (s0.auth.get i).msg ∨
    ∃ m, (s.auth.get i).msg = some m ∧ m.length ≤ max (B.shareCap p.replyBound) mw

/-- Reflexivity of `DhSimRel`. -/
theorem DhSimRel.refl {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (s : DhSimState) : DhSimRel B p mw s s :=
  ⟨.inl rfl, .inl rfl, fun _ => .inl rfl⟩

/-- Transitivity of `DhSimRel`. -/
theorem DhSimRel.trans {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {B : DhSimBounds F descDecoder} {p : PPTParam 2} {mw : ℕ}
    {s0 s1 s2 : DhSimState} (h01 : DhSimRel B p mw s0 s1) (h12 : DhSimRel B p mw s1 s2) :
    DhSimRel B p mw s0 s2 := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · rcases h12.1 with h | h
    · rw [h]; exact h01.1
    · exact .inr h
  · rcases h12.2.1 with h | h
    · rw [h]; exact h01.2.1
    · exact .inr h
  · rcases h12.2.2 i with h | h
    · rw [h]; exact h01.2.2 i
    · exact .inr h

/-- Additive encoded-state length bound deduced from `DhSimRel`. -/
theorem length_encDhSimState_of_rel {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {B : DhSimBounds F descDecoder} {p : PPTParam 2} {mw : ℕ}
    {s0 s : DhSimState} (h : DhSimRel B p mw s0 s) :
    (encDhSimState s).length ≤ (encDhSimState s0).length +
      (6 * B.orderCap p.replyBound + 4 + 2 * p.secParam +
        3 * (max (B.shareCap p.replyBound) mw + 1)) := by
  have hexps : (encOption encDhExps s.exps).length ≤
      (encOption encDhExps s0.exps).length + (3 * B.orderCap p.replyBound + 2) := by
    rcases h.1 with heq | ⟨e, heq, h0, h1⟩
    · rw [heq]; omega
    · rw [heq, length_encOption_some]
      change (encPair encNat encNat (e.exp0, e.exp1)).length + 1 ≤ _
      rw [length_encPair]
      dsimp only
      omega
  have hsp : (encNat s.auth.secParam).length ≤ (encNat s0.auth.secParam).length + p.secParam := by
    rcases h.2.1 with heq | heq
    · rw [heq]; omega
    · rw [heq]; have := length_encNat_le_self p.secParam; omega
  have hslot (i : Fin 2) : (encAuthSlot (s.auth.get i)).length ≤
      (encAuthSlot (s0.auth.get i)).length + (max (B.shareCap p.replyBound) mw + 1) := by
    rw [length_encAuthSlot, length_encAuthSlot]
    rcases h.2.2 i with heq | ⟨m, heq, hm⟩
    · rw [heq]; omega
    · rw [heq, length_encOption_some, encBits_apply]
      omega
  have hs0 : (encAuthSlot s.auth.slot0).length ≤
      (encAuthSlot s0.auth.slot0).length + (max (B.shareCap p.replyBound) mw + 1) := hslot 0
  have hs1 : (encAuthSlot s.auth.slot1).length ≤
      (encAuthSlot s0.auth.slot1).length + (max (B.shareCap p.replyBound) mw + 1) := hslot 1
  have hlen (st : DhSimState) : (encDhSimState st).length =
      2 * (encOption encDhExps st.exps).length + 1 +
        (2 * (encNat st.auth.secParam).length + 1 +
          (2 * (encAuthSlot st.auth.slot0).length + 1 + (encAuthSlot st.auth.slot1).length)) := by
    change (encPair (encOption encDhExps) encDuplexState (st.exps, st.auth)).length = _
    rw [length_encPair]
    change _ + (encPair encNat (encPair encAuthSlot encAuthSlot)
      (st.auth.secParam, st.auth.slot0, st.auth.slot1)).length = _
    rw [length_encPair, length_encPair]
  rw [hlen s, hlen s0]
  omega

private theorem decode_status_desc_le {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (b : ℕ) (w : List Bool)
    {st : KeGroupStatus F}
    (h : (dhIdealNetPort F descDecoder).replyDecoder.decode (List.take b w) = .inr st) :
    (F.encDesc st.desc).length ≤ B.descCap b := by
  have h1 := length_encDesc_le_dhIdealNetPort_reply F descDecoder st
  rw [← h] at h1
  have h2 := B.hd (List.take b w)
  have h3 : ((List.take b w).length + 1) ^ B.kd ≤ (b + 1) ^ B.kd :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (List.length_take_le _ _) 1) B.kd
  exact h1.trans (h2.trans (Nat.mul_le_mul_left B.cd h3))

private theorem mem_support_status_bind {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} {α : Type} (replyBound : ℕ)
    (k : KeGroupNetR F → ProbOracleComp (netSpec KeGroupNetQ (KeGroupNetR F)) α) {y : α}
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) replyBound
        (queryNet (.inr KeBackdoor.status) >>= k))) :
    ∃ w : List Bool,
      y ∈ OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) replyBound
          (k ((dhIdealNetPort F descDecoder).replyDecoder.decode (List.take replyBound w)))) := by
  simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net] at hy
  obtain ⟨_, hraw, hy'⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  obtain ⟨_, ht, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hraw
  obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ht
  exact ⟨w, hy'⟩

private theorem dhSim_step_bounds_small {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (s : DhSimState) (r : DhRealR F) (hr : ((dhRealNetPort F descDecoder).reply r).length ≤ 5) :
    DhSimRel B p mw s s ∧
      ((dhRealNetPort F descDecoder).reply r).length ≤
        B.descCap p.replyBound + B.shareCap p.replyBound +
          max (optWordLen s.auth.slot0.msg) (optWordLen s.auth.slot1.msg) + 5 :=
  ⟨DhSimRel.refl B p mw s, by omega⟩

/-- Single-step invariant and reply-length bound for any supported outcome of a lowered `dhSim F`
activation whose `send` payload (if any) has length at most `mw`. -/
theorem dhSim_step_bounds {F : DecodablePrimeOrderGroupFamily}
    {descDecoder : Decoder F.encDesc} (B : DhSimBounds F descDecoder) (p : PPTParam 2) (mw : ℕ)
    (q : DhRealQ)
    (hq : match q with | .inr (.inr (.inl (_, .send w))) => w.length ≤ mw | _ => True)
    (s : DhSimState) (y : DhRealR F × DhSimState)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (dhIdealNetPort F descDecoder)) p.replyBound
        (((dhSim F p.secParam p.corrupted).handle q).run s))) :
    DhSimRel B p mw s y.2 ∧
      ((dhRealNetPort F descDecoder).reply y.1).length ≤
        B.descCap p.replyBound + B.shareCap p.replyBound +
          max (optWordLen s.auth.slot0.msg) (optWordLen s.auth.slot1.msg) + 5 := by
  rcases q with pQ | ⟨⟨⟩ | a⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    refine dhSim_step_bounds_small B p mw s _ ?_
    simp only [WordPort.sum, encSum_inl, keGroupPartyPort_reply, List.length_cons,
      length_encOption_none]
    omega
  · obtain ⟨w, hy'⟩ := mem_support_status_bind (descDecoder := descDecoder) p.replyBound _ hy
    cases hdec : (dhIdealNetPort F descDecoder).replyDecoder.decode (List.take p.replyBound w) with
    | inl _ =>
      rw [hdec] at hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      refine dhSim_step_bounds_small B p mw s _ ?_
      simp only [WordPort.sum, encSum_inr, dhRawNetPort_reply, encSum_inl, List.length_cons,
        length_encOption_none]
      omega
    | inr st =>
      rw [hdec] at hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      have hdl := decode_status_desc_le B p.replyBound w hdec
      refine ⟨DhSimRel.refl B p mw s, ?_⟩
      simp only [WordPort.sum, encSum_inr, dhRawNetPort_reply, encSum_inl, List.length_cons,
        length_encOption_some]
      omega
  · obtain ⟨w, hy'⟩ := mem_support_status_bind (descDecoder := descDecoder) p.replyBound _ hy
    cases hdec : (dhIdealNetPort F descDecoder).replyDecoder.decode (List.take p.replyBound w) with
    | inl _ =>
      rw [hdec] at hy'
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'
      refine dhSim_step_bounds_small B p mw s _ ?_
      simp only [WordPort.sum, encSum_inr, dhRawNetPort_reply, encSum_inl, duplexPartyPort_reply,
        List.length_cons, length_encOption_none]
      omega
    | inr st =>
      rw [hdec] at hy'
      simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample] at hy'
      obtain ⟨e, he, hy''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy'
      obtain ⟨_, -, hy'''⟩ := OracleComp.mem_supportWith_bind_iff.mp hy''
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy'''
      have he' : e ∈ (dhResolveExps F p.secParam st.desc s.exps).eval.support := by
        simpa only [ProbOracleComp.support_sample] using he
      have hdl := decode_status_desc_le B p.replyBound w hdec
      have hord : (encNat (F.order st.desc)).length ≤ B.orderCap p.replyBound :=
        (B.ho st.desc).trans (Nat.mul_le_mul_left B.co
          (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) B.ko))
      obtain ⟨hlt0, hlt1⟩ := mem_support_dhResolveExps he'
      have he0 : (encNat e.exp0).length ≤ B.orderCap p.replyBound :=
        (length_encNat_mono (Nat.le_of_lt hlt0)).trans hord
      have he1 : (encNat e.exp1).length ≤ B.orderCap p.replyBound :=
        (length_encNat_mono (Nat.le_of_lt hlt1)).trans hord
      have hshare (i : Fin 2) :
          (shareWord F st.desc (e.get i)).length ≤ B.shareCap p.replyBound := by
        rw [shareWord_eq_encode]
        exact (B.he st.desc _).trans (Nat.mul_le_mul_left B.ce
          (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) B.ke))
      set auth₁ := dhSyncAuth F p.corrupted st e { s.auth with secParam := p.secParam }
      have hauth1_msg (i : Fin 2) : (auth₁.get i).msg = (s.auth.get i).msg ∨
          ∃ m, (auth₁.get i).msg = some m ∧ m.length ≤ B.shareCap p.replyBound := by
        dsimp only [auth₁]
        rw [dhSyncAuth_get]
        have hbase :
            ({ s.auth with secParam := p.secParam } : DuplexState).get i = s.auth.get i := by
          fin_cases i <;> rfl
        rw [hbase]
        split_ifs
        · cases hm : (s.auth.get i).msg with
          | none =>
            exact .inr ⟨shareWord F st.desc (e.get i), by simp [AuthSlot.submit, hm], hshare i⟩
          | some prev => exact .inl (by simp [AuthSlot.submit, hm])
        · exact .inl rfl
      have hauth1_len (i : Fin 2) : optWordLen (auth₁.get i).msg ≤
          B.shareCap p.replyBound +
            max (optWordLen s.auth.slot0.msg) (optWordLen s.auth.slot1.msg) := by
        rcases hauth1_msg i with heq | ⟨m, heq, hm⟩
        · rw [heq]
          fin_cases i
          · change optWordLen s.auth.slot0.msg ≤ _; omega
          · change optWordLen s.auth.slot1.msg ≤ _; omega
        · rw [heq]; dsimp only [optWordLen]; omega
      have hauth1_sp : auth₁.secParam = p.secParam := by
        dsimp only [auth₁, dhSyncAuth]
        split_ifs <;> simp
      set step := DuplexState.routed (fun _ _ => true) p.corrupted a auth₁
      have hstep_sp : step.2.secParam = p.secParam := by
        dsimp only [step]
        rcases a with ⟨k, x⟩ | ⟨k | k⟩
        · by_cases hk : k ∈ p.corrupted
          · cases x with
            | send m =>
              simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]
              change (auth₁.set k _).secParam = _; rw [DuplexState.secParam_set, hauth1_sp]
            | recv =>
              simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]
              exact hauth1_sp
          · simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]
            exact hauth1_sp
        · exact hauth1_sp
        · change (auth₁.set k _).secParam = _; rw [DuplexState.secParam_set, hauth1_sp]
      have hstep_msg (i : Fin 2) : (step.2.get i).msg = (s.auth.get i).msg ∨
          ∃ m, (step.2.get i).msg = some m ∧ m.length ≤ max (B.shareCap p.replyBound) mw := by
        have hlift {o : Option (List Bool)} (h : o = (auth₁.get i).msg) :
            o = (s.auth.get i).msg ∨
              ∃ m, o = some m ∧ m.length ≤ max (B.shareCap p.replyBound) mw := by
          rw [h]
          rcases hauth1_msg i with h' | ⟨m, h', hm⟩
          · exact .inl h'
          · exact .inr ⟨m, h', hm.trans (le_max_left _ _)⟩
        dsimp only [step]
        rcases a with ⟨k, x⟩ | ⟨k | k⟩
        · by_cases hk : k ∈ p.corrupted
          · cases x with
            | send m =>
              have hsd : (DuplexState.routed (fun _ _ => true) p.corrupted (.inl (k, .send m))
                  auth₁).2 = auth₁.set k ((auth₁.get k).submit (fun _ => true) m) := by
                simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
              rw [hsd]
              by_cases hik : i = k
              · subst hik; rw [DuplexState.get_set_self]
                cases hm : (auth₁.get i).msg with
                | none =>
                  exact .inr ⟨m, by simp [AuthSlot.submit, hm], hq.trans (le_max_right _ _)⟩
                | some prev => exact hlift (by simp [AuthSlot.submit, hm])
              · exact hlift (by rw [DuplexState.get_set_of_ne _ hik])
            | recv =>
              refine hlift ?_
              simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
          · refine hlift ?_
            simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
        · exact hlift rfl
        · have hsd : (DuplexState.routed (fun _ _ => true) p.corrupted (.inr (.release k))
              auth₁).2 = auth₁.set k (auth₁.get k).release := rfl
          rw [hsd]
          by_cases hik : i = k
          · subst hik; rw [DuplexState.get_set_self]
            exact hlift (by simp only [AuthSlot.release]; split_ifs <;> rfl)
          · exact hlift (by rw [DuplexState.get_set_of_ne _ hik])
      have hrep : ((dhRealNetPort F descDecoder).reply (.inr (.inr step.1))).length ≤
          B.descCap p.replyBound + B.shareCap p.replyBound +
            max (optWordLen s.auth.slot0.msg) (optWordLen s.auth.slot1.msg) + 5 := by
        dsimp only [step]
        rcases a with ⟨k, x⟩ | ⟨k | k⟩
        · by_cases hk : k ∈ p.corrupted
          · cases x with
            | send m =>
              have hr : (DuplexState.routed (fun _ _ => true) p.corrupted (.inl (k, .send m))
                  auth₁).1 = .inl none := by
                simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
              rw [hr]
              simp only [WordPort.sum, encSum_inr, dhRawNetPort_reply, encSum_inl,
                duplexPartyPort_reply, List.length_cons, length_encOption_none]
              omega
            | recv =>
              have hr : (DuplexState.routed (fun _ _ => true) p.corrupted (.inl (k, .recv))
                  auth₁).1 = .inl (auth₁.get (1 - k)).read := by
                simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
              rw [hr]
              have hrl : optWordLen (auth₁.get (1 - k)).read ≤
                  optWordLen (auth₁.get (1 - k)).msg := by
                simp only [AuthSlot.read]
                split_ifs
                · exact le_rfl
                · exact Nat.zero_le _
              have hopt := length_encOption_bits (auth₁.get (1 - k)).read
              have hbound := hauth1_len (1 - k)
              simp only [WordPort.sum, encSum_inr, dhRawNetPort_reply, encSum_inl,
                duplexPartyPort_reply, List.length_cons]
              omega
          · have hr : (DuplexState.routed (fun _ _ => true) p.corrupted (.inl (k, x))
                auth₁).1 = .inl none := by
              simp only [DuplexState.routed, routedPure, routeNet, hk, ↓reduceIte]; rfl
            rw [hr]
            simp only [WordPort.sum, encSum_inr, dhRawNetPort_reply, encSum_inl,
              duplexPartyPort_reply, List.length_cons, length_encOption_none]
            omega
        · have hr : (DuplexState.routed (fun _ _ => true) p.corrupted (.inr (.leak k))
              auth₁).1 = .inr (auth₁.get k).msg := rfl
          rw [hr]
          have hopt := length_encOption_bits (auth₁.get k).msg
          have hbound := hauth1_len k
          simp only [WordPort.sum, encSum_inr, dhRawNetPort_reply, duplexBackdoorPort_reply,
            List.length_cons]
          omega
        · have hr : (DuplexState.routed (fun _ _ => true) p.corrupted (.inr (.release k))
              auth₁).1 = .inr none := rfl
          rw [hr]
          simp only [WordPort.sum, encSum_inr, dhRawNetPort_reply, duplexBackdoorPort_reply,
            List.length_cons, length_encOption_none]
          omega
      exact ⟨⟨.inr ⟨e, rfl, he0, he1⟩, .inr hstep_sp, hstep_msg⟩, hrep⟩

end Cslib.Crypto.Protocols.UC
