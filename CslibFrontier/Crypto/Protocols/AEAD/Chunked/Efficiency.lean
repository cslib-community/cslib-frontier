/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AEAD.Chunked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option.Take
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Efficiency certificate for chunked INT-CTXT reduction

This module supplies the direct strict oracle-PPT efficiency certificate
`Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_chunkCIToSingleCI` for the multi-message chunked
ciphertext-integrity reduction `Cslib.Crypto.Protocols.AEAD.chunkCIToSingleCI`.

## Main results

* `Cslib.Crypto.Protocols.AEAD.encChunkCIQuery`, `Cslib.Crypto.Protocols.AEAD.encChunkCiphertext`,
  `Cslib.Crypto.Protocols.AEAD.encChunkScheduleInput`: canonical bit-string encodings for word-level
  chunked INT-CTXT queries, ciphertexts, and chunk schedules.
* `Cslib.Crypto.Protocols.AEAD.chunkCICodec`, `Cslib.Crypto.Protocols.AEAD.lowerEncQuery`: oracle
  codec and reply-capped word-level single-chunk encryption lowering.
* `Cslib.Crypto.Protocols.AEAD.isOraclePPTOn_chunkCIToSingleCI`: direct `IsOraclePPTOn` efficiency
  witness proving that lowering `chunkCIToSingleCI` to `FunctionOracleComp Unit` preserves strict
  oracle-PPT complexity for every polynomial-time chunk schedule and reply bound.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM

/-- Framed bit-string encoding of a word-level `ChunkCIQuery`. -/
enc_structure encChunkCIQuery : ChunkCIQuery (List Bool) (List Bool) where
  chunks : (encList encBits), msgNonce : encBits

/-- Framed bit-string encoding of a word-level `ChunkCiphertext`. -/
enc_structure encChunkCiphertext : ChunkCiphertext (List Bool) (List Bool) where
  msgNonce : encBits, chunks : (encList encBits)

/-- Encoding for the per-chunk schedule input `((caller, msgNonce), (idx, isFinal))`. -/
abbrev encChunkScheduleInput {α : Type} (input : α ↪ List Bool) :
    ((α × List Bool) × ℕ × Bool) ↪ List Bool :=
  encProd (encProd input encBits) (encProd encUnary encBool)

private def chunkCIQueryDecoder : PartialDecoder encChunkCIQuery :=
  PartialDecoder.checked
    (fun word =>
      ((PartialDecoder.pair (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))
          (PartialDecoder.ofDecoder Decoder.bits)).decode word).map
        fun (p : List (List Bool) × List Bool) => ⟨p.1, p.2⟩)
    (fun q => by
      have h := (PartialDecoder.pair (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))
        (PartialDecoder.ofDecoder Decoder.bits)).decode_enc (q.chunks, q.msgNonce)
      have hEnc : encChunkCIQuery q = encProd (encList encBits) encBits (q.chunks, q.msgNonce) :=
        rfl
      rw [hEnc, h]
      rfl)
    (by
      have h := (PartialDecoder.pair (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))
        (PartialDecoder.ofDecoder Decoder.bits)).computable
      realize_ppt)

/-- Oracle codec lifting a word-level chunked INT-CTXT adversary (`FunctionOracleComp Unit`) into
a typed `ProbOracleComp` over `ChunkCIQuery (List Bool) (List Bool)`. -/
def chunkCICodec :
    OracleCodec Unit (ChunkCIQuery (List Bool) (List Bool))
      (fun _ => Option (List (List Bool))) where
  encodeQuery q := ((), encChunkCIQuery q)
  decodeQuery req := chunkCIQueryDecoder.decode req.2
  decodeQuery_eq_some_iff req q := by
    rcases req with ⟨⟨⟩, w⟩
    simp [chunkCIQueryDecoder.decode_eq_some_iff]
  encodeReply _ := encSilentOption (encList encBits)

/-- Lowers a typed single-chunk `EncQuery` call to a reply-capped word-level
`FunctionOracleComp Unit` call matching `NonceCipher.encQueryCodec`. -/
@[expose] noncomputable def lowerEncQuery
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (q : EncQuery (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit (Option (List Bool)) := do
  let r ← List.take (replyBound q) <$>
    ProbOracleComp.query ((), encEncQuery encBits encBits encBits q)
  return if r.headD false then some r.tail else none

private enc_structure encChunkCIRedState :
    ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool) where
  ok : encBool, seenMsgNonces : (encList encBits),
  records : (encList (encForgery encBits encBits encBits))

private structure LowerQueryState where
  items : List (List Bool)
  idx : ℕ
  revCs? : Option (List (List Bool))
  recs : List (Forgery (List Bool) (List Bool) (List Bool))

private enc_structure encLowerQueryState : LowerQueryState where
  items : (encList encBits), idx : encUnary,
  revCs? : (encSilentOption (encList encBits)),
  recs : (encList (encForgery encBits encBits encBits))

private noncomputable def lowerQueryStep
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (s : LowerQueryState) : FunctionOracleComp Unit LowerQueryState :=
  match s.revCs? with
  | none => pure ⟨s.items.tail, s.idx + 1, none, s.recs⟩
  | some revCs => do
    let m := List.take qWordLen (s.items.headD [])
    let i := min s.idx total
    let isFinal := i + 1 == total
    let n := cfg.nonce i isFinal
    let d := cfg.ad i isFinal
    match ← lowerEncQuery replyBound ⟨m, d, n⟩ with
    | none => pure ⟨s.items.tail, s.idx + 1, none, s.recs⟩
    | some c =>
      pure ⟨s.items.tail, s.idx + 1, some (c :: revCs), ⟨c, d, n⟩ :: s.recs⟩

private theorem length_le_length_encList_bits {m : List Bool} {xs : List (List Bool)}
    (hm : m ∈ xs) : m.length ≤ (encList encBits xs).length := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
    simp only [encList_cons, List.length_append, Cslib.Encoding.length_delimit, encBits_apply]
    rcases List.mem_cons.mp hm with rfl | hrest
    · omega
    · have := ih hrest
      omega

private theorem length_le_length_encList_len (xs : List (List Bool)) :
    xs.length ≤ (encList encBits xs).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.length_cons, encList_cons, List.length_append, Cslib.Encoding.length_delimit]
    omega

private theorem encChunkCIQuery_lengths (q : ChunkCIQuery (List Bool) (List Bool)) :
    (encList encBits q.chunks).length ≤ (encChunkCIQuery q).length ∧
      q.msgNonce.length ≤ (encChunkCIQuery q).length := by
  change _ ≤ (Cslib.Encoding.delimit (encList encBits q.chunks) ++ q.msgNonce).length ∧
    _ ≤ (Cslib.Encoding.delimit (encList encBits q.chunks) ++ q.msgNonce).length
  simp only [List.length_append, Cslib.Encoding.length_delimit]
  omega

private theorem iterate_lowerQueryStep_none
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (k : ℕ) (items : List (List Bool)) (idx : ℕ)
    (recs : List (Forgery (List Bool) (List Bool) (List Bool))) :
    (fun s : LowerQueryState => (s.revCs?.map List.reverse, s.recs)) <$>
      OracleComp.iterate k (lowerQueryStep cfg total qWordLen replyBound)
        ⟨items, idx, none, recs⟩ =
      pure (none, recs) := by
  induction k generalizing items idx with
  | zero => simp
  | succ k ih =>
    simp only [OracleComp.iterate_succ_bind, lowerQueryStep, pure_bind]
    exact ih items.tail (idx + 1)

private theorem interpret_queryChunkListCI_eq_iterate
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (items : List (List Bool)) (offset : ℕ) (revCs : List (List Bool))
    (recs : List (Forgery (List Bool) (List Bool) (List Bool)))
    (hoff : offset + items.length ≤ total)
    (hlen : ∀ m ∈ items, m.length ≤ qWordLen) :
    (fun p : Option (List (List Bool)) × List (Forgery (List Bool) (List Bool) (List Bool)) =>
        (p.1.map (revCs.reverse ++ ·), p.2)) <$>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery replyBound))
        (queryChunkListCI cfg total (items.zipIdx offset) recs) =
      (fun s : LowerQueryState => (s.revCs?.map List.reverse, s.recs)) <$>
        OracleComp.iterate items.length (lowerQueryStep cfg total qWordLen replyBound)
          ⟨items, offset, some revCs, recs⟩ := by
  induction items generalizing offset revCs recs with
  | nil => simp [queryChunkListCI]
  | cons m rest ih =>
    have hmin : min offset total = offset := Nat.min_eq_left (by simp at hoff; omega)
    have htake : List.take qWordLen m = m := List.take_of_length_le (hlen m List.mem_cons_self)
    simp only [List.zipIdx_cons, queryChunkListCI, List.length_cons, OracleComp.iterate_succ_bind,
      lowerQueryStep, List.headD_cons, List.tail_cons, hmin, htake, OracleComp.interpret_bind,
      ProbOracleComp.interpret_query, map_bind, bind_assoc]
    congr 1
    funext opt
    cases opt with
    | none =>
      simpa using (iterate_lowerQueryStep_none cfg total qWordLen replyBound rest.length rest
        (offset + 1) recs).symm
    | some c =>
      dsimp only
      have hStep := ih (offset + 1) (c :: revCs)
        (⟨c, cfg.ad offset (offset + 1 == total), cfg.nonce offset (offset + 1 == total)⟩ :: recs)
        (by simp at hoff; omega) (fun x hx => hlen x (List.mem_cons_of_mem _ hx))
      rw [pure_bind, ← hStep]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, ← bind_pure_comp,
        bind_assoc, pure_bind, Option.map_map, Function.comp_def, List.reverse_cons,
        List.append_assoc, List.singleton_append]

private theorem interpret_run_interpret_state
    {ι κ State α : Type} {spec : OracleSpec ι} {target : OracleSpec κ}
    {m : Type → Type*} [Monad m] [LawfulMonad m]
    (handler : (q : ι) → StateT State (OracleComp target) (spec q))
    (oracle : (q : κ) → m (target q))
    (program : OracleComp spec α) (s : State) :
    OracleComp.interpret oracle ((OracleComp.interpret handler program).run s) =
      (OracleComp.interpret (m := StateT State m)
        (fun q st => OracleComp.interpret oracle ((handler q).run st)) program).run s := by
  induction program using OracleComp.induction generalizing s with
  | pure a => simp
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind]
    congr 1
    funext p
    exact ih p.1 p.2

private theorem length_encLowerQueryState (s : LowerQueryState) :
    (encLowerQueryState s).length =
      2 * (encList encBits s.items).length + 1 + (2 * s.idx + 1) +
        (2 * (encSilentOption (encList encBits) s.revCs?).length + 1) +
        (encList (encForgery encBits encBits encBits) s.recs).length := by
  change (Cslib.Encoding.delimit (encList encBits s.items) ++
    (Cslib.Encoding.delimit (List.replicate s.idx true) ++
      (Cslib.Encoding.delimit (encSilentOption (encList encBits) s.revCs?) ++
        encList (encForgery encBits encBits encBits) s.recs))).length = _
  simp only [List.length_append, Cslib.Encoding.length_delimit, List.length_replicate]
  omega

private theorem length_encForgery_bits (f : Forgery (List Bool) (List Bool) (List Bool)) :
    (encForgery encBits encBits encBits f).length =
      2 * f.ct.length + 1 + (2 * f.ad.length + 1) + f.nonce.length := by
  change (Cslib.Encoding.delimit f.ct ++ (Cslib.Encoding.delimit f.ad ++ f.nonce)).length = _
  simp only [List.length_append, Cslib.Encoding.length_delimit]
  omega

private theorem length_encEncQuery_bits (q : EncQuery (List Bool) (List Bool) (List Bool)) :
    (encEncQuery encBits encBits encBits q).length =
      2 * q.msg.length + 1 + (2 * q.ad.length + 1) + q.nonce.length := by
  change (Cslib.Encoding.delimit q.msg ++ (Cslib.Encoding.delimit q.ad ++ q.nonce)).length = _
  simp only [List.length_append, Cslib.Encoding.length_delimit]
  omega

private theorem length_encChunkCIRedState
    (st : ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :
    (encChunkCIRedState st).length =
      3 + (2 * (encList encBits st.seenMsgNonces).length + 1) +
        (encList (encForgery encBits encBits encBits) st.records).length := by
  change (Cslib.Encoding.delimit [st.ok] ++
    (Cslib.Encoding.delimit (encList encBits st.seenMsgNonces) ++
      encList (encForgery encBits encBits encBits) st.records)).length = _
  simp only [List.length_append, Cslib.Encoding.length_delimit, List.length_cons, List.length_nil]
  omega

private theorem schedule_cap_bounds {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    {cN dN cD dD cR dR : ℕ}
    (hNPoly : ∀ p : (α × List Bool) × ℕ × Bool,
      (encBits (((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)).length ≤
        cN * ((encChunkScheduleInput input p).length + 1) ^ dN)
    (hDPoly : ∀ p : (α × List Bool) × ℕ × Bool,
      (encBits (((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)).length ≤
        cD * ((encChunkScheduleInput input p).length + 1) ^ dD)
    (hRPoly : ∀ p : α × EncQuery (List Bool) (List Bool) (List Bool),
      (encUnary (replyBound p.1 p.2)).length ≤
        cR * ((encProd input (encEncQuery encBits encBits encBits) p).length + 1) ^ dR)
    (a : α) (q : ChunkCIQuery (List Bool) (List Bool)) :
    let w := (encChunkCIQuery q).length
    let nCap := cN * (2 * (2 * (input a).length + 1 + w) + 1 + (2 * w + 1 + 1) + 1) ^ dN
    let dCap := cD * (2 * (2 * (input a).length + 1 + w) + 1 + (2 * w + 1 + 1) + 1) ^ dD
    let rCap := cR * (2 * (input a).length + 1 + (2 * w + 1 + (2 * dCap + 1) + nCap) + 1) ^ dR
    (∀ i ≤ q.chunks.length, ∀ b, (((mcfg a).atMsg q.msgNonce).nonce i b).length ≤ nCap) ∧
      (∀ i ≤ q.chunks.length, ∀ b, (((mcfg a).atMsg q.msgNonce).ad i b).length ≤ dCap) ∧
      (∀ m, m.length ≤ w → ∀ i ≤ q.chunks.length, ∀ b,
        replyBound a ⟨m, ((mcfg a).atMsg q.msgNonce).ad i b,
          ((mcfg a).atMsg q.msgNonce).nonce i b⟩ ≤ rCap) := by
  have hlen := encChunkCIQuery_lengths q
  have hclen := length_le_length_encList_len q.chunks
  have hN : ∀ i ≤ q.chunks.length, ∀ b, (((mcfg a).atMsg q.msgNonce).nonce i b).length ≤
      cN * (2 * (2 * (input a).length + 1 + (encChunkCIQuery q).length) + 1 +
        (2 * (encChunkCIQuery q).length + 1 + 1) + 1) ^ dN := fun i hi b => by
    have h0 : (((mcfg a).atMsg q.msgNonce).nonce i b).length ≤
        cN * ((encChunkScheduleInput input ((a, q.msgNonce), (i, b))).length + 1) ^ dN := by
      simpa only [encBits_apply] using hNPoly ((a, q.msgNonce), (i, b))
    exact h0.trans (Nat.mul_le_mul_left cN (Nat.pow_le_pow_left (by
      simp only [encChunkScheduleInput, length_encProd, encBits_apply, encUnary_apply,
        encBool_apply, List.length_replicate, List.length_singleton]
      omega) dN))
  have hD : ∀ i ≤ q.chunks.length, ∀ b, (((mcfg a).atMsg q.msgNonce).ad i b).length ≤
      cD * (2 * (2 * (input a).length + 1 + (encChunkCIQuery q).length) + 1 +
        (2 * (encChunkCIQuery q).length + 1 + 1) + 1) ^ dD := fun i hi b => by
    have h0 : (((mcfg a).atMsg q.msgNonce).ad i b).length ≤
        cD * ((encChunkScheduleInput input ((a, q.msgNonce), (i, b))).length + 1) ^ dD := by
      simpa only [encBits_apply] using hDPoly ((a, q.msgNonce), (i, b))
    exact h0.trans (Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (by
      simp only [encChunkScheduleInput, length_encProd, encBits_apply, encUnary_apply,
        encBool_apply, List.length_replicate, List.length_singleton]
      omega) dD))
  refine ⟨hN, hD, fun m hm i hi b => ?_⟩
  have h0 : replyBound a ⟨m, ((mcfg a).atMsg q.msgNonce).ad i b,
      ((mcfg a).atMsg q.msgNonce).nonce i b⟩ ≤
      cR * ((encProd input (encEncQuery encBits encBits encBits)
        (a, ⟨m, ((mcfg a).atMsg q.msgNonce).ad i b,
          ((mcfg a).atMsg q.msgNonce).nonce i b⟩)).length + 1) ^ dR := by
    simpa only [encUnary_apply, List.length_replicate] using
      hRPoly (a, ⟨m, ((mcfg a).atMsg q.msgNonce).ad i b, ((mcfg a).atMsg q.msgNonce).nonce i b⟩)
  refine h0.trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left ?_ dR))
  have hni := hN i hi b
  have hdi := hD i hi b
  simp only [length_encProd, length_encEncQuery_bits]
  omega

private theorem lowerQueryStep_support_bounds
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    {nCap dCap rCap : ℕ}
    (hn : ∀ i ≤ total, ∀ b, (cfg.nonce i b).length ≤ nCap)
    (hd : ∀ i ≤ total, ∀ b, (cfg.ad i b).length ≤ dCap)
    (hr : ∀ m, m.length ≤ qWordLen → ∀ i ≤ total, ∀ b,
      replyBound ⟨m, cfg.ad i b, cfg.nonce i b⟩ ≤ rCap)
    (s next : LowerQueryState)
    (hnext : next ∈ OracleComp.support (lowerQueryStep cfg total qWordLen replyBound s)) :
    (encLowerQueryState next).length ≤
        (encLowerQueryState s).length + 2 + 2 * (2 * rCap + 2) +
          (2 * (2 * rCap + 1 + 2 * dCap + 1 + nCap) + 1) ∧
      (encList (encForgery encBits encBits encBits) next.recs).length ≤
        (encList (encForgery encBits encBits encBits) s.recs).length +
          (2 * (2 * rCap + 1 + 2 * dCap + 1 + nCap) + 1) := by
  have htail : (encList encBits s.items.tail).length ≤ (encList encBits s.items).length := by
    cases h : s.items with
    | nil => simp
    | cons x xs =>
      simp only [List.tail_cons, encList_cons, List.length_append]
      omega
  simp only [lowerQueryStep] at hnext
  cases hrev : s.revCs? with
  | none =>
    simp only [hrev] at hnext
    supp_cases hnext
    simp only [length_encLowerQueryState, hrev]
    omega
  | some revCs =>
    simp only [hrev, lowerEncQuery] at hnext
    supp_cases hnext with ⟨r, hrMem, hnext⟩
    rcases hrMem with ⟨a, ⟨raw, _, rfl⟩, rfl⟩
    have hmLe : (List.take qWordLen (s.items.headD [])).length ≤ qWordLen := List.length_take_le _ _
    have hiLe : min s.idx total ≤ total := Nat.min_le_right _ _
    have hnLe := hn _ hiLe (min s.idx total + 1 == total)
    have hdLe := hd _ hiLe (min s.idx total + 1 == total)
    have hrLe := hr _ hmLe _ hiLe (min s.idx total + 1 == total)
    split_ifs at hnext with hhd
    · supp_cases hnext
      have hcLe : (List.take (replyBound ⟨List.take qWordLen (s.items.headD []),
          cfg.ad (min s.idx total) (min s.idx total + 1 == total),
          cfg.nonce (min s.idx total) (min s.idx total + 1 == total)⟩) raw).tail.length ≤ rCap := by
        rw [List.length_tail]
        have := List.length_take_le (replyBound ⟨List.take qWordLen (s.items.headD []),
          cfg.ad (min s.idx total) (min s.idx total + 1 == total),
          cfg.nonce (min s.idx total) (min s.idx total + 1 == total)⟩) raw
        omega
      simp only [length_encLowerQueryState, hrev, encSilentOption_some, encList_cons,
        List.length_cons, List.length_append, Cslib.Encoding.length_delimit, length_encForgery_bits,
        encBits_apply]
      omega
    · supp_cases hnext
      simp only [length_encLowerQueryState, hrev, encSilentOption_none, encSilentOption_some,
        List.length_nil, List.length_cons]
      omega

private theorem iterate_lowerQueryStep_recs_le
    (cfg : ChunkConfig (List Bool) (List Bool) (List Bool)) (total qWordLen : ℕ)
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    {nCap dCap rCap : ℕ}
    (hn : ∀ i ≤ total, ∀ b, (cfg.nonce i b).length ≤ nCap)
    (hd : ∀ i ≤ total, ∀ b, (cfg.ad i b).length ≤ dCap)
    (hr : ∀ m, m.length ≤ qWordLen → ∀ i ≤ total, ∀ b,
      replyBound ⟨m, cfg.ad i b, cfg.nonce i b⟩ ≤ rCap)
    (k : ℕ) (s₀ next : LowerQueryState)
    (hnext : next ∈ OracleComp.support
      (OracleComp.iterate k (lowerQueryStep cfg total qWordLen replyBound) s₀)) :
    (encList (encForgery encBits encBits encBits) next.recs).length ≤
      (encList (encForgery encBits encBits encBits) s₀.recs).length +
        k * (2 * (2 * rCap + 1 + 2 * dCap + 1 + nCap) + 1) := by
  induction k generalizing s₀ with
  | zero =>
    simp only [OracleComp.iterate_zero] at hnext
    supp_cases hnext
    omega
  | succ k ih =>
    simp only [OracleComp.iterate_succ_bind] at hnext
    supp_cases hnext with ⟨mid, hmid, hrest⟩
    have h1 := (lowerQueryStep_support_bounds cfg total qWordLen replyBound hn hd hr s₀ mid hmid).2
    have h2 := ih mid hrest
    rw [Nat.succ_mul]
    omega

private noncomputable def lowerChunkCIHandler
    (mcfg : MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (req : Unit × List Bool)
    (st : ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp Unit
      (List Bool × ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :=
  match chunkCIQueryDecoder.decode req.2 with
  | none => pure ([], st)
  | some q =>
    let cfg := mcfg.atMsg q.msgNonce
    if st.ok && cfg.validChunks q.chunks && mcfg.validMsgNonce q.msgNonce &&
        !(st.seenMsgNonces.any fun m => m == q.msgNonce) then do
      let sEnd ← OracleComp.iterate q.chunks.length
        (lowerQueryStep cfg q.chunks.length req.2.length replyBound)
        ⟨q.chunks, 0, some [], st.records⟩
      match sEnd.revCs? with
      | some revCs =>
        pure (encSilentOption (encList encBits) (some revCs.reverse),
          ⟨true, q.msgNonce :: st.seenMsgNonces, sEnd.recs⟩)
      | none => pure ([], ⟨false, st.seenMsgNonces, sEnd.recs⟩)
    else
      pure ([], ⟨false, st.seenMsgNonces, st.records⟩)

private theorem lowerChunkCIHandler_eq_interpret
    (mcfg : MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (req : Unit × List Bool)
    (st : ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) :
    lowerChunkCIHandler mcfg replyBound req st =
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery replyBound))
        ((chunkCICodec.functionOracle (chunkCIHandler mcfg) req).run st) := by
  dsimp only [lowerChunkCIHandler, OracleCodec.functionOracle, chunkCICodec]
  cases hdec : chunkCIQueryDecoder.decode req.2 with
  | none => simp [StateT.run_pure]
  | some q =>
    have hqWord : encChunkCIQuery q = req.2 :=
      (chunkCIQueryDecoder.decode_eq_some_iff req.2 q).mp hdec
    have hlen : ∀ m ∈ q.chunks, m.length ≤ req.2.length := fun m hm =>
      (length_le_length_encList_bits hm).trans
        ((encChunkCIQuery_lengths q).1.trans (by rw [hqWord]))
    have hmem : ∀ [Decidable (q.msgNonce ∉ st.seenMsgNonces)],
        (!(st.seenMsgNonces.any fun m => m == q.msgNonce)) =
          decide (q.msgNonce ∉ st.seenMsgNonces) := by
      intro _
      cases h : st.seenMsgNonces.any (fun m => m == q.msgNonce) with
      | true =>
        rw [Bool.not_true, eq_comm, decide_eq_false_iff_not, not_not]
        rcases List.any_eq_true.mp h with ⟨x, hx, hxeq⟩
        exact (beq_iff_eq.mp hxeq) ▸ hx
      | false =>
        rw [Bool.not_false, eq_comm, decide_eq_true_eq]
        intro hIn
        have hEq : (q.msgNonce == q.msgNonce) = true := beq_self_eq_true _
        have hAny : st.seenMsgNonces.any (fun m => m == q.msgNonce) = true :=
          List.any_eq_true.mpr ⟨q.msgNonce, hIn, hEq⟩
        rw [h] at hAny
        cases hAny
    simp only [StateT.run_map]
    change (if _ then _ else _) =
      OracleComp.interpret _ ((fun p => (encSilentOption (encList encBits) p.1, p.2)) <$>
        chunkCIHandler mcfg q st)
    simp only [chunkCIHandler, ← hmem]
    cases hcond : (st.ok && (mcfg.atMsg q.msgNonce).validChunks q.chunks &&
        mcfg.validMsgNonce q.msgNonce && !(st.seenMsgNonces.any fun m => m == q.msgNonce)) with
    | true =>
      simp only [↓reduceIte]
      have hIter := interpret_queryChunkListCI_eq_iterate (mcfg.atMsg q.msgNonce)
        q.chunks.length req.2.length replyBound q.chunks 0 [] st.records (by omega) hlen
      simp only [List.reverse_nil, List.nil_append] at hIter
      have hId :
          (fun p : Option (List (List Bool)) × List (Forgery (List Bool) (List Bool) (List Bool)) =>
            (Option.map (fun x => x) p.1, p.2)) = id := by
        funext ⟨o, r⟩
        cases o <;> rfl
      rw [hId, id_map] at hIter
      simp only [map_bind, OracleComp.interpret_bind]
      rw [hIter, bind_map_left]
      congr 1
      funext sEnd
      cases sEnd.revCs? <;> simp [OracleComp.interpret_pure, encSilentOption_none]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_pure, OracleComp.interpret_pure,
        encSilentOption_none]

private theorem isOraclePPTOn_lowerQueryStep {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hReplyBound : ComputableInPolyTime
      (fun p : α × EncQuery (List Bool) (List Bool) (List Bool) => replyBound p.1 p.2)
      (encProd input (encEncQuery encBits encBits encBits)) encUnary) :
    IsOraclePPTOn
      (encProd (encProd (encProd input encChunkCIQuery) encChunkCIRedState) encLowerQueryState)
      encLowerQueryState
      (fun p => lowerQueryStep ((mcfg p.1.1.1).atMsg p.1.1.2.msgNonce)
        p.1.1.2.chunks.length (encChunkCIQuery p.1.1.2).length (replyBound p.1.1.1) p.2) := by
  have hNonce' : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encProd (encProd input encBits) (encProd encUnary encBool)) encBits := hNonce
  have hAd' : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encProd (encProd input encBits) (encProd encUnary encBool)) encBits := hAd
  have hqWord : ComputableInPolyTime
      (fun p : ((α × ChunkCIQuery (List Bool) (List Bool)) ×
          ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) × LowerQueryState =>
        (encChunkCIQuery p.1.1.2).length)
      (encProd (encProd (encProd input encChunkCIQuery) encChunkCIRedState) encLowerQueryState)
      encUnary :=
    (ComputableInPolyTime.encoding_length encChunkCIQuery).comp (by realize_ppt)
  have hSchedArg : ComputableInPolyTime
      (fun p : ((α × ChunkCIQuery (List Bool) (List Bool)) ×
          ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) × LowerQueryState =>
        ((p.1.1.1, p.1.1.2.msgNonce),
          (min p.2.idx p.1.1.2.chunks.length,
            min p.2.idx p.1.1.2.chunks.length + 1 == p.1.1.2.chunks.length)))
      (encProd (encProd (encProd input encChunkCIQuery) encChunkCIRedState) encLowerQueryState)
      (encProd (encProd input encBits) (encProd encUnary encBool)) := by
    realize_ppt
  have hStepN : ComputableInPolyTime
      (fun p : ((α × ChunkCIQuery (List Bool) (List Bool)) ×
          ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) × LowerQueryState =>
        ((mcfg p.1.1.1).atMsg p.1.1.2.msgNonce).nonce
          (min p.2.idx p.1.1.2.chunks.length) (min p.2.idx p.1.1.2.chunks.length + 1 ==
            p.1.1.2.chunks.length))
      (encProd (encProd (encProd input encChunkCIQuery) encChunkCIRedState) encLowerQueryState)
      encBits :=
    hNonce'.comp hSchedArg
  have hStepD : ComputableInPolyTime
      (fun p : ((α × ChunkCIQuery (List Bool) (List Bool)) ×
          ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) × LowerQueryState =>
        ((mcfg p.1.1.1).atMsg p.1.1.2.msgNonce).ad
          (min p.2.idx p.1.1.2.chunks.length) (min p.2.idx p.1.1.2.chunks.length + 1 ==
            p.1.1.2.chunks.length))
      (encProd (encProd (encProd input encChunkCIQuery) encChunkCIRedState) encLowerQueryState)
      encBits :=
    hAd'.comp hSchedArg
  unfold lowerQueryStep lowerEncQuery
  realize_ppt

private theorem isOraclePPTOn_lowerChunkCIHandler {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hValidChunks : ComputableInPolyTime
      (fun p : α × ChunkCIQuery (List Bool) (List Bool) =>
        ((mcfg p.1).atMsg p.2.msgNonce).validChunks p.2.chunks)
      (encProd input encChunkCIQuery) encBool)
    (hValidMsgNonce : ComputableInPolyTime
      (fun p : α × List Bool => (mcfg p.1).validMsgNonce p.2) (encProd input encBits) encBool)
    (hReplyBound : ComputableInPolyTime
      (fun p : α × EncQuery (List Bool) (List Bool) (List Bool) => replyBound p.1 p.2)
      (encProd input (encEncQuery encBits encBits encBits)) encUnary) :
    IsOraclePPTOn (encHandlerCall input (encFinEnum Unit) encChunkCIRedState)
      (encProd encBits encChunkCIRedState)
      (fun ⟨a, req, st⟩ => lowerChunkCIHandler (mcfg a) (replyBound a) req st) := by
  obtain ⟨cN, dN, hNPoly⟩ := hNonce.polyBounded_length.exists_le
  obtain ⟨cD, dD, hDPoly⟩ := hAd.polyBounded_length.exists_le
  obtain ⟨cR, dR, hRPoly⟩ := hReplyBound.polyBounded_length.exists_le
  have hStep := isOraclePPTOn_lowerQueryStep mcfg replyBound hNonce hAd hReplyBound
  let nCap := fun (p : (α × ChunkCIQuery (List Bool) (List Bool)) ×
      ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) =>
    cN * (2 * (2 * (input p.1.1).length + 1 + (encChunkCIQuery p.1.2).length) + 1 +
      (2 * (encChunkCIQuery p.1.2).length + 1 + 1) + 1) ^ dN
  let dCap := fun (p : (α × ChunkCIQuery (List Bool) (List Bool)) ×
      ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) =>
    cD * (2 * (2 * (input p.1.1).length + 1 + (encChunkCIQuery p.1.2).length) + 1 +
      (2 * (encChunkCIQuery p.1.2).length + 1 + 1) + 1) ^ dD
  let rCap := fun (p : (α × ChunkCIQuery (List Bool) (List Bool)) ×
      ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) =>
    cR * (2 * (input p.1.1).length + 1 +
      (2 * (encChunkCIQuery p.1.2).length + 1 + (2 * dCap p + 1) + nCap p) + 1) ^ dR
  let stepGrowth := fun p => 2 + 2 * (2 * rCap p + 2) +
    (2 * (2 * rCap p + 1 + 2 * dCap p + 1 + nCap p) + 1)
  have hStepPoly : PolyBounded
      (fun p => (encProd (encProd input encChunkCIQuery) encChunkCIRedState p).length)
      stepGrowth := by
    dsimp only [stepGrowth, rCap, dCap, nCap]
    growth_poly
  have hIter : IsOraclePPTOn (encProd (encProd input encChunkCIQuery) encChunkCIRedState)
      encLowerQueryState
      (fun p => OracleComp.iterate p.1.2.chunks.length
        (lowerQueryStep ((mcfg p.1.1).atMsg p.1.2.msgNonce) p.1.2.chunks.length
          (encChunkCIQuery p.1.2).length (replyBound p.1.1))
        ⟨p.1.2.chunks, 0, some [], p.2.records⟩) :=
    IsOraclePPTOn.iterateWith_of_bounded_growth (by realize_ppt)
      (by realize_ppt) hStep hStepPoly fun p s next hnext => by
        obtain ⟨hN, hD, hR⟩ := schedule_cap_bounds mcfg replyBound hNPoly hDPoly hRPoly p.1.1 p.1.2
        have hB := (lowerQueryStep_support_bounds _ _ _ _ hN hD hR s next hnext).1
        dsimp only [stepGrowth, rCap, dCap, nCap]
        omega
  have hDec : ComputableInPolyTime
      (fun x : α × (Unit × List Bool) ×
          ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool) =>
        chunkCIQueryDecoder.decode x.2.1.2)
      (encHandlerCall input (encFinEnum Unit) encChunkCIRedState)
      (encSilentOption encChunkCIQuery) :=
    chunkCIQueryDecoder.computable.comp (by realize_ppt [encHandlerCall])
  have hEq : (fun x : α × (Unit × List Bool) ×
        ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool) =>
      lowerChunkCIHandler (mcfg x.1) (replyBound x.1) x.2.1 x.2.2) =
    (fun x =>
      match chunkCIQueryDecoder.decode x.2.1.2 with
      | none => pure ([], x.2.2)
      | some q =>
        let cfg := (mcfg x.1).atMsg q.msgNonce
        if x.2.2.ok && cfg.validChunks q.chunks && (mcfg x.1).validMsgNonce q.msgNonce &&
            !(x.2.2.seenMsgNonces.any fun m => m == q.msgNonce) then do
          let sEnd ← OracleComp.iterate q.chunks.length
            (lowerQueryStep cfg q.chunks.length (encChunkCIQuery q).length (replyBound x.1))
            ⟨q.chunks, 0, some [], x.2.2.records⟩
          match sEnd.revCs? with
          | some revCs =>
            pure (encSilentOption (encList encBits) (some revCs.reverse),
              ⟨true, q.msgNonce :: x.2.2.seenMsgNonces, sEnd.recs⟩)
          | none => pure ([], ⟨false, x.2.2.seenMsgNonces, sEnd.recs⟩)
        else
          pure ([], ⟨false, x.2.2.seenMsgNonces, x.2.2.records⟩)) := by
    funext ⟨a, req, st⟩
    dsimp only [lowerChunkCIHandler]
    cases h : chunkCIQueryDecoder.decode req.2 with
    | none => rfl
    | some q => rw [← (chunkCIQueryDecoder.decode_eq_some_iff req.2 q).mp h]
  rw [hEq]
  realize_ppt [encHandlerCall]

private theorem computableInPolyTime_findForgedChunk {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits) :
    ComputableInPolyTime
      (fun p : (α × ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) ×
          ChunkCiphertext (List Bool) (List Bool) =>
        findForgedChunk ((mcfg p.1.1).atMsg p.2.msgNonce) p.1.2.records p.2.chunks)
      (encProd (encProd input encChunkCIRedState) encChunkCiphertext)
      (encSilentOption (encForgery encBits encBits encBits)) := by
  have hNonce' : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encProd (encProd input encBits) (encProd encUnary encBool)) encBits := hNonce
  have hAd' : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encProd (encProd input encBits) (encProd encUnary encBool)) encBits := hAd
  have heq : (fun p : (α × ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) ×
        ChunkCiphertext (List Bool) (List Bool) =>
      findForgedChunk ((mcfg p.1.1).atMsg p.2.msgNonce) p.1.2.records p.2.chunks) =
    (fun p =>
      (p.2.chunks.zipIdx.map fun q =>
        let isFinal := q.2 + 1 == p.2.chunks.length
        Forgery.mk q.1 (((mcfg p.1.1).atMsg p.2.msgNonce).ad q.2 isFinal)
          (((mcfg p.1.1).atMsg p.2.msgNonce).nonce q.2 isFinal)).find?
        (fun r => !(p.1.2.records.any fun g => g == r))) := by
    funext ⟨⟨a, st⟩, ct⟩
    dsimp only [findForgedChunk]
    congr 1
    funext r
    cases h : st.records.any (fun g => g == r) with
    | true =>
      simp only [Bool.not_true, decide_eq_false_iff_not, not_not]
      rcases List.any_eq_true.mp h with ⟨g, hg, hgeq⟩
      exact (beq_iff_eq.mp hgeq) ▸ hg
    | false =>
      simp only [Bool.not_false, decide_eq_true_eq]
      intro hIn
      have hAny : st.records.any (fun g => g == r) = true :=
        List.any_eq_true.mpr ⟨r, hIn, beq_self_eq_true r⟩
      rw [h] at hAny
      cases hAny
  rw [heq]
  realize_ppt

private theorem lower_chunkCIToSingleCI_eq {α : Type}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (adversary : α → FunctionOracleComp Unit (Option (ChunkCiphertext (List Bool) (List Bool)))) :
    (fun a =>
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery (replyBound a)))
        (chunkCIToSingleCI (mcfg a) (chunkCICodec.adapt (adversary a)))) =
    (fun a => do
      let (forge?, st) ←
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (lowerChunkCIHandler (mcfg a) (replyBound a)))
          (adversary a)).run ⟨true, [], []⟩
      return match forge? with
        | none => none
        | some ct => findForgedChunk ((mcfg a).atMsg ct.msgNonce) st.records ct.chunks) := by
  funext a
  dsimp only [chunkCIToSingleCI, OracleCodec.adapt]
  rw [ProbOracleComp.interpret_simulate, OracleComp.interpret_bind]
  simp only [OracleComp.interpret_pure]
  have hRunEq :
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
          (lowerEncQuery (replyBound a)))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (fun q =>
              OracleComp.interpret
                (OracleComp.sumHandler
                  (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
                  (chunkCIHandler (mcfg a)))
                (chunkCICodec.functionOracle ProbOracleComp.query q)))
          (adversary a)).run ⟨true, [], []⟩) =
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (lowerChunkCIHandler (mcfg a) (replyBound a)))
        (adversary a)).run ⟨true, [], []⟩ := by
    rw [interpret_run_interpret_state]
    congr 2
    funext q st
    cases q with
    | inl m =>
      simp [OracleComp.sumHandler, StateT.lift, OracleComp.interpret_map,
        ProbOracleComp.interpret_sample, ProbComp.unifFin, OracleComp.interpret_query]
    | inr req =>
      have hAdapt :
          OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (chunkCIHandler (mcfg a)))
            (chunkCICodec.functionOracle ProbOracleComp.query req) =
          chunkCICodec.functionOracle (chunkCIHandler (mcfg a)) req := by
        dsimp only [OracleCodec.functionOracle, chunkCICodec]
        cases hdec : chunkCIQueryDecoder.decode req.2 with
        | none => simp
        | some cq => simp [OracleComp.interpret_map, ProbOracleComp.interpret_query]
      simp only [OracleComp.sumHandler, hAdapt]
      exact (lowerChunkCIHandler_eq_interpret (mcfg a) (replyBound a) req st).symm
  rw [hRunEq]
  congr 1
  funext ⟨forge?, st⟩
  cases forge? <;> rfl

/-- **Direct strict oracle-PPT efficiency certificate for `chunkCIToSingleCI`:** for any
polynomial-time multi-message chunk schedule `mcfg`, polynomial-time reply bound `replyBound`, and
strict oracle-PPT chunked adversary `adversary`, lowering
`chunkCIToSingleCI (mcfg a) (chunkCICodec.adapt (adversary a))` to `FunctionOracleComp Unit` via
`lowerEncQuery` is strict oracle-PPT (`IsOraclePPTOn`). -/
theorem isOraclePPTOn_chunkCIToSingleCI {α : Type} {input : α ↪ List Bool}
    (mcfg : α → MultiChunkConfig (List Bool) (List Bool) (List Bool) (List Bool))
    (replyBound : α → EncQuery (List Bool) (List Bool) (List Bool) → ℕ)
    (adversary : α → FunctionOracleComp Unit (Option (ChunkCiphertext (List Bool) (List Bool))))
    (hNonce : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).nonce p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hAd : ComputableInPolyTime
      (fun p : (α × List Bool) × ℕ × Bool => ((mcfg p.1.1).atMsg p.1.2).ad p.2.1 p.2.2)
      (encChunkScheduleInput input) encBits)
    (hValidChunks : ComputableInPolyTime
      (fun p : α × ChunkCIQuery (List Bool) (List Bool) =>
        ((mcfg p.1).atMsg p.2.msgNonce).validChunks p.2.chunks)
      (encProd input encChunkCIQuery) encBool)
    (hValidMsgNonce : ComputableInPolyTime
      (fun p : α × List Bool => (mcfg p.1).validMsgNonce p.2) (encProd input encBits) encBool)
    (hReplyBound : ComputableInPolyTime
      (fun p : α × EncQuery (List Bool) (List Bool) (List Bool) => replyBound p.1 p.2)
      (encProd input (encEncQuery encBits encBits encBits)) encUnary)
    (hAdv : IsOraclePPTOn input (encSilentOption encChunkCiphertext) adversary) :
    IsOraclePPTOn input (encSilentOption (encForgery encBits encBits encBits))
      (fun a =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (lowerEncQuery (replyBound a)))
          (chunkCIToSingleCI (mcfg a) (chunkCICodec.adapt (adversary a)))) := by
  rw [lower_chunkCIToSingleCI_eq]
  have hHandler := isOraclePPTOn_lowerChunkCIHandler mcfg replyBound hNonce hAd hValidChunks
    hValidMsgNonce hReplyBound
  obtain ⟨cN, dN, hNPoly⟩ := hNonce.polyBounded_length.exists_le
  obtain ⟨cD, dD, hDPoly⟩ := hAd.polyBounded_length.exists_le
  obtain ⟨cR, dR, hRPoly⟩ := hReplyBound.polyBounded_length.exists_le
  let nCap : α → List Bool → ℕ := fun a w =>
    cN * (2 * (2 * (input a).length + 1 + w.length) + 1 + (2 * w.length + 1 + 1) + 1) ^ dN
  let dCap : α → List Bool → ℕ := fun a w =>
    cD * (2 * (2 * (input a).length + 1 + w.length) + 1 + (2 * w.length + 1 + 1) + 1) ^ dD
  let rCap : α → List Bool → ℕ := fun a w =>
    cR * (2 * (input a).length + 1 + (2 * w.length + 1 + (2 * dCap a w + 1) + nCap a w) + 1) ^ dR
  let outerGrowth : α → List Bool → ℕ := fun a w =>
    2 * (2 * w.length + 1) +
      w.length * (2 * (2 * rCap a w + 1 + 2 * dCap a w + 1 + nCap a w) + 1)
  have hOuterPoly : PolyBounded (fun p : α × List Bool => (encProd input encBits p).length)
      (fun p => outerGrowth p.1 p.2) := by
    dsimp only [outerGrowth, rCap, dCap, nCap]
    growth_poly
  have hRun := hAdv.run_interpret_preprocess_open_of_bounded_growth
    (input := input) (operationEncoding := encFinEnum Unit) (stateEncoding := encChunkCIRedState)
    (handler := fun a => lowerChunkCIHandler (mcfg a) (replyBound a))
    (prepare := id) (initial := fun _ => ⟨true, [], []⟩)
    (by realize_ppt) hHandler (.const _) (fun _ _ => True) (fun _ => trivial)
    (growth := outerGrowth) hOuterPoly fun a req st _ res hres => by
      refine ⟨trivial, ?_⟩
      simp only [lowerChunkCIHandler] at hres
      cases hdec : chunkCIQueryDecoder.decode req.2 with
      | none =>
        simp only [hdec] at hres
        supp_cases hres
        dsimp only
        omega
      | some q =>
        simp only [hdec] at hres
        have hqWord : encChunkCIQuery q = req.2 :=
          (chunkCIQueryDecoder.decode_eq_some_iff req.2 q).mp hdec
        have hqLen : (encChunkCIQuery q).length = req.2.length := congrArg List.length hqWord
        have hlen := encChunkCIQuery_lengths q
        have hclen := length_le_length_encList_len q.chunks
        obtain ⟨hN, hD, hR⟩ := schedule_cap_bounds mcfg replyBound hNPoly hDPoly hRPoly a q
        split_ifs at hres with hcond
        · supp_cases hres with ⟨sEnd, hsEnd, hres⟩
          have hRecs := iterate_lowerQueryStep_recs_le ((mcfg a).atMsg q.msgNonce)
            q.chunks.length req.2.length (replyBound a)
            hN hD (by simpa only [hqWord] using hR)
            q.chunks.length ⟨q.chunks, 0, some [], st.records⟩ sEnd hsEnd
          have hmul : q.chunks.length *
              (2 * (2 * rCap a req.2 + 1 + 2 * dCap a req.2 + 1 + nCap a req.2) + 1) ≤
              req.2.length *
              (2 * (2 * rCap a req.2 + 1 + 2 * dCap a req.2 + 1 + nCap a req.2) + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          cases hrev : sEnd.revCs? with
          | none =>
            simp only [hrev] at hres
            supp_cases hres
            simp only [length_encChunkCIRedState, outerGrowth, nCap, dCap, rCap,
              hqWord] at hRecs hmul ⊢
            omega
          | some revCs =>
            simp only [hrev] at hres
            supp_cases hres
            simp only [length_encChunkCIRedState, encList_cons, List.length_append,
              Cslib.Encoding.length_delimit, encBits_apply, outerGrowth, nCap, dCap, rCap,
              hqWord] at hRecs hmul hlen ⊢
            omega
        · supp_cases hres
          simp only [length_encChunkCIRedState]
          omega
  have hPostArg : ComputableInPolyTime
      (fun p : (α × Option (ChunkCiphertext (List Bool) (List Bool)) ×
          ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) ×
          ChunkCiphertext (List Bool) (List Bool) =>
        ((p.1.1, p.1.2.2), p.2))
      (encProd (encProd input (encProd (encSilentOption encChunkCiphertext) encChunkCIRedState))
        encChunkCiphertext)
      (encProd (encProd input encChunkCIRedState) encChunkCiphertext) := by
    realize_ppt
  have hPost : ComputableInPolyTime
      (fun p : (α × Option (ChunkCiphertext (List Bool) (List Bool)) ×
          ChunkCIRedState (List Bool) (List Bool) (List Bool) (List Bool)) ×
          ChunkCiphertext (List Bool) (List Bool) =>
        findForgedChunk ((mcfg p.1.1).atMsg p.2.msgNonce) p.1.2.2.records p.2.chunks)
      (encProd (encProd input (encProd (encSilentOption encChunkCiphertext) encChunkCIRedState))
        encChunkCiphertext)
      (encSilentOption (encForgery encBits encBits encBits)) :=
    (computableInPolyTime_findForgedChunk mcfg hNonce hAd).comp hPostArg
  realize_ppt

end Cslib.Crypto.Protocols.AEAD
