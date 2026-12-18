/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.AEAD.SIV
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict oracle-PPT efficiency certificates for Synthetic-IV (SIV) reductions

This module isolates the Turing-machine encodings and fixed-parameter strict oracle-PPT
(`IsOraclePPTOn`) certificates for the three explicit security reductions in
`CslibFrontier.Crypto.Protocols.AEAD.SIV`:

* `encSIVInput`, `encMRAEQuery`, `encMRAEEncQuery`, and `encMRAEForgery`: framed tuple encodings
  for SIV inputs, MRAE-CPA queries, MRAE INT-CTXT queries, and candidate forgeries.
* `SIVPolyCodec`: syntactic word-level polynomial-time codec bundle connecting typed queries and
  replies to single-channel word oracles under `OracleCodec.adapt` and `OracleCodec.toWord`.
  `SIVPolyCodec` certifies **syntactic word-level PPT runtime** on encoded queries and replies
  (fixed-parameter `IsOraclePPTOn` overhead; it does not certify asymptotic security-parameter
  scaling or hardware timing).
* `isOraclePPTOn_sivCPAToIV`, `isOraclePPTOn_sivCPAToPRF`, and `isOraclePPTOn_sivIntCtxtToPRF`:
  direct `IsOraclePPTOn` certificates for all three Layer-A SIV reductions.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.SIV.encSIVInput`,
  `Cslib.Crypto.Protocols.AEAD.SIV.encMRAEQuery`,
  `Cslib.Crypto.Protocols.AEAD.SIV.encMRAEEncQuery`,
  `Cslib.Crypto.Protocols.AEAD.SIV.encMRAEForgery`: framed encodings for SIV query and forgery
  structures.
* `Cslib.Crypto.Protocols.AEAD.SIV.encSIVReply`,
  `Cslib.Crypto.Protocols.AEAD.SIV.encSIVKeyArg`: named compound encodings for optional `(tag, ct)`
  replies and `(key, tag, payload)` inputs.
* `Cslib.Crypto.Protocols.AEAD.SIV.SIVPolyCodec`: syntactic word-level polynomial-time codec bundle
  for certifying typed SIV oracle reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.SIV.isOraclePPTOn_sivCPAToIV`,
  `Cslib.Crypto.Protocols.AEAD.SIV.isOraclePPTOn_sivCPAToPRF`,
  `Cslib.Crypto.Protocols.AEAD.SIV.isOraclePPTOn_sivIntCtxtToPRF`: fixed-parameter strict
  oracle-PPT certificates for `sivCPAToIV`, `sivCPAToPRF`, and `sivIntCtxtToPRF`.

## References

* [P. Rogaway and T. Shrimpton, *A Provable-Security Treatment of the Key-Wrap Problem*,
  EUROCRYPT 2006][RogawayShrimpton2006], Sections 3–5: SIV MRAE-CPA and INT-CTXT reductions.
* [S. Lucas, *ChaCha20-Poly1305-SIV*, C2SP v0.0.1][C2SPChaCha20Poly1305SIV]: motivates generic SIV
  misuse-resistant encryption and ciphertext integrity.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.SIV

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Framed encodings for SIV domain structures -/

section Encodings

variable {K₂ M D C C' T N X : Type}

/-- Framed tuple encoding of `SIVInput N D M` in declaration order `(nonce, ad, msg)`. -/
enc_structure encSIVInput (encN : N ↪ List Bool) (encD : D ↪ List Bool) (encM : M ↪ List Bool) :
    SIVInput N D M where
  nonce : encN, ad : encD, msg : encM

/-- Framed tuple encoding of `MRAEQuery M D N` in declaration order `(pair, ad, nonce)`. -/
enc_structure encMRAEQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool) (encN : N ↪ List Bool) :
    MRAEQuery M D N where
  pair : (encMessagePair encM), ad : encD, nonce : encN

/-- Framed tuple encoding of `MRAEEncQuery M D N` in declaration order `(msg, ad, nonce)`. -/
enc_structure encMRAEEncQuery (encM : M ↪ List Bool) (encD : D ↪ List Bool)
    (encN : N ↪ List Bool) : MRAEEncQuery M D N where
  msg : encM, ad : encD, nonce : encN

/-- Framed tuple encoding of `MRAEForgery D C N` in declaration order `(ciphertext, ad, nonce)`. -/
enc_structure encMRAEForgery (encD : D ↪ List Bool) (encC : C ↪ List Bool)
    (encN : N ↪ List Bool) : MRAEForgery D C N where
  ciphertext : encC, ad : encD, nonce : encN

/-- Compound encoding of an optional SIV ciphertext reply `Option (T × C')`: `none ↦ []`,
`some (t, c') ↦ true :: encProd encT encC' (t, c')` (with `t` framed). -/
abbrev encSIVReply (encT : T ↪ List Bool) (encC' : C' ↪ List Bool) :
    Option (T × C') ↪ List Bool :=
  encSilentOption (encProd encT encC')

/-- Compound encoding of a `(k₂, t, x)` encryption or decryption argument tuple, framing `k₂` and
`t`. -/
abbrev encSIVKeyArg (encK₂ : K₂ ↪ List Bool) (encT : T ↪ List Bool) (encX : X ↪ List Bool) :
    (K₂ × T × X) ↪ List Bool :=
  encProd encK₂ (encProd encT encX)

end Encodings

section ReductionEncodings

variable {N D M C : Type}

private enc_structure encMRAECPAState (encN : N ↪ List Bool)
    (encD : D ↪ List Bool) (encM : M ↪ List Bool) : MRAECPAState N D M where
  ok : encBool,
  seenLeft : (encList (encSIVInput encN encD encM)),
  seenRight : (encList (encSIVInput encN encD encM))

private enc_structure encMRAERecord (encN : N ↪ List Bool)
    (encD : D ↪ List Bool) (encC : C ↪ List Bool) : MRAERecord N D C where
  nonce : encN, ad : encD, ciphertext : encC

/-! ### 2. `SIVPolyCodec` and shared oracle-PPT helpers -/

/-- A typed single-channel word codec paired with polynomial-time query/reply coders and a reply
truncation cap, used to certify typed SIV oracle reductions with `IsOraclePPTOn`.

`SIVPolyCodec` certifies **syntactic word-level PPT runtime** on encoded queries and replies under
`encQ` and `encR` (fixed-parameter `IsOraclePPTOn` overhead; it does not certify asymptotic
security-parameter scaling or concrete hardware timing). -/
structure SIVPolyCodec (Q R : Type) (encQ : Q ↪ List Bool) (encR : R ↪ List Bool) where
  /-- Underlying `OracleCodec` between typed queries `Q → R` and single-channel word requests. -/
  codec : OracleCodec Unit Q (fun _ => R)
  /-- Polynomial-time query decoder. -/
  hDecodeQuery : ComputableInPolyTime codec.decodeQuery (encProd (encFinEnum Unit) encBits)
    (encSilentOption encQ)
  /-- Polynomial-time query encoder. -/
  hEncodeQuery : ComputableInPolyTime codec.encodeQuery encQ (encProd (encFinEnum Unit) encBits)
  /-- Polynomial-time reply encoder. -/
  hEncodeReply : ComputableInPolyTime (fun p : Q × R => codec.encodeReply p.1 p.2)
    (encProd encQ encR) encBits
  /-- Per-query word-reply truncation cap. -/
  replyCap : Q → ℕ
  /-- Total reply decoder from capped word replies. -/
  decodeReply : Q → List Bool → R
  /-- Polynomial-time reply-cap schedule. -/
  hReplyCap : ComputableInPolyTime replyCap encQ encUnary
  /-- Polynomial-time reply decoder. -/
  hDecodeReply : ComputableInPolyTime (fun p : Q × List Bool => decodeReply p.1 p.2)
    (encProd encQ encBits) encR
  /-- Inhabited fallback query for dead `Option.getD` branches. -/
  defaultQuery : Q

private theorem polyCodec_query_len_le {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : SIVPolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ q : Q, (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
  obtain ⟨c, d, hlen⟩ := pc.hDecodeQuery.polyBounded_length.exists_le
  refine ⟨c * 2 ^ d, d, fun q => ?_⟩
  have h := hlen (pc.codec.encodeQuery q)
  rw [pc.codec.decodeQuery_encodeQuery] at h
  have hunit : (encFinEnum Unit (pc.codec.encodeQuery q).1).length = 0 := by
    cases (pc.codec.encodeQuery q).1
    rfl
  have h2 : (encSilentOption encQ (some q)).length = (encQ q).length + 1 := by enc_len
  have h3 : (encProd (encFinEnum Unit) encBits (pc.codec.encodeQuery q)).length =
      (pc.codec.encodeQuery q).2.length + 1 := by
    rw [length_encProd, hunit, encBits_apply]
    omega
  rw [h2, h3] at h
  have h1 : (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := by
    have heq : (pc.codec.encodeQuery q).2.length + 1 + 1 =
        (pc.codec.encodeQuery q).2.length + 2 :=
      Nat.add_assoc _ 1 1
    rw [heq] at h
    omega
  calc (encQ q).length ≤ c * ((pc.codec.encodeQuery q).2.length + 2) ^ d := h1
    _ ≤ c * (2 * ((pc.codec.encodeQuery q).2.length + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    _ = c * 2 ^ d * ((pc.codec.encodeQuery q).2.length + 1) ^ d := by
        rw [Nat.mul_pow, mul_assoc]

private theorem polyCodec_reply_len_le {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (pc : SIVPolyCodec Q R encQ encR) :
    ∃ c d : ℕ, ∀ (q : Q) (w : List Bool),
      (encR (pc.decodeReply q (List.take (pc.replyCap q) w))).length ≤
        c * ((encQ q).length + 1) ^ d := by
  obtain ⟨cr, dr, hcap⟩ := pc.hReplyCap.polyBounded_length.exists_le
  obtain ⟨cd, dd, hdec⟩ := pc.hDecodeReply.polyBounded_length.exists_le
  refine ⟨cd * (2 + cr) ^ dd, (dr + 1) * dd, fun q w => ?_⟩
  let n := (encQ q).length + 1
  have hw : (List.take (pc.replyCap q) w).length ≤ cr * n ^ dr := (List.length_take_le _ _).trans
    (by simpa only [encUnary_apply, List.length_replicate] using hcap q)
  have h1 : n ≤ n ^ (dr + 1) := Nat.le_self_pow (Nat.succ_ne_zero dr) n
  have h2 : cr * n ^ dr ≤ cr * n ^ (dr + 1) :=
    Nat.mul_le_mul_left cr (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dr))
  have hbase : (encProd encQ encBits (q, List.take (pc.replyCap q) w)).length + 1 ≤
      (2 + cr) * n ^ (dr + 1) := by
    rw [Nat.add_mul]
    enc_len
  exact (hdec (q, List.take (pc.replyCap q) w)).trans
    ((Nat.mul_le_mul_left cd (Nat.pow_le_pow_left hbase dd)).trans_eq
      (by rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]))

private theorem simulate_run_interpret {Q₁ Q₂ Q₃ S α : Type}
    {spec₁ : OracleSpec Q₁} {spec₂ : OracleSpec Q₂} {spec₃ : OracleSpec Q₃}
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (program : ProbOracleComp spec₁ α) (s : S) :
    ProbOracleComp.simulate sim
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h)
        program).run s) =
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun q st => ProbOracleComp.simulate sim (h q st)))
        program).run s := by
  induction program using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q next ih =>
    change ProbOracleComp.simulate sim
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h)
        (OracleComp.query q >>= next)).run s) =
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun q st => ProbOracleComp.simulate sim (h q st)))
        (OracleComp.query q >>= next)).run s
    cases q with
    | inl m =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        StateT.run_lift, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
      exact congrArg _ (funext fun ⟨r, s'⟩ => ih r s')
    | inr q =>
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        ProbOracleComp.simulate_bind]
      exact congrArg _ (funext fun ⟨r, s'⟩ => ih r s')

private theorem simulate_functionOracle {Q₁ Q₂ Q₃ R₁ S : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Unit Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) R₁) (req : Unit × List Bool) (s : S) :
    ProbOracleComp.simulate sim
      (c.functionOracle (m := StateT S (ProbOracleComp spec₂)) h req s) =
      c.functionOracle (m := StateT S (ProbOracleComp spec₃))
        (fun q st => ProbOracleComp.simulate sim (h q st)) req s := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q =>
    dsimp only
    let h' : StateT S (ProbOracleComp spec₃) R₁ := fun st => ProbOracleComp.simulate sim (h q st)
    change ProbOracleComp.simulate sim ((c.encodeReply q <$> h q).run s) =
      (c.encodeReply q <$> h').run s
    rw [StateT.run_map, StateT.run_map, ProbOracleComp.simulate_map]
    rfl

private theorem run_functionOracle_bounded_growth
    {Caller Q R α State : Type} {input : Caller ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    {encOut : α ↪ List Bool} {encSt : State ↪ List Bool}
    (pcIn : SIVPolyCodec Q R encQ encR)
    {AWord : FunctionOracleComp Unit α}
    (hA : IsOraclePPTOn encUnit encOut fun _ => AWord)
    {typed : Caller → Q → StateT State (FunctionOracleComp Unit) R}
    (htyped : IsOraclePPTOn (encProd input (encProd encQ encSt)) (encProd encR encSt)
      fun p => typed p.1 p.2.1 p.2.2)
    (init : State) (growth : Caller → List Bool → ℕ)
    (hgrowth : PolyBounded (fun p : Caller × List Bool => (encProd input encBits p).length)
      fun p => growth p.1 p.2)
    (hpreserve : ∀ caller q st, ∀ res ∈ OracleComp.support (typed caller q st),
      (encSt res.2).length ≤ (encSt st).length + growth caller (pcIn.codec.encodeQuery q).2) :
    IsOraclePPTOn input (encProd encOut encSt) fun caller =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (pcIn.codec.functionOracle (typed caller))) AWord).run init := by
  have hhandler := IsOraclePPTOn.functionOracle_state (Caller := Caller)
    (input := input) (opEncoding := encFinEnum Unit) (typed := typed)
    pcIn.codec pcIn.defaultQuery pcIn.hDecodeQuery pcIn.hEncodeReply htyped
  refine hA.run_interpret_preprocess_open_of_bounded_growth
    (input := input) (prepare := fun _ => ()) (initial := fun _ => init)
    (growth := growth) (.const ()) hhandler (.const init)
    (fun _ _ => True) (fun _ => trivial) hgrowth ?_
  intro caller req st _ res hres
  unfold OracleCodec.functionOracle at hres
  cases hd : pcIn.codec.decodeQuery req with
  | none =>
    simp only [hd] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨trivial, Nat.le_add_right _ _⟩
  | some q =>
    simp only [hd] at hres
    change res ∈ OracleComp.support ((pcIn.codec.encodeReply q <$> typed caller q).run st) at hres
    rw [StateT.run_map] at hres
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hreq := (pcIn.codec.decodeQuery_eq_some_iff req q).mp hd
    rw [← hreq]
    exact ⟨trivial, hpreserve caller q st raw hraw⟩

private theorem computableInPolyTime_mraeCPAAdmissible
    {Caller M D N : Type} [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {input : Caller ↪ List Bool} {encM : M ↪ List Bool}
    {encD : D ↪ List Bool} {encN : N ↪ List Bool}
    {valid : M → M → Bool} {validNonce : N → Bool}
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    ComputableInPolyTime
      (fun p : Caller × MRAEQuery M D N × MRAECPAState N D M =>
        mraeCPAAdmissible valid validNonce p.2.1 p.2.2)
      (encProd input (encProd (encMRAEQuery encM encD encN) (encMRAECPAState encN encD encM)))
      encBool := by
  realize_ppt [mraeCPAAdmissible]

private theorem mraeCPAStateStep_len_le
    {M D N : Type} {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encN : N ↪ List Bool}
    (q : MRAEQuery M D N) (st : MRAECPAState N D M) :
    (encMRAECPAState encN encD encM (mraeCPAStateStep q st)).length ≤
      (encMRAECPAState encN encD encM st).length + 32 * (encMRAEQuery encM encD encN q).length +
        32 := by
  have hM₀ : (encM q.pair.msg₀).length ≤ (encMRAEQuery encM encD encN q).length := by
    enc_len [encMRAEQuery_apply, encMessagePair, encOfEquiv_apply, MessagePair.equivProd,
      Equiv.coe_fn_mk]
  have hM₁ : (encM q.pair.msg₁).length ≤ (encMRAEQuery encM encD encN q).length := by
    enc_len [encMRAEQuery_apply, encMessagePair, encOfEquiv_apply, MessagePair.equivProd,
      Equiv.coe_fn_mk]
  have hD : (encD q.ad).length ≤ (encMRAEQuery encM encD encN q).length := by
    enc_len [encMRAEQuery_apply]
  have hN : (encN q.nonce).length ≤ (encMRAEQuery encM encD encN q).length := by
    enc_len [encMRAEQuery_apply]
  enc_len [encMRAECPAState_apply, encSIVInput_apply, mraeCPAStateStep]

/-! ### 3. Fixed-parameter strict oracle-PPT certificates for SIV reductions -/

section ReductionCertificates

variable {K₂ M D T C' N : Type}

private theorem isOraclePPTOn_condQuery {α Q R γ : Type} {encA : α ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool} {encG : γ ↪ List Bool}
    (pcOut : SIVPolyCodec Q R encQ encR)
    {cond : α → Bool} {prep : α → Q} {post : α → R → γ} {fallback : α → γ}
    (hCond : ComputableInPolyTime cond encA encBool)
    (hPrep : ComputableInPolyTime prep encA encQ)
    (hPost : ComputableInPolyTime (fun p : α × R => post p.1 p.2) (encProd encA encR) encG)
    (hFall : ComputableInPolyTime fallback encA encG) :
    IsOraclePPTOn encA encG fun a =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (if cond a then do
          let r ← ProbOracleComp.query (spec := fun _ : Q => R) (prep a)
          pure (post a r)
        else
          pure (fallback a)) := by
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  refine (IsOraclePPTOn.cond hCond ((hQueryWord.preprocess hPrep).map_with hPost)
    (no := fun a => pure (fallback a)) (by realize_ppt)).of_eq fun a => ?_
  by_cases hcond : cond a = true
  · simp only [hcond, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_query,
      OracleCodec.toWord_pure, map_eq_bind_pure_comp, Function.comp_def]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem isOraclePPTOn_sivCPAToIVHandler [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encT : T ↪ List Bool}
    {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : SIVPolyCodec (MessagePair M) (Option (T × C'))
      (encMessagePair encM) (encSIVReply encT encC'))
    (valid : M → M → Bool) (validNonce : N → Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    IsOraclePPTOn
      (encProd encUnit (encProd (encMRAEQuery encM encD encN) (encMRAECPAState encN encD encM)))
      (encProd (encSIVReply encT encC') (encMRAECPAState encN encD encM))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivCPAToIVHandler valid validNonce p.2.1 p.2.2) :=
  isOraclePPTOn_condQuery pcOut
    (computableInPolyTime_mraeCPAAdmissible (input := encUnit) (encM := encM)
      (encD := encD) (encN := encN) hValid hValidNonce)
    (by realize_ppt) (by realize_ppt [mraeCPAStateStep]) (by realize_ppt)

/-- **Fixed-parameter strict oracle-PPT certificate for `sivCPAToIV`**: given polynomial-time
validity checks and syntactic word codecs for the MRAE-CPA (`pcIn`) and IV-CPA (`pcOut`) oracles,
translating `sivCPAToIV` to word queries via `pcOut.codec.toWord` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_sivCPAToIV [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encT : T ↪ List Bool}
    {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcIn : SIVPolyCodec (MRAEQuery M D N) (Option (T × C'))
      (encMRAEQuery encM encD encN) (encSIVReply encT encC'))
    (pcOut : SIVPolyCodec (MessagePair M) (Option (T × C'))
      (encMessagePair encM) (encSIVReply encT encC'))
    (valid : M → M → Bool) (validNonce : N → Bool)
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool)
    {AWord : FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivCPAToIV valid validNonce (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_sivCPAToIVHandler (D := D) (N := N) (encD := encD) (encN := encN)
    pcOut valid validNonce hValid hValidNonce
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  let growth (_ : Unit) (w : List Bool) : ℕ := 32 * (cq * (w.length + 1) ^ dq) + 32
  have hRun := run_functionOracle_bounded_growth (input := encUnit) pcIn hA
    (typed := fun _ q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (sivCPAToIVHandler valid validNonce q st))
    hTyped (⟨true, [], []⟩ : MRAECPAState N D M) growth
    (by
      dsimp only [growth]
      growth_poly)
    fun _ q st res hres => by
      dsimp only [sivCPAToIVHandler] at hres
      split_ifs at hres
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
          OracleCodec.queryWord, OracleComp.mem_supportWith_bind_iff] at hres
        obtain ⟨_, _, hres⟩ := hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        have hstep := mraeCPAStateStep_len_le (encM := encM) (encD := encD) (encN := encN) q st
        have hQ := hqLen q
        dsimp only [growth]
        omega
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encMRAECPAState_apply, growth]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [sivCPAToIV, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, simulate_run_interpret, OracleCodec.interpret_adapt,
    map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]

private theorem isOraclePPTOn_sivCPAToPRFHandler [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : SIVPolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (enc : K₂ → T → M → C') (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (hEnc : ComputableInPolyTime (fun p : K₂ × T × M => enc p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encM) encC')
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    IsOraclePPTOn
      (encProd encK₂ (encProd (encMRAEQuery encM encD encN) (encMRAECPAState encN encD encM)))
      (encProd (encSIVReply encT encC') (encMRAECPAState encN encD encM))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivCPAToPRFHandler enc valid validNonce p.1 b p.2.1 p.2.2) := by
  refine (isOraclePPTOn_condQuery pcOut
    (computableInPolyTime_mraeCPAAdmissible (input := encK₂) (encM := encM)
      (encD := encD) (encN := encN) hValid hValidNonce)
    (prep := fun p => ⟨p.2.1.nonce, p.2.1.ad, if b then p.2.1.pair.msg₁ else p.2.1.pair.msg₀⟩)
    (by realize_ppt)
    (post := fun p t => (some (t, enc p.1 t (if b then p.2.1.pair.msg₁ else p.2.1.pair.msg₀)),
      mraeCPAStateStep p.2.1 p.2.2))
    (by realize_ppt [mraeCPAStateStep])
    (fallback := fun p => (none, ⟨false, p.2.2.seenLeft, p.2.2.seenRight⟩))
    (by realize_ppt)).of_eq ?_
  rintro ⟨k₂, q, st⟩
  simp only [sivCPAToPRFHandler, MessagePair.select, Bool.cond_eq_ite]

/-- **Fixed-parameter strict oracle-PPT certificate for `sivCPAToPRF`**: given polynomial-time
encryption, key sampling, validity checks, and syntactic word codecs for the MRAE-CPA (`pcIn`) and
PRF (`pcOut`) oracles, translating `sivCPAToPRF` to word queries preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_sivCPAToPRF [DecidableEq N] [DecidableEq D] [DecidableEq M]
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcIn : SIVPolyCodec (MRAEQuery M D N) (Option (T × C'))
      (encMRAEQuery encM encD encN) (encSIVReply encT encC'))
    (pcOut : SIVPolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (enc : K₂ → T → M → C') (sampleK₂ : ProbComp K₂)
    (valid : M → M → Bool) (validNonce : N → Bool) (b : Bool)
    (hSampleK₂ : IsPPTOn encUnit encK₂ fun _ => sampleK₂)
    (hEnc : ComputableInPolyTime (fun p : K₂ × T × M => enc p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encM) encC')
    (hValid : ComputableInPolyTime (fun p : M × M => valid p.1 p.2) (encProd encM encM) encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool)
    {AWord : FunctionOracleComp Unit Bool}
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivCPAToPRF enc sampleK₂ valid validNonce b (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_sivCPAToPRFHandler pcOut enc valid validNonce b
    hEnc hValid hValidNonce
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  let growth (_ : K₂) (w : List Bool) : ℕ := 32 * (cq * (w.length + 1) ^ dq) + 32
  have hRun := run_functionOracle_bounded_growth (input := encK₂) pcIn hA
    (typed := fun k₂ q st => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (sivCPAToPRFHandler enc valid validNonce k₂ b q st))
    hTyped (⟨true, [], []⟩ : MRAECPAState N D M) growth
    (by
      dsimp only [growth]
      growth_poly)
    fun k₂ q st res hres => by
      dsimp only [sivCPAToPRFHandler] at hres
      split_ifs at hres
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
          OracleCodec.queryWord, OracleComp.mem_supportWith_bind_iff] at hres
        obtain ⟨_, _, hres⟩ := hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        have hstep := mraeCPAStateStep_len_le (encM := encM) (encD := encD) (encN := encN) q st
        have hQ := hqLen q
        dsimp only [growth]
        omega
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        enc_len [encMRAECPAState_apply, growth]
  have hCont := hRun.map (f := fun r => r.2.ok && r.1) (by realize_ppt)
  refine ((hSampleK₂.isOraclePPTOn (Operation := Unit)).bind hCont).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [sivCPAToPRF, OracleCodec.toWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, simulate_run_interpret,
    OracleCodec.interpret_adapt, map_eq_bind_pure_comp, Function.comp_def]
  simp_rw [simulate_functionOracle]

private theorem isOraclePPTOn_sivIntCtxtToPRFHandler
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : SIVPolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (enc : K₂ → T → M → C') (validMsg : M → Bool) (validNonce : N → Bool)
    (hEnc : ComputableInPolyTime (fun p : K₂ × T × M => enc p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encM) encC')
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    IsOraclePPTOn
      (encProd encK₂ (encProd (encMRAEEncQuery encM encD encN)
        (encList (encMRAERecord encN encD (encProd encT encC')))))
      (encProd (encSIVReply encT encC')
        (encList (encMRAERecord encN encD (encProd encT encC'))))
      fun p => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivIntCtxtToPRFHandler enc validMsg validNonce p.1 p.2.1 p.2.2) :=
  isOraclePPTOn_condQuery pcOut (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)

private def sivIntCtxtFinishWord
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encT : T ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : SIVPolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (dec : K₂ → T → C' → M) (validNonce : N → Bool)
    (k₂ : K₂) (r : MRAEForgery D (T × C') N × List (MRAERecord N D (T × C'))) :
    FunctionOracleComp Unit Bool :=
  if validNonce r.1.nonce && decide (⟨r.1.nonce, r.1.ad, r.1.ciphertext⟩ ∉ r.2) then
    (fun tCheck => decide (tCheck = r.1.ciphertext.1)) <$>
      pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply
        ⟨r.1.nonce, r.1.ad, dec k₂ r.1.ciphertext.1 r.1.ciphertext.2⟩
  else
    pure false

private theorem isOraclePPTOn_sivIntCtxtFinish
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcOut : SIVPolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (dec : K₂ → T → C' → M) (validNonce : N → Bool)
    (hDec : ComputableInPolyTime (fun p : K₂ × T × C' => dec p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encC') encM)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool) :
    IsOraclePPTOn
      (encProd encK₂ (encProd (encMRAEForgery encD (encProd encT encC') encN)
        (encList (encMRAERecord encN encD (encProd encT encC')))))
      encBool (fun p => sivIntCtxtFinishWord pcOut dec validNonce p.1 p.2) := by
  have hQueryWord :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  exact IsOraclePPTOn.cond (by realize_ppt)
    ((hQueryWord.preprocess (by realize_ppt)).map_with (by realize_ppt)) (by realize_ppt)

private theorem sivIntCtxtRecord_len_le
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    {enc : K₂ → T → M → C'} {ce de ct dt B KBound : ℕ}
    (heLen : ∀ p : K₂ × T × M,
      (encC' (enc p.1 p.2.1 p.2.2)).length ≤
        ce * ((encSIVKeyArg encK₂ encT encM p).length + 1) ^ de)
    {k₂ : K₂} (hk : (encK₂ k₂).length ≤ KBound)
    {q : MRAEEncQuery M D N} (hQ : (encMRAEEncQuery encM encD encN q).length ≤ B)
    {t : T} (ht : (encT t).length ≤
      ct * ((encSIVInput encN encD encM ⟨q.nonce, q.ad, q.msg⟩).length + 1) ^ dt) :
    (encMRAERecord encN encD (encProd encT encC') ⟨q.nonce, q.ad, (t, enc k₂ t q.msg)⟩).length ≤
      4 * B + 2 * (ct * (5 * B + 8) ^ dt) +
        ce * (2 * KBound + 2 * (ct * (5 * B + 8) ^ dt) + B + 4) ^ de + 8 := by
  have hM : (encM q.msg).length ≤ B := by enc_len [encMRAEEncQuery_apply] at hQ ⊢
  have hD : (encD q.ad).length ≤ B := by enc_len [encMRAEEncQuery_apply] at hQ ⊢
  have hN : (encN q.nonce).length ≤ B := by enc_len [encMRAEEncQuery_apply] at hQ ⊢
  have htB : (encT t).length ≤ ct * (5 * B + 8) ^ dt :=
    ht.trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by enc_len [encSIVInput_apply]) dt))
  have hcB : (encC' (enc k₂ t q.msg)).length ≤
      ce * (2 * KBound + 2 * (ct * (5 * B + 8) ^ dt) + B + 4) ^ de := by
    refine (heLen (k₂, t, q.msg)).trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left ?_ de))
    enc_len
  enc_len [encMRAERecord_apply]

/-- **Fixed-parameter strict oracle-PPT certificate for `sivIntCtxtToPRF`**: given polynomial-time
encryption, decryption, key sampling, validity checks, and syntactic word codecs for the MRAE
INT-CTXT (`pcIn`) and PRF (`pcOut`) oracles, translating `sivIntCtxtToPRF` to word queries
preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_sivIntCtxtToPRF
    [DecidableEq N] [DecidableEq D] [DecidableEq T] [DecidableEq C']
    {encK₂ : K₂ ↪ List Bool} {encM : M ↪ List Bool} {encD : D ↪ List Bool}
    {encT : T ↪ List Bool} {encC' : C' ↪ List Bool} {encN : N ↪ List Bool}
    (pcIn : SIVPolyCodec (MRAEEncQuery M D N) (Option (T × C'))
      (encMRAEEncQuery encM encD encN) (encSIVReply encT encC'))
    (pcOut : SIVPolyCodec (SIVInput N D M) T (encSIVInput encN encD encM) encT)
    (enc : K₂ → T → M → C') (dec : K₂ → T → C' → M) (sampleK₂ : ProbComp K₂)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (hSampleK₂ : IsPPTOn encUnit encK₂ fun _ => sampleK₂)
    (hEnc : ComputableInPolyTime (fun p : K₂ × T × M => enc p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encM) encC')
    (hDec : ComputableInPolyTime (fun p : K₂ × T × C' => dec p.1 p.2.1 p.2.2)
      (encSIVKeyArg encK₂ encT encC') encM)
    (hValidMsg : ComputableInPolyTime validMsg encM encBool)
    (hValidNonce : ComputableInPolyTime validNonce encN encBool)
    {AWord : FunctionOracleComp Unit (MRAEForgery D (T × C') N)}
    (hA : IsOraclePPTOn encUnit (encMRAEForgery encD (encProd encT encC') encN) fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (sivIntCtxtToPRF enc dec sampleK₂ validMsg validNonce (pcIn.codec.adapt AWord)) := by
  have hTyped := isOraclePPTOn_sivIntCtxtToPRFHandler pcOut enc validMsg validNonce
    hEnc hValidMsg hValidNonce
  have hFin := isOraclePPTOn_sivIntCtxtFinish pcOut dec validNonce hDec hValidNonce
  obtain ⟨cq, dq, hqLen⟩ := polyCodec_query_len_le pcIn
  obtain ⟨ct, dt, htLen⟩ := polyCodec_reply_len_le pcOut
  obtain ⟨ce, de, heLen⟩ := hEnc.polyBounded_length.exists_le
  let qB (w : List Bool) : ℕ := cq * (w.length + 1) ^ dq
  let growth (k₂ : K₂) (w : List Bool) : ℕ :=
    2 * (4 * qB w + 2 * (ct * (5 * qB w + 8) ^ dt) +
      ce * (2 * (encK₂ k₂).length + 2 * (ct * (5 * qB w + 8) ^ dt) + qB w + 4) ^ de + 8) + 2
  have hRun := run_functionOracle_bounded_growth (input := encK₂) pcIn hA
    (typed := fun k₂ q log => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
      (sivIntCtxtToPRFHandler enc validMsg validNonce k₂ q log))
    hTyped ([] : List (MRAERecord N D (T × C'))) growth
    (by
      dsimp only [growth, qB]
      growth_poly)
    fun k₂ q log res hres => by
      dsimp only [sivIntCtxtToPRFHandler] at hres
      split_ifs at hres
      · simp only [OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
          OracleCodec.queryWord] at hres
        supp_cases hres with ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl⟩
        have hrec := sivIntCtxtRecord_len_le heLen (KBound := (encK₂ k₂).length) le_rfl (hqLen q)
          (htLen ⟨q.nonce, q.ad, q.msg⟩ w)
        enc_len [growth, qB]
      · simp only [OracleCodec.toWord_pure] at hres
        obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
        exact Nat.le_add_right _ _
  have hCont := hRun.bind_with (second := sivIntCtxtFinishWord pcOut dec validNonce) hFin
  refine ((hSampleK₂.isOraclePPTOn (Operation := Unit)).bind hCont).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [sivIntCtxtToPRF, sivIntCtxtFinishWord, OracleCodec.toWord,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, simulate_run_interpret,
    OracleCodec.interpret_adapt]
  simp_rw [simulate_functionOracle]
  refine congrArg (Bind.bind _) (funext fun k₂ =>
    congrArg (Bind.bind _) (funext fun ⟨f, log⟩ => ?_))
  split_ifs
  · simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, Function.comp_def]
  · rfl

end ReductionCertificates

end ReductionEncodings

/-! ### Non-vacuity witness for `SIVPolyCodec` -/

/-- Concrete inhabited witness showing `SIVPolyCodec` is non-vacuous on a 1-bit `Bool` channel. -/
private example :
    Nonempty (SIVPolyCodec Bool Bool encBool encBool) := by
  let codec : OracleCodec Unit Bool (fun _ => Bool) :=
    { encodeQuery := fun b => ((), [b])
      decodeQuery := fun r => match r.2 with | [b] => some b | _ => none
      decodeQuery_eq_some_iff := by
        rintro ⟨⟨⟩, w⟩ b
        cases w with
        | nil => simp
        | cons a tl =>
          cases tl with
          | nil => simp [eq_comm]
          | cons _ _ => simp
      encodeReply := fun _ => encBool }
  refine ⟨⟨codec, ?_, ?_, ?_, fun _ => 1, fun _ w => w.headD false, ?_, ?_, false⟩⟩
  · change ComputableInPolyTime
      (fun r : Unit × List Bool => match r.2 with | [b] => some b | _ => none)
      (encProd (encFinEnum Unit) encBits) (encSilentOption encBool)
    have heq : (fun r : Unit × List Bool => match r.2 with | [b] => some b | _ => none) =
        fun r => if r.2.length = 1 then some (r.2.headD false) else none := by
      funext ⟨_, w⟩
      cases w with
      | nil => rfl
      | cons a tl => cases tl <;> rfl
    rw [heq]
    realize_ppt
  · change ComputableInPolyTime (fun b : Bool => ((), [b]))
      encBool (encProd (encFinEnum Unit) encBits)
    realize_ppt
  · change ComputableInPolyTime (fun p : Bool × Bool => [p.2])
      (encProd encBool encBool) encBits
    realize_ppt
  · realize_ppt
  · realize_ppt

end Cslib.Crypto.Protocols.AEAD.SIV
