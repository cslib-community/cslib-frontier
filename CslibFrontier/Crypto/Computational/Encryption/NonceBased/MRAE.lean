/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.AE
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Misuse-resistant authenticated encryption (`MRAE`)

This module defines real-or-random misuse-resistant authenticated encryption (`NonceCipher.MRAE`)
for deterministic nonce-based ciphers with associated data (`NonceCipher`), modeled on the
deterministic / misuse-resistant authenticated encryption paradigm of Rogaway and Shrimpton
(EUROCRYPT 2006). Unlike nonce-respecting `AE`, `MRAE` allows encryption queries to repeat nonces
arbitrarily across distinct `(msg, ad, nonce)` triples; only repeating the exact triple
`(msg, ad, nonce)` sets `ok := false` (since deterministic encryption would otherwise trivially
repeat the ciphertext).

We prove that `MRAE` implies nonce-respecting `AE` (`MRAE.ae`) via the explicit uniform strict
oracle-PPT reduction `aeToMRAEAdversary` (which tracks `(ok, seenNonces)` to reject repeated
nonces locally, ensuring every forwarded encryption query is fresh as a triple `(msg, ad, nonce)`
without needing polynomial-time computability of `validMsg` or `validNonce`), yielding exact
concrete advantage equality (`advantage_ae_eq_mrae`). We also derive `MRAE.indcpaAD`,
`MRAE.intCtxt`, `MRAE.ciphertextIntegrity`, and `MRAE.aead` directly without requiring a
decryption-length bound.

## Main definitions

* `Cslib.Crypto.NonceCipher.MRAEState`, `Cslib.Crypto.NonceCipher.MRAEIdealState`: structured
  states for the real and ideal MRAE challengers.
* `Cslib.Crypto.NonceCipher.mraeRealOracle`, `Cslib.Crypto.NonceCipher.mraeIdealOracle`,
  `Cslib.Crypto.NonceCipher.mraeRealExperiment`, `Cslib.Crypto.NonceCipher.mraeIdealExperiment`,
  `Cslib.Crypto.NonceCipher.mraeRealGame`, `Cslib.Crypto.NonceCipher.mraeIdealGame`,
  `Cslib.Crypto.NonceCipher.MRAE`: misuse-resistant real-or-random AE experiments and asymptotic
  security predicate.
* `Cslib.Crypto.NonceCipher.aeToMRAEHandler`, `Cslib.Crypto.NonceCipher.aeToMRAEAdversary`:
  explicit reduction from nonce-respecting `AE` to `MRAE`.

## Main results

* `Cslib.Crypto.NonceCipher.eval_mraeRealExperiment`,
  `Cslib.Crypto.NonceCipher.eval_mraeIdealExperiment`: `ProbOracleComp.runWith` output-distribution
  equations.
* `Cslib.Crypto.NonceCipher.isOraclePPT_aeToMRAEAdversary`: uniform strict oracle-PPT certificate
  for `aeToMRAEAdversary`.
* `Cslib.Crypto.NonceCipher.eval_mraeRealGame_aeToMRAEAdversary`,
  `Cslib.Crypto.NonceCipher.eval_mraeIdealGame_aeToMRAEAdversary`,
  `Cslib.Crypto.NonceCipher.advantage_ae_eq_mrae`, `Cslib.Crypto.NonceCipher.MRAE.ae`: `MRAE`
  implies nonce-respecting `AE` with exact concrete advantage equality.
* `Cslib.Crypto.NonceCipher.MRAE.indcpaAD`, `Cslib.Crypto.NonceCipher.MRAE.intCtxt`,
  `Cslib.Crypto.NonceCipher.MRAE.ciphertextIntegrity`, `Cslib.Crypto.NonceCipher.MRAE.aead`:
  `MRAE` implies `INDCPAAD`, `INTCTXT`, `CiphertextIntegrity`, and `AEAD` without a decryption
  length bound.
-/

public section

namespace Cslib.Crypto.NonceCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Typed real and ideal MRAE experiments -/

section Typed

variable {K M D C N : Type}

/-- State of the real MRAE challenger: tracks encryption admissibility `ok`, queried encryption
triples `seenQueries`, and logged `(ct, ad, nonce)` triples `log`. Nonces may repeat freely across
distinct `(msg, ad, nonce)` queries. -/
structure MRAEState (M D C N : Type) where
  /-- Whether all encryption queries so far satisfied domain and distinct-triple rules. -/
  ok : Bool
  /-- Encryption triples `(msg, ad, nonce)` already queried. -/
  seenQueries : List (EncQuery M D N)
  /-- `(ct, ad, nonce)` triples returned by earlier encryption queries. -/
  log : List (DecQuery C D N)

/-- State of the ideal MRAE challenger: tracks encryption admissibility `ok` and queried
encryption triples `seenQueries`. -/
structure MRAEIdealState (M D N : Type) where
  /-- Whether all encryption queries so far satisfied domain and distinct-triple rules. -/
  ok : Bool
  /-- Encryption triples `(msg, ad, nonce)` already queried. -/
  seenQueries : List (EncQuery M D N)

/-- Real-world two-channel oracle for misuse-resistant AE (`MRAE`):
* `Sum.inl q` (encryption): if `st.ok`, `validMsg q.msg`, `validNonce q.nonce`, and
  `q ∉ st.seenQueries` (allowing arbitrary nonce reuse across distinct `(msg, ad, nonce)` triples),
  encrypt `ct := E.encrypt k q.msg q.ad q.nonce`, record `q` and `⟨ct, q.ad, q.nonce⟩`, and return
  `some ct`; otherwise set `ok := false` and return `none`.
* `Sum.inr q` (decryption): if `st.ok`, `validNonce q.nonce`, and `q ∉ st.log`, return
  `E.decrypt k q.ct q.ad q.nonce`; otherwise return `none`. -/
@[expose]
def mraeRealOracle [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validNonce : N → Bool) (k : K)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEState M D C N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query) :=
  fun st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        let ct := E.encrypt k q.msg q.ad q.nonce
        pure (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else
        pure (none, ⟨false, st.seenQueries, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        pure (E.decrypt k q.ct q.ad q.nonce, st)
      else
        pure (none, st)

/-- Ideal-world two-channel oracle for misuse-resistant real-or-random AE (`MRAE`):
* `Sum.inl q` (encryption): if `st.ok`, `validMsg q.msg`, `validNonce q.nonce`, and
  `q ∉ st.seenQueries`, draw a fresh ciphertext `ct ← sampleCt q.msg`, record `q`, and return
  `some ct`; otherwise set `ok := false` and return `none`.
* `Sum.inr _` (decryption): always returns `none` without changing `st`. -/
@[expose]
def mraeIdealOracle [DecidableEq M] [DecidableEq D] [DecidableEq N]
    (sampleCt : M → ProbComp C) (validMsg : M → Bool) (validNonce : N → Bool)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEIdealState M D N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query) :=
  fun st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then do
        let ct ← sampleCt q.msg
        return (some ct, ⟨true, q :: st.seenQueries⟩)
      else
        pure (none, ⟨false, st.seenQueries⟩)
    | Sum.inr _ =>
      pure (none, st)

/-- Typed real-world MRAE experiment: sample `k ← sampleKey`, run `adversary` against
`E.mraeRealOracle validMsg validNonce k`, and return `st.ok && guess`. -/
@[expose]
noncomputable def mraeRealExperiment [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp Bool := do
  let k ← sampleKey
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.mraeRealOracle validMsg validNonce k))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Typed ideal-world MRAE experiment: run `adversary` against
`mraeIdealOracle sampleCt validMsg validNonce`, and return `st.ok && guess`. -/
@[expose]
noncomputable def mraeIdealExperiment [DecidableEq M] [DecidableEq D] [DecidableEq N]
    (sampleCt : M → ProbComp C) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (mraeIdealOracle (D := D) sampleCt validMsg validNonce))
      adversary).run ⟨true, []⟩
  return (st.ok && guess)

/-- Output distribution of `NonceCipher.mraeRealExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_mraeRealExperiment [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (E.mraeRealExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.mraeRealOracle validMsg validNonce k q st))
          adversary ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [mraeRealExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

/-- Output distribution of `NonceCipher.mraeIdealExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_mraeIdealExperiment [DecidableEq M] [DecidableEq D] [DecidableEq N]
    (sampleCt : M → ProbComp C) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval (mraeIdealOracle (D := D) sampleCt validMsg validNonce q st))
        adversary ⟨true, []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [mraeIdealExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

end Typed

/-! ### Word-level MRAE games and security predicate -/

/-- Word-level real MRAE game, adapting a two-channel distinguisher via `aeadTwoChannelCodec`. -/
@[expose]
noncomputable def mraeRealGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Bool Bool) : ProbComp Bool :=
  E.mraeRealExperiment sampleKey validMsg validNonce (aeadTwoChannelCodec.adapt adversary)

/-- Word-level ideal MRAE game with ciphertext-length schedule `ctLen`, sampling uniform
`(ctLen msg.length)`-bit ciphertexts on distinct admissible `(msg, ad, nonce)` encryption queries
and rejecting every decryption query. -/
@[expose]
noncomputable def mraeIdealGame (ctLen : ℕ → ℕ) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Bool Bool) : ProbComp Bool :=
  mraeIdealExperiment (D := List Bool) (fun msg => BitString.sampleList (ctLen msg.length))
    validMsg validNonce (aeadTwoChannelCodec.adapt adversary)

/-- Real-or-random misuse-resistant authenticated encryption (`MRAE`) for a family of word-level
nonce-based ciphers with associated data and ciphertext-length schedule `ctLen`. This uniform
strict oracle-PPT totalization with fixed canonical word codec `aeadTwoChannelCodec` is novel to
this library (modeled on the deterministic / misuse-resistant AE definition of Rogaway and
Shrimpton, EUROCRYPT 2006, whose primary PDF was not inspected directly for section/page locators
in this pass). It implies nonce-respecting `AE`, `INDCPAAD`, `INTCTXT`, `CiphertextIntegrity`, and
`AEAD`. -/
@[expose]
def MRAE (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).mraeRealGame (sampleKey n) (validMsg n) (validNonce n)
      (A n [])))
    (fun A n => ProbComp.eval (mraeIdealGame (ctLen n) (validMsg n) (validNonce n) (A n [])))
    (IsOraclePPT encBool)

/-! ### `MRAE` implies nonce-respecting `AE`, `INDCPAAD`, and `INTCTXT` -/

/-- Stateful handler for `aeToMRAEAdversary` enforcing nonce uniqueness on encryption queries:
* On encryption channel `false`, decodable query `q`: if `ok && decide (q.nonce ∉ seenNonces)`,
  forward `(false, req)` to the MRAE oracle (truncating reply to `ctLen q.msg.length + 1`); if the
  returned ciphertext word is nonempty, keep `ok := true` and record `q.nonce :: seenNonces`, and
  otherwise (MRAE rejected an invalid query) set `ok := false` without recording `q.nonce`. If `ok`
  is already `false` or `q.nonce ∈ seenNonces`, set `ok := false` and return `[]` without querying.
* On decryption channel `true`, decodable query `q`: if `ok`, forward `(true, req)` (truncating
  reply to `decBound q.ct.length + 1`); otherwise return `[]`. -/
@[expose]
noncomputable def aeToMRAEHandler (ctLen decBound : ℕ → ℕ) (request : Bool × List Bool) :
    StateT (Bool × List (List Bool)) (FunctionOracleComp Bool) (List Bool)
  | (ok, seen) =>
    if request.1 then
      match decodeDecQuery request.2 with
      | none => pure ([], (ok, seen))
      | some q =>
        if ok then
          (fun pt => (pt, (true, seen))) <$>
            (List.take (decBound q.ct.length + 1) <$> ProbOracleComp.query (true, request.2))
        else
          pure ([], (false, seen))
    else
      match decodeEncQuery request.2 with
      | none => pure ([], (ok, seen))
      | some q =>
        if ok && decide (q.nonce ∉ seen) then
          (fun ct => if ct.isEmpty then (ct, (false, seen)) else (ct, (true, q.nonce :: seen))) <$>
            (List.take (ctLen q.msg.length + 1) <$> ProbOracleComp.query (false, request.2))
        else
          pure ([], (false, seen))

/-- Reduction from nonce-respecting `AE` to misuse-resistant `MRAE`: run `adversary n []` against
`aeToMRAEHandler (ctLen n) (decBound n)` from `(true, [])`, and return `ok && guess`. -/
@[expose]
noncomputable def aeToMRAEAdversary (ctLen decBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun n _ => do
    let (guess, ok, _) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (aeToMRAEHandler (ctLen n) (decBound n)))
      (adversary n [])).run (true, [])
    return (ok && guess)

/-- Input bundle for `aeToMRAEHandler` avoiding nested tuple projection chains. -/
private structure MRAEHandlerCall where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Auxiliary input word (unused by the handler). -/
  aux : List Bool
  /-- Channel tag (`false` = encrypt, `true` = decrypt). -/
  channel : Bool
  /-- Raw request word. -/
  word : List Bool
  /-- Local admissibility flag (`true` while all encryption nonces are distinct). -/
  ok : Bool
  /-- Encryption nonces seen so far. -/
  seen : List (List Bool)

private enc_structure encMRAEHandlerCall : MRAEHandlerCall where
  secParam : encUnary,
  aux : encBits,
  channel : encBool,
  word : encBits,
  ok : encBool,
  seen : (encList encBits)

private theorem aeToMRAEHandler_eq_ite (ctLen decBound : ℕ → ℕ) (ch : Bool) (word : List Bool)
    (ok : Bool) (seen : List (List Bool)) :
    aeToMRAEHandler ctLen decBound (ch, word) (ok, seen) =
      let w₀ := undelimit word
      let rest := dropDelimited word
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if ch then
        if delimit w₀ ++ delimit ad ++ nonce == word then
          if ok then
            (fun pt => (pt, (true, seen))) <$>
              (List.take (decBound w₀.length + 1) <$> ProbOracleComp.query (true, word))
          else
            pure ([], (false, seen))
        else
          pure ([], (ok, seen))
      else
        if delimit w₀ ++ delimit ad ++ nonce == word then
          if ok && decide (nonce ∉ seen) then
            (fun ct => if ct.isEmpty then (ct, (false, seen)) else (ct, (true, nonce :: seen))) <$>
              (List.take (ctLen w₀.length + 1) <$> ProbOracleComp.query (false, word))
          else
            pure ([], (false, seen))
        else
          pure ([], (ok, seen)) := by
  unfold aeToMRAEHandler
  rw [decodeDecQuery_eq_ite, decodeEncQuery_eq_ite]
  dsimp only
  split_ifs <;> simp_all

private theorem isOraclePPTOn_aeToMRAEHandler {ctLen decBound : ℕ → ℕ → ℕ}
    (hctLen : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × ℕ => decBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn encMRAEHandlerCall (encProd encBits (encProd encBool (encList encBits)))
      (fun x : MRAEHandlerCall =>
        aeToMRAEHandler (ctLen x.secParam) (decBound x.secParam)
          (x.channel, x.word) (x.ok, x.seen)) := by
  simp_rw [aeToMRAEHandler_eq_ite]
  realize_ppt

/-- `aeToMRAEAdversary` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_aeToMRAEAdversary {ctLen decBound : ℕ → ℕ → ℕ}
    (hctLen : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × ℕ => decBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (aeToMRAEAdversary ctLen decBound adversary) := by
  have hhandler := (isOraclePPTOn_aeToMRAEHandler hctLen hdecBound).preprocess
    (input := encHandlerCall (encProd encUnary encBits) encBool
      (encProd encBool (encList encBits)))
    (prepare := fun ⟨⟨n, aux⟩, ⟨ch, word⟩, ⟨ok, seen⟩⟩ => ⟨n, aux, ch, word, ok, seen⟩)
    (by realize_ppt [encHandlerCall])
  let resources (caller : ℕ × List Bool) (word : List Bool) : ℕ :=
    ctLen caller.1 (undelimit word).length + decBound caller.1 (undelimit word).length +
      2 * word.length + 4
  have hrun : IsOraclePPTOn (encProd encUnary encBits)
      (encProd encBool (encProd encBool (encList encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (aeToMRAEHandler (ctLen caller.1) (decBound caller.1)))
          (adversary caller.1 [])).run (true, [])) := by
    apply hadversary.run_interpret_preprocess_open
      (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
      (initial := fun _ => (true, ([] : List (List Bool))))
      (resources := resources)
      (by realize_ppt) hhandler (ComputableInPolyTime.const _)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt [resources])
    intro caller ⟨ch, word⟩ ⟨ok, seen⟩ _ result hresult
    unfold aeToMRAEHandler at hresult
    cases ch
    · simp only [Bool.false_eq_true, ↓reduceIte] at hresult
      cases hdec : decodeEncQuery word with
      | none =>
        simp only [hdec] at hresult
        rw [OracleComp.eq_of_mem_supportWith_pure hresult]
        exact ⟨trivial, by simp, by dsimp only [resources]; omega⟩
      | some q =>
        simp only [hdec] at hresult
        have hword : delimit q.msg ++ delimit q.ad ++ q.nonce = word := by
          simpa [encEncQuery_apply] using (decodeEncQuery_eq_some_iff word q).mp hdec
        have hmsg : q.msg = undelimit word := by
          rw [← hword, List.append_assoc, undelimit_delimit_append]
        have hnonceLen : q.nonce.length ≤ word.length := by
          rw [← hword]; simp; omega
        split_ifs at hresult
        · obtain ⟨ct, hctSupp, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
          obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hctSupp
          split_ifs
          · refine ⟨trivial, ?_, ?_⟩
            · dsimp only [resources]
              have htk : (List.take (ctLen caller.1 q.msg.length + 1) raw).length ≤
                  ctLen caller.1 q.msg.length + 1 := List.length_take_le _ _
              rw [hmsg] at htk ⊢
              omega
            · enc_len [resources]
          · refine ⟨trivial, ?_, ?_⟩
            · dsimp only [resources]
              have htk : (List.take (ctLen caller.1 q.msg.length + 1) raw).length ≤
                  ctLen caller.1 q.msg.length + 1 := List.length_take_le _ _
              rw [hmsg] at htk ⊢
              omega
            · enc_len [resources]
        · rw [OracleComp.eq_of_mem_supportWith_pure hresult]
          exact ⟨trivial, by simp, by enc_len [resources]⟩
    · simp only [↓reduceIte] at hresult
      cases hdec : decodeDecQuery word with
      | none =>
        simp only [hdec] at hresult
        rw [OracleComp.eq_of_mem_supportWith_pure hresult]
        exact ⟨trivial, by simp, by dsimp only [resources]; omega⟩
      | some q =>
        simp only [hdec] at hresult
        have hword : delimit q.ct ++ delimit q.ad ++ q.nonce = word := by
          simpa [encDecQuery_apply] using (decodeDecQuery_eq_some_iff word q).mp hdec
        have hctw : q.ct = undelimit word := by
          rw [← hword, List.append_assoc, undelimit_delimit_append]
        split_ifs at hresult
        · obtain ⟨pt, hptSupp, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
          obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hptSupp
          refine ⟨trivial, ?_, ?_⟩
          · dsimp only [resources]
            have htk : (List.take (decBound caller.1 q.ct.length + 1) raw).length ≤
                decBound caller.1 q.ct.length + 1 := List.length_take_le _ _
            rw [hctw] at htk ⊢
            omega
          · enc_len [resources]
        · rw [OracleComp.eq_of_mem_supportWith_pure hresult]
          exact ⟨trivial, by simp, by enc_len [resources]⟩
  realize_ppt [aeToMRAEAdversary]

/-- Helper: if `mSt.ok = true` and every query in `mSt.seenQueries` has its nonce in `seen`, then
a fresh nonce `q.nonce ∉ seen` implies `q ∉ mSt.seenQueries`. -/
private theorem not_mem_seenQueries_of_nonce_not_mem
    {seen : List (List Bool)} {seenQ : List (EncQuery (List Bool) (List Bool) (List Bool))}
    (hinv : ∀ q' ∈ seenQ, q'.nonce ∈ seen)
    {q : EncQuery (List Bool) (List Bool) (List Bool)} (hfresh : q.nonce ∉ seen) :
    q ∉ seenQ :=
  fun hmem => hfresh (hinv q hmem)

/-- In the real MRAE world, `aeToMRAEAdversary ctLen decBound adversary` has the exact same output
distribution as `aeRealGame` whenever `ctLen n` bounds ciphertexts and `decBound n` bounds
decrypted plaintexts. -/
theorem eval_mraeRealGame_aeToMRAEAdversary
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctLen decBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctLen n))
    (hdec : E.DecryptionLengthLE sampleKey validNonce (decBound n)) :
    ProbComp.eval (E.mraeRealGame sampleKey validMsg validNonce
        (aeToMRAEAdversary ctLen decBound adversary n [])) =
      ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce (adversary n [])) := by
  simp only [mraeRealGame, aeRealGame, eval_mraeRealExperiment, eval_aeRealExperiment,
    aeToMRAEAdversary]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [aeadTwoChannelCodec.runWith_adapt, aeadTwoChannelCodec.runWith_adapt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  let oOuter : Bool × List Bool →
      StateT (MRAEState (List Bool) (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    aeadTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (E.mraeRealOracle validMsg validNonce k q st))
  let oTarget : Bool × List Bool →
      StateT (AEState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    aeadTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (E.aeRealOracle validMsg validNonce k q st))
  let rep : Bool × List (List Bool) →
      MRAEState (List Bool) (List Bool) (List Bool) (List Bool) →
      AEState (List Bool) (List Bool) (List Bool) :=
    fun ⟨hOk, hSeen⟩ mSt => ⟨hOk && mSt.ok, hSeen, mSt.log⟩
  let inv : Bool × List (List Bool) →
      MRAEState (List Bool) (List Bool) (List Bool) (List Bool) → Prop :=
    fun ⟨_, hSeen⟩ mSt => mSt.ok = true → ∀ q' ∈ mSt.seenQueries, q'.nonce ∈ hSeen
  have hsim := ProbOracleComp.runWith_run_interpret_map_state_of_invariant
    (aeToMRAEHandler (ctLen n) (decBound n)) oOuter oTarget rep inv
    (fun req hSt mSt hinv a hSt' mSt' hmem => ?_) (fun req hSt mSt hinv => ?_)
    (adversary n []) (true, []) ⟨true, [], []⟩ (by simp [inv])
  · have hmap := congrArg (PMF.map fun (guess, st) => st.ok && guess) hsim
    simp only [PMF.map_comp, Function.comp_def, rep, Bool.true_and] at hmap
    simpa only [PMF.map, Function.comp_def, Bool.and_comm, Bool.and_left_comm] using hmap
  · rcases req with ⟨ch, word⟩
    rcases hSt with ⟨hOk, hSeen⟩
    cases ch
    · dsimp only [aeToMRAEHandler, StateT.run, inv] at hmem hinv ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      cases hdecQ : decodeEncQuery word with
      | none =>
        simp only [hdecQ, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
        exact hinv
      | some q =>
        simp only [hdecQ] at hmem
        split_ifs at hmem with hlocal
        · have hqOut : aeadTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
            simp [aeadTwoChannelCodec, hdecQ]
          simp only [Functor.map_map, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query] at hmem
          dsimp only [oOuter] at hmem
          rw [functionOracle_stateT_of_some _ _ hqOut] at hmem
          dsimp only [mraeRealOracle] at hmem
          split_ifs at hmem with hcond
          · simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.map, id_eq,
              aeadTwoChannelCodec_encodeReply_inl, encSilentOption_some, List.take_succ_cons,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hmem
            rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
            intro _ q' hq'
            rcases List.mem_cons.mp hq' with rfl | htail
            · exact List.mem_cons_self
            · simp only [Bool.and_eq_true] at hcond
              exact List.mem_cons_of_mem _ (hinv hcond.1.1.1 q' htail)
          · simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.map, id_eq,
              Prod.mk.injEq] at hmem
            rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
            intro hfalse
            exact Bool.noConfusion hfalse
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
          exact hinv
    · dsimp only [aeToMRAEHandler, StateT.run, inv] at hmem hinv ⊢
      simp only [↓reduceIte] at hmem
      cases hdecQ : decodeDecQuery word with
      | none =>
        simp only [hdecQ, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
        exact hinv
      | some q =>
        simp only [hdecQ] at hmem
        split_ifs at hmem with hlocal
        · have hqOut : aeadTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
            simp [aeadTwoChannelCodec, hdecQ]
          simp only [Functor.map_map, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query] at hmem
          dsimp only [oOuter] at hmem
          rw [functionOracle_stateT_of_some _ _ hqOut] at hmem
          dsimp only [mraeRealOracle] at hmem
          split_ifs at hmem <;>
            (simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.map,
              id_eq, Prod.mk.injEq] at hmem; rcases hmem with ⟨⟨_, rfl⟩, rfl⟩; exact hinv)
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
          exact hinv
  · rcases req with ⟨ch, word⟩
    rcases hSt with ⟨hOk, hSeen⟩
    cases ch
    · dsimp only [aeToMRAEHandler, StateT.run, rep, inv] at hinv ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hdecQ : decodeEncQuery word with
      | none =>
        have hqTar : aeadTwoChannelCodec.decodeQuery (false, word) = none := by
          simp [aeadTwoChannelCodec, hdecQ]
        dsimp only [oTarget]
        rw [ProbOracleComp.runWith_pure, PMF.pure_map, functionOracle_stateT_of_none _ _ hqTar]
      | some q =>
        have hqOut : aeadTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
          simp [aeadTwoChannelCodec, hdecQ]
        dsimp only
        split_ifs with hlocal
        · simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          dsimp only [oOuter, oTarget]
          rw [functionOracle_stateT_of_some _ _ hqOut, functionOracle_stateT_of_some _ _ hqOut]
          dsimp only [mraeRealOracle, aeRealOracle]
          split_ifs with h1 h2 h3
          · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
              aeadTwoChannelCodec_encodeReply_inl]
            simp only [Bool.and_eq_true] at h1
            rw [take_encSilentOption_some_of_le
              (hct k hk q.msg q.ad q.nonce h1.1.1.2 h1.1.2)]
            simp only [encSilentOption_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              Bool.true_and]
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal h1 h2
            exact h2 ⟨⟨⟨⟨hlocal.1, h1.1.1.1⟩, h1.1.1.2⟩, h1.1.2⟩, hlocal.2⟩
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal h1 h3
            exact h1 ⟨⟨⟨h3.1.1.1.2, h3.1.1.2⟩, h3.1.2⟩,
              not_mem_seenQueries_of_nonce_not_mem (hinv h3.1.1.1.2) h3.2⟩
          · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, Bool.false_and,
              aeadTwoChannelCodec_encodeReply_inl, encSilentOption_none, List.take_nil,
              List.isEmpty_nil, ↓reduceIte]
        · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
          dsimp only [oTarget]
          rw [functionOracle_stateT_of_some _ _ hqOut]
          dsimp only [aeRealOracle]
          split_ifs with h2
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal h2
            exact hlocal ⟨h2.1.1.1.1, h2.2⟩
          · simp only [ProbComp.eval_pure, PMF.pure_map, Bool.false_and,
              aeadTwoChannelCodec_encodeReply_inl, encSilentOption_none]
    · dsimp only [aeToMRAEHandler, StateT.run, rep, inv] at hinv ⊢
      simp only [↓reduceIte]
      cases hdecQ : decodeDecQuery word with
      | none =>
        have hqTar : aeadTwoChannelCodec.decodeQuery (true, word) = none := by
          simp [aeadTwoChannelCodec, hdecQ]
        dsimp only [oTarget]
        rw [ProbOracleComp.runWith_pure, PMF.pure_map, functionOracle_stateT_of_none _ _ hqTar]
      | some q =>
        have hqOut : aeadTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
          simp [aeadTwoChannelCodec, hdecQ]
        dsimp only
        split_ifs with hlocal
        · simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          dsimp only [oOuter, oTarget]
          rw [functionOracle_stateT_of_some _ _ hqOut, functionOracle_stateT_of_some _ _ hqOut]
          dsimp only [mraeRealOracle, aeRealOracle]
          simp only [hlocal, Bool.true_and]
          split_ifs with hcond
          · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, Bool.true_and,
              aeadTwoChannelCodec_encodeReply_inr]
            simp only [Bool.and_eq_true] at hcond
            cases hdecVal : E.decrypt k q.ct q.ad q.nonce with
            | none => simp only [encSilentOption_none, List.take_nil]
            | some m =>
              rw [take_encSilentOption_some_of_le
                (hdec k hk q.ct q.ad q.nonce m hcond.1.2 hdecVal)]
          · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, Bool.true_and,
              aeadTwoChannelCodec_encodeReply_inr, encSilentOption_none, List.take_nil]
        · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
          dsimp only [oTarget]
          rw [functionOracle_stateT_of_some _ _ hqOut]
          dsimp only [aeRealOracle]
          simp only [Bool.not_eq_true] at hlocal
          simp only [hlocal, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
            PMF.pure_map, aeadTwoChannelCodec_encodeReply_inr, encSilentOption_none]

/-- In the ideal MRAE world, `aeToMRAEAdversary ctLen decBound adversary` has the exact same output
distribution as `aeIdealGame` (for any `decBound`, since ideal decryption always returns `none`). -/
theorem eval_mraeIdealGame_aeToMRAEAdversary
    (validMsg validNonce : List Bool → Bool) (ctLen decBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    ProbComp.eval (mraeIdealGame (ctLen n) validMsg validNonce
        (aeToMRAEAdversary ctLen decBound adversary n [])) =
      ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce (adversary n [])) := by
  simp only [mraeIdealGame, aeIdealGame, eval_mraeIdealExperiment, eval_aeIdealExperiment,
    aeToMRAEAdversary]
  rw [aeadTwoChannelCodec.runWith_adapt, aeadTwoChannelCodec.runWith_adapt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  let oOuter : Bool × List Bool →
      StateT (MRAEIdealState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    aeadTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (mraeIdealOracle (D := List Bool)
        (fun msg => BitString.sampleList (ctLen n msg.length)) validMsg validNonce q st))
  let oTarget : Bool × List Bool → StateT (AEIdealState (List Bool)) PMF (List Bool) :=
    aeadTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (aeIdealOracle (D := List Bool)
        (fun msg => BitString.sampleList (ctLen n msg.length)) validMsg validNonce q st))
  let rep : Bool × List (List Bool) →
      MRAEIdealState (List Bool) (List Bool) (List Bool) →
      AEIdealState (List Bool) :=
    fun ⟨hOk, hSeen⟩ mSt => ⟨hOk && mSt.ok, hSeen⟩
  let inv : Bool × List (List Bool) →
      MRAEIdealState (List Bool) (List Bool) (List Bool) → Prop :=
    fun ⟨_, hSeen⟩ mSt => mSt.ok = true → ∀ q' ∈ mSt.seenQueries, q'.nonce ∈ hSeen
  have hsim := ProbOracleComp.runWith_run_interpret_map_state_of_invariant
    (aeToMRAEHandler (ctLen n) (decBound n)) oOuter oTarget rep inv
    (fun req hSt mSt hinv a hSt' mSt' hmem => ?_) (fun req hSt mSt hinv => ?_)
    (adversary n []) (true, []) ⟨true, []⟩ (by simp [inv])
  · have hmap := congrArg (PMF.map fun (guess, st) => st.ok && guess) hsim
    simp only [PMF.map_comp, Function.comp_def, rep, Bool.true_and] at hmap
    simpa only [PMF.map, Function.comp_def, Bool.and_comm, Bool.and_left_comm] using hmap
  · rcases req with ⟨ch, word⟩
    rcases hSt with ⟨hOk, hSeen⟩
    cases ch
    · dsimp only [aeToMRAEHandler, StateT.run, inv] at hmem hinv ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      cases hdecQ : decodeEncQuery word with
      | none =>
        simp only [hdecQ, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
        exact hinv
      | some q =>
        simp only [hdecQ] at hmem
        split_ifs at hmem with hlocal
        · have hqOut : aeadTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
            simp [aeadTwoChannelCodec, hdecQ]
          simp only [Functor.map_map, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query] at hmem
          dsimp only [oOuter] at hmem
          rw [functionOracle_stateT_of_some _ _ hqOut] at hmem
          dsimp only [mraeIdealOracle] at hmem
          split_ifs at hmem with hcond
          · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.map, id_eq,
              aeadTwoChannelCodec_encodeReply_inl, encSilentOption_some, List.take_succ_cons,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, _, ⟨_, rfl⟩, rfl⟩
            intro _ q' hq'
            rcases List.mem_cons.mp hq' with rfl | htail
            · exact List.mem_cons_self
            · simp only [Bool.and_eq_true] at hcond
              exact List.mem_cons_of_mem _ (hinv hcond.1.1.1 q' htail)
          · simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.map, id_eq,
              Prod.mk.injEq] at hmem
            rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
            intro hfalse
            exact Bool.noConfusion hfalse
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
          exact hinv
    · dsimp only [aeToMRAEHandler, StateT.run, inv] at hmem hinv ⊢
      simp only [↓reduceIte] at hmem
      cases hdecQ : decodeDecQuery word with
      | none =>
        simp only [hdecQ, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff,
          Prod.mk.injEq] at hmem
        rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
        exact hinv
      | some q =>
        simp only [hdecQ] at hmem
        split_ifs at hmem with hlocal
        · have hqOut : aeadTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
            simp [aeadTwoChannelCodec, hdecQ]
          simp only [Functor.map_map, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query] at hmem
          dsimp only [oOuter] at hmem
          rw [functionOracle_stateT_of_some _ _ hqOut] at hmem
          dsimp only [mraeIdealOracle] at hmem
          simp only [ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff, Prod.map, id_eq,
            Prod.mk.injEq] at hmem
          rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
          exact hinv
        · simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨⟨_, rfl⟩, rfl⟩
          exact hinv
  · rcases req with ⟨ch, word⟩
    rcases hSt with ⟨hOk, hSeen⟩
    cases ch
    · dsimp only [aeToMRAEHandler, StateT.run, rep, inv] at hinv ⊢
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hdecQ : decodeEncQuery word with
      | none =>
        have hqTar : aeadTwoChannelCodec.decodeQuery (false, word) = none := by
          simp [aeadTwoChannelCodec, hdecQ]
        dsimp only [oTarget]
        rw [ProbOracleComp.runWith_pure, PMF.pure_map, functionOracle_stateT_of_none _ _ hqTar]
      | some q =>
        have hqOut : aeadTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
          simp [aeadTwoChannelCodec, hdecQ]
        dsimp only
        split_ifs with hlocal
        · simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          dsimp only [oOuter, oTarget]
          rw [functionOracle_stateT_of_some _ _ hqOut, functionOracle_stateT_of_some _ _ hqOut]
          dsimp only [mraeIdealOracle, aeIdealOracle]
          split_ifs with h1 h2 h3
          · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
              Prod.map, id_eq, aeadTwoChannelCodec_encodeReply_inl]
            refine PMF.bind_congr_on_support _ _ _ fun ct hctSupp => ?_
            rw [BitString.eval_sampleList] at hctSupp
            have hctLen := BitString.length_of_mem_support_uniformList hctSupp
            rw [take_encSilentOption_some_of_le hctLen.le]
            simp only [encSilentOption_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
              Bool.true_and]
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal h1 h2
            exact h2 ⟨⟨⟨⟨hlocal.1, h1.1.1.1⟩, h1.1.1.2⟩, h1.1.2⟩, hlocal.2⟩
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal h1 h3
            exact h1 ⟨⟨⟨h3.1.1.1.2, h3.1.1.2⟩, h3.1.2⟩,
              not_mem_seenQueries_of_nonce_not_mem (hinv h3.1.1.1.2) h3.2⟩
          · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq, Bool.false_and,
              aeadTwoChannelCodec_encodeReply_inl, encSilentOption_none, List.take_nil,
              List.isEmpty_nil, ↓reduceIte]
        · simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
          dsimp only [oTarget]
          rw [functionOracle_stateT_of_some _ _ hqOut]
          dsimp only [aeIdealOracle]
          split_ifs with h2
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal h2
            exact hlocal ⟨h2.1.1.1.1, h2.2⟩
          · simp only [ProbComp.eval_pure, PMF.pure_map, Bool.false_and,
              aeadTwoChannelCodec_encodeReply_inl, encSilentOption_none]
    · dsimp only [aeToMRAEHandler, StateT.run, rep, inv] at hinv ⊢
      simp only [↓reduceIte]
      cases hdecQ : decodeDecQuery word with
      | none =>
        have hqTar : aeadTwoChannelCodec.decodeQuery (true, word) = none := by
          simp [aeadTwoChannelCodec, hdecQ]
        dsimp only [oTarget]
        rw [ProbOracleComp.runWith_pure, PMF.pure_map, functionOracle_stateT_of_none _ _ hqTar]
      | some q =>
        have hqOut : aeadTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
          simp [aeadTwoChannelCodec, hdecQ]
        dsimp only
        split_ifs with hlocal
        · simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          dsimp only [oOuter, oTarget]
          rw [functionOracle_stateT_of_some _ _ hqOut, functionOracle_stateT_of_some _ _ hqOut]
          dsimp only [mraeIdealOracle, aeIdealOracle]
          simp only [hlocal, Bool.true_and, ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
            aeadTwoChannelCodec_encodeReply_inr, encSilentOption_none, List.take_nil]
        · simp only [Bool.not_eq_true] at hlocal
          simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
          dsimp only [oTarget]
          rw [functionOracle_stateT_of_some _ _ hqOut]
          dsimp only [aeIdealOracle]
          simp only [hlocal, Bool.false_and, ProbComp.eval_pure, PMF.pure_map,
            aeadTwoChannelCodec_encodeReply_inr, encSilentOption_none]

/-- Exact concrete advantage equality: the nonce-respecting `AE` advantage of `adversary` equals
the `MRAE` advantage of `aeToMRAEAdversary ctLen decBound adversary`. -/
theorem advantage_ae_eq_mrae
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctLen decBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctLen n))
    (hdec : E.DecryptionLengthLE sampleKey validNonce (decBound n)) :
    Game.advantage
        (ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce (adversary n [])))
        (ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce (adversary n []))) =
      Game.advantage
        (ProbComp.eval (E.mraeRealGame sampleKey validMsg validNonce
          (aeToMRAEAdversary ctLen decBound adversary n [])))
        (ProbComp.eval (mraeIdealGame (ctLen n) validMsg validNonce
          (aeToMRAEAdversary ctLen decBound adversary n []))) := by
  rw [eval_mraeRealGame_aeToMRAEAdversary E sampleKey validMsg validNonce ctLen decBound
      adversary n hct hdec,
    eval_mraeIdealGame_aeToMRAEAdversary validMsg validNonce ctLen decBound adversary n]

/-- Misuse-resistant AE security (`MRAE`) implies nonce-respecting AE security (`AE`). -/
theorem MRAE.ae
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen decBound : ℕ → ℕ → ℕ}
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hdecBoundPoly : ComputableInPolyTime (fun p : ℕ × ℕ => decBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hdec : ∀ n, (E n).DecryptionLengthLE (sampleKey n) (validNonce n) (decBound n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    AE E sampleKey validMsg validNonce ctLen := by
  intro adversary hadversary
  have hneg := hmrae _ (isOraclePPT_aeToMRAEAdversary hctLenPoly hdecBoundPoly hadversary)
  refine hneg.congr fun n => ?_
  exact (advantage_ae_eq_mrae (E n) (sampleKey n) (validMsg n) (validNonce n) ctLen decBound
    adversary n (hct n) (hdec n)).symm

/-! ### Direct `MRAE` implications without a decryption-length bound -/

/-- A cipher whose decryption truncates every accepted plaintext to the empty word `[]` preserves
the real-world MRAE behavior of `aeToMRAEAdversary ctLen (fun _ _ => 0)` on `cpaToAEAdversary`
and `intCtxtToAEAdversary`, allowing `MRAE.indcpaAD` and `MRAE.intCtxt` to omit `decBound`. -/
private def zeroPlaintextCipher
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt := E.encrypt
  decrypt k c d nonce := (E.decrypt k c d nonce).map fun _ => []

private theorem decryptionLengthLE_zeroPlaintextCipher
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validNonce : List Bool → Bool) :
    (zeroPlaintextCipher E).DecryptionLengthLE sampleKey validNonce (fun _ => 0) := by
  intro k _ c d nonce m _ hdec
  simp only [zeroPlaintextCipher, Option.map_eq_some_iff] at hdec
  rcases hdec with ⟨_, _, rfl⟩
  exact Nat.le_refl 0

private theorem eval_mraeRealGame_aeToMRAE_zero_eq_zeroPlaintext
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    ProbComp.eval (E.mraeRealGame sampleKey validMsg validNonce
        (aeToMRAEAdversary ctLen (fun _ _ => 0) adversary n [])) =
      ProbComp.eval ((zeroPlaintextCipher E).mraeRealGame sampleKey validMsg validNonce
        (aeToMRAEAdversary ctLen (fun _ _ => 0) adversary n [])) := by
  simp only [mraeRealGame, eval_mraeRealExperiment, aeToMRAEAdversary]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  rw [aeadTwoChannelCodec.runWith_adapt, aeadTwoChannelCodec.runWith_adapt]
  simp only [runWith_norm, pmf_norm]
  congr 1
  congr 1
  funext req ⟨⟨hOk, hSeen⟩, mSt⟩
  rcases req with ⟨ch, word⟩
  cases ch
  · dsimp only [aeToMRAEHandler, StateT.run]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hdecQ : decodeEncQuery word with
    | none => rfl
    | some q =>
      dsimp only
      split_ifs with hlocal
      · have hqOut : aeadTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
          simp [aeadTwoChannelCodec, hdecQ]
        simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        rw [functionOracle_stateT_of_some _ _ hqOut, functionOracle_stateT_of_some _ _ hqOut]
        dsimp only [mraeRealOracle, zeroPlaintextCipher]
      · rfl
  · dsimp only [aeToMRAEHandler, StateT.run]
    simp only [↓reduceIte]
    cases hdecQ : decodeDecQuery word with
    | none => rfl
    | some q =>
      dsimp only
      split_ifs with hlocal
      · have hqOut : aeadTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
          simp [aeadTwoChannelCodec, hdecQ]
        simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        rw [functionOracle_stateT_of_some _ _ hqOut, functionOracle_stateT_of_some _ _ hqOut]
        dsimp only [mraeRealOracle, zeroPlaintextCipher]
        split_ifs with hcond
        · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
            aeadTwoChannelCodec_encodeReply_inr]
          cases E.decrypt k q.ct q.ad q.nonce <;> simp
        · simp only [ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq,
            aeadTwoChannelCodec_encodeReply_inr]
      · rfl

private theorem MRAE.ae_zeroPlaintextCipher
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    AE (fun n => zeroPlaintextCipher (E n)) sampleKey validMsg validNonce ctLen := by
  intro adversary hadversary
  have hneg := hmrae _ (isOraclePPT_aeToMRAEAdversary (decBound := fun _ _ => 0) hctLenPoly
    (ComputableInPolyTime.const 0) hadversary)
  refine hneg.congr fun n => ?_
  dsimp only
  rw [eval_mraeRealGame_aeToMRAE_zero_eq_zeroPlaintext,
    eval_mraeRealGame_aeToMRAEAdversary (zeroPlaintextCipher (E n)) (sampleKey n)
      (validMsg n) (validNonce n) ctLen (fun _ _ => 0) adversary n (hct n)
      (decryptionLengthLE_zeroPlaintextCipher (E n) (sampleKey n) (validNonce n)),
    eval_mraeIdealGame_aeToMRAEAdversary]

/-- Misuse-resistant AE security (`MRAE`) implies associated-data IND-CPA security (`INDCPAAD`),
without requiring a decryption-length bound. -/
theorem MRAE.indcpaAD
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → Bool}
    {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hvalidPoly : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => valid n m₀ m₁)
      encValidPairInput encBool)
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadm : ∀ n m₀ m₁, valid n m₀ m₁ = true →
      validMsg n m₀ = true ∧ validMsg n m₁ = true ∧ ctLen n m₀.length = ctLen n m₁.length)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    INDCPAAD E sampleKey valid validNonce :=
  AE.indcpaAD (E := fun n => zeroPlaintextCipher (E n)) hvalidPoly hctLenPoly hadm hct
    (hmrae.ae_zeroPlaintextCipher hctLenPoly hct)

/-- Misuse-resistant AE security (`MRAE`) implies multi-query ciphertext integrity (`INTCTXT`),
without requiring a decryption-length bound. -/
theorem MRAE.intCtxt
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    INTCTXT E sampleKey validMsg validNonce := by
  have hintZero := AE.intCtxt (E := fun n => zeroPlaintextCipher (E n)) hctLenPoly hct
    (hmrae.ae_zeroPlaintextCipher hctLenPoly hct)
  apply INTCTXT.of_negligible
  intro adversary hadversary
  refine (hintZero.negligible adversary hadversary).congr fun n => ?_
  have heq : (E n).intCtxtGame (sampleKey n) (validMsg n) (validNonce n) (adversary n []) =
      (zeroPlaintextCipher (E n)).intCtxtGame (sampleKey n) (validMsg n) (validNonce n)
        (adversary n []) := by
    simp only [intCtxtGame, intCtxtExperiment]
    congr 1
    funext k
    congr 1
    congr 1
    congr 1
    funext q
    cases q with
    | inl _ => rfl
    | inr q' =>
      cases q' with
      | inl _ => rfl
      | inr q'' =>
        funext st
        simp [intCtxtOracle, zeroPlaintextCipher]
  rw [heq]

/-- Misuse-resistant AE security (`MRAE`) implies single-forgery `CiphertextIntegrity`, without
requiring a decryption-length bound. -/
theorem MRAE.ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    CiphertextIntegrity E sampleKey validMsg validNonce :=
  (hmrae.intCtxt hctLenPoly hct).ciphertextIntegrity hctLenPoly hct

/-- Misuse-resistant AE security (`MRAE`) implies `AEAD` (`INDCPAAD ∧ CiphertextIntegrity`),
without requiring a decryption-length bound. -/
theorem MRAE.aead
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → Bool}
    {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hvalidPoly : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => valid n m₀ m₁)
      encValidPairInput encBool)
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadm : ∀ n m₀ m₁, valid n m₀ m₁ = true →
      validMsg n m₀ = true ∧ validMsg n m₁ = true ∧ ctLen n m₀.length = ctLen n m₁.length)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    AEAD E sampleKey valid validMsg validNonce :=
  ⟨hmrae.indcpaAD hvalidPoly hctLenPoly hadm hct, hmrae.ciphertextIntegrity hctLenPoly hct⟩

end Cslib.Crypto.NonceCipher
