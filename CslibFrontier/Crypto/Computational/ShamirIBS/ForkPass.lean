/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.Scheme
public import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
public import CslibFrontier.Languages.Probabilistic.Forking
public import Cslib.Foundations.Data.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.EncLen

/-!
# Native forking pass for RSA Shamir IBS

This module implements one strict-PPT pass of the adaptive EUF-ID-CMA forking reduction for RSA
Shamir identity-based signatures (`ShamirIBS`), together with its exact agreement with the typed
forking program `OracleComp.forkingAlgorithm`.

* **Oracle channels (`ShamirOracleOp`):** `hashId` (`H₁`), `hashMsg` (`H₂`), `extract`
  (identity key extraction), and `sign` (message signing).
* **Guarded saved-coin replay (`savedShamirReplay`):** truncates the forger's coins at the
  input-dependent clock while rejecting keys above `keyC * (n + 1) ^ keyD`.
* **Native pass (`shamirForkStep`, `shamirForkRun`, `shamirForkFinish`, `shamirForkPass`):**
  runs the replay against pre-sampled identity units `uSlots`, simulated signing
  randomness/challenges `(signNonces, signChals)`, `H₂` answer bank `answers`, challenge residue
  `y`, and guessed target slot `targetIdx`. Certified in `isPPTOn_shamirForkPass`
  via `IsOraclePPTOn.run_interpret_preprocess`.
* **Typed agreement (`shamirTypedProgram`, `eval_shamirForkPass`):** proves that when `answers`
  has length `savedCoinBudget c d keyC keyD n + 1`, the native pass computes the exact outcome of
  `OracleComp.forkingAlgorithm`.
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Probability OracleComp Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Oracle operations and encodings -/

/-- The four oracle channels of the adaptive EUF-ID-CMA game for Shamir IBS. -/
inductive ShamirOracleOp : Type
  | hashId
  | hashMsg
  | extract
  | sign
  deriving DecidableEq

/-- Map `ShamirOracleOp` bijectively to `Bool × Bool` for compact binary encoding. -/
@[expose] def ShamirOracleOp.toBoolPair : ShamirOracleOp → Bool × Bool
  | .hashId => (false, false)
  | .hashMsg => (false, true)
  | .extract => (true, false)
  | .sign => (true, true)

theorem ShamirOracleOp.toBoolPair_injective :
    Function.Injective ShamirOracleOp.toBoolPair := by
  intro a b h
  cases a <;> cases b <;> simp_all [ShamirOracleOp.toBoolPair]

instance : Finite ShamirOracleOp :=
  Finite.of_injective _ ShamirOracleOp.toBoolPair_injective

/-- Canonical binary encoding of `ShamirOracleOp`. -/
@[expose] def encShamirOracleOp : ShamirOracleOp ↪ List Bool :=
  ⟨fun op => encProd encBool encBool op.toBoolPair,
    (encProd encBool encBool).injective.comp ShamirOracleOp.toBoolPair_injective⟩

/-- Encoding of a Shamir IBS forgery tuple `(id, msg, sig)`. -/
abbrev encShamirForgery : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Total word decoder returning `(id, msg, sig)`. -/
@[expose] def shamirForgeryDecoder : Decoder encShamirForgery :=
  Decoder.bits.pair (Decoder.bits.pair Decoder.bits)

theorem decode_encShamirForgery (x : List Bool × List Bool × List Bool) :
    shamirForgeryDecoder.decode (encShamirForgery x) = x :=
  shamirForgeryDecoder.decode_enc x

/-- The raw oracle calls of a Shamir IBS word forger. -/
abbrev RawShamirSpec : OracleSpec (ShamirOracleOp × List Bool) :=
  fun _ => List Bool

/-- Guard the public key length, truncate the saved coin tape, and decode `(id, msg, sig)` with
external channels passed explicitly. -/
@[expose] def savedShamirReplay {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (query : ShamirOracleOp → List Bool → OracleComp spec (List Bool))
    (c d keyC keyD : ℕ) :
    ℕ × List Bool × List Bool → OracleComp spec (List Bool × List Bool × List Bool)
  | (n, pk, tape) =>
    if pk.length ≤ keyC * (n + 1) ^ keyD then
      shamirForgeryDecoder.decode <$>
        machine.runCoins query
          (tape.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d))
          (encProd encUnary encBits (n, pk))
    else pure ([], [], [])

@[fun_prop] theorem isOraclePPTOn_savedShamirReplay {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) :
    IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) encShamirForgery
      (savedShamirReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD) := by
  change IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) encShamirForgery
    fun p : ℕ × List Bool × List Bool =>
      savedShamirReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD (p.1, p.2.1, p.2.2)
  simp only [savedShamirReplay]
  refine IsOraclePPTOn.ite (by fun_prop)
    (IsOraclePPTOn.map ?_ shamirForgeryDecoder.computableInPolyTime)
    (ComputableInPolyTime.const ([], [], [])).isOraclePPTOn
  refine machine.isOraclePPTOn_runCoins.preprocess
    (prepare := fun p : ℕ × List Bool × List Bool =>
      (p.2.2.take (c * ((encProd encUnary encBits (p.1, p.2.1)).length + 1) ^ d),
        encProd encUnary encBits (p.1, p.2.1))) ?_
  exact (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)).prod
    (ComputableInPolyTime.encoding_comp (by fun_prop))

theorem savedShamirReplay_eq_interpret {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (query : ShamirOracleOp → List Bool → OracleComp spec (List Bool))
    (c d keyC keyD : ℕ) (input : ℕ × List Bool × List Bool) :
    savedShamirReplay machine query c d keyC keyD input =
      interpret (fun request => query request.1 request.2)
        (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
          (op, word)) c d keyC keyD input) := by
  rcases input with ⟨n, pk, tape⟩
  simp only [savedShamirReplay]
  split_ifs <;> simp [interpret_map, interpret_runCoins]

theorem interpret_sumHandler_savedShamirReplay {k : ℕ} {Control : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (left : (n : ℕ) → m (Fin (n + 1)))
    (right : (q : ShamirOracleOp × List Bool) → m (List Bool))
    (c d keyC keyD : ℕ) (input : ℕ × List Bool × List Bool) :
    interpret (sumHandler left right)
      (savedShamirReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD input) =
      interpret right
        (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
          (op, word)) c d keyC keyD input) := by
  rw [savedShamirReplay_eq_interpret, interpret_interpret]
  congr 1 with q
  exact ProbOracleComp.interpret_query left right (q.1, q.2)

theorem isQueryBounded_savedShamirReplay {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (query : ShamirOracleOp → List Bool → OracleComp spec (List Bool))
    (hquery : ∀ op word, IsQueryBounded (query op word) 1) (c d keyC keyD n : ℕ)
    (pk coins : List Bool) :
    IsQueryBounded (savedShamirReplay machine query c d keyC keyD (n, pk, coins))
      (savedCoinBudget c d keyC keyD n) := by
  dsimp only [savedShamirReplay]
  split_ifs with hpk
  · refine (isCostBounded_map_iff _ _ _).mpr
      ((machine.isCostBounded_runCoins query 1 hquery _ _).mono ?_)
    simpa only [List.length_take, Nat.mul_one] using
      (Nat.min_le_left _ _).trans (clock_le_savedCoinBudget c d keyC keyD n hpk)
  · exact .pure _ _

/-! ### Pass state, banks, step, and final check -/

/-- Entry in the `H₁` table binding identity `id` to call slot `slot` and residue `idVal`. -/
structure ShamirH1Entry where
  /-- Identity bitstring queried to `H₁`. -/
  id : List Bool
  /-- Assigned pre-sampled identity slot index. -/
  slot : ℕ
  /-- Derived `H₁` group residue modulo `N`. -/
  idVal : ℕ

/-- Encoding of a `ShamirH1Entry` (`slot` in unary so lookup and cloning stay linear). -/
enc_structure encShamirH1Entry : ShamirH1Entry where
  id : encBits, slot : encUnary, idVal : encNat

/-- Entry in the `H₂` table matching `SchnorrForkEntry`. -/
structure ShamirForkEntry where
  /-- Encoded `H₂` point `(id, t, msg)`. -/
  point : List Bool
  /-- Assigned `H₂` challenge bitstring. -/
  challenge : List Bool
  /-- `0` when programmed by `sign`, `i + 1` for the reduction's own `H₂` query `i`. -/
  tag : ℕ

/-- Encoding of a `ShamirForkEntry`. -/
enc_structure encShamirForkEntry : ShamirForkEntry where
  point : encBits, challenge : encBits, tag : encUnary

/-- Presampled inputs and banks for one pass of the Shamir IBS reduction. -/
structure ShamirForkBanks where
  /-- Target RSA challenge residue `y = x ^ e % N`. -/
  y : ℕ
  /-- Guessed identity slot index for embedding `y`. -/
  targetIdx : ℕ
  /-- Pre-sampled unit exponents `u_i` for identity slots. -/
  uSlots : List ℕ
  /-- Pre-sampled signing nonces modulo `N`. -/
  signNonces : List ℕ
  /-- Pre-sampled simulated challenge bitstrings for signing queries. -/
  signChals : List (List Bool)
  /-- Forking-lemma `H₂` answer bank. -/
  answers : List (List Bool)

/-- Encoding of `ShamirForkBanks`. -/
enc_structure encShamirForkBanks : ShamirForkBanks where
  y : encNat, targetIdx : encUnary, uSlots : (encList encNat),
  signNonces : (encList encNat), signChals : (encList encBits), answers : (encList encBits)

/-- Mutable state of one pass of the Shamir IBS reduction. -/
structure ShamirForkState where
  /-- Association list caching `H₁` identity mappings. -/
  h1Table : List ShamirH1Entry
  /-- Association list caching `H₂` point mappings and fork tags. -/
  h2Table : List ShamirForkEntry
  /-- Identities queried to the `extract` oracle. -/
  extractLog : List (List Bool)
  /-- Identity-message pairs queried to the `sign` oracle. -/
  signLog : List (List Bool × List Bool)
  /-- True once `extract` is called on the guessed `targetIdx`. -/
  aborted : Bool
  /-- Count of distinct adversary-side `H₂` queries served from `answers`. -/
  count : ℕ
  /-- Total number of oracle calls executed so far. -/
  used : ℕ

/-- Encoding of `ShamirForkState`. -/
enc_structure encShamirForkState : ShamirForkState where
  h1Table : (encList encShamirH1Entry), h2Table : (encList encShamirForkEntry),
  extractLog : (encList encBits), signLog : (encList (encProd encBits encBits)),
  aborted : encBool, count : encUnary, used : encUnary

/-- Full input of one native pass. -/
structure ShamirForkPassInput where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Target RSA public key `(N, e)`. -/
  publicKey : RSAPublicKey
  /-- Saved random coin tape for replay. -/
  tape : List Bool
  /-- Pre-sampled oracle banks and challenge data. -/
  banks : ShamirForkBanks

/-- Encoding of `ShamirForkPassInput`. -/
enc_structure encShamirForkPassInput : ShamirForkPassInput where
  secParam : encUnary, publicKey : encRSAPublicKey, tape : encBits, banks : encShamirForkBanks

/-- Output of one native pass. -/
structure ShamirForkResult where
  /-- Forking-lemma `H₂` query tag (`0` for abort/invalid, `i + 1` for query `i`). -/
  forkTag : ℕ
  /-- Identity slot index of the forged identity. -/
  slot : ℕ
  /-- Challenge bitstring at the forgery point. -/
  challenge : List Bool
  /-- Forged identity bitstring. -/
  id : List Bool
  /-- Forged message bitstring. -/
  msg : List Bool
  /-- Encoded forged signature word `(t, s)`. -/
  sig : List Bool

/-- Encoding of `ShamirForkResult`. -/
enc_structure encShamirForkResult : ShamirForkResult where
  forkTag : encUnary, slot : encUnary, challenge : encBits,
  id : encBits, msg : encBits, sig : encBits

/-- Look up `id` in `st.h1Table` or register it at slot `st.used` when `uSlots` suffices. -/
@[expose] def shamirEnsureId (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) : ℕ × ℕ × ShamirForkState :=
  (st.h1Table.find? (fun entry => entry.id == id)).elim
    (if st.used < banks.uSlots.length then
      let slot := st.used
      let u := banks.uSlots.getD slot 1
      let uPow := powMod pk.N u pk.e
      let idVal := if pk.N = 0 then 0 else
        if slot == banks.targetIdx then (banks.y * uPow) % pk.N else uPow % pk.N
      (slot, idVal, ShamirForkState.mk (⟨id, slot, idVal⟩ :: st.h1Table)
        st.h2Table st.extractLog st.signLog st.aborted st.count st.used)
    else
      (0, if pk.N = 0 then 0 else 1 % pk.N, st))
    fun entry => (entry.slot, if pk.N = 0 then 0 else entry.idVal % pk.N, st)

/-- Handle a `hashId` call in the native pass. -/
@[expose] def shamirStepHashId (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) : List Bool × ShamirForkState :=
  let (_, idVal, st₁) := shamirEnsureId pk banks st word
  (encNat idVal, ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog st₁.signLog
    st₁.aborted st₁.count (st₁.used + 1))

/-- Handle a `hashMsg` call in the native pass. -/
@[expose] def shamirStepHashMsg (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) : List Bool × ShamirForkState :=
  let (_, _, st₁) := shamirEnsureId pk banks st (idOfHashPoint word)
  (st₁.h2Table.find? (fun entry => entry.point == word)).elim
    (if st₁.count < banks.answers.length then
      let ch := banks.answers.getD st₁.count []
      (ch, ShamirForkState.mk st₁.h1Table (⟨word, ch, st₁.count + 1⟩ :: st₁.h2Table)
        st₁.extractLog st₁.signLog st₁.aborted (st₁.count + 1) (st₁.used + 1))
    else
      ([], ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog st₁.signLog
        st₁.aborted st₁.count (st₁.used + 1)))
    fun entry => (entry.challenge, ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog
      st₁.signLog st₁.aborted st₁.count (st₁.used + 1))

/-- Handle an `extract` call in the native pass, aborting if `slot == banks.targetIdx`. -/
@[expose] def shamirStepExtract (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) : List Bool × ShamirForkState :=
  let (slot, _, st₁) := shamirEnsureId pk banks st word
  if slot == banks.targetIdx then
    ([], ShamirForkState.mk st₁.h1Table st₁.h2Table (word :: st₁.extractLog) st₁.signLog
      true st₁.count (st₁.used + 1))
  else
    let sk := if pk.N = 0 then 0 else (banks.uSlots.getD slot 1) % pk.N
    (encNat sk, ShamirForkState.mk st₁.h1Table st₁.h2Table (word :: st₁.extractLog) st₁.signLog
      st₁.aborted st₁.count (st₁.used + 1))

/-- Handle a `sign` call in the native pass without a secret key for the target slot. -/
@[expose] def shamirStepSign (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) : List Bool × ShamirForkState :=
  let im := (Decoder.bits.pair Decoder.bits).decode word
  let (_, idVal, st₁) := shamirEnsureId pk banks st im.1
  let r := if pk.N = 0 then 0 else (banks.signNonces.getD st₁.used 1) % pk.N
  let chBits := banks.signChals.getD st₁.used []
  let sig := if pk.N = 0 then encodeSig (0, 0) else
    simSignCoreWord pk.N pk.e idVal r (challengeVal chBits)
  let t := (decodeSig sig).1
  let pt := hashPoint im.1 t im.2
  (sig, ShamirForkState.mk st₁.h1Table (⟨pt, chBits, 0⟩ :: st₁.h2Table) st₁.extractLog
    (im :: st₁.signLog) st₁.aborted st₁.count (st₁.used + 1))

/-- Execute one oracle call of the native pass. -/
@[expose] def shamirForkStep (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (request : ShamirOracleOp × List Bool) (st : ShamirForkState) :
    List Bool × ShamirForkState :=
  if request.1 = .hashId then shamirStepHashId pk banks request.2 st
  else if request.1 = .hashMsg then shamirStepHashMsg pk banks request.2 st
  else if request.1 = .extract then shamirStepExtract pk banks request.2 st
  else shamirStepSign pk banks request.2 st

/-- Run the guarded replay of a forger against `shamirForkStep`. -/
@[expose] noncomputable def shamirForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (input : ShamirForkPassInput) :
    ProbComp ((List Bool × List Bool × List Bool) × ShamirForkState) :=
  (interpret
    (sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun request st => pure (shamirForkStep input.publicKey input.banks request st)))
    (savedShamirReplay machine (fun op word => ProbOracleComp.query (op, word))
      c d keyC keyD
      (input.secParam, encRSAPublicKey input.publicKey, input.tape))).run
    ⟨[], [], [], [], false, 0, 0⟩

/-- Final check of one native pass. -/
@[expose] def shamirForkFinish (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (out : (List Bool × List Bool × List Bool) × ShamirForkState) : ShamirForkResult :=
  let ((id, msg, sig), st) := out
  let (slot, idVal, st₁) := shamirEnsureId pk banks st id
  let t := (decodeSig sig).1
  let pt := hashPoint id t msg
  let (chBits, tag, queries) :=
    (st₁.h2Table.find? (fun entry => entry.point == pt)).elim
      (banks.answers.getD st₁.count [], st₁.count + 1, st₁.count + 1)
      fun entry => (entry.challenge, entry.tag, st₁.count)
  let won := (!st₁.aborted) &&
    verifyWord pk idVal (challengeVal chBits) sig &&
    (!st₁.extractLog.contains id) &&
    (!st₁.signLog.contains (id, msg))
  let valid := won && (0 < tag) && (tag ≤ banks.answers.length) && (tag ≤ queries)
  ⟨if valid then tag else 0, slot, chBits, id, msg, sig⟩

/-- Complete native pass of the Shamir IBS forking reduction. -/
@[expose] noncomputable def shamirForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (input : ShamirForkPassInput) : ProbComp ShamirForkResult :=
  shamirForkFinish input.publicKey input.banks <$>
    shamirForkRun machine c d keyC keyD input

/-! ### Polynomial-time certificates for `shamirForkStep`, `shamirForkFinish`, and `shamirForkPass`
-/

private theorem poly_shamirEnsureId_miss {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {banks : α → ShamirForkBanks}
    {st : α → ShamirForkState} {idWord : α → List Bool}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hb : ComputableInPolyTime banks enc encShamirForkBanks)
    (hst : ComputableInPolyTime st enc encShamirForkState)
    (hid : ComputableInPolyTime idWord enc encBits) :
    ComputableInPolyTime
      (fun a => if (st a).used < (banks a).uSlots.length then
        let slot := (st a).used
        let u := (banks a).uSlots.getD slot 1
        let uPow := powMod (pk a).N u (pk a).e
        let idVal := if (pk a).N = 0 then 0 else
          if slot == (banks a).targetIdx then ((banks a).y * uPow) % (pk a).N else uPow % (pk a).N
        (slot, idVal, ShamirForkState.mk (⟨idWord a, slot, idVal⟩ :: (st a).h1Table)
          (st a).h2Table (st a).extractLog (st a).signLog (st a).aborted (st a).count (st a).used)
      else (0, if (pk a).N = 0 then 0 else 1 % (pk a).N, st a))
      enc (encProd encUnary (encProd encNat encShamirForkState)) := by
  have hN := encRSAPublicKey_N_polyTime hpk
  have he := encRSAPublicKey_e_polyTime hpk
  have hslot : ComputableInPolyTime (fun a => (st a).used) enc encUnary := by fun_prop
  have huSlots : ComputableInPolyTime (fun a => (banks a).uSlots) enc (encList encNat) := by
    fun_prop
  have huLen : ComputableInPolyTime (fun a => (banks a).uSlots.length) enc encUnary :=
    (ComputableInPolyTime.length_list encNat).comp huSlots
  have hu : ComputableInPolyTime (fun a => (banks a).uSlots.getD (st a).used 1) enc encNat :=
    ComputableInPolyTime.listGetDWithInput huSlots hslot 1
  have huPow := computableInPolyTime_powMod hN hu he
  have hy : ComputableInPolyTime (fun a => (banks a).y) enc encNat := by fun_prop
  have htarget : ComputableInPolyTime (fun a => (banks a).targetIdx) enc encUnary := by fun_prop
  have hzero : ComputableInPolyTime (fun a => decide ((pk a).N = 0)) enc encBool :=
    ComputableInPolyTime.decide_eq' hN (ComputableInPolyTime.const 0)
  have hidValBranch := ComputableInPolyTime.ite (hslot.beq htarget)
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hy huPow) hN)
    (ComputableInPolyTime.binary_mod' huPow hN)
  have hidVal := ComputableInPolyTime.ite_decide hzero (ComputableInPolyTime.const 0) hidValBranch
  have hcond : ComputableInPolyTime (fun a => decide ((st a).used < (banks a).uSlots.length))
      enc encBool := ComputableInPolyTime.unary_lt.comp (hslot.prod huLen)
  have hentry : ComputableInPolyTime (fun a => (⟨idWord a, (st a).used,
      if (pk a).N = 0 then 0 else
        if (st a).used == (banks a).targetIdx then
          ((banks a).y * powMod (pk a).N ((banks a).uSlots.getD (st a).used 1) (pk a).e) %
            (pk a).N
        else powMod (pk a).N ((banks a).uSlots.getD (st a).used 1) (pk a).e % (pk a).N⟩ :
        ShamirH1Entry)) enc encShamirH1Entry := by fun_prop
  have hst' : ComputableInPolyTime (fun a => ShamirForkState.mk
      (⟨idWord a, (st a).used,
        if (pk a).N = 0 then 0 else
          if (st a).used == (banks a).targetIdx then
            ((banks a).y * powMod (pk a).N ((banks a).uSlots.getD (st a).used 1) (pk a).e) %
              (pk a).N
          else powMod (pk a).N ((banks a).uSlots.getD (st a).used 1) (pk a).e % (pk a).N⟩ ::
        (st a).h1Table)
      (st a).h2Table (st a).extractLog (st a).signLog (st a).aborted (st a).count (st a).used)
      enc encShamirForkState := by fun_prop
  have hbranch1 := hslot.prod (hidVal.prod hst')
  have hzUnary : ComputableInPolyTime (fun _ : α => (0 : ℕ)) enc encUnary :=
    ComputableInPolyTime.const 0
  have hzNat : ComputableInPolyTime (fun _ : α => (0 : ℕ)) enc encNat :=
    ComputableInPolyTime.const 0
  have hoNat : ComputableInPolyTime (fun _ : α => (1 : ℕ)) enc encNat :=
    ComputableInPolyTime.const 1
  have hbranch2 := hzUnary.prod
    ((ComputableInPolyTime.ite_decide hzero hzNat
      (ComputableInPolyTime.binary_mod' hoNat hN)).prod hst)
  exact ComputableInPolyTime.ite_decide hcond hbranch1 hbranch2

private theorem poly_shamirEnsureId {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {banks : α → ShamirForkBanks}
    {st : α → ShamirForkState} {idWord : α → List Bool}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hb : ComputableInPolyTime banks enc encShamirForkBanks)
    (hst : ComputableInPolyTime st enc encShamirForkState)
    (hid : ComputableInPolyTime idWord enc encBits) :
    ComputableInPolyTime (fun a => shamirEnsureId (pk a) (banks a) (st a) (idWord a))
      enc (encProd encUnary (encProd encNat encShamirForkState)) := by
  unfold shamirEnsureId
  have htable : ComputableInPolyTime (fun a => (st a).h1Table) enc
      (encList encShamirH1Entry) := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : α × ShamirH1Entry => p.2.id == idWord p.1)
      (encProd enc encShamirH1Entry) encBool := by
    have hfst := ComputableInPolyTime.fst enc encShamirH1Entry
    have hid1 := hid.comp hfst
    have hid2 : ComputableInPolyTime (fun p : α × ShamirH1Entry => p.2.id)
        (encProd enc encShamirH1Entry) encBits := by fun_prop
    exact hid2.beq hid1
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a entry => entry.id == idWord a) htable htest
  have hhit : ComputableInPolyTime
      (fun p : α × ShamirH1Entry =>
        (p.2.slot, if (pk p.1).N = 0 then 0 else p.2.idVal % (pk p.1).N, st p.1))
      (encProd enc encShamirH1Entry)
      (encProd encUnary (encProd encNat encShamirForkState)) := by
    have hfst := ComputableInPolyTime.fst enc encShamirH1Entry
    have hpk1 := hpk.comp hfst
    have hN := encRSAPublicKey_N_polyTime hpk1
    have hidVal : ComputableInPolyTime (fun p : α × ShamirH1Entry => p.2.idVal)
        (encProd enc encShamirH1Entry) encNat := by fun_prop
    have hmod := ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hN (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_mod' hidVal hN)
    have hst1 := hst.comp hfst
    have hslot : ComputableInPolyTime (fun p : α × ShamirH1Entry => p.2.slot)
        (encProd enc encShamirH1Entry) encUnary := by fun_prop
    exact hslot.prod (hmod.prod hst1)
  exact ComputableInPolyTime.optionElimWithInput hfind
    (poly_shamirEnsureId_miss hpk hb hst hid)
    (body := fun a entry =>
      (entry.slot, if (pk a).N = 0 then 0 else entry.idVal % (pk a).N, st a)) hhit

private theorem poly_shamirStepHashId {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {banks : α → ShamirForkBanks}
    {word : α → List Bool} {st : α → ShamirForkState}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hb : ComputableInPolyTime banks enc encShamirForkBanks)
    (hw : ComputableInPolyTime word enc encBits)
    (hst : ComputableInPolyTime st enc encShamirForkState) :
    ComputableInPolyTime (fun a => shamirStepHashId (pk a) (banks a) (word a) (st a))
      enc (encProd encBits encShamirForkState) := by
  unfold shamirStepHashId
  have hens := poly_shamirEnsureId hpk hb hst hw
  have hidVal := hens.snd'.fst'
  have hst1 := hens.snd'.snd'
  exact (ComputableInPolyTime.encoding_comp hidVal).prod (by fun_prop)

private theorem poly_shamirStepHashMsg_miss {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {banks : α → ShamirForkBanks}
    {word : α → List Bool} {st : α → ShamirForkState}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hb : ComputableInPolyTime banks enc encShamirForkBanks)
    (hw : ComputableInPolyTime word enc encBits)
    (hst : ComputableInPolyTime st enc encShamirForkState) :
    ComputableInPolyTime
      (fun a =>
        let st₁ := (shamirEnsureId (pk a) (banks a) (st a) (idOfHashPoint (word a))).2.2
        if st₁.count < (banks a).answers.length then
          let ch := (banks a).answers.getD st₁.count []
          (ch, ShamirForkState.mk st₁.h1Table (⟨word a, ch, st₁.count + 1⟩ :: st₁.h2Table)
            st₁.extractLog st₁.signLog st₁.aborted (st₁.count + 1) (st₁.used + 1))
        else
          ([], ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog st₁.signLog
            st₁.aborted st₁.count (st₁.used + 1)))
      enc (encProd encBits encShamirForkState) := by
  have hidPoint := computableInPolyTime_idOfHashPoint.comp hw
  have hst1 := (poly_shamirEnsureId hpk hb hst hidPoint).snd'.snd'
  have hcount : ComputableInPolyTime
      (fun a => (shamirEnsureId (pk a) (banks a) (st a) (idOfHashPoint (word a))).2.2.count)
      enc encUnary := by fun_prop
  have hans : ComputableInPolyTime (fun a => (banks a).answers) enc (encList encBits) := by
    fun_prop
  have haLen : ComputableInPolyTime (fun a => (banks a).answers.length) enc encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hans
  have hch := ComputableInPolyTime.listGetDWithInput hans hcount []
  have hcond : ComputableInPolyTime
      (fun a => decide ((shamirEnsureId (pk a) (banks a) (st a)
        (idOfHashPoint (word a))).2.2.count < (banks a).answers.length)) enc encBool :=
    ComputableInPolyTime.unary_lt.comp (hcount.prod haLen)
  have hb1 : ComputableInPolyTime
      (fun a =>
        let st₁ := (shamirEnsureId (pk a) (banks a) (st a) (idOfHashPoint (word a))).2.2
        let ch := (banks a).answers.getD st₁.count []
        (ch, ShamirForkState.mk st₁.h1Table (⟨word a, ch, st₁.count + 1⟩ :: st₁.h2Table)
          st₁.extractLog st₁.signLog st₁.aborted (st₁.count + 1) (st₁.used + 1)))
      enc (encProd encBits encShamirForkState) := by fun_prop
  have hb2 : ComputableInPolyTime
      (fun a =>
        let st₁ := (shamirEnsureId (pk a) (banks a) (st a) (idOfHashPoint (word a))).2.2
        ([], ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog st₁.signLog
          st₁.aborted st₁.count (st₁.used + 1)))
      enc (encProd encBits encShamirForkState) := by fun_prop
  exact ComputableInPolyTime.ite_decide hcond hb1 hb2

private theorem poly_shamirStepHashMsg {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {banks : α → ShamirForkBanks}
    {word : α → List Bool} {st : α → ShamirForkState}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hb : ComputableInPolyTime banks enc encShamirForkBanks)
    (hw : ComputableInPolyTime word enc encBits)
    (hst : ComputableInPolyTime st enc encShamirForkState) :
    ComputableInPolyTime (fun a => shamirStepHashMsg (pk a) (banks a) (word a) (st a))
      enc (encProd encBits encShamirForkState) := by
  unfold shamirStepHashMsg
  have hidPoint := computableInPolyTime_idOfHashPoint.comp hw
  have hens := poly_shamirEnsureId hpk hb hst hidPoint
  have hst1 := hens.snd'.snd'
  have htable : ComputableInPolyTime
      (fun a => (shamirEnsureId (pk a) (banks a) (st a) (idOfHashPoint (word a))).2.2.h2Table)
      enc (encList encShamirForkEntry) := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : α × ShamirForkEntry => p.2.point == word p.1)
      (encProd enc encShamirForkEntry) encBool := by
    have hw1 := hw.comp (ComputableInPolyTime.fst enc encShamirForkEntry)
    have hpt : ComputableInPolyTime (fun p : α × ShamirForkEntry => p.2.point)
        (encProd enc encShamirForkEntry) encBits := by fun_prop
    exact hpt.beq hw1
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun a entry => entry.point == word a) htable htest
  have hhit : ComputableInPolyTime
      (fun p : α × ShamirForkEntry =>
        let st₁ := (shamirEnsureId (pk p.1) (banks p.1) (st p.1) (idOfHashPoint (word p.1))).2.2
        (p.2.challenge, ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog
          st₁.signLog st₁.aborted st₁.count (st₁.used + 1)))
      (encProd enc encShamirForkEntry) (encProd encBits encShamirForkState) := by
    have hst1' := hst1.comp (ComputableInPolyTime.fst enc encShamirForkEntry)
    fun_prop
  exact ComputableInPolyTime.optionElimWithInput hfind
    (poly_shamirStepHashMsg_miss hpk hb hw hst)
    (body := fun a entry =>
      let st₁ := (shamirEnsureId (pk a) (banks a) (st a) (idOfHashPoint (word a))).2.2
      (entry.challenge, ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog
        st₁.signLog st₁.aborted st₁.count (st₁.used + 1))) hhit

private theorem poly_shamirStepExtract {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {banks : α → ShamirForkBanks}
    {word : α → List Bool} {st : α → ShamirForkState}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hb : ComputableInPolyTime banks enc encShamirForkBanks)
    (hw : ComputableInPolyTime word enc encBits)
    (hst : ComputableInPolyTime st enc encShamirForkState) :
    ComputableInPolyTime (fun a => shamirStepExtract (pk a) (banks a) (word a) (st a))
      enc (encProd encBits encShamirForkState) := by
  unfold shamirStepExtract
  have hens := poly_shamirEnsureId hpk hb hst hw
  have hslot := hens.fst'
  have hst1 := hens.snd'.snd'
  have hN := encRSAPublicKey_N_polyTime hpk
  have hzero := ComputableInPolyTime.decide_eq' hN (ComputableInPolyTime.const 0)
  have huSlots : ComputableInPolyTime (fun a => (banks a).uSlots) enc (encList encNat) := by
    fun_prop
  have hu := ComputableInPolyTime.listGetDWithInput huSlots hslot 1
  have hsk := ComputableInPolyTime.ite_decide hzero (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.binary_mod' hu hN)
  have htarget : ComputableInPolyTime (fun a => (banks a).targetIdx) enc encUnary := by fun_prop
  have hb1 : ComputableInPolyTime
      (fun a =>
        let st₁ := (shamirEnsureId (pk a) (banks a) (st a) (word a)).2.2
        ([], ShamirForkState.mk st₁.h1Table st₁.h2Table (word a :: st₁.extractLog) st₁.signLog
          true st₁.count (st₁.used + 1)))
      enc (encProd encBits encShamirForkState) := by fun_prop
  have hb2 : ComputableInPolyTime
      (fun a =>
        let slot := (shamirEnsureId (pk a) (banks a) (st a) (word a)).1
        let st₁ := (shamirEnsureId (pk a) (banks a) (st a) (word a)).2.2
        let sk := if (pk a).N = 0 then 0 else ((banks a).uSlots.getD slot 1) % (pk a).N
        (encNat sk, ShamirForkState.mk st₁.h1Table st₁.h2Table (word a :: st₁.extractLog)
          st₁.signLog st₁.aborted st₁.count (st₁.used + 1)))
      enc (encProd encBits encShamirForkState) := by
    have hesk := ComputableInPolyTime.encoding_comp hsk
    have hstOut : ComputableInPolyTime
        (fun a =>
          let st₁ := (shamirEnsureId (pk a) (banks a) (st a) (word a)).2.2
          ShamirForkState.mk st₁.h1Table st₁.h2Table (word a :: st₁.extractLog)
            st₁.signLog st₁.aborted st₁.count (st₁.used + 1))
        enc encShamirForkState := by fun_prop
    exact hesk.prod hstOut
  exact ComputableInPolyTime.ite (hslot.beq htarget) hb1 hb2

private theorem poly_shamirForkEntry_mk {α : Type} {enc : α ↪ List Bool}
    {pt ch : α → List Bool} {tag : α → ℕ}
    (hpt : ComputableInPolyTime pt enc encBits)
    (hch : ComputableInPolyTime ch enc encBits)
    (htag : ComputableInPolyTime tag enc encUnary) :
    ComputableInPolyTime (fun a => ShamirForkEntry.mk (pt a) (ch a) (tag a))
      enc encShamirForkEntry := by
  fun_prop

private theorem poly_shamirForkState_mk {α : Type} {enc : α ↪ List Bool}
    {h1 : α → List ShamirH1Entry} {h2 : α → List ShamirForkEntry}
    {ex : α → List (List Bool)} {sg : α → List (List Bool × List Bool)}
    {ab : α → Bool} {cnt usd : α → ℕ}
    (hh1 : ComputableInPolyTime h1 enc (encList encShamirH1Entry))
    (hh2 : ComputableInPolyTime h2 enc (encList encShamirForkEntry))
    (hex : ComputableInPolyTime ex enc (encList encBits))
    (hsg : ComputableInPolyTime sg enc (encList (encProd encBits encBits)))
    (hab : ComputableInPolyTime ab enc encBool)
    (hcnt : ComputableInPolyTime cnt enc encUnary)
    (husd : ComputableInPolyTime usd enc encUnary) :
    ComputableInPolyTime
      (fun a => ShamirForkState.mk (h1 a) (h2 a) (ex a) (sg a) (ab a) (cnt a) (usd a))
      enc encShamirForkState := by
  fun_prop

private theorem poly_shamirStepSign {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {banks : α → ShamirForkBanks}
    {word : α → List Bool} {st : α → ShamirForkState}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hb : ComputableInPolyTime banks enc encShamirForkBanks)
    (hw : ComputableInPolyTime word enc encBits)
    (hst : ComputableInPolyTime st enc encShamirForkState) :
    ComputableInPolyTime (fun a => shamirStepSign (pk a) (banks a) (word a) (st a))
      enc (encProd encBits encShamirForkState) := by
  unfold shamirStepSign
  have him : ComputableInPolyTime (fun a => (Decoder.bits.pair Decoder.bits).decode (word a))
      enc (encProd encBits encBits) :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hw
  have hens := poly_shamirEnsureId hpk hb hst him.fst'
  have hidVal := hens.snd'.fst'
  have hst1 := hens.snd'.snd'
  have hused : ComputableInPolyTime (fun a => (shamirEnsureId (pk a) (banks a) (st a)
      ((Decoder.bits.pair Decoder.bits).decode (word a)).1).2.2.used) enc encUnary := by
    fun_prop
  have hN := encRSAPublicKey_N_polyTime hpk
  have he := encRSAPublicKey_e_polyTime hpk
  have hnonces : ComputableInPolyTime (fun a => (banks a).signNonces) enc (encList encNat) := by
    fun_prop
  have hchals : ComputableInPolyTime (fun a => (banks a).signChals) enc (encList encBits) := by
    fun_prop
  have hzero := ComputableInPolyTime.decide_eq' hN (ComputableInPolyTime.const 0)
  have hr := ComputableInPolyTime.ite_decide hzero (ComputableInPolyTime.const 0)
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.listGetDWithInput hnonces hused 1) hN)
  have hch := ComputableInPolyTime.listGetDWithInput hchals hused []
  have hc := computableInPolyTime_challengeVal hch
  have hsig := ComputableInPolyTime.ite_decide hzero
    (ComputableInPolyTime.const (encodeSig (0, 0)))
    (computableInPolyTime_simSignCoreWord hN he hidVal hr hc)
  have ht := (computableInPolyTime_decodeSig.comp hsig).fst'
  have hpt := computableInPolyTime_hashPoint him.fst' ht him.snd'
  have hentry := poly_shamirForkEntry_mk hpt hch (ComputableInPolyTime.const 0)
  have hh2old : ComputableInPolyTime (fun a => (shamirEnsureId (pk a) (banks a) (st a)
      ((Decoder.bits.pair Decoder.bits).decode (word a)).1).2.2.h2Table)
      enc (encList encShamirForkEntry) := by fun_prop
  have hh2 := (ComputableInPolyTime.cons encShamirForkEntry).comp (hentry.prod hh2old)
  have hh1 : ComputableInPolyTime (fun a => (shamirEnsureId (pk a) (banks a) (st a)
      ((Decoder.bits.pair Decoder.bits).decode (word a)).1).2.2.h1Table)
      enc (encList encShamirH1Entry) := by fun_prop
  have hex : ComputableInPolyTime (fun a => (shamirEnsureId (pk a) (banks a) (st a)
      ((Decoder.bits.pair Decoder.bits).decode (word a)).1).2.2.extractLog)
      enc (encList encBits) := by fun_prop
  have hsgOld : ComputableInPolyTime (fun a => (shamirEnsureId (pk a) (banks a) (st a)
      ((Decoder.bits.pair Decoder.bits).decode (word a)).1).2.2.signLog)
      enc (encList (encProd encBits encBits)) := by fun_prop
  have hsg := (ComputableInPolyTime.cons (encProd encBits encBits)).comp (him.prod hsgOld)
  have hab : ComputableInPolyTime (fun a => (shamirEnsureId (pk a) (banks a) (st a)
      ((Decoder.bits.pair Decoder.bits).decode (word a)).1).2.2.aborted) enc encBool := by
    fun_prop
  have hcnt : ComputableInPolyTime (fun a => (shamirEnsureId (pk a) (banks a) (st a)
      ((Decoder.bits.pair Decoder.bits).decode (word a)).1).2.2.count) enc encUnary := by
    fun_prop
  have husd := ComputableInPolyTime.unary_succ.comp hused
  exact hsig.prod (poly_shamirForkState_mk hh1 hh2 hex hsg hab hcnt husd)

theorem computableInPolyTime_shamirForkStep :
    ComputableInPolyTime
      (fun x : RSAPublicKey × ShamirForkBanks × (ShamirOracleOp × List Bool) × ShamirForkState =>
        shamirForkStep x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd encRSAPublicKey (encProd encShamirForkBanks
        (encProd (encProd encShamirOracleOp encBits) encShamirForkState)))
      (encProd encBits encShamirForkState) := by
  unfold shamirForkStep
  let E := encProd encRSAPublicKey (encProd encShamirForkBanks
    (encProd (encProd encShamirOracleOp encBits) encShamirForkState))
  have hpk : ComputableInPolyTime (fun x => x.1) E encRSAPublicKey := by fun_prop
  have hb : ComputableInPolyTime (fun x => x.2.1) E encShamirForkBanks := by fun_prop
  have hop : ComputableInPolyTime (fun x => x.2.2.1.1) E encShamirOracleOp := by fun_prop
  have hw : ComputableInPolyTime (fun x => x.2.2.1.2) E encBits := by fun_prop
  have hst : ComputableInPolyTime (fun x => x.2.2.2) E encShamirForkState := by fun_prop
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hop (ComputableInPolyTime.const ShamirOracleOp.hashId))
    (poly_shamirStepHashId hpk hb hw hst)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hop (ComputableInPolyTime.const ShamirOracleOp.hashMsg))
      (poly_shamirStepHashMsg hpk hb hw hst)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hop (ComputableInPolyTime.const ShamirOracleOp.extract))
        (poly_shamirStepExtract hpk hb hw hst)
        (poly_shamirStepSign hpk hb hw hst)))

private theorem nat_encLength_le_of_le {x y : ℕ} (h : x ≤ y) :
    (encNat x).length ≤ (encNat y).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem idVal_encLength_le (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) :
    (encNat (shamirEnsureId pk banks st id).2.1).length ≤ (encNat pk.N).length := by
  unfold shamirEnsureId
  cases h : st.h1Table.find? (fun entry => entry.id == id) with
  | some entry =>
    simp only [Option.elim_some]
    by_cases h0 : pk.N = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      exact nat_encLength_le_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
  | none =>
    simp only [Option.elim_none]
    by_cases hlt : st.used < banks.uSlots.length
    · simp only [hlt, ↓reduceIte]
      by_cases h0 : pk.N = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hslot : st.used == banks.targetIdx
        · simp only [hslot, ↓reduceIte]
          exact nat_encLength_le_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
        · simp only [hslot, Bool.false_eq_true, ↓reduceIte]
          exact nat_encLength_le_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
    · simp only [hlt, ↓reduceIte]
      by_cases h0 : pk.N = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact nat_encLength_le_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le

private theorem shamirForkInvariant_step (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (request : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hinv : ∀ entry ∈ st.h2Table, entry.challenge.length ≤ (encShamirForkBanks banks).length) :
    ∀ entry ∈ (shamirForkStep pk banks request st).2.h2Table,
      entry.challenge.length ≤ (encShamirForkBanks banks).length := by
  have he_lt (b : ShamirForkBanks) (l : List (List Bool))
      (hl : (encList encBits l).length ≤ (encShamirForkBanks b).length) (idx : ℕ) :
      (l.getD idx []).length ≤ (encShamirForkBanks b).length := by
    rw [List.getD_eq_getElem?_getD]
    cases hg : l[idx]? with
    | none => simp
    | some ch =>
      have hmem := (length_le_encList_of_mem encBits (List.mem_of_getElem? hg)).trans hl
      simp only [encBits_apply] at hmem
      exact hmem
  have hbank_ans : (encList encBits banks.answers).length ≤ (encShamirForkBanks banks).length := by
    enc_len [encShamirForkBanks_apply]
  have hbank_ch : (encList encBits banks.signChals).length ≤ (encShamirForkBanks banks).length := by
    enc_len [encShamirForkBanks_apply]
  have hens_tab (id : List Bool) :
      (shamirEnsureId pk banks st id).2.2.h2Table = st.h2Table := by
    unfold shamirEnsureId
    cases st.h1Table.find? _ with
    | some _ => rfl
    | none => split_ifs <;> rfl
  unfold shamirForkStep
  split_ifs
  · simp only [shamirStepHashId, hens_tab]; exact hinv
  · simp only [shamirStepHashMsg]
    cases hfind : (shamirEnsureId pk banks st (idOfHashPoint request.2)).2.2.h2Table.find? _ with
    | some _ => simp only [Option.elim_some, hens_tab]; exact hinv
    | none =>
      simp only [Option.elim_none]
      split_ifs
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact he_lt banks banks.answers hbank_ans _
        · rw [hens_tab] at he; exact hinv e he
      · rw [hens_tab]; exact hinv
  · simp only [shamirStepExtract]
    split_ifs <;> exact fun e he => by simp only [hens_tab] at he; exact hinv e he
  · simp only [shamirStepSign]
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact he_lt banks banks.signChals hbank_ch _
    · rw [hens_tab] at he; exact hinv e he

private theorem polyBounded_stepAux :
    ∃ c₀ d₀ : ℕ, ∀ w : List Bool,
      (idOfHashPoint w).length ≤ c₀ * (w.length + 1) ^ d₀ ∧
      (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w)).length ≤
        c₀ * (w.length + 1) ^ d₀ := by
  have h1 := computableInPolyTime_idOfHashPoint.polyBounded_length
  have h2 := (Decoder.bits.pair Decoder.bits).computableInPolyTime.polyBounded_length
  obtain ⟨c₁, d₁, hc₁⟩ := h1.exists_le
  obtain ⟨c₂, d₂, hc₂⟩ := h2.exists_le
  refine ⟨c₁ + c₂, max d₁ d₂, fun w => ?_⟩
  have hpow₁ := Nat.pow_le_pow_right (Nat.succ_pos w.length) (le_max_left d₁ d₂)
  have hpow₂ := Nat.pow_le_pow_right (Nat.succ_pos w.length) (le_max_right d₁ d₂)
  have hb₁ := (hc₁ w).trans (Nat.mul_le_mul_left c₁ hpow₁)
  have hb₂ := (hc₂ w).trans (Nat.mul_le_mul_left c₂ hpow₂)
  simp only [encBits_apply] at hb₁ hb₂ ⊢
  refine ⟨hb₁.trans ?_, hb₂.trans ?_⟩
  · nlinarith
  · nlinarith

private theorem encShamirForkState_length_add (st st' : ShamirForkState)
    {d1 d2 d3 d4 dc du : ℕ}
    (h1 : (encList encShamirH1Entry st'.h1Table).length ≤
      (encList encShamirH1Entry st.h1Table).length + d1)
    (h2 : (encList encShamirForkEntry st'.h2Table).length ≤
      (encList encShamirForkEntry st.h2Table).length + d2)
    (h3 : (encList encBits st'.extractLog).length ≤ (encList encBits st.extractLog).length + d3)
    (h4 : (encList (encProd encBits encBits) st'.signLog).length ≤
      (encList (encProd encBits encBits) st.signLog).length + d4)
    (hc : st'.count ≤ st.count + dc) (hu : st'.used ≤ st.used + du) :
    (encShamirForkState st').length ≤
      (encShamirForkState st).length + 2 * d1 + 2 * d2 + 2 * d3 + 2 * d4 + 2 * dc + du := by
  have hab : (encBool st'.aborted).length = (encBool st.aborted).length := by
    cases st'.aborted <;> cases st.aborted <;> rfl
  simp only [encShamirForkState_apply, length_encProd, hab, encUnary_apply, List.length_replicate]
  omega

private theorem shamirEnsureId_growth (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) (stepCap : ℕ) (hstep_pos : 1 ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hid : id.length ≤ stepCap) :
    (encList encShamirH1Entry (shamirEnsureId pk banks st id).2.2.h1Table).length ≤
      (encList encShamirH1Entry st.h1Table).length + 15 * stepCap ∧
    (shamirEnsureId pk banks st id).2.2.h2Table = st.h2Table ∧
    (shamirEnsureId pk banks st id).2.2.extractLog = st.extractLog ∧
    (shamirEnsureId pk banks st id).2.2.signLog = st.signLog ∧
    (shamirEnsureId pk banks st id).2.2.count = st.count ∧
    (shamirEnsureId pk banks st id).2.2.used = st.used := by
  unfold shamirEnsureId
  cases h : st.h1Table.find? _ with
  | some _ => exact ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [Option.elim_none]
    by_cases hlt : st.used < banks.uSlots.length
    · simp only [hlt, ↓reduceIte]
      have hnat : (encNat (if pk.N = 0 then 0 else
          if st.used == banks.targetIdx then
            (banks.y * powMod pk.N (banks.uSlots.getD st.used 1) pk.e) % pk.N
          else powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N)).length ≤ stepCap := by
        by_cases h0 : pk.N = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          refine (nat_encLength_le_of_le ?_).trans hNcap
          split_ifs <;> exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
      have hslot_le : st.used ≤ stepCap := hlt.le.trans huSlots_cap
      refine ⟨?_, trivial, trivial, trivial, trivial, trivial⟩
      simp only [encList_cons, List.length_append, length_delimit, encShamirH1Entry_apply,
        length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
      omega
    · simp only [hlt, ↓reduceIte]
      exact ⟨by simp, trivial, trivial, trivial, trivial, trivial⟩

private theorem shamirStepHashMsg_bounds (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) (stepCap : ℕ) (hstep_pos : 1 ≤ stepCap)
    (hinv : ∀ entry ∈ st.h2Table, entry.challenge.length ≤ (encShamirForkBanks banks).length)
    (hbLen : (encShamirForkBanks banks).length ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hbans_cap : (encList encBits banks.answers).length ≤ stepCap)
    (hdec1 : (idOfHashPoint word).length ≤ stepCap) (hreq : word.length ≤ stepCap) :
    (shamirStepHashMsg pk banks word st).1.length ≤ 40 * stepCap ∧
    (encShamirForkState (shamirStepHashMsg pk banks word st).2).length ≤
      (encShamirForkState st).length + 200 * stepCap := by
  simp only [shamirStepHashMsg]
  have hg := shamirEnsureId_growth pk banks st (idOfHashPoint word) stepCap hstep_pos hNcap
    huSlots_cap hdec1
  set st₁ := (shamirEnsureId pk banks st (idOfHashPoint word)).2.2
  cases hfind : st₁.h2Table.find? (fun entry => entry.point == word) with
  | some entry =>
    have hmem := (hinv entry (hg.2.1 ▸ List.mem_of_find?_eq_some hfind)).trans hbLen
    simp only [Option.elim_some]
    refine ⟨hmem.trans (by omega),
      (encShamirForkState_length_add st (ShamirForkState.mk st₁.h1Table st₁.h2Table
          st₁.extractLog st₁.signLog st₁.aborted st₁.count (st₁.used + 1))
        (d2 := 0) (d3 := 0) (d4 := 0) (dc := 0) (du := 1)
        hg.1 (by rw [hg.2.1]; omega) (by rw [hg.2.2.1]; omega) (by rw [hg.2.2.2.1]; omega)
        (by rw [hg.2.2.2.2.1]; omega) (by rw [hg.2.2.2.2.2])).trans ?_⟩
    omega
  | none =>
    simp only [Option.elim_none]
    by_cases hcnt : st₁.count < banks.answers.length
    · simp only [hcnt, ↓reduceIte]
      have hch_len : (banks.answers.getD st₁.count []).length ≤ stepCap := by
        rw [List.getD_eq_getElem?_getD]
        cases hget : banks.answers[st₁.count]? with
        | none => simp
        | some ch =>
          have hmc := (length_le_encList_of_mem encBits (List.mem_of_getElem? hget)).trans hbans_cap
          simpa only [encBits_apply, Option.getD_some] using hmc
      have hcnt_len : st₁.count ≤ stepCap :=
        (hcnt.le.trans (length_le_length_encList encBits banks.answers)).trans hbans_cap
      have h2add : (encList encShamirForkEntry (⟨word, banks.answers.getD st₁.count [],
          st₁.count + 1⟩ :: st₁.h2Table)).length ≤
          (encList encShamirForkEntry st.h2Table).length + 20 * stepCap := by
        rw [hg.2.1]
        simp only [encList_cons, List.length_append, length_delimit, encShamirForkEntry_apply,
          length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
        omega
      refine ⟨hch_len.trans (by omega),
        (encShamirForkState_length_add st (ShamirForkState.mk st₁.h1Table
            (⟨word, banks.answers.getD st₁.count [], st₁.count + 1⟩ :: st₁.h2Table)
            st₁.extractLog st₁.signLog st₁.aborted (st₁.count + 1) (st₁.used + 1))
          (d3 := 0) (d4 := 0) (dc := 1) (du := 1)
          hg.1 h2add (by rw [hg.2.2.1]; omega) (by rw [hg.2.2.2.1]; omega)
          (by rw [hg.2.2.2.2.1]) (by rw [hg.2.2.2.2.2])).trans ?_⟩
      omega
    · simp only [hcnt, ↓reduceIte]
      refine ⟨by simp,
        (encShamirForkState_length_add st (ShamirForkState.mk st₁.h1Table st₁.h2Table
            st₁.extractLog st₁.signLog st₁.aborted st₁.count (st₁.used + 1))
          (d2 := 0) (d3 := 0) (d4 := 0) (dc := 0) (du := 1)
          hg.1 (by rw [hg.2.1]; omega) (by rw [hg.2.2.1]; omega) (by rw [hg.2.2.2.1]; omega)
          (by rw [hg.2.2.2.2.1]; omega) (by rw [hg.2.2.2.2.2])).trans ?_⟩
      omega

private theorem shamirStepExtract_bounds (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) (stepCap : ℕ) (hstep_pos : 1 ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hreq : word.length ≤ stepCap) :
    (shamirStepExtract pk banks word st).1.length ≤ 40 * stepCap ∧
    (encShamirForkState (shamirStepExtract pk banks word st).2).length ≤
      (encShamirForkState st).length + 200 * stepCap := by
  simp only [shamirStepExtract]
  have hg := shamirEnsureId_growth pk banks st word stepCap hstep_pos hNcap huSlots_cap hreq
  have hexAdd : (encList encBits
      (word :: (shamirEnsureId pk banks st word).2.2.extractLog)).length ≤
      (encList encBits st.extractLog).length + 3 * stepCap := by
    rw [hg.2.2.1]
    simp only [encList_cons, List.length_append, length_delimit, encBits_apply]
    omega
  set st₁ := (shamirEnsureId pk banks st word).2.2
  by_cases hslot : (shamirEnsureId pk banks st word).1 == banks.targetIdx
  · simp only [hslot, ↓reduceIte]
    refine ⟨by simp,
      (encShamirForkState_length_add st (ShamirForkState.mk st₁.h1Table st₁.h2Table
          (word :: st₁.extractLog) st₁.signLog true st₁.count (st₁.used + 1))
        (d2 := 0) (d4 := 0) (dc := 0) (du := 1)
        hg.1 (by rw [hg.2.1]; omega) hexAdd (by rw [hg.2.2.2.1]; omega)
        (by rw [hg.2.2.2.2.1]; omega) (by rw [hg.2.2.2.2.2])).trans ?_⟩
    omega
  · simp only [hslot, Bool.false_eq_true, ↓reduceIte]
    have hsk_cap : (encNat (if pk.N = 0 then 0 else
        (banks.uSlots.getD (shamirEnsureId pk banks st word).1 1) % pk.N)).length ≤
        stepCap := by
      by_cases h0 : pk.N = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact (nat_encLength_le_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le).trans hNcap
    refine ⟨hsk_cap.trans (by omega),
      (encShamirForkState_length_add st (ShamirForkState.mk st₁.h1Table st₁.h2Table
          (word :: st₁.extractLog) st₁.signLog st₁.aborted st₁.count (st₁.used + 1))
        (d2 := 0) (d4 := 0) (dc := 0) (du := 1)
        hg.1 (by rw [hg.2.1]; omega) hexAdd (by rw [hg.2.2.2.1]; omega)
        (by rw [hg.2.2.2.2.1]; omega) (by rw [hg.2.2.2.2.2])).trans ?_⟩
    omega

private theorem shamirStepSign_bounds (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) (stepCap : ℕ)
    (hstep_pos : 1 ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hbch_cap : (encList encBits banks.signChals).length ≤ stepCap)
    (hdec2 : (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode word)).length ≤
      stepCap) :
    (shamirStepSign pk banks word st).1.length ≤ 40 * stepCap ∧
    (encShamirForkState (shamirStepSign pk banks word st).2).length ≤
      (encShamirForkState st).length + 200 * stepCap := by
  simp only [shamirStepSign]
  set im := (Decoder.bits.pair Decoder.bits).decode word
  have him1_len : im.1.length ≤ stepCap := by enc_len at hdec2 ⊢
  have him2_len : im.2.length ≤ stepCap := by enc_len at hdec2 ⊢
  have hg := shamirEnsureId_growth pk banks st im.1 stepCap hstep_pos hNcap huSlots_cap him1_len
  set st₁ := (shamirEnsureId pk banks st im.1).2.2
  set sig := if pk.N = 0 then encodeSig (0, 0) else
    simSignCoreWord pk.N pk.e (shamirEnsureId pk banks st im.1).2.1
      (if pk.N = 0 then 0 else banks.signNonces.getD st₁.used 1 % pk.N)
      (challengeVal (banks.signChals.getD st₁.used []))
  have ht_len : (decodeSig sig).1 ≤ pk.N := by
    by_cases h0 : pk.N = 0
    · simp [sig, h0, decodeSig_encodeSig]
    · simp only [sig, h0, ↓reduceIte, simSignCoreWord, decodeSig_encodeSig]
      exact (simCommitWord_lt (Nat.pos_of_ne_zero h0) _ _ _ _).le
  have hs_len : (decodeSig sig).2 ≤ pk.N := by
    by_cases h0 : pk.N = 0
    · simp [sig, h0, decodeSig_encodeSig]
    · simp only [sig, h0, ↓reduceIte, simSignCoreWord, decodeSig_encodeSig]
      exact (simRespondWord_lt (Nat.pos_of_ne_zero h0) _ _ _ _).le
  have hsig_len : sig.length ≤ 4 * stepCap + 8 := by
    have hsig_eq : sig = encodeSig ((decodeSig sig).1, (decodeSig sig).2) := by
      by_cases h0 : pk.N = 0 <;> simp [sig, h0, simSignCoreWord]
    have hb1 := (nat_encLength_le_of_le ht_len).trans hNcap
    have hb2 := (nat_encLength_le_of_le hs_len).trans hNcap
    rw [hsig_eq]
    enc_len [encodeSig] at hb1 hb2 ⊢
  have hpt_len : (hashPoint im.1 (decodeSig sig).1 im.2).length ≤ 6 * stepCap + 8 := by
    have hb1 := (nat_encLength_le_of_le ht_len).trans hNcap
    enc_len [hashPoint] at him1_len him2_len hb1 ⊢
  have hch_len : (banks.signChals.getD st₁.used []).length ≤ stepCap := by
    rw [List.getD_eq_getElem?_getD]
    cases hget : banks.signChals[st₁.used]? with
    | none => simp
    | some ch =>
      have hmc := (length_le_encList_of_mem encBits (List.mem_of_getElem? hget)).trans hbch_cap
      simpa only [encBits_apply, Option.getD_some] using hmc
  have h2add : (encList encShamirForkEntry
      (⟨hashPoint im.1 (decodeSig sig).1 im.2, banks.signChals.getD st₁.used [], 0⟩ ::
        st₁.h2Table)).length ≤
      (encList encShamirForkEntry st.h2Table).length + 65 * stepCap := by
    rw [hg.2.1]
    simp only [encList_cons, List.length_append, length_delimit, encShamirForkEntry_apply,
      length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
    omega
  have hsgAdd : (encList (encProd encBits encBits) (im :: st₁.signLog)).length ≤
      (encList (encProd encBits encBits) st.signLog).length + 3 * stepCap := by
    rw [hg.2.2.2.1]
    simp only [encList_cons, List.length_append, length_delimit]
    omega
  have hstate := encShamirForkState_length_add st
    (ShamirForkState.mk st₁.h1Table
      (⟨hashPoint im.1 (decodeSig sig).1 im.2, banks.signChals.getD st₁.used [], 0⟩ :: st₁.h2Table)
      st₁.extractLog (im :: st₁.signLog) st₁.aborted st₁.count (st₁.used + 1))
    (d3 := 0) (dc := 0) (du := 1)
    hg.1 h2add (by rw [hg.2.2.1]; exact le_rfl) hsgAdd
    (by rw [hg.2.2.2.2.1]; exact le_rfl) (by rw [hg.2.2.2.2.2])
  refine ⟨hsig_len.trans (by omega), hstate.trans (by omega)⟩

private theorem shamirForkStep_bounds (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (request : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hinv : ∀ entry ∈ st.h2Table, entry.challenge.length ≤ (encShamirForkBanks banks).length)
    (c₀ d₀ : ℕ)
    (hdec : (idOfHashPoint request.2).length ≤ c₀ * (request.2.length + 1) ^ d₀ ∧
      (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode request.2)).length ≤
        c₀ * (request.2.length + 1) ^ d₀) :
    (shamirForkStep pk banks request st).1.length ≤
      40 * ((encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length +
        c₀ * (request.2.length + 1) ^ d₀ + request.2.length + 1) ∧
    (encShamirForkState (shamirForkStep pk banks request st).2).length ≤
      (encShamirForkState st).length +
        200 * ((encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length +
          c₀ * (request.2.length + 1) ^ d₀ + request.2.length + 1) := by
  have hbLen : (encShamirForkBanks banks).length ≤
      (encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length := by enc_len
  have hNlen : (encNat pk.N).length ≤
      (encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length := by
    have h1 : (encNat pk.N).length ≤ (encRSAPublicKey pk).length := by
      enc_len [encRSAPublicKey_apply]
    have h2 : (encRSAPublicKey pk).length ≤
        (encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length := by enc_len
    exact h1.trans h2
  have huSlots : (encList encNat banks.uSlots).length ≤
      (encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length := by
    have h1 : (encList encNat banks.uSlots).length ≤ (encShamirForkBanks banks).length := by
      enc_len [encShamirForkBanks_apply]
    exact h1.trans hbLen
  have hbans : (encList encBits banks.answers).length ≤
      (encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length := by
    have h1 : (encList encBits banks.answers).length ≤ (encShamirForkBanks banks).length := by
      enc_len [encShamirForkBanks_apply]
    exact h1.trans hbLen
  have hbch : (encList encBits banks.signChals).length ≤
      (encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length := by
    have h1 : (encList encBits banks.signChals).length ≤ (encShamirForkBanks banks).length := by
      enc_len [encShamirForkBanks_apply]
    exact h1.trans hbLen
  set stepCap := (encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length +
    c₀ * (request.2.length + 1) ^ d₀ + request.2.length + 1
  have huSlots_cap : banks.uSlots.length ≤ stepCap :=
    ((length_le_length_encList encNat banks.uSlots).trans huSlots).trans (by omega)
  have hNcap : (encNat pk.N).length ≤ stepCap := hNlen.trans (by omega)
  cases h1 : request.1 <;> simp only [shamirForkStep, h1, ite_true, ite_false,
    show (ShamirOracleOp.hashMsg = .hashId) = False by decide,
    show (ShamirOracleOp.extract = .hashId) = False by decide,
    show (ShamirOracleOp.extract = .hashMsg) = False by decide,
    show (ShamirOracleOp.sign = .hashId) = False by decide,
    show (ShamirOracleOp.sign = .hashMsg) = False by decide,
    show (ShamirOracleOp.sign = .extract) = False by decide]
  · simp only [shamirStepHashId]
    have hlen := (idVal_encLength_le pk banks st request.2).trans hNcap
    have hg := shamirEnsureId_growth pk banks st request.2 stepCap (by omega) hNcap huSlots_cap
      (by omega)
    set st₁ := (shamirEnsureId pk banks st request.2).2.2
    refine ⟨hlen.trans (by omega),
      (encShamirForkState_length_add st (ShamirForkState.mk st₁.h1Table st₁.h2Table
          st₁.extractLog st₁.signLog st₁.aborted st₁.count (st₁.used + 1))
        (d2 := 0) (d3 := 0) (d4 := 0) (dc := 0) (du := 1)
        hg.1 (by rw [hg.2.1]; omega) (by rw [hg.2.2.1]; omega)
        (by rw [hg.2.2.2.1]; omega) (by rw [hg.2.2.2.2.1]; omega)
        (by rw [hg.2.2.2.2.2])).trans ?_⟩
    omega
  · exact shamirStepHashMsg_bounds pk banks request.2 st stepCap (by omega) hinv
      (hbLen.trans (by omega)) hNcap huSlots_cap (hbans.trans (by omega))
      (hdec.1.trans (by omega)) (by omega)
  · exact shamirStepExtract_bounds pk banks request.2 st stepCap (by omega) hNcap huSlots_cap
      (by omega)
  · exact shamirStepSign_bounds pk banks request.2 st stepCap (by omega) hNcap huSlots_cap
      (hbch.trans (by omega)) (hdec.2.trans (by omega))

theorem isPPTOn_shamirForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD : ℕ) :
    IsPPTOn encShamirForkPassInput
      (encProd encShamirForgery encShamirForkState)
      (shamirForkRun machine c d keyC keyD) := by
  obtain ⟨c₀, d₀, hdec⟩ := polyBounded_stepAux
  have hhandler : IsPPTOn
      (encProd encShamirForkPassInput
        (encProd (encProd encShamirOracleOp encBits) encShamirForkState))
      (encProd encBits encShamirForkState)
      (fun (caller, request, st) =>
        pure (shamirForkStep caller.publicKey caller.banks request st)) :=
    (computableInPolyTime_shamirForkStep.comp
      (show ComputableInPolyTime
        (fun x : ShamirForkPassInput × (ShamirOracleOp × List Bool) × ShamirForkState =>
          (x.1.publicKey, x.1.banks, x.2.1, x.2.2)) _ _ by fun_prop)).isPPTOn
  refine (isOraclePPTOn_savedShamirReplay machine c d keyC keyD).run_interpret_preprocess
    (input := encShamirForkPassInput) (operationEncoding := encShamirOracleOp)
    (stateEncoding := encShamirForkState)
    (handler := fun caller request st =>
      pure (shamirForkStep caller.publicKey caller.banks request st))
    (prepare := fun caller : ShamirForkPassInput =>
      (caller.secParam, encRSAPublicKey caller.publicKey, caller.tape))
    (initial := fun _ => (⟨[], [], [], [], false, 0, 0⟩ : ShamirForkState))
    (resources := fun caller word => 200 * ((encShamirForkPassInput caller).length +
      c₀ * (word.length + 1) ^ d₀ + word.length + 1))
    (by fun_prop) hhandler (ComputableInPolyTime.const _)
    (fun caller st =>
      ∀ e ∈ st.h2Table, e.challenge.length ≤ (encShamirForkBanks caller.banks).length)
    (fun _ _ => by simp) (by fun_prop) ?_
  intro caller request st hinv result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  refine ⟨shamirForkInvariant_step caller.publicKey caller.banks request st hinv, ?_, ?_⟩
  · have hb := (shamirForkStep_bounds caller.publicKey caller.banks request st hinv c₀ d₀
      (hdec request.2)).1
    have hpb :
        (encProd encRSAPublicKey encShamirForkBanks (caller.publicKey, caller.banks)).length ≤
          (encShamirForkPassInput caller).length := by
      enc_len [encShamirForkPassInput_apply]
    omega
  · have hb := (shamirForkStep_bounds caller.publicKey caller.banks request st hinv c₀ d₀
      (hdec request.2)).2
    have hpb :
        (encProd encRSAPublicKey encShamirForkBanks (caller.publicKey, caller.banks)).length ≤
          (encShamirForkPassInput caller).length := by
      enc_len [encShamirForkPassInput_apply]
    omega

private theorem poly_shamirForkFinish_lookup :
    ComputableInPolyTime
      (fun x : (RSAPublicKey × ShamirForkBanks) ×
          ((List Bool × List Bool × List Bool) × ShamirForkState) =>
        let r := (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2
        (r.h2Table.find? (fun entry =>
          entry.point == hashPoint x.2.1.1 (decodeSig x.2.1.2.2).1 x.2.1.2.1)).elim
            (x.1.2.answers.getD r.count [], r.count + 1, r.count + 1)
            (fun entry => (entry.challenge, entry.tag, r.count)))
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd (encProd encBits (encProd encBits encBits)) encShamirForkState))
      (encProd encBits (encProd encUnary encUnary)) := by
  let E := encProd (encProd encRSAPublicKey encShamirForkBanks)
    (encProd (encProd encBits (encProd encBits encBits)) encShamirForkState)
  have hpk : ComputableInPolyTime (fun x => x.1.1) E encRSAPublicKey := by fun_prop
  have hb : ComputableInPolyTime (fun x => x.1.2) E encShamirForkBanks := by fun_prop
  have hid : ComputableInPolyTime (fun x => x.2.1.1) E encBits := by fun_prop
  have hmsg : ComputableInPolyTime (fun x => x.2.1.2.1) E encBits := by fun_prop
  have hsig : ComputableInPolyTime (fun x => x.2.1.2.2) E encBits := by fun_prop
  have hst : ComputableInPolyTime (fun x => x.2.2) E encShamirForkState := by fun_prop
  have hens := poly_shamirEnsureId hpk hb hst hid
  have hst1 := hens.snd'.snd'
  have ht := (computableInPolyTime_decodeSig.comp hsig).fst'
  have hpt := computableInPolyTime_hashPoint hid ht hmsg
  have htable : ComputableInPolyTime
      (fun x => (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.h2Table)
      E (encList encShamirForkEntry) := by fun_prop
  have htest : ComputableInPolyTime
      (fun p : ((RSAPublicKey × ShamirForkBanks) ×
          ((List Bool × List Bool × List Bool) × ShamirForkState)) × ShamirForkEntry =>
        p.2.point == hashPoint p.1.2.1.1 (decodeSig p.1.2.1.2.2).1 p.1.2.1.2.1)
      (encProd E encShamirForkEntry) encBool := by
    have hpt1 := hpt.comp (ComputableInPolyTime.fst E encShamirForkEntry)
    have hpt2 : ComputableInPolyTime (fun p : _ × ShamirForkEntry => p.2.point)
        (encProd E encShamirForkEntry) encBits := by fun_prop
    exact hpt2.beq hpt1
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun x entry =>
      entry.point == hashPoint x.2.1.1 (decodeSig x.2.1.2.2).1 x.2.1.2.1)
    htable htest
  have hcount : ComputableInPolyTime
      (fun x => (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.count) E encUnary := by fun_prop
  have hans : ComputableInPolyTime (fun x => x.1.2.answers) E (encList encBits) := by fun_prop
  have hfresh := ComputableInPolyTime.listGetDWithInput hans hcount []
  have hmiss : ComputableInPolyTime
      (fun x => ((x.1.2.answers.getD (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.count []),
        (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.count + 1,
        (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.count + 1))
      E (encProd encBits (encProd encUnary encUnary)) := by fun_prop
  have hhit : ComputableInPolyTime
      (fun p : ((RSAPublicKey × ShamirForkBanks) ×
          ((List Bool × List Bool × List Bool) × ShamirForkState)) × ShamirForkEntry =>
        (p.2.challenge, p.2.tag,
          (shamirEnsureId p.1.1.1 p.1.1.2 p.1.2.2 p.1.2.1.1).2.2.count))
      (encProd E encShamirForkEntry)
      (encProd encBits (encProd encUnary encUnary)) := by
    have hcount' := hcount.comp (ComputableInPolyTime.fst E encShamirForkEntry)
    fun_prop
  exact ComputableInPolyTime.optionElimWithInput hfind hmiss
    (body := fun x entry =>
      (entry.challenge, entry.tag, (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.count))
    hhit

private theorem poly_shamirForkFinish_valid :
    ComputableInPolyTime
      (fun x : (RSAPublicKey × ShamirForkBanks) ×
          ((List Bool × List Bool × List Bool) × ShamirForkState) =>
        let r := (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2
        let res := (r.h2Table.find? (fun entry =>
          entry.point == hashPoint x.2.1.1 (decodeSig x.2.1.2.2).1 x.2.1.2.1)).elim
            (x.1.2.answers.getD r.count [], r.count + 1, r.count + 1)
            (fun entry => (entry.challenge, entry.tag, r.count))
        (((!r.aborted && verifyWord x.1.1
              (shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.1 (challengeVal res.1) x.2.1.2.2) &&
            !r.extractLog.contains x.2.1.1) &&
            !r.signLog.contains (x.2.1.1, x.2.1.2.1)) &&
          decide (0 < res.2.1) && decide (res.2.1 ≤ x.1.2.answers.length) &&
          decide (res.2.1 ≤ res.2.2))
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd (encProd encBits (encProd encBits encBits)) encShamirForkState))
      encBool := by
  let E := encProd (encProd encRSAPublicKey encShamirForkBanks)
    (encProd (encProd encBits (encProd encBits encBits)) encShamirForkState)
  have hpk : ComputableInPolyTime (fun x => x.1.1) E encRSAPublicKey := by fun_prop
  have hb : ComputableInPolyTime (fun x => x.1.2) E encShamirForkBanks := by fun_prop
  have hid : ComputableInPolyTime (fun x => x.2.1.1) E encBits := by fun_prop
  have hsig : ComputableInPolyTime (fun x => x.2.1.2.2) E encBits := by fun_prop
  have hst : ComputableInPolyTime (fun x => x.2.2) E encShamirForkState := by fun_prop
  have hidVal := (poly_shamirEnsureId hpk hb hst hid).snd'.fst'
  have hst1 := (poly_shamirEnsureId hpk hb hst hid).snd'.snd'
  have hlookup := poly_shamirForkFinish_lookup
  have hch := hlookup.fst'
  have htag := hlookup.snd'.fst'
  have hqueries := hlookup.snd'.snd'
  have hans : ComputableInPolyTime (fun x => x.1.2.answers) E (encList encBits) := by fun_prop
  have haLen : ComputableInPolyTime (fun x => x.1.2.answers.length) E encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hans
  have hver := computableInPolyTime_verifyWord hpk hidVal
    (computableInPolyTime_challengeVal hch) hsig
  have hab : ComputableInPolyTime
      (fun x => !(shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.aborted) E encBool := by fun_prop
  have hex : ComputableInPolyTime
      (fun x => !(shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.extractLog.contains x.2.1.1)
      E encBool := by fun_prop
  have hsg : ComputableInPolyTime
      (fun x => !(shamirEnsureId x.1.1 x.1.2 x.2.2 x.2.1.1).2.2.signLog.contains
        (x.2.1.1, x.2.1.2.1))
      E encBool := by fun_prop
  have hwon := ((hab.bool_and' hver).bool_and' hex).bool_and' hsg
  have hzlt : ComputableInPolyTime (fun _ : _ => (0 : ℕ)) E encUnary :=
    ComputableInPolyTime.const 0
  have c1 := ComputableInPolyTime.unary_lt.comp (hzlt.prod htag)
  have c2 := ComputableInPolyTime.unary_le.comp (htag.prod haLen)
  have c3 := ComputableInPolyTime.unary_le.comp (htag.prod hqueries)
  exact ((hwon.bool_and' c1).bool_and' c2).bool_and' c3

theorem computableInPolyTime_shamirForkFinish :
    ComputableInPolyTime
      (fun x : (RSAPublicKey × ShamirForkBanks) ×
          ((List Bool × List Bool × List Bool) × ShamirForkState) =>
        shamirForkFinish x.1.1 x.1.2 x.2)
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd encShamirForgery encShamirForkState))
      encShamirForkResult := by
  unfold shamirForkFinish
  let E := encProd (encProd encRSAPublicKey encShamirForkBanks)
    (encProd encShamirForgery encShamirForkState)
  have hpk : ComputableInPolyTime (fun x => x.1.1) E encRSAPublicKey := by fun_prop
  have hb : ComputableInPolyTime (fun x => x.1.2) E encShamirForkBanks := by fun_prop
  have hid : ComputableInPolyTime (fun x => x.2.1.1) E encBits := by fun_prop
  have hmsg : ComputableInPolyTime (fun x => x.2.1.2.1) E encBits := by fun_prop
  have hsig : ComputableInPolyTime (fun x => x.2.1.2.2) E encBits := by fun_prop
  have hst : ComputableInPolyTime (fun x => x.2.2) E encShamirForkState := by fun_prop
  have hslot := (poly_shamirEnsureId hpk hb hst hid).fst'
  have hlookup := poly_shamirForkFinish_lookup
  have hzlt : ComputableInPolyTime (fun _ : _ => (0 : ℕ)) E encUnary :=
    ComputableInPolyTime.const 0
  have hforkTag := ComputableInPolyTime.ite poly_shamirForkFinish_valid hlookup.snd'.fst' hzlt
  have hfin := hforkTag.prod (hslot.prod (hlookup.fst'.prod (hid.prod (hmsg.prod hsig))))
  exact (show ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool × List Bool × List Bool =>
    ShamirForkResult.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) _ _ by
    fun_prop).comp hfin

theorem isPPTOn_shamirForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD : ℕ) :
    IsPPTOn encShamirForkPassInput encShamirForkResult
      (shamirForkPass machine c d keyC keyD) := by
  have hrun := isPPTOn_shamirForkRun machine c d keyC keyD
  have hprep : ComputableInPolyTime
      (fun p : ShamirForkPassInput × ((List Bool × List Bool × List Bool) × ShamirForkState) =>
        ((p.1.publicKey, p.1.banks), p.2))
      (encProd encShamirForkPassInput
        (encProd (encProd encBits (encProd encBits encBits)) encShamirForkState))
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd (encProd encBits (encProd encBits encBits)) encShamirForkState)) := by fun_prop
  exact (hrun.map_with (computableInPolyTime_shamirForkFinish.comp hprep)).congr fun _ => rfl

/-! ### Typed forking program and exact agreement -/

/-- The `H₂` oracle specification of the typed Shamir IBS forking program: queries carry
`(point, slot, idVal)` so a successful fork shares `slot` and `idVal` across both passes. -/
abbrev ShamirH2Spec (w : ℕ) : OracleSpec (List Bool × ℕ × ℕ) :=
  fun _ => BitString w

/-- Execute one oracle call of the typed Shamir IBS forking program. -/
@[expose] def shamirTypedStep {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (request : ShamirOracleOp × List Bool) (st : ShamirForkState) :
    OracleComp (ShamirH2Spec w) (List Bool × ShamirForkState) :=
  if request.1 = .hashMsg then
    let (_, _, st₁) := shamirEnsureId pk banks st (idOfHashPoint request.2)
    (st₁.h2Table.find? (fun entry => entry.point == request.2)).elim
      (let (slot, idVal, _) := shamirEnsureId pk banks st (idOfHashPoint request.2)
      (fun ch => (List.ofFn ch, ShamirForkState.mk st₁.h1Table
        (⟨request.2, List.ofFn ch, st₁.count + 1⟩ :: st₁.h2Table)
        st₁.extractLog st₁.signLog st₁.aborted (st₁.count + 1) (st₁.used + 1))) <$>
        OracleComp.query (spec := ShamirH2Spec w) (request.2, slot, idVal))
      fun entry => pure (entry.challenge, ShamirForkState.mk st₁.h1Table st₁.h2Table
        st₁.extractLog st₁.signLog st₁.aborted st₁.count (st₁.used + 1))
  else pure (shamirForkStep pk banks request st)

/-- Typed final check returning `(validIndexInput, result)`. -/
@[expose] def shamirTypedFinish {w : ℕ} (answersLen : ℕ) (pk : RSAPublicKey)
    (banks : ShamirForkBanks)
    (out : (List Bool × List Bool × List Bool) × ShamirForkState) :
    OracleComp (ShamirH2Spec w) (Option ℕ × ShamirForkResult) :=
  let ((id, msg, sig), st) := out
  let (slot, idVal, st₁) := shamirEnsureId pk banks st id
  let t := (decodeSig sig).1
  let pt := hashPoint id t msg
  let checkWith (chBits : List Bool) (pos : Option ℕ) (queries : ℕ) :
      Option ℕ × ShamirForkResult :=
    let won := (!st₁.aborted) &&
      verifyWord pk idVal (challengeVal chBits) sig &&
      (!st₁.extractLog.contains id) &&
      (!st₁.signLog.contains (id, msg))
    let tag := pos.elim 0 (· + 1)
    let valid := won && (0 < tag) && (tag ≤ answersLen) && (tag ≤ queries)
    (if won then pos else none, ⟨if valid then tag else 0, slot, chBits, id, msg, sig⟩)
  (st₁.h2Table.find? (fun entry => entry.point == pt)).elim
    ((fun ch => checkWith (List.ofFn ch) (some st₁.count) (st₁.count + 1)) <$>
      OracleComp.query (spec := ShamirH2Spec w) (pt, slot, idVal))
    fun entry =>
      let pos := if entry.tag = 0 then none else some (entry.tag - 1)
      pure (checkWith entry.challenge pos st₁.count)

/-- The typed Shamir IBS forking program over saved replay coins and presampled banks. -/
@[expose] def shamirTypedProgram {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks) (tape : List Bool) :
    OracleComp (ShamirH2Spec w) (Option ℕ × ShamirForkResult) :=
  ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
      (fun req => shamirTypedStep pk banks req)
      (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
        (op, word)) c d keyC keyD (n, encRSAPublicKey pk, tape))).run
      ⟨[], [], [], [], false, 0, 0⟩) >>=
    shamirTypedFinish banks.answers.length pk banks

private theorem shamirForkStep_eq_typed {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (answers : List (BitString w)) (hb_ans : banks.answers = answers.map List.ofFn)
    (default : BitString w) (req : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hle : st.count + 1 ≤ answers.length) :
    runWithAnswers default (shamirTypedStep (w := w) pk banks req st) (answers.drop st.count) =
      (shamirForkStep pk banks req st,
        if req.1 = .hashMsg ∧
            ((shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find?
              (fun entry => entry.point == req.2)).isNone
          then [(req.2, (shamirEnsureId pk banks st (idOfHashPoint req.2)).1,
            (shamirEnsureId pk banks st (idOfHashPoint req.2)).2.1)]
          else []) := by
  have hcount : st.count < answers.length := by omega
  cases h1 : req.1
  · simp [shamirTypedStep, shamirForkStep, h1, runWithAnswers_pure]
  · rw [shamirTypedStep, shamirForkStep]
    simp only [h1, ite_true, show (ShamirOracleOp.hashMsg = .hashId) = False by decide, ite_false,
      shamirStepHashMsg, true_and]
    set ens := shamirEnsureId pk banks st (idOfHashPoint req.2)
    have hlen_ans : banks.answers.length = answers.length := by simp [hb_ans]
    cases hfind : ens.2.2.h2Table.find? (fun entry => entry.point == req.2) with
    | some entry =>
      simp only [Option.elim_some, Option.isNone_some, Bool.false_eq_true, ite_false,
        runWithAnswers_pure]
    | none =>
      simp only [Option.elim_none, Option.isNone_none, ite_true, runWithAnswers_map_query]
      have hcnt1 : ens.2.2.count = st.count := by
        dsimp only [ens]; unfold shamirEnsureId
        cases st.h1Table.find? _ with
        | some _ => rfl
        | none =>
          dsimp only
          split_ifs <;> rfl
      have hdrop : (answers.drop st.count).headD default = answers[st.count] := by
        rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hcount,
          Option.getD_some]
      have hget : banks.answers.getD st.count [] = List.ofFn answers[st.count] := by
        rw [hb_ans, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcount]
        rfl
      simp only [hcnt1, hcount, hlen_ans, ite_true, hdrop, hget]
  · simp [shamirTypedStep, shamirForkStep, h1, runWithAnswers_pure]
  · simp [shamirTypedStep, shamirForkStep, h1, runWithAnswers_pure]

private theorem shamirForkStep_count_le (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (req : ShamirOracleOp × List Bool) (st : ShamirForkState) :
    (shamirForkStep pk banks req st).2.count ≤ st.count + 1 ∧
    st.count ≤ (shamirForkStep pk banks req st).2.count := by
  have hcnt : ∀ id, (shamirEnsureId pk banks st id).2.2.count = st.count := fun id => by
    unfold shamirEnsureId
    cases st.h1Table.find? _ with
    | some _ => rfl
    | none => dsimp only; split_ifs <;> rfl
  cases h1 : req.1 <;> simp only [shamirForkStep, h1, shamirStepHashId, shamirStepHashMsg,
    shamirStepExtract, shamirStepSign, ite_true, ite_false,
    show (ShamirOracleOp.hashMsg = .hashId) = False by decide,
    show (ShamirOracleOp.extract = .hashId) = False by decide,
    show (ShamirOracleOp.extract = .hashMsg) = False by decide,
    show (ShamirOracleOp.sign = .hashId) = False by decide,
    show (ShamirOracleOp.sign = .hashMsg) = False by decide,
    show (ShamirOracleOp.sign = .extract) = False by decide]
  · rw [hcnt]; exact ⟨Nat.le_succ _, le_rfl⟩
  · cases h : (shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find? _
    · dsimp only [Option.elim_none]
      split_ifs <;> rw [hcnt] <;> exact ⟨by (try dsimp only); omega, by (try dsimp only); omega⟩
    · simp only [Option.elim_some]; rw [hcnt]; exact ⟨Nat.le_succ _, le_rfl⟩
  · split_ifs <;> simp only [] <;> rw [hcnt] <;> exact ⟨Nat.le_succ _, le_rfl⟩
  · rw [hcnt]; exact ⟨Nat.le_succ _, le_rfl⟩

private theorem shamirForkStep_count_eq {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (answers : List (BitString w)) (hb_ans : banks.answers = answers.map List.ofFn)
    (req : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hle : st.count + 1 ≤ answers.length) :
    (shamirForkStep pk banks req st).2.count = st.count +
      (if req.1 = .hashMsg ∧
          ((shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find?
            (fun entry => entry.point == req.2)).isNone
        then 1 else 0) := by
  have hcnt0 : ∀ id, (shamirEnsureId pk banks st id).2.2.count = st.count := fun id => by
    unfold shamirEnsureId
    cases st.h1Table.find? _ <;> dsimp only
    · split_ifs <;> rfl
    · rfl
  cases h1 : req.1 <;> simp only [shamirForkStep, h1, shamirStepHashId, shamirStepHashMsg,
    shamirStepExtract, shamirStepSign, ite_true, ite_false, false_and,
    show (ShamirOracleOp.hashMsg = .hashId) = False by decide,
    show (ShamirOracleOp.extract = .hashId) = False by decide,
    show (ShamirOracleOp.extract = .hashMsg) = False by decide,
    show (ShamirOracleOp.sign = .hashId) = False by decide,
    show (ShamirOracleOp.sign = .hashMsg) = False by decide,
    show (ShamirOracleOp.sign = .extract) = False by decide]
  · simp [hcnt0]
  · cases hfind : (shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find? _
    · have hlt : st.count < banks.answers.length := by rw [hb_ans, List.length_map]; omega
      simp [Option.elim_none, hcnt0, hlt]
    · simp [Option.elim_some, hcnt0]
  · split_ifs <;> simp [hcnt0]
  · simp [hcnt0]

private theorem run_shamirFork_eq_typed {α : Type} {w : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (answers : List (BitString w))
    (hb_ans : banks.answers = answers.map List.ofFn) (default : BitString w)
    (prog : OracleComp RawShamirSpec α) (q : ℕ) (hq : IsQueryBounded prog q)
    (st : ShamirForkState) (hle : st.count + q + 1 ≤ answers.length) :
    ∃ r, runWithAnswers default
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep pk banks req) prog).run st)
      (answers.drop st.count) = r ∧
      r.1.1 = ((interpret (m := StateT ShamirForkState Id)
        (fun req st => pure (shamirForkStep pk banks req st)) prog).run st).1 ∧
      r.1.2 = ((interpret (m := StateT ShamirForkState Id)
        (fun req st => pure (shamirForkStep pk banks req st)) prog).run st).2 ∧
      r.1.2.count = st.count + r.2.length ∧
      r.1.2.count + 1 ≤ answers.length := by
  induction hq generalizing st with
  | pure a n =>
    refine ⟨((a, st), []), ?_, rfl, rfl, by simp, by dsimp only; omega⟩
    simp [interp_norm, runWithAnswers_pure]
  | @liftBind req cont rem hrem ih =>
    have hstep := shamirForkStep_eq_typed pk banks answers hb_ans default req st (by omega)
    have hq_next : (shamirForkStep pk banks req st).2.count + rem + 1 ≤ answers.length := by
      have hc := (shamirForkStep_count_le pk banks req st).1
      omega
    obtain ⟨r₂, hr₂, hr₂_1, hr₂_2, hr₂_cnt, hr₂_le⟩ :=
      ih ((shamirForkStep pk banks req st).1) ((shamirForkStep pk banks req st).2) hq_next
    have hcnt_step := shamirForkStep_count_eq pk banks answers hb_ans req st (by omega)
    let qs := if req.1 = .hashMsg ∧
        ((shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find?
          (fun entry => entry.point == req.2)).isNone
      then [(req.2, (shamirEnsureId pk banks st (idOfHashPoint req.2)).1,
        (shamirEnsureId pk banks st (idOfHashPoint req.2)).2.1)]
      else []
    refine ⟨(r₂.1, qs ++ r₂.2), ?_, hr₂_1, hr₂_2, ?_, hr₂_le⟩
    · simp only [interp_norm, StateT.run_bind, runWithAnswers_bind]
      rw [show StateT.run (shamirTypedStep pk banks req) st =
        shamirTypedStep pk banks req st from rfl, hstep]
      dsimp only
      split_ifs with hsplit
      · simp only [qs, hsplit, and_self, ite_true, List.length_singleton, List.drop_drop]
        rw [show st.count + 1 = (shamirForkStep pk banks req st).2.count from by
          simp only [hcnt_step, hsplit, and_self, ite_true]]
        rw [hr₂]
      · simp only [qs, hsplit, ite_false, List.length_nil, List.drop_drop, Nat.add_zero]
        rw [show st.count = (shamirForkStep pk banks req st).2.count from by
          simp only [hcnt_step, hsplit, ite_false, Nat.add_zero]]
        rw [hr₂]
    · dsimp only [qs]
      rw [hr₂_cnt, hcnt_step, List.length_append]
      split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

private theorem eval_interpret_pure_step {α : Type} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (prog : OracleComp RawShamirSpec α) (q : ℕ) (hq : IsQueryBounded prog q)
    (st : ShamirForkState) :
    ProbComp.eval ((interpret (m := StateT ShamirForkState ProbComp)
      (fun req s => pure (shamirForkStep pk banks req s)) prog).run st) =
      PMF.pure ((interpret (m := StateT ShamirForkState Id)
        (fun req s => pure (shamirForkStep pk banks req s)) prog).run st) := by
  induction hq generalizing st with
  | pure a n =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
    rfl
  | @liftBind req cont rem hrem ih =>
    simp only [interp_norm, StateT.run_bind]
    have hL : StateT.run (fun s => (pure (shamirForkStep pk banks req s) : ProbComp _)) st =
        pure (shamirForkStep pk banks req st) := rfl
    have hR : StateT.run (fun s => (pure (shamirForkStep pk banks req s) : Id _)) st =
        pure (shamirForkStep pk banks req st) := rfl
    rw [hL, hR]
    simp only [pure_bind]
    exact ih _ _

private theorem shamirForkFinish_eq_typed {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (answers : List (BitString w)) (hb_ans : banks.answers = answers.map List.ofFn)
    (default : BitString w) (id msg sig : List Bool) (st : ShamirForkState)
    (queries : List (List Bool × ℕ × ℕ)) (hcnt : st.count = queries.length)
    (hbound : st.count < answers.length) :
    shamirForkFinish pk banks ((id, msg, sig), st) =
      (runWithAnswers default
        (shamirTypedFinish (w := w) answers.length pk banks ((id, msg, sig), st))
        (answers.drop queries.length)).1.2 := by
  unfold shamirForkFinish shamirTypedFinish
  dsimp only
  set ens := shamirEnsureId pk banks st id
  have hcnt_st1 : ens.2.2.count = st.count := by
    dsimp only [ens]; unfold shamirEnsureId
    cases st.h1Table.find? _ with
    | some _ => rfl
    | none => dsimp only; split_ifs <;> rfl
  cases hfind : ens.2.2.h2Table.find? (fun entry => entry.point ==
      hashPoint id (decodeSig sig).1 msg) with
  | some entry =>
    simp only [Option.elim_some, runWithAnswers_pure, hb_ans, List.length_map]
    have htag : (if entry.tag = 0 then (none : Option ℕ) else some (entry.tag - 1)).elim 0
        (· + 1) = entry.tag := by
      cases entry.tag <;> simp
    rw [htag]
  | none =>
    simp only [Option.elim_none, runWithAnswers_map_query, hb_ans, List.length_map]
    have hdrop : (answers.drop queries.length).headD default = answers[st.count] := by
      rw [← hcnt, List.headD_eq_head?_getD, List.head?_drop,
        List.getElem?_eq_getElem hbound, Option.getD_some]
    have hget : (answers.map List.ofFn).getD ens.2.2.count [] = List.ofFn answers[st.count] := by
      rw [hcnt_st1, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hbound, Option.map_some, Option.getD_some]
    rw [hget, hdrop, hcnt_st1]
    dsimp only [Option.elim]
    congr 1

/-- **Native pass agrees exactly with `OracleComp.forkingAlgorithm` on `shamirTypedProgram`.** -/
theorem eval_shamirForkPass {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks) (tape : List Bool)
    (answers : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w)
    (hb_ans : banks.answers = (List.ofFn answers).map List.ofFn) (default : BitString w) :
    ProbComp.eval (shamirForkPass machine c d keyC keyD ⟨n, pk, tape, banks⟩) =
      PMF.pure ((OracleComp.runWithAnswersOutput
        (OracleComp.forkingAlgorithm default (savedCoinBudget c d keyC keyD n + 1)
          (fun t => shamirTypedProgram machine c d keyC keyD n pk banks t)
          tape answers).2).2) := by
  have hbd := isQueryBounded_savedShamirReplay machine
    (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c d keyC keyD n (encRSAPublicKey pk) tape
  have hrun_eq : ProbComp.eval (shamirForkRun machine c d keyC keyD ⟨n, pk, tape, banks⟩) =
      PMF.pure (((interpret (m := StateT ShamirForkState Id)
        (fun req st => pure (shamirForkStep pk banks req st))
        (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
          (op, word)) c d keyC keyD (n, encRSAPublicKey pk, tape))).run
          ⟨[], [], [], [], false, 0, 0⟩)) := by
    simp only [shamirForkRun, interpret_sumHandler_savedShamirReplay]
    exact eval_interpret_pure_step pk banks _ _ hbd _
  rw [shamirForkPass, ProbComp.eval_map, hrun_eq, PMF.pure_map]
  congr 1
  obtain ⟨r, hr, hr1, hr2, hrcnt, hle⟩ := run_shamirFork_eq_typed pk banks (List.ofFn answers)
    hb_ans default _ (savedCoinBudget c d keyC keyD n) hbd ⟨[], [], [], [], false, 0, 0⟩
    (by simp)
  simp only [List.drop_zero] at hr
  rcases hres : ((interpret (m := StateT ShamirForkState Id)
    (fun req st => pure (shamirForkStep pk banks req st))
    (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
      (op, word)) c d keyC keyD (n, encRSAPublicKey pk, tape))).run
      ⟨[], [], [], [], false, 0, 0⟩) with ⟨⟨id, msg, sig⟩, st⟩
  rw [hres] at hr1 hr2
  have hr_pair : r.1 = ((id, msg, sig), st) := Prod.ext hr1 hr2
  simp only [OracleComp.forkingAlgorithm, OracleComp.runWithAnswersOutput, shamirTypedProgram,
    runWithAnswers_bind, hr, hr_pair]
  simp only [List.length_ofFn, Nat.zero_add] at hrcnt hle
  rw [hr2] at hrcnt hle
  dsimp only at hrcnt hle
  rw [hb_ans, List.length_map]
  exact shamirForkFinish_eq_typed pk banks (List.ofFn answers) hb_ans default id msg sig st r.2
    hrcnt (by rw [List.length_ofFn]; omega)

end Cslib.Crypto.ShamirIBS
