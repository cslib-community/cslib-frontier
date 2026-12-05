/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Memoize
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Commitment.Basic
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import CslibFrontier.Languages.Probabilistic.UniformNat
-- `import all`: reads private `CRTDecoupling` definitions (`runBadH5WithChallenge`,
-- `h5LogHandler`, `h5LogHandlerP`) for exact eager-vs-lazy `PMF` correspondences.
import all CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecoupling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin

/-!
# Certified lazy-`H5` strict-PPT reductions for CRT witness-reuse decoupling

This module certifies word-level uniform strict-PPT lazy-`H5` realizations of the two finite
`BadH5` reductions in `Cslib.Crypto.AnonymousToken.CRTDecoupling` (`#7068`, `#5293`), replacing
exponential full-`H5`-table sampling with association-list memoization (`Cslib.memoize`) and
dyadic target-slot sampling (`ProbComp.sampleDyadicIndex`).

This is an original intermediate step for the standalone non-black-box `G8 → G8.5` batch model
(`G8` following `[BaumEtAl2026FAEST]` §10.10 Theorem 10.42 and `G8.5` being this library's
intermediate hop), not the full end-to-end VOLE-ACT unlinkability theorem or composition with
`G1–G8`, which remain open under `#7068`.

Out-of-range word `H5` queries (`q.gate ≥ nMult n`) are ignored (returning `[]` without modifying
the memoization cache or querying the typed `H5` oracle). In-range queries normalize `q.iv` to
width `ivLen n` and `q.label` to width `lam n` via `BitString.listRow`, padding short words with
`false` and truncating overlong words.

## Main definitions

* `bitsToZMod`, `zmodToBits`: fixed-width conversion between `List Bool` and `Fin k → ZMod 2`.
* `WordCRTToken`, `WordCRTInput`, `WordH5Query`, `WordH5Cache`, `WordBadH5HidingState`, their
  generated structure encodings (`encWordH5Query` with unary `gate`), and total decoders
  (`wordH5QueryDecoder`, `wordBadH5HidingStateDecoder`).
* `WordCRTAdversary`, `WordCRTAdversary.toTyped`, `WordG85Setup`, `WordG85Setup.toTyped`,
  `openingCommitmentZMod`.
* `badH5HidingReductionWord`, `badH5BindingReductionWord`: uniform strict-PPT lazy-`H5` hiding
  and binding reductions reusing `Unlinkability.WordOpeningCommitment.toCommitmentScheme`.
* `g8WordGame`, `g85WordGame`, `ivCollisionWordGame`: word-level batch and IV-collision games.

## Main results

* `isPPT_badH5HidingReductionWord`, `isPPTOn_badH5BindingReductionWord`: uniform strict-PPT
  certificates for the lazy-`H5` hiding and binding reductions.
* `advantage_hidingGame_badH5HidingReductionWord_eq`: exact dyadic-scaled hiding-advantage
  equality with `CRTDecoupling.badH5HidingReduction`.
* `succProbability_bindingGame_badH5BindingReductionWord_eq`: exact dyadic-scaled binding
  success-probability equality with `CRTDecoupling.badH5BindingReduction`.
* `g85IvCollisionProb_toTyped_eq`: exact equality between `g85IvCollisionProb` and
  `ivCollisionWordGame`.
* `crtDecoupleWordGame_advantage_le`: concrete word-level `G8 → G8.5` advantage bound.
* `negligible_crtDecoupleWordGame_of_hiding_binding`: asymptotic `G8 → G8.5` decoupling under
  standard `CommitmentScheme.ComputationalHiding`, `CommitmentScheme.Binding`
  (`[BonehShoup2023]`, Section 8.12, Definition 8.8, p. 344), and negligible IV-collision
  probability.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], §10.10 Theorem 10.42
  (`G6`–`G11`, pp. 115–121).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 8.12 (Definition 8.8, p. 344).
* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`) and Proof status
  (`#proof-status`).
-/

public section

namespace Cslib.Crypto.AnonymousToken.CRTDecoupling

open Probability Turing.MultiTapeTM
open Cslib.Crypto.AnonymousToken.Unlinkability
open Cslib.Crypto.AnonymousToken.CRTHazard
open scoped BigOperators ENNReal NNReal

/-! ### 1. Fixed-width bit-list and `ZMod 2` vector conversions -/

/-- View a bit list as a length-`k` vector over `ZMod 2`, padding missing bits with `0`. -/
@[expose] def bitsToZMod (k : ℕ) (w : List Bool) : Fin k → ZMod 2 :=
  BitString.toZModSpace (Fin k) (BitString.ofList k w)

/-- Serialize a length-`k` vector over `ZMod 2` as a length-`k` bit list. -/
@[expose] def zmodToBits {k : ℕ} (v : Fin k → ZMod 2) : List Bool :=
  List.ofFn ((BitString.toZModSpace (Fin k)).symm v)

@[simp] private theorem length_zmodToBits {k : ℕ} (v : Fin k → ZMod 2) :
    (zmodToBits v).length = k := by simp [zmodToBits]

@[simp] private theorem bitsToZMod_zmodToBits {k : ℕ} (v : Fin k → ZMod 2) :
    bitsToZMod k (zmodToBits v) = v := by
  simp only [bitsToZMod, zmodToBits, BitString.ofList_ofFn, LinearEquiv.apply_symm_apply]

private theorem zmodToBits_bitsToZMod {k : ℕ} {w : List Bool} (hw : w.length = k) :
    zmodToBits (bitsToZMod k w) = w := by
  simp only [bitsToZMod, zmodToBits, LinearEquiv.symm_apply_apply, BitString.ofFn_ofList hw]

private theorem zmodToBits_bitsToZMod_eq_listRow (k : ℕ) (w : List Bool) :
    zmodToBits (bitsToZMod k w) = BitString.listRow k 0 w := by
  simp only [bitsToZMod, zmodToBits, LinearEquiv.symm_apply_apply, BitString.listRow_zero]

private theorem bitsToZMod_replicate_false (k : ℕ) :
    bitsToZMod k (List.replicate k false) = 0 := by
  funext i
  change BitString.bitEquiv.symm ((List.replicate k false).getD i.val false) = 0
  simp [i.isLt]

private theorem zmodToBits_add3 {k : ℕ} (a b c : List Bool) :
    zmodToBits (bitsToZMod k a + bitsToZMod k b + bitsToZMod k c) =
      BitString.listXor k [a, b, c] := by
  have hsum : BitString.ofList k a + BitString.ofList k b + BitString.ofList k c =
      ∑ i : Fin 3, BitString.ofList k (![a, b, c] i) := by simp [Fin.sum_univ_three]
  have hlist : List.ofFn ![a, b, c] = [a, b, c] := by simp [List.ofFn_succ]
  simp only [bitsToZMod, ← map_add, zmodToBits, LinearEquiv.symm_apply_apply, hsum,
    ← BitString.listXor_eq_ofFn_sum, hlist]

private theorem eval_map_bitsToZMod_sampleList (k : ℕ) :
    (ProbComp.eval (BitString.sampleList k)).map (bitsToZMod k) =
      PMF.uniformOfFintype (Fin k → ZMod 2) := by
  rw [BitString.eval_sampleList]
  change ((PMF.uniformOfFintype (BitString k)).map List.ofFn).map (bitsToZMod k) = _
  rw [PMF.map_comp]
  have hcomp : bitsToZMod k ∘ List.ofFn = (BitString.toZModSpace (Fin k)).toEquiv :=
    funext fun b => by
      change BitString.toZModSpace (Fin k) (BitString.ofList k (List.ofFn b)) = _
      rw [BitString.ofList_ofFn]; rfl
  rw [hcomp, Probability.PMF.uniformOfFintype_map_equiv]

private theorem eval_mapM_range_eq_samplePi_map {α : Type} :
    ∀ (k : ℕ) (f : ℕ → ProbComp α),
      ProbComp.eval ((List.range k).mapM f) =
        (ProbComp.eval (samplePi k fun i => f i.val)).map List.ofFn
  | 0, _ => by simp [samplePi]
  | k + 1, f => by
    rw [List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    simp only [samplePi, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    have ih := congrArg (PMF.map (x :: ·)) (eval_mapM_range_eq_samplePi_map k (f ∘ Nat.succ))
    simpa only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, List.ofFn_succ,
      Fin.cases_zero, Fin.cases_succ, Fin.val_succ] using ih

private theorem eval_samplePi_map {α β : Type} (h : α → β) :
    ∀ (k : ℕ) (f : Fin k → ProbComp α),
      (ProbComp.eval (samplePi k f)).map (fun v i => h (v i)) =
        ProbComp.eval (samplePi k fun i => h <$> f i)
  | 0, _ => by
    simp only [samplePi, ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (funext fun i => i.elim0)
  | k + 1, f => by
    simp only [samplePi, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [← eval_samplePi_map h k (fun i => f i.succ), PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun rest =>
      congrArg PMF.pure (funext fun i => Fin.cases rfl (fun _ => rfl) i))

private theorem eval_samplePi_congr {α : Type} :
    ∀ (k : ℕ) {f g : Fin k → ProbComp α},
      (∀ i, ProbComp.eval (f i) = ProbComp.eval (g i)) →
      ProbComp.eval (samplePi k f) = ProbComp.eval (samplePi k g)
  | 0, _, _, _ => rfl
  | k + 1, f, g, hfg => by
    simp only [samplePi, ProbComp.eval_bind, ProbComp.eval_pure, hfg 0]
    exact congrArg (PMF.bind _) (funext fun _ => by
      rw [eval_samplePi_congr k (fun i => hfg i.succ)])

private theorem eval_samplePi_uniform {α : Type} [Fintype α] [Nonempty α] :
    ∀ (k : ℕ),
      ProbComp.eval (samplePi k fun _ => ProbComp.uniform α) =
        PMF.uniformOfFintype (Fin k → α)
  | 0 => by
    ext v; have : v = Fin.elim0 := funext fun i => i.elim0
    subst this; simp [samplePi, Probability.PMF.uniformOfFintype_apply]
  | k + 1 => by
    simp only [samplePi, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      eval_samplePi_uniform k]
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) := Fin.consEquiv fun _ => α
    rw [← Probability.PMF.uniformOfFintype_map_equiv e, ← Probability.PMF.uniformOfFintype_prod,
      PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    exact congrArg (PMF.bind _) (funext fun rest =>
      congrArg PMF.pure (funext fun i => Fin.cases rfl (fun _ => rfl) i))

private theorem mem_support_samplePi_iff {α : Type} :
    ∀ {k : ℕ} {f : Fin k → ProbComp α} {v : Fin k → α},
      v ∈ (ProbComp.eval (samplePi k f)).support ↔ ∀ i, v i ∈ (ProbComp.eval (f i)).support
  | 0, _, v => by
    have : v = Fin.elim0 := funext fun i => i.elim0
    subst this; simp [samplePi]
  | k + 1, f, v => by
    simp only [samplePi, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨fun ⟨x, hx, rest, hrest, h⟩ i =>
        h ▸ Fin.cases hx (fun j => mem_support_samplePi_iff.mp hrest j) i,
      fun hv => ⟨v 0, hv 0, fun j => v j.succ,
        mem_support_samplePi_iff.mpr fun j => hv j.succ,
        funext fun i => Fin.cases rfl (fun _ => rfl) i⟩⟩

/-! ### 2. Word-level encodings, total decoders, and protocol interface -/

/-- Framed compound encoding for `(n, ck, j)` with unary `n`, raw `ck`, and unary `j`. -/
abbrev encSecKeyIdx : (ℕ × List Bool × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encBits encUnary)

/-- Framed compound encoding for `(n, ck, j, e)` with unary `n`, raw `ck`, and unary `j, e`. -/
abbrev encSecKeyIdxPair : (ℕ × List Bool × ℕ × ℕ) ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encUnary encUnary))

/-- Word-level binding collision tuple `(c, (m₀, o₀), (m₁, o₁))` matching
`CommitmentScheme.bindingGame`. -/
abbrev WordBindingCollision : Type :=
  List Bool × (List Bool × List Bool) × (List Bool × List Bool)

/-- Framed encoding of `WordBindingCollision` matching `CommitmentScheme.Binding`: framed `c`,
then framed `(m₀, o₀)` (with framed `m₀`), then `(m₁, o₁)` (with framed `m₁`). -/
abbrev encWordBindingCollision : WordBindingCollision ↪ List Bool :=
  encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits))

/-- Framed encoding of a list of raw bit strings (`cmult` rows). -/
abbrev encWordGateTable : List (List Bool) ↪ List Bool :=
  encList encBits

/-- Word-level CRT proof token `(com, iv, d, cmult)`. -/
structure WordCRTToken where
  /-- Note commitment word `c`. -/
  com : List Bool
  /-- Per-proof initialization vector word `iv`. -/
  iv : List Bool
  /-- Verifier mask delta word `d`. -/
  d : List Bool
  /-- Garbled gate multiplier rows `cmult`. -/
  cmult : List (List Bool)
  deriving DecidableEq

/-- Framed layout encoding of `WordCRTToken` (`com`, `iv`, `d` framed as `encBits`, followed by
`cmult` as `encWordGateTable`). -/
enc_structure encWordCRTToken : WordCRTToken where
  com : encBits, iv : encBits, d : encBits, cmult : encWordGateTable

attribute [fun_prop] encWordCRTToken_com_polyTime encWordCRTToken_iv_polyTime
  encWordCRTToken_d_polyTime encWordCRTToken_cmult_polyTime encWordCRTToken_mk_polyTime

/-- Framed encoding of a list of `WordCRTToken`s. -/
abbrev encWordCRTTokenList : List WordCRTToken ↪ List Bool :=
  encList encWordCRTToken

/-- Word-level distinguisher input `(ck, tokens)`. -/
structure WordCRTInput where
  /-- Commitment key word `ck`. -/
  ck : List Bool
  /-- List of `qTok n` CRT proof tokens. -/
  tokens : List WordCRTToken
  deriving DecidableEq

/-- Framed layout encoding of `WordCRTInput` (`ck` framed as `encBits`, followed by `tokens` as
`encWordCRTTokenList`). -/
enc_structure encWordCRTInput : WordCRTInput where
  ck : encBits, tokens : encWordCRTTokenList

attribute [fun_prop] encWordCRTInput_ck_polyTime encWordCRTInput_tokens_polyTime
  encWordCRTInput_mk_polyTime

/-- Word-level `H5` oracle query `(iv, gate, label)` with unary-encoded `gate` (`encUnary`). -/
structure WordH5Query where
  /-- Per-proof initialization vector word `iv`. -/
  iv : List Bool
  /-- CRT multiplication gate index `e` (unary-encoded). -/
  gate : ℕ
  /-- Candidate Free-XOR wire label word `L`. -/
  label : List Bool
  deriving DecidableEq

/-- Framed layout encoding of `WordH5Query` (`iv` framed as `encBits`, `gate` framed in unary
`encUnary`, `label` as `encBits`). -/
enc_structure encWordH5Query : WordH5Query where
  iv : encBits, gate : encUnary, label : encBits

attribute [fun_prop] encWordH5Query_iv_polyTime encWordH5Query_gate_polyTime
  encWordH5Query_label_polyTime encWordH5Query_mk_polyTime

/-- Total decoder for `encWordH5Query` (unary `gate`). -/
@[expose] def wordH5QueryDecoder : Decoder encWordH5Query :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.bits)).map
    (fun (iv, gate, label) => ⟨iv, gate, label⟩)
    (fun q => (q.iv, q.gate, q.label))
    (fun _ => rfl)
    (fun (iv, gate, label) => (encWordH5Query_apply ⟨iv, gate, label⟩).symm)

/-- Association-list cache for lazy word-level `H5` simulation. -/
abbrev WordH5Cache : Type := List (WordH5Query × List Bool)

/-- Framed memoization-cache encoding for `WordH5Cache`. -/
abbrev encWordH5Cache : WordH5Cache ↪ List Bool :=
  encMemoCache encWordH5Query encBits

/-- Two-stage state saved across `badH5HidingReductionWord`. -/
structure WordBadH5HidingState where
  /-- Commitment key word `ck`. -/
  ck : List Bool
  /-- Sampled target token index `j*` (unary-encoded). -/
  jStar : ℕ
  /-- Whether `j* < qTok n` (inactive padding slots immediately output `false`). -/
  active : Bool
  deriving DecidableEq

/-- Framed layout encoding of `WordBadH5HidingState` (`ck` framed as `encBits`, `jStar` framed
in unary `encUnary`, `active` as `encBool`). -/
enc_structure encWordBadH5HidingState : WordBadH5HidingState where
  ck : encBits, jStar : encUnary, active : encBool

attribute [fun_prop] encWordBadH5HidingState_ck_polyTime encWordBadH5HidingState_jStar_polyTime
  encWordBadH5HidingState_active_polyTime encWordBadH5HidingState_mk_polyTime

/-- Total decoder for `encWordBadH5HidingState` (unary `jStar`). -/
@[expose] def wordBadH5HidingStateDecoder : Decoder encWordBadH5HidingState :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.bool)).map
    (fun (ck, jStar, active) => ⟨ck, jStar, active⟩)
    (fun s => (s.ck, s.jStar, s.active))
    (fun _ => rfl)
    (fun (ck, jStar, active) => (encWordBadH5HidingState_apply ⟨ck, jStar, active⟩).symm)

/-- Word-level `H5`-adaptive distinguisher taking `(n, encWordCRTInput ⟨ck, tokens⟩)` and issuing
queries on the single `Unit` oracle channel. -/
abbrev WordCRTAdversary : Type :=
  ℕ → List Bool → WordOracleComp Unit Bool

/-- Single-query word-to-typed `H5` adapter, returning `[]` on out-of-range gates `≥ nMult`. -/
private def liftWordH5Step (ivLen nMult lam nMask : ℕ) (req : Unit × List Bool) :
    ProbOracleComp (H5Spec (BitString ivLen) nMult lam nMask) (List Bool) :=
  let q := wordH5QueryDecoder.decode req.2
  if h : q.gate < nMult then
    zmodToBits <$> ProbOracleComp.query
      ⟨BitString.ofList ivLen q.iv, ⟨q.gate, h⟩, bitsToZMod lam q.label⟩
  else
    pure []

/-- Lift a single-channel `WordOracleComp Unit Bool` to a typed `H5Spec` oracle program. -/
private def liftWordH5 (ivLen nMult lam nMask : ℕ) (prog : WordOracleComp Unit Bool) :
    ProbOracleComp (H5Spec (BitString ivLen) nMult lam nMask) Bool :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (liftWordH5Step ivLen nMult lam nMask))
    prog

/-- Convert a `WordCRTAdversary` to a typed `H5Spec` distinguisher at parameters
`(ivLen, nMult, lam, nMask, qTok, n)`. -/
def WordCRTAdversary.toTyped (adv : WordCRTAdversary)
    (ivLen nMult lam nMask qTok n : ℕ) (ck : List Bool)
    (tokens : Fin qTok → CRTProofToken (List Bool) (BitString ivLen) nMult lam nMask) :
    ProbOracleComp (H5Spec (BitString ivLen) nMult lam nMask) Bool :=
  let wordToks : List WordCRTToken := List.ofFn fun j =>
    let t := tokens j
    ⟨t.com, List.ofFn t.iv, zmodToBits t.d, List.ofFn fun e => zmodToBits (t.cmult e)⟩
  liftWordH5 ivLen nMult lam nMask (adv n (encWordCRTInput ⟨ck, wordToks⟩))

/-- Fixed-width `Fin (lam n) → ZMod 2` `OpeningCommitment` view of a `WordOpeningCommitment`. -/
@[expose] def openingCommitmentZMod (Com : WordOpeningCommitment) (lam : ℕ → ℕ) (n : ℕ) :
    OpeningCommitment (List Bool) (CommitMsg (List Bool) (List Bool)) (List Bool)
      (Fin (lam n) → ZMod 2) where
  keyGen := Com.keyGen n
  openSample := bitsToZMod (lam n) <$> Com.openSample n
  eval ck m r := Com.eval n ck (encCommitMsg m) (zmodToBits r)

/-- Uniform word-level configuration family for non-black-box `G8 → G8.5` CRT witness-reuse
decoupling (`#7068`), bundling unary-encoded dimensions and strict-PPT / polynomial-time
certificates. -/
structure WordG85Setup where
  /-- Word-level opening commitment scheme (reused from `Unlinkability`). -/
  Com : WordOpeningCommitment
  /-- Number of multiplication gates `nMult n` (unary-encoded). -/
  nMult : ℕ → ℕ
  /-- Opening and label bit-width `λ(n)` (unary-encoded). -/
  lam : ℕ → ℕ
  /-- `H5` output mask bit-width `nMask n` (unary-encoded). -/
  nMask : ℕ → ℕ
  /-- Number of non-adaptive token bundles `qTok n` (unary-encoded). -/
  qTok : ℕ → ℕ
  /-- Per-proof IV bit-width `ivLen n` (unary-encoded). -/
  ivLen : ℕ → ℕ
  /-- Token count is strictly positive at every security parameter. -/
  qTok_pos : ∀ n, 0 < qTok n
  /-- Every sampled commitment opening has exact length `lam n`. -/
  openSample_len : ∀ n r, r ∈ (ProbComp.eval (Com.openSample n)).support → r.length = lam n
  /-- Non-adaptive real note message for token `j` under `(n, ck)`. -/
  msgs : ℕ → List Bool → ℕ → CommitMsg (List Bool) (List Bool)
  /-- Per-token IV sampler for token `j` under `(n, ck)`. -/
  ivGen : ℕ → List Bool → ℕ → ProbComp (List Bool)
  /-- Every sampled IV has exact length `ivLen n`. -/
  ivGen_len : ∀ n ck j iv, iv ∈ (ProbComp.eval (ivGen n ck j)).support → iv.length = ivLen n
  /-- Base garbled-circuit wire label `L₀(n, ck, j, e)` (interpreted at width `lam n`). -/
  baseLabel : ℕ → List Bool → ℕ → ℕ → List Bool
  /-- `nMult` is computable in polynomial time (unary output). -/
  nMult_polyTime : ComputableInPolyTime nMult encUnary encUnary
  /-- `lam` is computable in polynomial time (unary output). -/
  lam_polyTime : ComputableInPolyTime lam encUnary encUnary
  /-- `nMask` is computable in polynomial time (unary output). -/
  nMask_polyTime : ComputableInPolyTime nMask encUnary encUnary
  /-- `qTok` is computable in polynomial time (unary output). -/
  qTok_polyTime : ComputableInPolyTime qTok encUnary encUnary
  /-- `ivLen` is computable in polynomial time (unary output). -/
  ivLen_polyTime : ComputableInPolyTime ivLen encUnary encUnary
  /-- `msgs` is computable in polynomial time on `(n, ck, j)`. -/
  msgs_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, j⟩ => msgs n ck j) encSecKeyIdx encCommitMsg
  /-- `ivGen` is uniform strict PPT on `(n, ck, j)`. -/
  ivGen_ppt : IsPPTOn encSecKeyIdx encBits (fun ⟨n, ck, j⟩ => ivGen n ck j)
  /-- `baseLabel` is computable in polynomial time on `(n, ck, j, e)`. -/
  baseLabel_polyTime : ComputableInPolyTime
    (fun ⟨n, ck, j, e⟩ => baseLabel n ck j e) encSecKeyIdxPair encBits

namespace WordG85Setup

/-- `NeZero` witness for `setup.qTok n`. -/
instance instNeZeroQTok (setup : WordG85Setup) (n : ℕ) : NeZero (setup.qTok n) :=
  ⟨(setup.qTok_pos n).ne'⟩

/-- Typed `G85Setup` induced at security parameter `n` for word adversary `adv`. -/
@[expose] def toTyped (setup : WordG85Setup) (adv : WordCRTAdversary) (n : ℕ) :
    G85Setup (List Bool) (List Bool) (List Bool) (List Bool) (BitString (setup.ivLen n))
      (setup.nMult n) (setup.lam n) (setup.nMask n) (setup.qTok n) where
  Com := openingCommitmentZMod setup.Com setup.lam n
  msgs ck j := setup.msgs n ck j.val
  ivGen ck j := BitString.ofList (setup.ivLen n) <$> setup.ivGen n ck j.val
  baseLabel ck j e := bitsToZMod (setup.lam n) (setup.baseLabel n ck j.val e.val)
  adv := adv.toTyped (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n)
    (setup.qTok n) n

end WordG85Setup

/-! ### 3. Lazy word-level `H5` handler and certified reductions -/

private def canonicalizeWordH5Query (ivLen lam : ℕ) (q : WordH5Query) : WordH5Query where
  iv := BitString.listRow ivLen 0 q.iv
  gate := q.gate
  label := BitString.listRow lam 0 q.label

private noncomputable def lazyH5HandlerWord (ivLen nMult nMask lam : ℕ)
    (req : Unit × List Bool) (cache : WordH5Cache) : ProbComp (List Bool × WordH5Cache) :=
  let q := wordH5QueryDecoder.decode req.2
  if q.gate < nMult then
    Cslib.memoize (fun _ => BitString.sampleList nMask)
      (canonicalizeWordH5Query ivLen lam q) cache
  else
    pure ([], cache)

private structure WordBadH5Args where
  n : ℕ
  ck : List Bool
  jStar : ℕ
  cStar : List Bool

private enc_structure encWordBadH5Args : WordBadH5Args where
  n : encUnary, ck : encBits, jStar : encUnary, cStar : encBits

private structure WordBadH5Result where
  ivStar : List Bool
  dStar : List Bool
  cache : WordH5Cache

private enc_structure encWordBadH5Result : WordBadH5Result where
  ivStar : encBits, dStar : encBits, cache : encWordH5Cache

attribute [local fun_prop] encWordBadH5Args_n_polyTime encWordBadH5Args_ck_polyTime
  encWordBadH5Args_jStar_polyTime encWordBadH5Args_cStar_polyTime encWordBadH5Args_mk_polyTime
  encWordBadH5Result_ivStar_polyTime encWordBadH5Result_dStar_polyTime
  encWordBadH5Result_cache_polyTime encWordBadH5Result_mk_polyTime

private def badH5WordPred (setup : WordG85Setup) (n : ℕ) (ck : List Bool) (jStar : ℕ)
    (ivStar dStar : List Bool) (m0 : CommitMsg (List Bool) (List Bool)) (cStar : List Bool)
    (q : WordH5Query) : Bool :=
  let candOpen := BitString.listXor (setup.lam n)
    [q.label, setup.baseLabel n ck jStar q.gate, dStar]
  decide (q.iv = ivStar) && decide (setup.Com.eval n ck (encCommitMsg m0) candOpen = cStar)

private noncomputable def runBadH5WordWithChallenge (setup : WordG85Setup)
    (adv : WordCRTAdversary) (a : WordBadH5Args) : ProbComp WordBadH5Result := do
  let q := setup.qTok a.n
  let lam := setup.lam a.n
  let rOthers ← (List.range q).mapM fun j =>
    if j = a.jStar then pure (List.replicate lam false) else setup.Com.openSample a.n
  let ds ← (List.range q).mapM fun _ => BitString.sampleList lam
  let ivs ← (List.range q).mapM fun j => setup.ivGen a.n a.ck j
  let cmults ← (List.range q).mapM fun _ =>
    (List.range (setup.nMult a.n)).mapM fun _ => BitString.sampleList (setup.nMask a.n)
  let tokens : List WordCRTToken := (List.range q).map fun j =>
    let c := if j = a.jStar then a.cStar
      else setup.Com.eval a.n a.ck (encCommitMsg (setup.msgs a.n a.ck j)) (rOthers.getD j [])
    ⟨c, ivs.getD j [], ds.getD j [], cmults.getD j []⟩
  let runRes ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (lazyH5HandlerWord (setup.ivLen a.n) (setup.nMult a.n) (setup.nMask a.n) lam))
    (adv a.n (encWordCRTInput ⟨a.ck, tokens⟩))).run []
  return ⟨ivs.getD a.jStar [], ds.getD a.jStar [], runRes.2⟩

/-- Uniform strict-PPT lazy-`H5` hiding reduction (`Encryption.WordAdversary`) realizing
`CRTDecoupling.badH5HidingReduction` via `Cslib.memoize` and `ProbComp.sampleDyadicIndex`. -/
noncomputable def badH5HidingReductionWord (setup : WordG85Setup)
    (adv : WordCRTAdversary) : Encryption.WordAdversary where
  choose n keyWord := do
    let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
    let q := setup.qTok n
    let jStar ← ProbComp.sampleDyadicIndex q
    if jStar < q then
      let m0 := setup.msgs n ck jStar
      return ((encCommitMsg m0, encCommitMsg m0.bumpBal),
        encWordBadH5HidingState ⟨ck, jStar, true⟩)
    else
      let dummy := encCommitMsg ⟨[], [], 0⟩
      return ((dummy, dummy), encWordBadH5HidingState ⟨ck, 0, false⟩)
  guess n stateWord cStar := do
    let st := wordBadH5HidingStateDecoder.decode stateWord
    if st.active then
      let res ← runBadH5WordWithChallenge setup adv ⟨n, st.ck, st.jStar, cStar⟩
      let m0 := setup.msgs n st.ck st.jStar
      return res.cache.any fun e =>
        badH5WordPred setup n st.ck st.jStar res.ivStar res.dStar m0 cStar e.1
    else
      return false

/-- Uniform strict-PPT lazy-`H5` commitment-binding reduction realizing
`CRTDecoupling.badH5BindingReduction` via `Cslib.memoize` and `ProbComp.sampleDyadicIndex`. -/
noncomputable def badH5BindingReductionWord (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (keyWord : List Bool) :
    ProbComp WordBindingCollision := do
  let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
  let q := setup.qTok n
  let jStar ← ProbComp.sampleDyadicIndex q
  if jStar < q then
    let rDummy ← setup.Com.openSample n
    let m0 := setup.msgs n ck jStar
    let m0Word := encCommitMsg m0
    let m1Word := encCommitMsg m0.bumpBal
    let cStar := setup.Com.eval n ck m1Word rDummy
    let res ← runBadH5WordWithChallenge setup adv ⟨n, ck, jStar, cStar⟩
    let found? := res.cache.find? fun e =>
      badH5WordPred setup n ck jStar res.ivStar res.dStar m0 cStar e.1
    return found?.elim (cStar, (m0Word, []), (m0Word, [])) fun e =>
      let r0 := BitString.listXor (setup.lam n)
        [e.1.label, setup.baseLabel n ck jStar e.1.gate, res.dStar]
      (cStar, (m0Word, r0), (m1Word, rDummy))
  else
    return ([], ([], []), ([], []))

/-! ### 4. Uniform strict-PPT certificates -/

private theorem computableInPolyTime_msgs_comp (setup : WordG85Setup)
    {γ : Type} {encIn : γ ↪ List Bool} {n j : γ → ℕ} {ck : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => setup.msgs (n x) (ck x) (j x)) encIn encCommitMsg :=
  setup.msgs_polyTime.comp (hn.prod (hck.prod hj))

private theorem computableInPolyTime_baseLabel_comp (setup : WordG85Setup)
    {γ : Type} {encIn : γ ↪ List Bool} {n j e : γ → ℕ} {ck : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hj : ComputableInPolyTime j encIn encUnary)
    (he : ComputableInPolyTime e encIn encUnary) :
    ComputableInPolyTime (fun x => setup.baseLabel (n x) (ck x) (j x) (e x)) encIn encBits :=
  setup.baseLabel_polyTime.comp (hn.prod (hck.prod (hj.prod he)))

private theorem computableInPolyTime_bumpBal :
    ComputableInPolyTime (CommitMsg.bumpBal (Nullifier := List Bool) (Context := List Bool))
      encCommitMsg encCommitMsg := by
  unfold CommitMsg.bumpBal; fun_prop

attribute [local fun_prop] computableInPolyTime_msgs_comp computableInPolyTime_baseLabel_comp
  computableInPolyTime_bumpBal WordG85Setup.nMult_polyTime WordG85Setup.lam_polyTime
  WordG85Setup.nMask_polyTime WordG85Setup.qTok_polyTime WordG85Setup.ivLen_polyTime

private structure WordRunH5Caller where
  n : ℕ
  ck : List Bool
  tokens : List WordCRTToken

private enc_structure encWordRunH5Caller : WordRunH5Caller where
  n : encUnary, ck : encBits, tokens : encWordCRTTokenList

attribute [local fun_prop] encWordRunH5Caller_n_polyTime encWordRunH5Caller_ck_polyTime
  encWordRunH5Caller_tokens_polyTime encWordRunH5Caller_mk_polyTime

private theorem lazyH5HandlerWord_growth (ivLen nMult nMask lam : ℕ)
    (req : Unit × List Bool) (cache : WordH5Cache) {res : List Bool × WordH5Cache}
    (hmem : res ∈ (ProbComp.eval (lazyH5HandlerWord ivLen nMult nMask lam req cache)).support) :
    (encWordH5Cache res.2).length ≤
      (encWordH5Cache cache).length + (8 * ivLen + 8 * nMult + 4 * lam + 2 * nMask + 15) := by
  dsimp only [lazyH5HandlerWord] at hmem
  set q := wordH5QueryDecoder.decode req.2
  by_cases hlt : q.gate < nMult
  · simp only [hlt, ↓reduceIte, ProbComp.eval_memoize] at hmem
    have hval : ∀ v ∈ (ProbComp.eval (BitString.sampleList nMask)).support,
        (encBits v).length ≤ nMask := fun v hv => by
      rw [BitString.eval_sampleList] at hv
      simpa using (BitString.length_of_mem_support_uniformList hv).le
    have hgro := memoize_cache_growth_le encWordH5Query encBits _
      (canonicalizeWordH5Query ivLen lam q) cache nMask hval res hmem
    have hqLen : (encWordH5Query (canonicalizeWordH5Query ivLen lam q)).length ≤
        2 * ivLen + 2 * nMult + lam + 3 := by
      simp only [encWordH5Query_apply, canonicalizeWordH5Query, length_encProd, encBits_apply,
        encUnary_apply, List.length_replicate, BitString.length_listRow]
      omega
    dsimp only [encWordH5Cache]
    omega
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    subst hmem; exact Nat.le_add_right _ _

private theorem isPPTOn_runLazyH5 (setup : WordG85Setup) (adv : WordCRTAdversary)
    (hadv : IsOraclePPT encBool adv) :
    IsPPTOn encWordRunH5Caller (encProd encBool encWordH5Cache) (fun c =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5HandlerWord (setup.ivLen c.n) (setup.nMult c.n)
            (setup.nMask c.n) (setup.lam c.n)))
        (adv c.n (encWordCRTInput ⟨c.ck, c.tokens⟩))).run []) := by
  let growth (c : WordRunH5Caller) (_ : List Bool) : ℕ :=
    8 * setup.ivLen c.n + 8 * setup.nMult c.n + 4 * setup.lam c.n + 2 * setup.nMask c.n + 15
  have hword : ComputableInPolyTime
      (fun c : WordRunH5Caller => encWordCRTInput ⟨c.ck, c.tokens⟩)
      encWordRunH5Caller encBits :=
    (ComputableInPolyTime.of_eq (f := encWordCRTInput) (encOut := encBits) fun _ => rfl).comp
      (by fun_prop)
  have hprep : ComputableInPolyTime
      (fun c : WordRunH5Caller => (c.n, encWordCRTInput ⟨c.ck, c.tokens⟩))
      encWordRunH5Caller (encProd encUnary encBits) :=
    (encWordRunH5Caller_n_polyTime .id').prod hword
  have hhandler : IsPPTOn (encHandlerCall encWordRunH5Caller encUnit encWordH5Cache)
      (encProd encBits encWordH5Cache)
      (fun ⟨c, req, cache⟩ =>
        lazyH5HandlerWord (setup.ivLen c.n) (setup.nMult c.n)
          (setup.nMask c.n) (setup.lam c.n) req cache) := by
    ppt [lazyH5HandlerWord, canonicalizeWordH5Query]
  have hgrowth : PolyBounded
      (fun p : WordRunH5Caller × List Bool => (encProd encWordRunH5Caller encBits p).length)
      (fun ⟨c, w⟩ => growth c w) :=
    (show ComputableInPolyTime (fun p : WordRunH5Caller × List Bool => growth p.1 p.2)
      (encProd encWordRunH5Caller encBits) encUnary by
      dsimp only [growth]; fun_prop).polyBounded
  exact hadv.run_interpret_preprocess_of_bounded_growth (operationEncoding := encUnit)
    (growth := growth) hprep hhandler (.const []) (fun _ _ => True) (fun _ => trivial) hgrowth
    fun c req cache _ res hres => ⟨trivial, lazyH5HandlerWord_growth _ _ _ _ req cache hres⟩

private theorem isPPTOn_runBadH5WordWithChallenge (setup : WordG85Setup)
    (adv : WordCRTAdversary) (hadv : IsOraclePPT encBool adv) :
    IsPPTOn encWordBadH5Args encWordBadH5Result (runBadH5WordWithChallenge setup adv) := by
  have hR : IsPPTOn encWordBadH5Args (encList encBits) (fun a =>
      (List.range (setup.qTok a.n)).mapM fun j =>
        if j = a.jStar then pure (List.replicate (setup.lam a.n) false)
        else setup.Com.openSample a.n) := by
    refine IsPPTOn.mapMWith (element := encUnary) ?_ (by fun_prop)
    have := setup.Com.openSample_ppt; ppt
  have hD : IsPPTOn encWordBadH5Args (encList encBits) (fun a =>
      (List.range (setup.qTok a.n)).mapM fun _ => BitString.sampleList (setup.lam a.n)) :=
    IsPPTOn.mapMWith (element := encUnary) (by ppt) (by fun_prop)
  have hIV : IsPPTOn encWordBadH5Args (encList encBits) (fun a =>
      (List.range (setup.qTok a.n)).mapM fun j => setup.ivGen a.n a.ck j) :=
    IsPPTOn.mapMWith (element := encUnary)
      (setup.ivGen_ppt.preprocess
        (prepare := fun p : WordBadH5Args × ℕ => (p.1.n, p.1.ck, p.2)) (by fun_prop))
      (by fun_prop)
  have hRow : IsPPTOn (encProd encWordBadH5Args encUnary) encWordGateTable (fun p =>
      (List.range (setup.nMult p.1.n)).mapM fun _ => BitString.sampleList (setup.nMask p.1.n)) :=
    IsPPTOn.mapMWith (element := encUnary) (by ppt) (by fun_prop)
  have hCM : IsPPTOn encWordBadH5Args (encList encWordGateTable) (fun a =>
      (List.range (setup.qTok a.n)).mapM fun _ =>
        (List.range (setup.nMult a.n)).mapM fun _ => BitString.sampleList (setup.nMask a.n)) :=
    IsPPTOn.mapMWith (element := encUnary) hRow (by fun_prop)
  have hRun := isPPTOn_runLazyH5 setup adv hadv
  unfold runBadH5WordWithChallenge
  apply hR.bind_with
  apply (hD.preprocess (by fun_prop)).bind_with
  apply (hIV.preprocess (by fun_prop)).bind_with
  apply (hCM.preprocess (by fun_prop)).bind_with
  dsimp only
  have hEncM : ComputableInPolyTime encCommitMsg encCommitMsg encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let mkCaller : (((WordBadH5Args × List (List Bool)) × List (List Bool)) × List (List Bool)) ×
      List (List (List Bool)) → WordRunH5Caller :=
    fun ⟨⟨⟨⟨a, rO⟩, ds⟩, ivs⟩, cmults⟩ =>
      ⟨a.n, a.ck, (List.range (setup.qTok a.n)).map fun j =>
        let c := if j = a.jStar then a.cStar
          else setup.Com.eval a.n a.ck (encCommitMsg (setup.msgs a.n a.ck j)) (rO.getD j [])
        ⟨c, ivs.getD j [], ds.getD j [], cmults.getD j []⟩⟩
  have hPrep : ComputableInPolyTime mkCaller
      (encProd (encProd (encProd (encProd encWordBadH5Args (encList encBits))
        (encList encBits)) (encList encBits)) (encList encWordGateTable))
      encWordRunH5Caller := by
    dsimp only [mkCaller]; polytime
  apply (hRun.preprocess hPrep).bind_with
  ppt

private theorem computableInPolyTime_badH5WordPred (setup : WordG85Setup)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n jStar : γ → ℕ} {ck ivStar dStar cStar : γ → List Bool}
    {m0 : γ → CommitMsg (List Bool) (List Bool)} {q : γ → WordH5Query}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hj : ComputableInPolyTime jStar encIn encUnary)
    (hiv : ComputableInPolyTime ivStar encIn encBits)
    (hd : ComputableInPolyTime dStar encIn encBits)
    (hm : ComputableInPolyTime m0 encIn encCommitMsg)
    (hc : ComputableInPolyTime cStar encIn encBits)
    (hq : ComputableInPolyTime q encIn encWordH5Query) :
    ComputableInPolyTime
      (fun x => badH5WordPred setup (n x) (ck x) (jStar x) (ivStar x) (dStar x) (m0 x) (cStar x)
        (q x))
      encIn encBool := by
  have hmW : ComputableInPolyTime (fun x => encCommitMsg (m0 x)) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encCommitMsg) (encOut := encBits) fun _ => rfl).comp hm
  polytime [badH5WordPred]

attribute [local fun_prop] computableInPolyTime_badH5WordPred

/-- `badH5HidingReductionWord` is uniform strict PPT (`Encryption.WordAdversary.IsPPT`). -/
theorem isPPT_badH5HidingReductionWord (setup : WordG85Setup) (adv : WordCRTAdversary)
    (hadv : IsOraclePPT encBool adv) :
    (badH5HidingReductionWord setup adv).IsPPT := by
  have hEncM : ComputableInPolyTime encCommitMsg encCommitMsg encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hEncS : ComputableInPolyTime encWordBadH5HidingState encWordBadH5HidingState encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  constructor
  · have hJ : IsPPTOn (encProd encUnary encBits) encUnary
        (fun p => ProbComp.sampleDyadicIndex (setup.qTok p.1)) :=
      Cslib.Probability.isPPTOn_sampleDyadicIndex (by fun_prop)
    unfold badH5HidingReductionWord
    refine hJ.bind_with ?_; ppt
  · have hRun := isPPTOn_runBadH5WordWithChallenge setup adv hadv
    unfold badH5HidingReductionWord
    dsimp only
    apply IsPPTOn.ite (by polytime) _ (by ppt)
    apply (hRun.preprocess (by polytime)).bind_with
    ppt

private structure WordBindFinishArgs where
  n : ℕ
  ck : List Bool
  jStar : ℕ
  rDummy : List Bool
  res : WordBadH5Result

private enc_structure encWordBindFinishArgs : WordBindFinishArgs where
  n : encUnary, ck : encBits, jStar : encUnary, rDummy : encBits, res : encWordBadH5Result

attribute [local fun_prop] encWordBindFinishArgs_n_polyTime encWordBindFinishArgs_ck_polyTime
  encWordBindFinishArgs_jStar_polyTime encWordBindFinishArgs_rDummy_polyTime
  encWordBindFinishArgs_res_polyTime encWordBindFinishArgs_mk_polyTime

private def finishBadH5Binding (setup : WordG85Setup) (a : WordBindFinishArgs) :
    WordBindingCollision :=
  let m0 := setup.msgs a.n a.ck a.jStar
  let m0Word := encCommitMsg m0
  let m1Word := encCommitMsg m0.bumpBal
  let cStar := setup.Com.eval a.n a.ck m1Word a.rDummy
  let found? := a.res.cache.find? fun e =>
    badH5WordPred setup a.n a.ck a.jStar a.res.ivStar a.res.dStar m0 cStar e.1
  found?.elim (cStar, (m0Word, []), (m0Word, [])) fun e =>
    let r0 := BitString.listXor (setup.lam a.n)
      [e.1.label, setup.baseLabel a.n a.ck a.jStar e.1.gate, a.res.dStar]
    (cStar, (m0Word, r0), (m1Word, a.rDummy))

private theorem computableInPolyTime_finishBadH5Binding (setup : WordG85Setup) :
    ComputableInPolyTime (finishBadH5Binding setup)
      encWordBindFinishArgs encWordBindingCollision := by
  have hEncM : ComputableInPolyTime encCommitMsg encCommitMsg encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hm0 : ComputableInPolyTime (fun a : WordBindFinishArgs => setup.msgs a.n a.ck a.jStar)
      encWordBindFinishArgs encCommitMsg := by fun_prop
  have hm0W : ComputableInPolyTime
      (fun a : WordBindFinishArgs => encCommitMsg (setup.msgs a.n a.ck a.jStar))
      encWordBindFinishArgs encBits := hEncM.comp hm0
  have hm1W : ComputableInPolyTime
      (fun a : WordBindFinishArgs => encCommitMsg (setup.msgs a.n a.ck a.jStar).bumpBal)
      encWordBindFinishArgs encBits := hEncM.comp (computableInPolyTime_bumpBal.comp hm0)
  have hcStar : ComputableInPolyTime
      (fun a : WordBindFinishArgs =>
        setup.Com.eval a.n a.ck (encCommitMsg (setup.msgs a.n a.ck a.jStar).bumpBal) a.rDummy)
      encWordBindFinishArgs encBits :=
    setup.Com.computableInPolyTime_eval_comp (by fun_prop) (by fun_prop) hm1W (by fun_prop)
  have hfind : ComputableInPolyTime
      (fun a : WordBindFinishArgs => a.res.cache.find? fun e =>
        badH5WordPred setup a.n a.ck a.jStar a.res.ivStar a.res.dStar
          (setup.msgs a.n a.ck a.jStar)
          (setup.Com.eval a.n a.ck (encCommitMsg (setup.msgs a.n a.ck a.jStar).bumpBal) a.rDummy)
          e.1)
      encWordBindFinishArgs (encOption (encProd encWordH5Query encBits)) := by
    refine ComputableInPolyTime.findWithInput (by fun_prop) ?_
    exact computableInPolyTime_badH5WordPred setup (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (hm0.comp (.fst _ _)) (hcStar.comp (.fst _ _)) (by fun_prop)
  unfold finishBadH5Binding
  refine ComputableInPolyTime.optionElimWithInput hfind
    (hcStar.prod ((hm0W.prod (.const [])).prod (hm0W.prod (.const [])))) ?_
  have hr0 : ComputableInPolyTime
      (fun ⟨a, q, _⟩ =>
        BitString.listXor (setup.lam a.n)
          [q.label, setup.baseLabel a.n a.ck a.jStar q.gate, a.res.dStar])
      (encProd encWordBindFinishArgs (encProd encWordH5Query encBits)) encBits := by
    polytime
  exact (hcStar.comp (.fst _ _)).prod
    (((hm0W.comp (.fst _ _)).prod hr0).prod ((hm1W.comp (.fst _ _)).prod (by fun_prop)))

/-- `badH5BindingReductionWord` is uniform strict PPT in the sense required by
`CommitmentScheme.Binding`. -/
theorem isPPTOn_badH5BindingReductionWord (setup : WordG85Setup) (adv : WordCRTAdversary)
    (hadv : IsOraclePPT encBool adv) :
    IsPPTOn (encProd encUnary encBits) encWordBindingCollision
      (fun p => badH5BindingReductionWord setup adv p.1 p.2) := by
  have hJ : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p => ProbComp.sampleDyadicIndex (setup.qTok p.1)) :=
    Cslib.Probability.isPPTOn_sampleDyadicIndex (by fun_prop)
  have hRun := isPPTOn_runBadH5WordWithChallenge setup adv hadv
  have hOpen := setup.Com.openSample_ppt
  have hEncM : ComputableInPolyTime encCommitMsg encCommitMsg encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hFin := computableInPolyTime_finishBadH5Binding setup
  unfold badH5BindingReductionWord
  apply hJ.bind_with
  apply IsPPTOn.ite (by fun_prop) _ (by ppt)
  apply (hOpen.preprocess (by fun_prop)).bind_with
  dsimp only
  apply (hRun.preprocess (by polytime)).bind_with
  exact (hFin.comp (show ComputableInPolyTime
      (fun (p : (((ℕ × List Bool) × ℕ) × List Bool) × WordBadH5Result) =>
        match p with
        | ((((n, keyWord), jStar), rDummy), res) =>
          ⟨n, ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2, jStar, rDummy, res⟩)
      (encProd (encProd (encProd (encProd encUnary encBits) encUnary) encBits) encWordBadH5Result)
      encWordBindFinishArgs by polytime)).isPPTOn

/-! ### 5. Eager-vs-lazy `H5` simulation and exact advantage equalities -/

private def trackHit {Q V α : Type} (pred : Q → Bool)
    (prog : ProbOracleComp (fun _ : Q => V) α) : ProbOracleComp (fun _ : Q => V) Bool :=
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (fun q hit => (·, hit || pred q) <$> ProbOracleComp.query q))
    prog).run false

private theorem interpret_trackHit_eager {Q V α : Type} (pred : Q → Bool)
    (h5 : Q → V) (prog : ProbOracleComp (fun _ : Q => V) α) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (h5 q)))
        (trackHit pred prog) =
      (ProbOracleComp.runWith (fun q log => PMF.pure (h5 q, q :: log)) prog []).map
        (fun res => res.2.any pred) := by
  have hro := congrArg (PMF.map Prod.fst) <|
    ProbOracleComp.run_interpret_readOnly (fun q (_ : Unit) => PMF.pure (h5 q))
      (trackHit pred prog) ()
  simp only [PMF.map_comp, Function.comp_def] at hro
  rw [show (fun x : Bool => x) = id from rfl, PMF.map_id] at hro
  rw [← hro, trackHit, ← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_run_interpret, PMF.map_comp, PMF.map_comp]
  have hsim := congrArg (PMF.map fun x : α × Bool × Unit => x.2.1) <|
    ProbOracleComp.runWith_map_state (fun q log => PMF.pure (h5 q, q :: log))
      (fun q (st : Bool × Unit) => (ProbOracleComp.runWith
        (fun q' (u : Unit) => (PMF.pure (h5 q')).map (·, u))
        ((fun v => (v, st.1 || pred q)) <$> ProbOracleComp.query q) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
      (fun log => (log.any pred, ()))
      (fun q log => by simp [ProbOracleComp.runWith_query, Bool.or_comm]) prog []
  simpa only [PMF.map_comp, Function.comp_def, List.any_nil, StateT.run, Prod.map] using hsim.symm

private theorem runWith_memoize_trackHit {Q V α : Type} [BEq Q] [LawfulBEq Q]
    (pred : Q → Bool) (dist : Q → PMF V) (prog : ProbOracleComp (fun _ : Q => V) α) :
    (ProbOracleComp.runWith (Cslib.memoize dist) (trackHit pred prog) []).map Prod.fst =
      (ProbOracleComp.runWith (Cslib.memoize dist) prog []).map
        (fun res => res.2.any fun e => pred e.1) := by
  rw [trackHit, ProbOracleComp.runWith_map, ProbOracleComp.runWith_run_interpret, PMF.map_comp,
    PMF.map_comp]
  have hsim := congrArg (PMF.map fun x : α × Bool × List (Q × V) => x.2.1) <|
    ProbOracleComp.runWith_map_state (Cslib.memoize dist)
      (fun q (st : Bool × List (Q × V)) => (ProbOracleComp.runWith (Cslib.memoize dist)
        ((fun v => (v, st.1 || pred q)) <$> ProbOracleComp.query q) st.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
      (fun c => (c.any fun e => pred e.1, c))
      (fun q c => by
        simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp,
          Function.comp_def]
        cases hlook : c.lookup q with
        | some v =>
          rw [Cslib.memoize_of_some _ _ _ _ hlook]
          obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
          have hhit : ((c.any fun e => pred e.1) || pred q) = (c.any fun e => pred e.1) := by
            cases hp : pred q
            · simp
            · have hany : (c.any fun e => pred e.1) = true :=
                List.any_eq_true.mpr ⟨(q, v), by simp [hlist], hp⟩
              simp [hany]
          simp [hhit]
        | none =>
          rw [Cslib.memoize_of_none _ _ _ hlook]
          simp [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map,
            Bool.or_comm])
      prog []
  simpa only [PMF.map_comp, Function.comp_def, List.any_nil, StateT.run, Prod.map] using hsim.symm

private theorem eager_log_any_eq_memoize_any {Q V α : Type}
    [Fintype Q] [DecidableEq Q] [Fintype V] [Nonempty V]
    (pred : Q → Bool) (prog : ProbOracleComp (fun _ : Q => V) α) :
    (PMF.uniformOfFintype (Q → V)).bind (fun h5 =>
        (ProbOracleComp.runWith (fun q log => PMF.pure (h5 q, q :: log)) prog []).map
          fun res => res.2.any pred) =
      (ProbOracleComp.runWith (Cslib.memoize fun _ => PMF.uniformOfFintype V) prog []).map
        fun res => res.2.any fun e => pred e.1 := by
  have heq := RandomOracle.interpret_prob_eq_memoize
    (fun _ : Q => PMF.uniformOfFintype V) (trackHit pred prog)
  rw [PMF.pi_uniformOfFintype, PMF.monad_bind_eq_bind] at heq
  simpa only [interpret_trackHit_eager pred _ prog, runWith_memoize_trackHit pred _ prog] using heq

private def CanonicalH5Cache (ivLen nMult nMask lam : ℕ) (cache : WordH5Cache) : Prop :=
  ∀ e ∈ cache, e.1.iv.length = ivLen ∧ e.1.gate < nMult ∧
    e.1.label.length = lam ∧ e.2.length = nMask

private def repH5Cache (ivLen nMult lam nMask : ℕ) :
    WordH5Cache → List (H5Query (BitString ivLen) nMult lam × (Fin nMask → ZMod 2))
  | [] => []
  | (q, ans) :: rest =>
    if h : q.gate < nMult then
      (⟨BitString.ofList ivLen q.iv, ⟨q.gate, h⟩, bitsToZMod lam q.label⟩,
        bitsToZMod nMask ans) :: repH5Cache ivLen nMult lam nMask rest
    else
      repH5Cache ivLen nMult lam nMask rest

private theorem beq_canonical_query_iff {ivLen nMult lam : ℕ}
    {q q' : WordH5Query} (hq : q.gate < nMult) (hq' : q'.gate < nMult)
    (hiv' : q'.iv.length = ivLen) (hlab' : q'.label.length = lam) :
    ((⟨BitString.ofList ivLen q.iv, ⟨q.gate, hq⟩, bitsToZMod lam q.label⟩ :
        H5Query (BitString ivLen) nMult lam) ==
      ⟨BitString.ofList ivLen q'.iv, ⟨q'.gate, hq'⟩, bitsToZMod lam q'.label⟩) =
      (canonicalizeWordH5Query ivLen lam q == q') := by
  cases q' with | mk iv' g' lab' =>
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, canonicalizeWordH5Query, H5Query.mk.injEq, Fin.mk.injEq,
    WordH5Query.mk.injEq]
  have hiv : BitString.ofList ivLen q.iv = BitString.ofList ivLen iv' ↔
      BitString.listRow ivLen 0 q.iv = iv' := by
    rw [BitString.listRow_zero]
    exact ⟨fun h => by rw [h, BitString.ofFn_ofList hiv'],
      fun h => by simpa [BitString.ofList_ofFn] using congrArg (BitString.ofList ivLen) h⟩
  have hlab : bitsToZMod lam q.label = bitsToZMod lam lab' ↔
      BitString.listRow lam 0 q.label = lab' := by
    rw [← zmodToBits_bitsToZMod_eq_listRow]
    exact ⟨fun h => by rw [h, zmodToBits_bitsToZMod hlab'],
      fun h => by simpa using congrArg (bitsToZMod lam) h⟩
  rw [hiv, hlab]

private theorem lookup_repH5Cache {ivLen nMult lam nMask : ℕ}
    (cache : WordH5Cache) (hinv : CanonicalH5Cache ivLen nMult nMask lam cache)
    (q : WordH5Query) (hq : q.gate < nMult) :
    (repH5Cache ivLen nMult lam nMask cache).lookup
        ⟨BitString.ofList ivLen q.iv, ⟨q.gate, hq⟩, bitsToZMod lam q.label⟩ =
      (cache.lookup (canonicalizeWordH5Query ivLen lam q)).map (bitsToZMod nMask) := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q', ans'⟩
    have hhd := hinv (q', ans') List.mem_cons_self
    simp only [repH5Cache, hhd.2.1, ↓reduceDIte, List.lookup,
      beq_canonical_query_iff hq hhd.2.1 hhd.1 hhd.2.2.1]
    cases canonicalizeWordH5Query ivLen lam q == q'
    · exact ih fun e he => hinv e (List.mem_cons_of_mem _ he)
    · rfl

private theorem canonicalH5Cache_step {ivLen nMult nMask lam : ℕ}
    {req : Unit × List Bool} {cache : WordH5Cache}
    (hinv : CanonicalH5Cache ivLen nMult nMask lam cache)
    {res : List Bool × WordH5Cache}
    (hmem : res ∈ (ProbComp.eval (lazyH5HandlerWord ivLen nMult nMask lam req cache)).support) :
    CanonicalH5Cache ivLen nMult nMask lam res.2 := by
  dsimp only [lazyH5HandlerWord] at hmem
  by_cases hlt : (wordH5QueryDecoder.decode req.2).gate < nMult
  · simp only [hlt, ↓reduceIte, ProbComp.eval_memoize] at hmem
    rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hmem with
      ⟨_, heq⟩ | ⟨_, hv, heq⟩
    · exact heq ▸ hinv
    · rw [BitString.eval_sampleList] at hv; rw [heq]; intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact ⟨BitString.length_listRow .., hlt, BitString.length_listRow ..,
          BitString.length_of_mem_support_uniformList hv⟩
      · exact hinv e htl
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    exact hmem ▸ hinv

private theorem lazyH5HandlerWord_step_sim {ivLen nMult lam nMask : ℕ}
    (req : Unit × List Bool) (cache : WordH5Cache)
    (hinv : CanonicalH5Cache ivLen nMult nMask lam cache) :
    (ProbComp.eval (lazyH5HandlerWord ivLen nMult nMask lam req cache)).map
        (fun x => (x.1, repH5Cache ivLen nMult lam nMask x.2)) =
      ProbOracleComp.runWith
        (Cslib.memoize fun _ => PMF.uniformOfFintype (Fin nMask → ZMod 2))
        (liftWordH5Step ivLen nMult lam nMask req)
        (repH5Cache ivLen nMult lam nMask cache) := by
  dsimp only [lazyH5HandlerWord, liftWordH5Step]
  set q := wordH5QueryDecoder.decode req.2
  by_cases hlt : q.gate < nMult
  · simp only [hlt, ↓reduceIte, ↓reduceDIte, ProbComp.eval_memoize, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query]
    have hlookEq := lookup_repH5Cache cache hinv q hlt
    cases hlook : cache.lookup (canonicalizeWordH5Query ivLen lam q) with
    | some ans =>
      rw [hlook] at hlookEq
      rw [Cslib.memoize_of_some _ _ _ _ hlook, Cslib.memoize_of_some _ _ _ _ hlookEq]
      obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
      have hlen : ans.length = nMask :=
        (hinv (canonicalizeWordH5Query ivLen lam q, ans) (by simp [hlist])).2.2.2
      simp only [PMF.monad_pure_eq_pure, PMF.pure_map, Prod.map, id_eq,
        zmodToBits_bitsToZMod hlen]
    | none =>
      rw [hlook] at hlookEq
      rw [Cslib.memoize_of_none _ _ _ hlook, Cslib.memoize_of_none _ _ _ hlookEq,
        ← eval_map_bitsToZMod_sampleList nMask]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
        PMF.pure_map, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ans hans => ?_
      rw [BitString.eval_sampleList] at hans
      have hlen := BitString.length_of_mem_support_uniformList hans
      simp only [Prod.map, id_eq, zmodToBits_bitsToZMod hlen, repH5Cache, hlt, ↓reduceDIte,
        canonicalizeWordH5Query, BitString.listRow_zero, BitString.ofList_ofFn]
      rw [show bitsToZMod lam (List.ofFn (BitString.ofList lam q.label)) =
        bitsToZMod lam q.label by simp only [bitsToZMod, BitString.ofList_ofFn]]
  · simp [hlt]

private theorem eval_lazyH5_run_eq {ivLen nMult lam nMask : ℕ}
    (prog : WordOracleComp Unit Bool) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5HandlerWord ivLen nMult nMask lam)) prog).run [])).map
        (fun res => (res.1, repH5Cache ivLen nMult lam nMask res.2)) =
      ProbOracleComp.runWith
        (Cslib.memoize fun _ => PMF.uniformOfFintype (Fin nMask → ZMod 2))
        (liftWordH5 ivLen nMult lam nMask prog) [] := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  have hrhs : ProbOracleComp.runWith
      (Cslib.memoize fun _ => PMF.uniformOfFintype (Fin nMask → ZMod 2))
      (liftWordH5 ivLen nMult lam nMask prog) [] =
      ProbOracleComp.runWith (fun req s => ProbOracleComp.runWith
        (Cslib.memoize fun _ => PMF.uniformOfFintype (Fin nMask → ZMod 2))
        (liftWordH5Step ivLen nMult lam nMask req) s) prog [] := by
    simp only [liftWordH5, ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
    congr 2; funext op; cases op with
    | inl k => simp [OracleComp.sumHandler, ProbOracleComp.sample, ProbComp.unifFin,
        interp_norm]
    | inr req => rfl
  rw [hrhs]
  exact ProbOracleComp.runWith_map_state_of_invariant
    (fun req s => ProbComp.eval (lazyH5HandlerWord ivLen nMult nMask lam req s)) _
    (repH5Cache ivLen nMult lam nMask) (CanonicalH5Cache ivLen nMult nMask lam)
    (fun _ _ hs _ _ hm => canonicalH5Cache_step hs hm)
    (fun req s hs => lazyH5HandlerWord_step_sim req s hs)
    prog [] (fun _ h => by simp at h)

private theorem any_badH5WordPred_eq_rep (setup : WordG85Setup) (n : ℕ) (ck : List Bool)
    (jStar : Fin (setup.qTok n)) {ivStar dStar : List Bool}
    (hiv : ivStar.length = setup.ivLen n) (cStar : List Bool) (cache : WordH5Cache)
    (hinv : CanonicalH5Cache (setup.ivLen n) (setup.nMult n) (setup.nMask n) (setup.lam n)
      cache) :
    (cache.any fun e => badH5WordPred setup n ck jStar.val ivStar dStar
        (setup.msgs n ck jStar.val) cStar e.1) =
      ((repH5Cache (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n) cache).any
        fun e => decide (e.1.iv = BitString.ofList (setup.ivLen n) ivStar) &&
          decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val))
            (zmodToBits (e.1.label +
              bitsToZMod (setup.lam n) (setup.baseLabel n ck jStar.val e.1.gate.val) +
              bitsToZMod (setup.lam n) dStar)) = cStar)) := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, ans⟩
    have hhd := hinv (q, ans) List.mem_cons_self
    have hivEq : decide (q.iv = ivStar) =
        decide (BitString.ofList (setup.ivLen n) q.iv =
          BitString.ofList (setup.ivLen n) ivStar) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h => h ▸ rfl, fun h => by
        have := congrArg List.ofFn h
        rwa [BitString.ofFn_ofList hhd.1, BitString.ofFn_ofList hiv] at this⟩
    have htl := ih fun e he => hinv e (List.mem_cons_of_mem _ he)
    simp only [repH5Cache, hhd.2.1, ↓reduceDIte, List.any_cons, badH5WordPred,
      zmodToBits_add3, hivEq]
    exact congrArg (_ || ·) htl

private theorem eval_lazyH5_any_eq_eager_log (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (ck : List Bool) (jStar : Fin (setup.qTok n)) {ivStar : List Bool}
    (hiv : ivStar.length = setup.ivLen n) (dStar : Fin (setup.lam n) → ZMod 2)
    (cStar : List Bool)
    (tok : Fin (setup.qTok n) →
      CRTProofToken (List Bool) (BitString (setup.ivLen n)) (setup.nMult n)
        (setup.lam n) (setup.nMask n)) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (lazyH5HandlerWord (setup.ivLen n) (setup.nMult n)
            (setup.nMask n) (setup.lam n)))
        (adv n (encWordCRTInput ⟨ck, List.ofFn fun j =>
          ⟨(tok j).com, List.ofFn (tok j).iv, zmodToBits (tok j).d,
            List.ofFn fun e => zmodToBits ((tok j).cmult e)⟩⟩))).run [])).map
        (fun res => res.2.any fun e => badH5WordPred setup n ck jStar.val ivStar
          (zmodToBits dStar) (setup.msgs n ck jStar.val) cStar e.1) =
      (PMF.uniformOfFintype (H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n) →
        Fin (setup.nMask n) → ZMod 2)).bind fun h5 =>
        (ProbOracleComp.runWith (fun q log => PMF.pure (h5 q, q :: log))
          (adv.toTyped (setup.ivLen n) (setup.nMult n) (setup.lam n) (setup.nMask n)
            (setup.qTok n) n ck tok) []).map fun res => res.2.any fun q =>
              decide (q.iv = BitString.ofList (setup.ivLen n) ivStar) &&
                decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val))
                  (zmodToBits (q.label +
                    bitsToZMod (setup.lam n) (setup.baseLabel n ck jStar.val q.gate.val) +
                    dStar)) = cStar) := by
  rw [eager_log_any_eq_memoize_any]
  change _ = (ProbOracleComp.runWith _ (liftWordH5 _ _ _ _ _) []).map _
  rw [← eval_lazyH5_run_eq, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun res hres => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hres
  have hinv := ProbOracleComp.runWith_invariant _
    (CanonicalH5Cache (setup.ivLen n) (setup.nMult n) (setup.nMask n) (setup.lam n))
    (fun _ _ hs _ _ hm => canonicalH5Cache_step hs hm) _ []
    (fun _ h => by simp at h) res.1 res.2 hres
  simpa only [Function.comp_def, bitsToZMod_zmodToBits] using
    any_badH5WordPred_eq_rep setup n ck jStar hiv (dStar := zmodToBits dStar) cStar res.2 hinv

private theorem eval_sample_d (k width : ℕ) :
    ProbComp.eval ((List.range k).mapM fun _ => BitString.sampleList width) =
      (PMF.uniformOfFintype (Fin k → Fin width → ZMod 2)).map
        fun d => List.ofFn fun j => zmodToBits (d j) := by
  rw [eval_mapM_range_eq_samplePi_map, ← eval_samplePi_uniform (α := Fin width → ZMod 2) k]
  have hcongr : ∀ _ : Fin k,
      ProbComp.eval (bitsToZMod width <$> BitString.sampleList width) =
        ProbComp.eval (ProbComp.uniform (Fin width → ZMod 2)) := fun _ => by
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, eval_map_bitsToZMod_sampleList]
  rw [← eval_samplePi_congr k hcongr, ← eval_samplePi_map (bitsToZMod width) k, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun d hd => ?_
  refine congrArg List.ofFn (funext fun j => (zmodToBits_bitsToZMod ?_).symm)
  have hj := (mem_support_samplePi_iff.mp hd) j
  rw [BitString.eval_sampleList] at hj
  exact BitString.length_of_mem_support_uniformList hj

private theorem eval_sample_cmult (qTok nMult nMask : ℕ) :
    ProbComp.eval ((List.range qTok).mapM fun _ =>
        (List.range nMult).mapM fun _ => BitString.sampleList nMask) =
      (PMF.uniformOfFintype (Fin qTok → Fin nMult → Fin nMask → ZMod 2)).map
        fun cm => List.ofFn fun j => List.ofFn fun e => zmodToBits (cm j e) := by
  rw [eval_mapM_range_eq_samplePi_map,
    ← eval_samplePi_uniform (α := Fin nMult → Fin nMask → ZMod 2) qTok]
  have hrow : ∀ _ : Fin qTok,
      ProbComp.eval ((List.range nMult).mapM fun _ => BitString.sampleList nMask) =
      ProbComp.eval ((fun r => List.ofFn fun e => zmodToBits (r e)) <$>
        ProbComp.uniform (Fin nMult → Fin nMask → ZMod 2)) := fun _ => by
    simp only [ProbComp.eval_map, ProbComp.eval_uniform, eval_sample_d]
  rw [eval_samplePi_congr qTok hrow, ← eval_samplePi_map _ qTok, PMF.map_comp]; rfl

private theorem eval_sample_rOthers (setup : WordG85Setup) (n : ℕ) (jStar : Fin (setup.qTok n)) :
    ProbComp.eval (samplePi (setup.qTok n) fun j : Fin (setup.qTok n) =>
        if j = jStar then pure (0 : Fin (setup.lam n) → ZMod 2)
        else bitsToZMod (setup.lam n) <$> setup.Com.openSample n) =
      (ProbComp.eval (samplePi (setup.qTok n) fun j : Fin (setup.qTok n) =>
        if j.val = jStar.val then pure (List.replicate (setup.lam n) false)
        else setup.Com.openSample n)).map (fun r j => bitsToZMod (setup.lam n) (r j)) := by
  rw [eval_samplePi_map]
  refine eval_samplePi_congr _ fun j => ?_
  by_cases hj : j = jStar
  · simp [hj, bitsToZMod_replicate_false]
  · simp [hj, show j.val ≠ jStar.val from fun h => hj (Fin.ext h)]

private theorem eval_runBadH5WordWithChallenge_any_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) (ck : List Bool) (jStar : Fin (setup.qTok n))
    (cStar : List Bool) :
    (ProbComp.eval (runBadH5WordWithChallenge setup adv ⟨n, ck, jStar.val, cStar⟩)).map
        (fun res => res.cache.any fun e => badH5WordPred setup n ck jStar.val res.ivStar
          res.dStar (setup.msgs n ck jStar.val) cStar e.1) =
      (ProbComp.eval (runBadH5WithChallenge (setup.toTyped adv n) ck jStar cStar)).map
        (fun ⟨ivStar, dStar, qs⟩ => qs.any fun q =>
          decide (q.iv = ivStar) &&
            decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck jStar.val))
              (zmodToBits (q.label +
                bitsToZMod (setup.lam n) (setup.baseLabel n ck jStar.val q.gate.val) +
                dStar)) = cStar)) := by
  simp only [runBadH5WordWithChallenge, runBadH5WithChallenge, WordG85Setup.toTyped,
    openingCommitmentZMod, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, ProbOracleComp.eval_runState, h5LogHandlerP]
  rw [eval_mapM_range_eq_samplePi_map, eval_sample_d, eval_mapM_range_eq_samplePi_map,
    eval_sample_cmult, PMF.bind_comm (PMF.uniformOfFintype (H5Query _ _ _ → _)),
    eval_sample_rOthers]
  simp only [PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun rO hrO => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (H5Query _ _ _ → _))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (H5Query _ _ _ → _)), ← eval_samplePi_map]
  simp only [PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ivs hivs => ?_
  rw [PMF.bind_comm (PMF.uniformOfFintype (H5Query _ _ _ → _))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun cmult _ => ?_
  have hivLen (j : Fin (setup.qTok n)) : (ivs j).length = setup.ivLen n :=
    setup.ivGen_len n ck j.val (ivs j) ((mem_support_samplePi_iff.mp hivs) j)
  have hrLen (j : Fin (setup.qTok n)) : (rO j).length = setup.lam n := by
    have hj := (mem_support_samplePi_iff.mp hrO) j
    by_cases h : j.val = jStar.val
    · simp only [h, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hj; simp [hj]
    · simp only [h, ↓reduceIte] at hj; exact setup.openSample_len n (rO j) hj
  let tok : Fin (setup.qTok n) →
      CRTProofToken (List Bool) (BitString (setup.ivLen n)) (setup.nMult n)
        (setup.lam n) (setup.nMask n) := fun j =>
    ⟨if j = jStar then cStar else setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j.val))
      (zmodToBits (bitsToZMod (setup.lam n) (rO j))),
      BitString.ofList (setup.ivLen n) (ivs j), d j, cmult j⟩
  have htok : (List.range (setup.qTok n)).map (fun j =>
      (⟨if j = jStar.val then cStar
        else setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j)) ((List.ofFn rO).getD j []),
        (List.ofFn ivs).getD j [], (List.ofFn fun j => zmodToBits (d j)).getD j [],
        (List.ofFn fun j => List.ofFn fun e => zmodToBits (cmult j e)).getD j []⟩ :
        WordCRTToken)) =
      List.ofFn fun j => ⟨(tok j).com, List.ofFn (tok j).iv, zmodToBits (tok j).d,
        List.ofFn fun e => zmodToBits ((tok j).cmult e)⟩ :=
    List.ext_getElem (by simp) fun j hj _ => by
      simp only [List.length_map, List.length_range] at hj
      let jf : Fin (setup.qTok n) := ⟨j, hj⟩
      simp only [tok, List.getElem_map, List.getElem_range, List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some,
        Fin.ext_iff]
      rw [BitString.ofFn_ofList (hivLen jf), zmodToBits_bitsToZMod (hrLen jf)]
  rw [htok]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, jStar.isLt, ↓reduceDIte,
    Option.getD_some]
  simpa only [PMF.map, Function.comp_def, Fin.eta, tok] using
    eval_lazyH5_any_eq_eager_log setup adv n ck jStar (hivLen jStar) (d jStar) cStar tok

private theorem mul_uniform_eq_dyadic_ite (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    (N : ℝ) * ((∑ i : Fin N, f i.val) / N) =
      (dyadicSize N : ℝ) *
        ((∑ i : Fin (dyadicSize N), if i.val < N then f i.val else 0) / dyadicSize N) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hDne : (dyadicSize N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (dyadicSize N)
  rw [mul_div_cancel₀ _ hNne, mul_div_cancel₀ _ hDne,
    Fin.sum_univ_eq_sum_range f N,
    Fin.sum_univ_eq_sum_range (fun i => if i < N then f i else 0) (dyadicSize N),
    ← Finset.sum_range_add_sum_Ico _ (lt_dyadicSize N).le]
  have h1 : ∑ i ∈ Finset.range N, (if i < N then f i else 0) = ∑ i ∈ Finset.range N, f i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  have h2 : ∑ i ∈ Finset.Ico N (dyadicSize N), (if i < N then f i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)
  rw [h1, h2, add_zero]

private noncomputable def badH5HideSlotGame (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (bHide : Bool) (jStar : ℕ) : Game := do
  let ck ← ProbComp.eval (setup.Com.keyGen n)
  let r ← ProbComp.eval (setup.Com.openSample n)
  let m0 := setup.msgs n ck jStar
  let cStar := setup.Com.eval n ck (encCommitMsg (if bHide then m0.bumpBal else m0)) r
  (ProbComp.eval (runBadH5WordWithChallenge setup adv ⟨n, ck, jStar, cStar⟩)).map fun res =>
    res.cache.any fun e => badH5WordPred setup n ck jStar res.ivStar res.dStar m0 cStar e.1

private theorem eval_typed_hiding_eq_uniform (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (bHide : Bool) :
    ProbComp.eval ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
        (badH5HidingReduction (setup.toTyped adv n)) bHide) =
      (PMF.uniformOfFintype (Fin (setup.qTok n))).bind fun j =>
        badH5HideSlotGame setup adv n bHide j.val := by
  simp only [Commitment.Scheme.hidingExperiment, lrExperiment, badH5HidingReduction,
    OpeningCommitment.toScheme, Commitment.Scheme.commitment, WordG85Setup.toTyped,
    openingCommitmentZMod, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    ProbComp.eval_uniform, ↓reduceIte, PMF.bind_bind, PMF.pure_bind, PMF.bind_map,
    Function.comp_def, badH5HideSlotGame]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hsel : (MessagePair.mk (setup.msgs n ck j.val) (setup.msgs n ck j.val).bumpBal).select
      bHide = if bHide then (setup.msgs n ck j.val).bumpBal else setup.msgs n ck j.val := by
    cases bHide <;> rfl
  rw [hsel, zmodToBits_bitsToZMod (setup.openSample_len n r hr)]
  exact (eval_runBadH5WordWithChallenge_any_eq setup adv n ck j _).symm

private theorem eval_word_hiding_eq_uniform (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) (bHide : Bool) :
    setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
        (badH5HidingReductionWord setup adv) bHide n =
      (PMF.uniformOfFintype (Fin (dyadicSize (setup.qTok n)))).bind fun j =>
        if j.val < setup.qTok n then badH5HideSlotGame setup adv n bHide j.val
        else PMF.pure false := by
  simp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
    WordOpeningCommitment.keyDist, WordOpeningCommitment.toCommitmentScheme,
    badH5HidingReductionWord, PMF.monad_bind_eq_bind, ProbComp.eval_bind, PMF.bind_bind,
    PMF.bind_map, Function.comp_def, Decoder.decode_enc, and_true, badH5HideSlotGame]
  rw [PMF.bind_comm]
  simp only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  by_cases hlt : j.val < setup.qTok n
  · simp only [hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      wordBadH5HidingStateDecoder.decode_enc]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun r _ => by cases bHide <;> rfl
  · simp only [hlt, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      wordBadH5HidingStateDecoder.decode_enc, Bool.false_eq_true, PMF.bind_const]

/-- Exact dyadic-scaled hiding-advantage equality between `CRTDecoupling.badH5HidingReduction`
and `badH5HidingReductionWord` at security parameter `n`. -/
theorem advantage_hidingGame_badH5HidingReductionWord_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) :
    ((setup.qTok n : ℕ) : ℝ) *
        (Experiment.advantage
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
            (badH5HidingReduction (setup.toTyped adv n)) false)
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
            (badH5HidingReduction (setup.toTyped adv n)) true) : ℝ) =
      ((dyadicSize (setup.qTok n) : ℕ) : ℝ) *
        (Game.advantage
          (setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
            (badH5HidingReductionWord setup adv) false n)
          (setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
            (badH5HidingReductionWord setup adv) true n) : ℝ) := by
  let f (i : ℕ) : ℝ :=
    (Game.succProbability (badH5HideSlotGame setup adv n false i) : ℝ) -
      Game.succProbability (badH5HideSlotGame setup adv n true i)
  have hdiff (i : Fin (dyadicSize (setup.qTok n))) :
      (Game.succProbability (if i.val < setup.qTok n then
          badH5HideSlotGame setup adv n false i.val else PMF.pure false) : ℝ) -
        Game.succProbability (if i.val < setup.qTok n then
          badH5HideSlotGame setup adv n true i.val else PMF.pure false) =
      if i.val < setup.qTok n then f i.val else 0 := by
    split_ifs <;> simp [f, Game.succProbability]
  simp only [Experiment.advantage, Game.coe_advantage, eval_typed_hiding_eq_uniform,
    eval_word_hiding_eq_uniform, Game.succProbability_uniform, NNReal.coe_div, NNReal.coe_sum,
    NNReal.coe_natCast, Fintype.card_fin, ← sub_div, ← Finset.sum_sub_distrib, hdiff]
  have heq := congrArg abs (mul_uniform_eq_dyadic_ite (setup.qTok n) (setup.qTok_pos n) f)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at heq
  simpa only [f] using heq

private theorem eval_typed_binding_eq_uniform (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) :
    ProbComp.eval ((openingCommitmentZMod setup.Com setup.lam n).toScheme.bindingExperiment
        (badH5BindingReduction (setup.toTyped adv n))) =
      (PMF.uniformOfFintype (Fin (setup.qTok n))).bind fun j =>
        badH5HideSlotGame setup adv n true j.val := by
  simp only [Commitment.Scheme.bindingExperiment, badH5BindingReduction,
    OpeningCommitment.toScheme, WordG85Setup.toTyped, openingCommitmentZMod,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, badH5HideSlotGame, ↓reduceIte]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun rDummy hrD => ?_
  have hrEq := zmodToBits_bitsToZMod (setup.openSample_len n rDummy hrD)
  rw [eval_runBadH5WordWithChallenge_any_eq setup adv n ck j _, PMF.map]
  simp only [hrEq]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨ivStar, dStar, qs⟩ _ => ?_
  let P (q : H5Query (BitString (setup.ivLen n)) (setup.nMult n) (setup.lam n)) : Bool :=
    decide (q.iv = ivStar) &&
      decide (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j.val))
        (zmodToBits (q.label +
          bitsToZMod (setup.lam n) (setup.baseLabel n ck j.val q.gate.val) + dStar)) =
        setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j.val).bumpBal) rDummy)
  dsimp only [Function.comp_def]
  cases hq : qs.find? P with
  | none =>
    have hnone : qs.any P = false := List.any_eq_false.mpr (List.find?_eq_none.mp hq)
    simp only [P] at hq hnone
    simp only [hnone, ProbComp.eval_pure, PMF.pure_bind, Commitment.Scheme.isBindingCollision,
      ne_eq, not_true_eq_false, decide_false, Bool.false_and]
  | some q =>
    have hqp := List.find?_some hq
    have hqev := of_decide_eq_true (Bool.and_eq_true_iff.mp hqp).2
    have hany : qs.any P = true := List.any_eq_true.mpr ⟨q, List.mem_of_find?_eq_some hq, hqp⟩
    simp only [P] at hq hany
    simp only [hany, hrEq, ProbComp.eval_pure, PMF.pure_bind, Commitment.Scheme.isBindingCollision,
      ne_eq, (CommitMsg.bumpBal_ne _).symm, not_false_eq_true, decide_true, hqev, Bool.and_self]

private theorem eval_word_binding_eq_uniform (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) :
    setup.Com.toCommitmentScheme.bindingGame setup.Com.keyDist
        (badH5BindingReductionWord setup adv) n =
      (PMF.uniformOfFintype (Fin (dyadicSize (setup.qTok n)))).bind fun j =>
        if j.val < setup.qTok n then badH5HideSlotGame setup adv n true j.val
        else PMF.pure false := by
  simp only [CommitmentScheme.bindingGame, WordOpeningCommitment.keyDist,
    WordOpeningCommitment.toCommitmentScheme, badH5BindingReductionWord,
    PMF.monad_bind_eq_bind, ProbComp.eval_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, Decoder.decode_enc, badH5HideSlotGame, ↓reduceIte]
  rw [PMF.bind_comm]
  simp only [ProbComp.eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  by_cases hlt : j.val < setup.qTok n
  · simp only [hlt, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun rDummy _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun res _ => ?_
    let P (e : WordH5Query × List Bool) : Bool :=
      badH5WordPred setup n ck j.val res.ivStar res.dStar (setup.msgs n ck j.val)
        (setup.Com.eval n ck (encCommitMsg (setup.msgs n ck j.val).bumpBal) rDummy) e.1
    change PMF.pure _ = PMF.pure (res.cache.any P)
    cases hq : res.cache.find? P with
    | none =>
      have hnone : res.cache.any P = false := List.any_eq_false.mpr (List.find?_eq_none.mp hq)
      simp only [P] at hq
      simp only [hnone, Option.elim_none, CommitmentScheme.isBindingCollision, ne_eq,
        not_true_eq_false, decide_false, Bool.false_and]
    | some e =>
      have hqp := List.find?_some hq
      have hqev := of_decide_eq_true (Bool.and_eq_true_iff.mp hqp).2
      have hne : encCommitMsg (setup.msgs n ck j.val) ≠
          encCommitMsg (setup.msgs n ck j.val).bumpBal :=
        fun h => CommitMsg.bumpBal_ne _ (encCommitMsg.injective h).symm
      have hany : res.cache.any P = true :=
        List.any_eq_true.mpr ⟨e, List.mem_of_find?_eq_some hq, hqp⟩
      simp only [P] at hq
      simp only [hany, Option.elim_some, CommitmentScheme.isBindingCollision, ne_eq, hne,
        not_false_eq_true, decide_true, hqev, Bool.and_self]
  · simp [hlt, CommitmentScheme.isBindingCollision, PMF.bind_const]

/-- Exact dyadic-scaled binding success-probability equality between
`CRTDecoupling.badH5BindingReduction` and `badH5BindingReductionWord` at security parameter `n`. -/
theorem succProbability_bindingGame_badH5BindingReductionWord_eq (setup : WordG85Setup)
    (adv : WordCRTAdversary) (n : ℕ) :
    ((setup.qTok n : ℕ) : ℝ) *
        (Experiment.succProbability
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.bindingExperiment
            (badH5BindingReduction (setup.toTyped adv n))) : ℝ) =
      ((dyadicSize (setup.qTok n) : ℕ) : ℝ) *
        (Game.succProbability
          (setup.Com.toCommitmentScheme.bindingGame setup.Com.keyDist
            (badH5BindingReductionWord setup adv) n) : ℝ) := by
  let f (i : ℕ) : ℝ := Game.succProbability (badH5HideSlotGame setup adv n true i)
  have hterm (i : Fin (dyadicSize (setup.qTok n))) :
      (Game.succProbability (if i.val < setup.qTok n then
        badH5HideSlotGame setup adv n true i.val else PMF.pure false) : ℝ) =
      if i.val < setup.qTok n then f i.val else 0 := by
    split_ifs <;> simp [f, Game.succProbability]
  simp only [Experiment.succProbability, eval_typed_binding_eq_uniform,
    eval_word_binding_eq_uniform, Game.succProbability_uniform, NNReal.coe_div, NNReal.coe_sum,
    NNReal.coe_natCast, Fintype.card_fin, hterm]
  exact mul_uniform_eq_dyadic_ite (setup.qTok n) (setup.qTok_pos n) f

/-! ### 6. Word-level games and concrete/asymptotic `G8 → G8.5` decoupling -/

/-- Word-level coupled `G8` batch game at security parameter `n`. -/
@[expose] noncomputable def g8WordGame (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) : Game :=
  g8Game (setup.toTyped adv n)

/-- Word-level decoupled `G8.5` batch game at security parameter `n`. -/
@[expose] noncomputable def g85WordGame (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) : Game :=
  g85Game (setup.toTyped adv n)

/-- Word-level IV-collision experiment: returns `true` iff two sampled IVs collide across the
`qTok n` token slots under `ck ← setup.Com.keyGen n`. -/
@[expose] noncomputable def ivCollisionWordGame (setup : WordG85Setup) (n : ℕ) : Game :=
  ProbComp.eval do
    let ck ← setup.Com.keyGen n
    let ivs ← (List.range (setup.qTok n)).mapM (setup.ivGen n ck)
    return decide (¬ ivs.Nodup)

/-- `g85IvCollisionProb` on `setup.toTyped adv n` equals the success probability of
`ivCollisionWordGame setup n` (independent of `adv`). -/
theorem g85IvCollisionProb_toTyped_eq (setup : WordG85Setup) (adv : WordCRTAdversary) (n : ℕ) :
    g85IvCollisionProb (setup.toTyped adv n) =
      (Game.succProbability (ivCollisionWordGame setup n) : ℝ) := by
  rw [g85IvCollisionProb, Game.coe_succProbability]
  congr 1
  suffices h : ((ProbComp.eval (g85FullRun (setup.toTyped adv n))).map
      fun (_, _, ivColl) => ivColl) = ivCollisionWordGame setup n by rw [h]
  simp only [g85FullRun, ivCollisionWordGame, WordG85Setup.toTyped, openingCommitmentZMod,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_const,
    eval_mapM_range_eq_samplePi_map, ← eval_samplePi_map, PMF.bind_map, Function.comp_def]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ck _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun ivs hivs => ?_
  have hlen (j : Fin (setup.qTok n)) : (ivs j).length = setup.ivLen n :=
    setup.ivGen_len n ck j.val (ivs j) ((mem_support_samplePi_iff.mp hivs) j)
  have hiff : Function.Injective (fun j => BitString.ofList (setup.ivLen n) (ivs j)) ↔
      (List.ofFn ivs).Nodup := by
    rw [List.nodup_ofFn]
    refine ⟨fun h i j hij => h (congrArg _ hij), fun h i j hij => h ?_⟩
    have := congrArg List.ofFn hij
    rwa [BitString.ofFn_ofList (hlen i), BitString.ofFn_ofList (hlen j)] at this
  simp [hiff]

/-- Concrete word-level `G8 → G8.5` CRT witness-reuse decoupling bound (`#7068`) via the
certified lazy-`H5` reductions `badH5HidingReductionWord` and `badH5BindingReductionWord`. -/
theorem crtDecoupleWordGame_advantage_le (setup : WordG85Setup) (adv : WordCRTAdversary)
    (n : ℕ) :
    (Game.advantage (g8WordGame setup adv n) (g85WordGame setup adv n) : ℝ) ≤
      ((dyadicSize (setup.qTok n) : ℕ) : ℝ) *
        ((Game.advantage
            (setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
              (badH5HidingReductionWord setup adv) false n)
            (setup.Com.toCommitmentScheme.hidingGame setup.Com.keyDist
              (badH5HidingReductionWord setup adv) true n) : ℝ) +
          (Game.succProbability
            (setup.Com.toCommitmentScheme.bindingGame setup.Com.keyDist
              (badH5BindingReductionWord setup adv) n) : ℝ)) +
        (Game.succProbability (ivCollisionWordGame setup n) : ℝ) := by
  have hbase := crtDecouple_advantage_le (setup.toTyped adv n)
  have hhide := advantage_hidingGame_badH5HidingReductionWord_eq setup adv n
  have hbind := succProbability_bindingGame_badH5BindingReductionWord_eq setup adv n
  have hiv := g85IvCollisionProb_toTyped_eq setup adv n
  change (Game.advantage (g8WordGame setup adv n) (g85WordGame setup adv n) : ℝ) ≤
    ((setup.qTok n : ℕ) : ℝ) *
      ((Experiment.advantage
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
            (badH5HidingReduction (setup.toTyped adv n)) false)
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.hidingExperiment
            (badH5HidingReduction (setup.toTyped adv n)) true) : ℝ) +
        (Experiment.succProbability
          ((openingCommitmentZMod setup.Com setup.lam n).toScheme.bindingExperiment
            (badH5BindingReduction (setup.toTyped adv n))) : ℝ)) +
      g85IvCollisionProb (setup.toTyped adv n) at hbase
  linarith

/-- Asymptotic non-black-box `G8 → G8.5` CRT witness-reuse decoupling step (original to this
library for the standalone batch model, `#7068`; `G8` follows `[BaumEtAl2026FAEST]` §10.10
Theorem 10.42 and `G8.5` is this library's intermediate hop; not the end-to-end VOLE-ACT
unlinkability theorem): assuming standard computational hiding and computational binding
(`[BonehShoup2023]`, Section 8.12, Definition 8.8, p. 344) for
`setup.Com.toCommitmentScheme` and negligible IV-collision probability for `setup.ivGen`,
every uniform strict oracle-PPT `WordCRTAdversary` has negligible distinguishing advantage
between `g8WordGame` and `g85WordGame`. -/
theorem negligible_crtDecoupleWordGame_of_hiding_binding (setup : WordG85Setup)
    (hhide : setup.Com.toCommitmentScheme.ComputationalHiding setup.Com.keyDist)
    (hbind : setup.Com.toCommitmentScheme.Binding setup.Com.keyDist)
    (hivColl : Negligible fun n => Game.succProbability (ivCollisionWordGame setup n))
    (adv : WordCRTAdversary) (hadv : IsOraclePPT encBool adv) :
    Negligible fun n =>
      Game.advantage (g8WordGame setup adv n) (g85WordGame setup adv n) := by
  have hHide := hhide (badH5HidingReductionWord setup adv)
    (isPPT_badH5HidingReductionWord setup adv hadv)
  have hBind := hbind (badH5BindingReductionWord setup adv)
    (isPPTOn_badH5BindingReductionWord setup adv hadv)
  have hqPoly : PolynomiallyBounded setup.qTok := by
    obtain ⟨c, d, h⟩ := setup.qTok_polyTime.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨c, d, by
      simpa only [encUnary_apply, List.length_replicate] using h⟩
  have hdyadPoly : PolynomiallyBounded (fun n => dyadicSize (setup.qTok n)) := by fun_prop
  have hdom := ((hHide.add_fun hBind).polynomiallyBounded_mul hdyadPoly).add_fun hivColl
  refine negligible_of_le hdom fun n => ?_
  rw [← NNReal.coe_le_coe]
  exact (crtDecoupleWordGame_advantage_le setup adv n).trans_eq (by
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast])

end Cslib.Crypto.AnonymousToken.CRTDecoupling
