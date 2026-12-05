/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS.Scheme
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.Forking
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive EUF-ID-CMA security of word-level Hess IBS under co-CDH

This module proves asymptotic adaptive chosen-identity chosen-message unforgeability
(`HessIBSEufIdCma`) for word-level Hess identity-based signatures
(`CslibFrontier.Crypto.Protocols.HessIBS.Scheme`) in the random-oracle model directly under
`PrimeOrderGroupFamily.CoCDH` (zero new hardness assumptions).

## Proof architecture

1. **Adaptive EUF-ID-CMA game (`hessIBSEufIdCmaGame`, `HessIBSEufIdCma`)**: the adversary
   receives `(1^n, d, mpk)` and adaptively queries four oracle channels (`HessOracleOp`: `H₁`
   into `G₀`, `H₂` into `ZMod q`, `Extract`, and `Sign`), winning when it outputs a valid fresh
   signature `(id*, msg*, sig*)` with `id*` never extracted and `(id*, msg*)` never signed.
2. **Ideal key/nonce hop (`closeTo_hessIBSEufIdCmaGame_ideal`)**: replaces `hessSetupWord` and
   `sampleExp` signing nonces by ideal uniform `ZMod q` draws at statistical cost
   `(B + 1) / 2 ^ n`, where `B` is the saved-coin query budget.
3. **Zero-knowledge signing simulation (`closeTo_hessIdeal_sim`)**: replaces real signing using
   `msk` by simulator draws `(a, v) ← ZMod q × ZMod q` programming `H₂(id, msg, r) := v` at
   statistical cost `B ^ 2 / q`.
4. **Forking reduction to BLS EUF-CMA**: converts any uniform strict oracle-PPT Hess IBS forger
   into a uniform strict oracle-PPT BLS word forger (`hessToBlsForger`) running two spliced
   passes over `H₂` against the persistent BLS random oracle `H₁` and signing oracle `Extract`,
   extracting `s • H₁(id*)` on any successful fork via `hessExtractKeyWord_of_fork`, and invoking
   `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.HessOracleOp`, `Cslib.Crypto.Protocols.HessIBS.encHessOracleOp`:
  four-channel adaptive IBS oracle interface.
* `Cslib.Crypto.Protocols.HessIBS.HessIBSForger`, `Cslib.Crypto.Protocols.HessIBS.encHessInput`,
  `Cslib.Crypto.Protocols.HessIBS.encHessForgery`: adaptive word-level IBS forger interface.
* `Cslib.Crypto.Protocols.HessIBS.hessIBSEufIdCmaGame`,
  `Cslib.Crypto.Protocols.HessIBS.HessIBSEufIdCma`: adaptive EUF-ID-CMA game and asymptotic
  unforgeability predicate.

## References

* Florian Hess, *Efficient Identity Based Signature Schemes Based on Pairings*, Selected Areas in
  Cryptography (SAC 2002), 2003.
* M. Bellare, C. Namprempre, G. Neven, *Security Proofs for Identity-Based Identification and
  Signature Schemes*, Journal of Cryptology, 2009.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature
open Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Oracle interface and adaptive EUF-ID-CMA game -/

/-- Four oracle channels of the adaptive EUF-ID-CMA Hess IBS game: `H₁` (identity hash into `G₀`),
`H₂` (Fiat–Shamir challenge hash into `ZMod q`), `Extract` (identity key extraction), and `Sign`
(identity signing). -/
inductive HessOracleOp where
  /-- Random oracle `H₁ : List Bool → G₀`. -/
  | hashId
  /-- Random oracle `H₂ : List Bool → ZMod q`. -/
  | hashMsg
  /-- Key extraction oracle `id ↦ s • H₁(id)`. -/
  | extract
  /-- Signing oracle `(id, msg) ↦ HessSign(s • H₁(id), id, msg)`. -/
  | sign
  deriving DecidableEq

/-- `HessOracleOp` has 4 elements, hence is `Finite`. -/
instance : Finite HessOracleOp :=
  Finite.of_equiv (Bool × Bool)
    { toFun := fun
        | (false, false) => .hashId
        | (false, true) => .hashMsg
        | (true, false) => .extract
        | (true, true) => .sign
      invFun := fun
        | .hashId => (false, false)
        | .hashMsg => (false, true)
        | .extract => (true, false)
        | .sign => (true, true)
      left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
      right_inv := by intro op; cases op <;> rfl }

/-- Fixed two-bit injective encoding of `HessOracleOp`. -/
@[expose] def encHessOracleOp : HessOracleOp ↪ List Bool where
  toFun
    | .hashId => [false, false]
    | .hashMsg => [false, true]
    | .extract => [true, false]
    | .sign => [true, true]
  inj' := by intro a b h; cases a <;> cases b <;> simp_all

/-- Public input `(1^n, d, mpkWord)` to an adaptive Hess IBS forger. -/
abbrev encHessInput (P : PairingGroupFamily) : ℕ × P.G₀.Desc × List Bool ↪ List Bool :=
  encProd encUnary (encProd P.G₀.encDesc encBits)

/-- Output encoding `(idStar, msgStar, sigStar)` of a Hess IBS forgery. -/
abbrev encHessForgery : List Bool × List Bool × List Bool ↪ List Bool :=
  encWordTriple

/-- Adaptive word-level Hess IBS forger taking `(n, d, mpkWord)` with 4-channel oracle access
and outputting `(idStar, msgStar, sigStar)`. -/
abbrev HessIBSForger (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc → List Bool → WordOracleComp HessOracleOp (List Bool × List Bool × List Bool)

/-- Uniform strict oracle-PPT predicate for a `HessIBSForger`. -/
@[expose] def HessIBSForger.IsOraclePPT {P : PairingGroupFamily} (A : HessIBSForger P) : Prop :=
  IsOraclePPTOn (encHessInput P) encHessForgery (fun x => A x.1 x.2.1 x.2.2)

/-- Joint game state `(h1Cache, h2Cache, extractedIds, signedPairs)` of the adaptive Hess IBS
EUF-ID-CMA game. -/
abbrev HessGameState (P : PairingGroupFamily) (d : P.G₀.Desc) : Type :=
  List (List Bool × P.G₀.Carrier d) ×
  List (List Bool × ZMod (P.G₀.order d)) ×
  List (List Bool) ×
  List (List Bool × List Bool)

/-- Stateful oracle handler of the real adaptive EUF-ID-CMA game with native `sampleExp` signing
nonces. -/
@[expose] noncomputable def hessGameOracle (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mskWord : List Bool) :
    HessOracleOp × List Bool → StateT (HessGameState P d) PMF (List Bool)
  | (.hashId, id), (h1, h2, ext, sgn) => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      return (P.G₀.encode d qid, (h1', h2, ext, sgn))
  | (.hashMsg, pt), (h1, h2, ext, sgn) => do
      let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d)) pt h2
      return (P.G₀.encScalar d v, (h1, h2', ext, sgn))
  | (.extract, id), (h1, h2, ext, sgn) => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      return (hessExtractWord P d mskWord (P.G₀.encode d qid), (h1', h2, id :: ext, sgn))
  | (.sign, req), (h1, h2, ext, sgn) => do
      let (id, msg) := hessPairDecoder.decode req
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      let skWord := hessExtractWord P d mskWord (P.G₀.encode d qid)
      let k ← ProbComp.eval (P.G₀.sampleExp n d)
      let rWord := hessCommitWord P d k
      let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d)) (encodeHashPoint id msg rWord) h2
      return (hessSignCoreWord P d skWord k (P.G₀.encScalar d v),
        (h1', h2', ext, (id, msg) :: sgn))

/-- Final winning predicate of the adaptive EUF-ID-CMA game, sharing `h1` and `h2` caches with the
forger's execution. -/
@[expose] noncomputable def hessGameFinish (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (mpkWord : List Bool)
    (out : (List Bool × List Bool × List Bool) × HessGameState P.toPairingGroupFamily d) :
    PMF Bool := do
  let ((idStar, msgStar, sigStar), (h1, h2, ext, sgn)) := out
  let (uWord, vWord) := hessPairDecoder.decode sigStar
  let (qid, _) ← ROMSignature.oracle (P.G₀.Carrier d) idStar h1
  let rWord := hessRecoverCommitWord P.toPairingGroupFamily d mpkWord (P.G₀.encode d qid)
    uWord vWord
  let (vStar, _) ← ROMSignature.oracle (ZMod (P.G₀.order d))
    (encodeHashPoint idStar msgStar rWord) h2
  return hessVerifyCheckWord P d sigStar (P.G₀.encScalar d vStar) &&
    !ext.contains idStar && !sgn.contains (idStar, msgStar)

/-- **Adaptive EUF-ID-CMA game for word-level Hess IBS**: runs native setup `hessSetupWord`,
answers `A`'s adaptive `H₁`, `H₂`, `Extract`, and `Sign` queries via `hessGameOracle`, and checks
validity and freshness via `hessGameFinish`. -/
@[expose] noncomputable def hessIBSEufIdCmaGame (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (A : HessIBSForger P.toPairingGroupFamily) :
    Game := do
  let (mpkWord, mskWord) ← ProbComp.eval (hessSetupWord P.toPairingGroupFamily n d)
  let out ← ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d mskWord)
    (A n d mpkWord) ([], [], [], [])
  hessGameFinish P d mpkWord out

/-- **Asymptotic adaptive EUF-ID-CMA security of word-level Hess IBS**: every uniform strict
oracle-PPT forger wins `hessIBSEufIdCmaGame` along `description` with negligible probability. -/
@[expose] def HessIBSEufIdCma (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] : Prop :=
  ∀ A : HessIBSForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (hessIBSEufIdCmaGame P n (description n) A)

/-! ### Section 2: Ideal and zero-knowledge-simulated intermediate games -/

/-- Game 1 oracle: identical to `hessGameOracle`, except signing draws ideal uniform `k : ZMod q`
and uses master secret `s : ZMod q`. -/
private noncomputable def hessIdealOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) :
    HessOracleOp × List Bool → StateT (HessGameState P d) PMF (List Bool)
  | (.hashId, id), (h1, h2, ext, sgn) => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      return (P.G₀.encode d qid, (h1', h2, ext, sgn))
  | (.hashMsg, pt), (h1, h2, ext, sgn) => do
      let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d)) pt h2
      return (P.G₀.encScalar d v, (h1, h2', ext, sgn))
  | (.extract, id), (h1, h2, ext, sgn) => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      return (P.G₀.encode d (s • qid), (h1', h2, id :: ext, sgn))
  | (.sign, req), (h1, h2, ext, sgn) => do
      let (id, msg) := hessPairDecoder.decode req
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      let k ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let rWord := P.GT.encode d (k • P.GT.generator d)
      let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d)) (encodeHashPoint id msg rWord) h2
      let uWord := P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d)
      return (encWordPair (uWord, P.G₀.encScalar d v), (h1', h2', ext, (id, msg) :: sgn))

/-- Game 2 oracle: signing simulates without `s` by sampling uniform `(a, v) : ZMod q × ZMod q`,
setting `u = a • g₀`, computing `r = e(u, g₁) - v • e(qid, mpk)`, and programming `H₂` at
`(id, msg, r)` with `v`. -/
private noncomputable def hessSimOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) :
    HessOracleOp × List Bool → StateT (HessGameState P d) PMF (List Bool)
  | (.hashId, id), (h1, h2, ext, sgn) => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      return (P.G₀.encode d qid, (h1', h2, ext, sgn))
  | (.hashMsg, pt), (h1, h2, ext, sgn) => do
      let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d)) pt h2
      return (P.G₀.encScalar d v, (h1, h2', ext, sgn))
  | (.extract, id), (h1, h2, ext, sgn) => do
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      return (P.G₀.encode d (s • qid), (h1', h2, id :: ext, sgn))
  | (.sign, req), (h1, h2, ext, sgn) => do
      let (id, msg) := hessPairDecoder.decode req
      let (qid, h1') ← ROMSignature.oracle (P.G₀.Carrier d) id h1
      let a ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let v ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let u := a • P.G₀.generator d
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      let rWord := hessRecoverCommitWord P d mpkWord (P.G₀.encode d qid)
        (P.G₀.encode d u) (P.G₀.encScalar d v)
      let pt := encodeHashPoint id msg rWord
      return (encWordPair (P.G₀.encode d u, P.G₀.encScalar d v),
        (h1', (pt, v) :: h2, ext, (id, msg) :: sgn))

/-! ### Section 3: Finite-domain lazy random oracle equals uniform random function -/

/-- The finite set of all oracle queries reachable in an `OracleComp` over a finite digest type. -/
private def queryFinset {Query Digest α : Type} [DecidableEq Query] [Fintype Digest] :
    OracleComp (fun _ : Query => Digest) α → Finset Query
  | .pure _ => ∅
  | .liftBind q cont => insert q (Finset.univ.biUnion fun d => queryFinset (cont d))

/-- Every query made by `prog` lies inside `dom`. -/
private def QueriesIn {Query Digest α : Type} (dom : Finset Query) :
    OracleComp (fun _ : Query => Digest) α → Prop
  | .pure _ => True
  | .liftBind q cont => q ∈ dom ∧ ∀ d, QueriesIn dom (cont d)

private theorem queriesIn_mono {Query Digest α : Type} {dom₁ dom₂ : Finset Query}
    (hsub : dom₁ ⊆ dom₂) :
    ∀ {prog : OracleComp (fun _ : Query => Digest) α}, QueriesIn dom₁ prog → QueriesIn dom₂ prog
  | .pure _, _ => trivial
  | .liftBind _ _, ⟨hq, hc⟩ => ⟨hsub hq, fun d => queriesIn_mono hsub (hc d)⟩

private theorem queriesIn_queryFinset {Query Digest α : Type} [DecidableEq Query] [Fintype Digest] :
    ∀ prog : OracleComp (fun _ : Query => Digest) α, QueriesIn (queryFinset prog) prog
  | .pure _ => trivial
  | .liftBind _ cont =>
      ⟨Finset.mem_insert_self _ _, fun d =>
        queriesIn_mono
          (fun _ hx => Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ d, hx⟩))
          (queriesIn_queryFinset (cont d))⟩

/-- Deterministically execute an oracle program using a fixed function `f : Query → Digest`. -/
private def detRunOracle {Query Digest α : Type} (f : Query → Digest) :
    OracleComp (fun _ : Query => Digest) α → α
  | .pure a => a
  | .liftBind q cont => detRunOracle f (cont (f q))

private theorem detRunOracle_bind {Query Digest α β : Type} (f : Query → Digest)
    (prog : OracleComp (fun _ : Query => Digest) α)
    (cont : α → OracleComp (fun _ : Query => Digest) β) :
    detRunOracle f (prog >>= cont) = detRunOracle f (cont (detRunOracle f prog)) := by
  induction prog using OracleComp.induction with
  | pure _ => rfl
  | query_bind _ _ ih => exact ih _

private theorem detRunOracle_congr {Query Digest α : Type} {dom : Finset Query}
    {f g : Query → Digest} {prog : OracleComp (fun _ : Query => Digest) α}
    (hdom : QueriesIn dom prog) (hfg : ∀ q ∈ dom, f q = g q) :
    detRunOracle f prog = detRunOracle g prog := by
  induction prog using OracleComp.induction with
  | pure _ => rfl
  | query_bind q k ih =>
      change detRunOracle f (k (f q)) = detRunOracle g (k (g q))
      rw [hfg q hdom.1]
      exact ih (g q) (hdom.2 (g q))

private theorem uniform_update_bind {ι Digest γ : Type} [DecidableEq ι] [Fintype ι]
    [Fintype Digest] [Nonempty Digest] (i : ι) (k : (ι → Digest) → PMF γ) :
    ((PMF.uniformOfFintype Digest).bind fun d =>
      (PMF.uniformOfFintype (ι → Digest)).bind fun f => k (Function.update f i d)) =
    (PMF.uniformOfFintype (ι → Digest)).bind k := by
  conv_rhs =>
    rw [← Probability.PMF.uniformOfFintype_prod_map_fst (α := ι → Digest) (β := Digest),
      PMF.bind_map]
  have hprod :
      ((PMF.uniformOfFintype Digest).bind fun d =>
        (PMF.uniformOfFintype (ι → Digest)).bind fun f => k (Function.update f i d)) =
      (PMF.uniformOfFintype (Digest × (ι → Digest))).bind
        (fun p => k (Function.update p.2 i p.1)) := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
  rw [hprod]
  relabel_uniform (fun p : Digest × (ι → Digest) => (Function.update p.2 i p.1, p.2 i))
  rintro ⟨d₁, f₁⟩ ⟨d₂, f₂⟩ h
  have ⟨hu, hi⟩ := Prod.mk.inj h
  have hd : d₁ = d₂ := by simpa using congrFun hu i
  refine Prod.ext hd (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; exact hi
  · simpa [Function.update_of_ne hj] using congrFun hu j

private theorem map_fst_runWith_oracle_none_step {Query Digest α : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest] (dom : Finset Query)
    (q : Query) (hq : q ∈ dom) (cont : Digest → OracleComp (fun _ : Query => Digest) α)
    (hcont : ∀ d, QueriesIn dom (cont d))
    (cache : List (Query × Digest)) (default : Digest)
    (hlook : @List.lookup Query Digest instBEqOfDecidableEq q cache = none)
    (ih : ∀ d, (OracleComp.runWith (ROMSignature.oracle Digest) (cont d)
        ((q, d) :: cache)).map Prod.fst =
      (PMF.uniformOfFintype (dom → Digest)).map fun f =>
        detRunOracle (fun x => (@List.lookup Query Digest instBEqOfDecidableEq x
          ((q, d) :: cache)).getD (if hx : x ∈ dom then f ⟨x, hx⟩ else default)) (cont d)) :
    ((PMF.uniformOfFintype Digest).bind fun d =>
      (OracleComp.runWith (ROMSignature.oracle Digest) (cont d)
        ((q, d) :: cache)).map Prod.fst) =
    (PMF.uniformOfFintype (dom → Digest)).map fun f =>
      detRunOracle (fun x => (@List.lookup Query Digest instBEqOfDecidableEq x cache).getD
        (if hx : x ∈ dom then f ⟨x, hx⟩ else default)) (cont (f ⟨q, hq⟩)) := by
  have hstep :
      ((PMF.uniformOfFintype Digest).bind fun d =>
        (OracleComp.runWith (ROMSignature.oracle Digest) (cont d)
          ((q, d) :: cache)).map Prod.fst) =
      (PMF.uniformOfFintype Digest).bind fun d =>
        (PMF.uniformOfFintype (dom → Digest)).bind fun f =>
          PMF.pure (detRunOracle
            (fun x => (@List.lookup Query Digest instBEqOfDecidableEq x cache).getD
              (if hx : x ∈ dom then Function.update f ⟨q, hq⟩ d ⟨x, hx⟩ else default))
            (cont d)) := by
    refine PMF.bind_congr_on_support _ _ _ fun d _ => ?_
    rw [ih d, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun f _ => congrArg PMF.pure ?_
    refine detRunOracle_congr (hcont d) fun x hx => ?_
    by_cases hxq : x = q
    · subst hxq
      simp only [List.lookup, beq_self_eq_true, Option.getD_some,
        hlook, Option.getD_none, hx, ↓reduceDIte, Function.update_self]
    · have hne : @BEq.beq Query instBEqOfDecidableEq x q = false := decide_eq_false hxq
      have hneSub : (⟨x, hx⟩ : dom) ≠ ⟨q, hq⟩ := fun h => hxq (congrArg Subtype.val h)
      simp only [List.lookup, hne, hx, ↓reduceDIte, Function.update_of_ne hneSub]
  rw [hstep, ← PMF.bind_pure_comp]
  dsimp only [Function.comp_def]
  rw [← uniform_update_bind (⟨q, hq⟩ : dom) fun f : dom → Digest =>
    PMF.pure (detRunOracle
      (fun x => (@List.lookup Query Digest instBEqOfDecidableEq x cache).getD
        (if hx : x ∈ dom then f ⟨x, hx⟩ else default)) (cont (f ⟨q, hq⟩)))]
  refine PMF.bind_congr_on_support _ _ _ fun d _ =>
    PMF.bind_congr_on_support _ _ _ fun f _ => congrArg PMF.pure ?_
  simp only [Function.update_self]

/-- **Lazy random oracle equals uniform random function on any finite domain**: running `prog`
against the lazy memoized oracle `ROMSignature.oracle Digest` from `cache` produces the exact
same output distribution as drawing `f ← PMF.uniformOfFintype (dom → Digest)` once and running
`prog` deterministically with `cache` overriding `f`. -/
private theorem map_fst_runWith_oracle_eq_uniform_fun {Query Digest α : Type}
    [DecidableEq Query] [Fintype Digest] [Nonempty Digest] (dom : Finset Query)
    (prog : OracleComp (fun _ : Query => Digest) α) (hdom : QueriesIn dom prog)
    (cache : List (Query × Digest)) (default : Digest) :
    (OracleComp.runWith (ROMSignature.oracle Digest) prog cache).map Prod.fst =
      (PMF.uniformOfFintype (dom → Digest)).map fun f =>
        detRunOracle (fun q => (@List.lookup Query Digest instBEqOfDecidableEq q cache).getD
          (if hq : q ∈ dom then f ⟨q, hq⟩ else default))
          prog := by
  induction prog using OracleComp.induction generalizing cache with
  | pure a =>
      rw [OracleComp.runWith_pure, PMF.pure_map]
      exact (PMF.map_const (PMF.uniformOfFintype (dom → Digest)) a).symm
  | query_bind q cont ih =>
      obtain ⟨hq, hcont⟩ := hdom
      rw [PFunctor.FreeM.bind_eq_bind, OracleComp.runWith_bind, OracleComp.runWith_query,
        PMF.map_bind]
      cases hlook : @List.lookup Query Digest instBEqOfDecidableEq q cache with
      | some d =>
          have hor : ROMSignature.oracle Digest q cache = PMF.pure (d, cache) := by
            unfold ROMSignature.oracle Cslib.memoize
            simp only [hlook, PMF.monad_pure_eq_pure]
          rw [hor, PMF.pure_bind, ih d (hcont d) cache]
          refine congrArg (PMF.map · _) (funext fun f => ?_)
          change detRunOracle _ (cont d) =
            detRunOracle _ (cont ((@List.lookup Query Digest instBEqOfDecidableEq q cache).getD _))
          rw [hlook]; rfl
      | none =>
          have hor : ROMSignature.oracle Digest q cache =
              (PMF.uniformOfFintype Digest).map fun d => (d, (q, d) :: cache) := by
            unfold ROMSignature.oracle Cslib.memoize
            simp only [hlook, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
            exact (PMF.bind_pure_comp _ _).symm
          rw [hor, PMF.bind_map]
          dsimp only [Function.comp_def]
          rw [map_fst_runWith_oracle_none_step dom q hq cont hcont cache default hlook
            (fun d => ih d (hcont d) ((q, d) :: cache))]
          refine congrArg (PMF.map · _) (funext fun f => ?_)
          change detRunOracle _ (cont (f ⟨q, hq⟩)) =
            detRunOracle _ (cont ((@List.lookup Query Digest instBEqOfDecidableEq q cache).getD _))
          simp [hlook, hq]

/-! ### Section 4: Stateful `CloseTo` with invariant and Game 0 → Game 1 → Game 2 hops -/

/-- Query-bounded stateful `CloseTo` transport maintaining an invariant `inv` on the state. -/
private theorem closeTo_runWith_of_inv {ι α σ : Type} {spec : OracleSpec ι}
    {left right : (q : ι) → StateT σ PMF (spec q)} {inv : ℕ → σ → Prop} {ε : ℝ≥0∞}
    (hstep : ∀ k q s, inv (k + 1) s →
      CloseTo (left q s) (right q s) ε ∧
      (∀ res ∈ (left q s).support, inv k res.2) ∧
      (∀ res ∈ (right q s).support, inv k res.2))
    {prog : OracleComp spec α} :
    ∀ {m : ℕ}, prog.IsQueryBounded m → ∀ s, inv m s →
      CloseTo (OracleComp.runWith left prog s) (OracleComp.runWith right prog s) (m * ε) := by
  intro m hq
  induction hq with
  | pure a n =>
      intro s _
      simpa only [OracleComp.runWith_pure] using
        (CloseTo.refl (PMF.pure (a, s))).mono (by simp)
  | liftBind q cont n _ ih =>
      intro s hs
      obtain ⟨hclose, _, hr⟩ := hstep n q s hs
      have hrun : ∀ (h : (q : ι) → StateT σ PMF (spec q)),
          OracleComp.runWith h (PFunctor.FreeM.liftBind q cont) s =
            (h q s).bind fun res => OracleComp.runWith h (cont res.1) res.2 := fun h => by
        change OracleComp.runWith h (OracleComp.query q >>= cont) s = _
        rw [OracleComp.runWith_bind, OracleComp.runWith_query]
      change CloseTo (OracleComp.runWith left (PFunctor.FreeM.liftBind q cont) s)
        (OracleComp.runWith right (PFunctor.FreeM.liftBind q cont) s) _
      rw [hrun left, hrun right]
      have hbind := hclose.bind fun res hres => ih res.1 res.2 (hr res hres)
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using hbind

private theorem closeTo_hessGameOracle_ideal_sign (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) (req : List Bool)
    (h1 : List (List Bool × P.G₀.Carrier d)) (h2 : List (List Bool × ZMod (P.G₀.order d)))
    (ext : List (List Bool)) (sgn : List (List Bool × List Bool)) :
    CloseTo
      (hessGameOracle P n d (P.G₀.encScalar d s) (.sign, req) (h1, h2, ext, sgn))
      (hessIdealOracle P d s (.sign, req) (h1, h2, ext, sgn))
      (1 / 2 ^ n : ℝ≥0) := by
  dsimp only [hessGameOracle, hessIdealOracle]
  refine CloseTo.bind_right (ROMSignature.oracle (P.G₀.Carrier d)
      (hessPairDecoder.decode req).1 h1) fun ⟨qid, h1'⟩ _ => ?_
  have hsk := hessExtractWord_encode P d s qid
  have hk := (P.G₀.closeTo_uniform_sampleExp n d).symm
  let signBody (k : ZMod (P.G₀.order d)) : PMF (List Bool × HessGameState P d) := do
    let rWord := P.GT.encode d (k • P.GT.generator d)
    let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d))
      (encodeHashPoint (hessPairDecoder.decode req).1 (hessPairDecoder.decode req).2 rWord) h2
    let uWord := P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d)
    return (encWordPair (uWord, P.G₀.encScalar d v),
      (h1', h2', ext, ((hessPairDecoder.decode req).1, (hessPairDecoder.decode req).2) :: sgn))
  have hbl := hk.bind_left signBody
  rw [PMF.bind_map] at hbl
  have hcongr :
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun k : ℕ => do
        let rWord := hessCommitWord P d k
        let (v, h2') ← ROMSignature.oracle (ZMod (P.G₀.order d))
          (encodeHashPoint (hessPairDecoder.decode req).1
            (hessPairDecoder.decode req).2 rWord) h2
        return (hessSignCoreWord P d (hessExtractWord P d (P.G₀.encScalar d s)
          (P.G₀.encode d qid)) k (P.G₀.encScalar d v),
          (h1', h2', ext,
            ((hessPairDecoder.decode req).1, (hessPairDecoder.decode req).2) :: sgn))) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun k : ℕ =>
        signBody (k : ZMod (P.G₀.order d))) := by
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    simp only [signBody, hsk, hessCommitWord_eq, toParams_commit, hessSignCoreWord_encode,
      encodeSig]
  dsimp only
  change CloseTo ((ProbComp.eval (P.G₀.sampleExp n d)).bind _)
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind signBody) _
  rw [hcongr]
  exact hbl

/-- Helper: one step of `hessGameOracle` vs `hessIdealOracle` when `mskWord = encScalar s` has
statistical distance at most `1 / 2 ^ n` (zero on `hashId`, `hashMsg`, `extract`, and `1 / 2 ^ n`
on `sign`). -/
private theorem closeTo_hessGameOracle_ideal_step (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    (q : HessOracleOp × List Bool) (st : HessGameState P d) :
    CloseTo
      (hessGameOracle P n d (P.G₀.encScalar d s) q st)
      (hessIdealOracle P d s q st)
      (1 / 2 ^ n : ℝ≥0) := by
  rcases q with ⟨op, req⟩
  rcases st with ⟨h1, h2, ext, sgn⟩
  cases op with
  | hashId => exact (CloseTo.refl _).mono (by simp)
  | hashMsg => exact (CloseTo.refl _).mono (by simp)
  | extract =>
      have heq : hessGameOracle P n d (P.G₀.encScalar d s) (.extract, req) (h1, h2, ext, sgn) =
          hessIdealOracle P d s (.extract, req) (h1, h2, ext, sgn) := by
        simp only [hessGameOracle, hessIdealOracle, hessExtractWord_encode]
      exact heq ▸ (CloseTo.refl _).mono (by simp)
  | sign => exact closeTo_hessGameOracle_ideal_sign P n d s req h1 h2 ext sgn

/-- Auxiliary collision bound: for an injective function `g : α → β` and a list `L : List β`, the
probability that `g a ∈ L` under uniform `a : α` is at most `L.length / |α|`. -/
private theorem uniform_mem_list_le {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (L : List β) :
    ((PMF.uniformOfFintype α).map fun a => decide (g a ∈ L)) true ≤
      (L.length : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  induction L with
  | nil => simp
  | cons b L ih =>
      have hle :
          ((PMF.uniformOfFintype α).map fun a => decide (g a ∈ b :: L)) true ≤
          ((PMF.uniformOfFintype α).map fun a => decide (g a = b)) true +
          ((PMF.uniformOfFintype α).map fun a => decide (g a ∈ L)) true := by
        simp only [PMF.map_apply, List.mem_cons]
        rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        refine Summable.tsum_le_tsum (fun a => ?_) CompleteLattice.summable CompleteLattice.summable
        by_cases h1 : g a = b <;> by_cases h2 : g a ∈ L <;> simp [h1, h2]
      have hsingle : ((PMF.uniformOfFintype α).map fun a => decide (g a = b)) true ≤
          (1 : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
        by_cases hex : ∃ a₀, g a₀ = b
        · obtain ⟨a₀, ha₀⟩ := hex
          rw [PMF.map_apply, tsum_eq_single a₀]
          · simp [ha₀, PMF.uniformOfFintype_apply, one_div]
          · intro a ha
            have hne : g a ≠ b := fun h => ha (hg (h.trans ha₀.symm))
            simp [hne]
        · have hzero : ((PMF.uniformOfFintype α).map fun a => decide (g a = b)) true = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
            intro a
            have hne : g a ≠ b := fun h => hex ⟨a, h⟩
            simp [hne]
          rw [hzero]; simp
      calc ((PMF.uniformOfFintype α).map fun a => decide (g a ∈ b :: L)) true
          ≤ (1 : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) + (L.length : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) :=
            hle.trans (add_le_add hsingle ih)
        _ = ((b :: L).length : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
            rw [← ENNReal.add_div, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

/-- Agreement-outside-bad-event `CloseTo` helper: if `f` and `g` agree whenever `bad x = false`,
then `μ.bind f` and `μ.bind g` are `CloseTo` within `(μ.map bad) true`. -/
private theorem closeTo_bind_of_agree_outside {α β : Type} (μ : PMF α) (f g : α → PMF β)
    (bad : α → Bool) (hagree : ∀ x, bad x = false → f x = g x) :
    CloseTo (μ.bind f) (μ.bind g) ((μ.map bad) true) := by
  classical
  intro event
  have htsum : ∀ h : α → PMF β,
      (μ.bind h).toOuterMeasure event = ∑' x, μ x * (h x).toOuterMeasure event := by
    intro h
    simp only [PMF.toOuterMeasure_apply]
    have h1 : (∑' b : β, event.indicator (μ.bind h) b) =
        ∑' b, ∑' x, μ x * event.indicator (h x) b := by
      refine tsum_congr fun b => ?_
      by_cases hb : b ∈ event <;> simp [Set.indicator, hb, PMF.bind_apply]
    rw [h1, tsum_comm]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
  rw [htsum f, htsum g, PMF.map_apply,
    ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
  refine Summable.tsum_le_tsum (fun x => ?_) CompleteLattice.summable CompleteLattice.summable
  cases hb : bad x with
  | false => simp [hagree x hb]
  | true =>
      have h1 : (f x).toOuterMeasure event ≤ 1 := by
        calc (f x).toOuterMeasure event ≤ (f x).toOuterMeasure Set.univ :=
              (f x).toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by
              rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
              exact PMF.tsum_coe (f x)
      simp only [↓reduceIte]
      calc μ x * (f x).toOuterMeasure event
          ≤ μ x * 1 := mul_le_mul_of_nonneg_left h1 (by simp)
        _ = μ x := mul_one _
        _ ≤ μ x * (g x).toOuterMeasure event + μ x := le_add_self

private theorem hessSimSign_relabel (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (id msg : List Bool) (qid : P.G₀.Carrier d)
    (h1' : List (List Bool × P.G₀.Carrier d)) (h2 : List (List Bool × ZMod (P.G₀.order d)))
    (ext : List (List Bool)) (sgn : List (List Bool × List Bool)) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        let u := a • P.G₀.generator d
        let rWord := hessRecoverCommitWord P d (P.G₁.encode d (s • P.G₁.generator d))
          (P.G₀.encode d qid) (P.G₀.encode d u) (P.G₀.encScalar d v)
        PMF.pure (encWordPair (P.G₀.encode d u, P.G₀.encScalar d v),
          (h1', (encodeHashPoint id msg rWord, v) :: h2, ext, (id, msg) :: sgn))) =
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun k =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        let rWord := P.GT.encode d (k • P.GT.generator d)
        let uWord := P.G₀.encode d (v • (s • qid) + k • P.G₀.generator d)
        PMF.pure (encWordPair (uWord, P.G₀.encScalar d v),
          (h1', (encodeHashPoint id msg rWord, v) :: h2, ext, (id, msg) :: sgn))) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨qLog, hqid⟩ := (P.G₀.smul_generator_bijective d).surjective qid
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
  let hbi := Equiv.subRight (v * (s * qLog))
  have hmap : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map hbi =
      PMF.uniformOfFintype (ZMod (P.G₀.order d)) := by
    ext y
    rw [PMF.map_apply, tsum_eq_single (hbi.symm y)]
    · simp [PMF.uniformOfFintype_apply]
    · intro x hx
      have hne : hbi x ≠ y := fun h => hx (by rw [← h, hbi.symm_apply_apply])
      simp [hne.symm]
  conv_rhs => rw [← hmap, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  have ha : a = v * s * qLog + (a - v * (s * qLog)) := by ring
  have hu : a • P.G₀.generator d =
      v • (s • qid) + (a - v * (s * qLog)) • P.G₀.generator d := by
    rw [← hqid, smul_smul, smul_smul, ← add_smul, ← ha]
  have hr : hessRecoverCommitWord P d (P.G₁.encode d (s • P.G₁.generator d))
      (P.G₀.encode d qid) (P.G₀.encode d (a • P.G₀.generator d)) (P.G₀.encScalar d v) =
      P.GT.encode d ((a - v * (s * qLog)) • P.GT.generator d) := by
    rw [hessRecoverCommitWord_encode]; congr 1
    dsimp only [toParams]; rw [← hqid]; dsimp only
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
      P.pair_generator d, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  dsimp only [Function.comp_def, hbi]
  rw [Equiv.subRight_apply, hr, hu]

/-- **One-step zero-knowledge signing simulation**: replacing real ideal signing by ZK simulated
signing changes the joint reply/state distribution by at most `h2.length / q`. -/
private theorem closeTo_hessIdeal_sim_sign_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    (req : List Bool) (st : HessGameState P d) :
    CloseTo
      (hessIdealOracle P d s (.sign, req) st)
      (hessSimOracle P d s (.sign, req) st)
      ((st.2.1.length : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rcases st with ⟨h1, h2, ext, sgn⟩
  dsimp only [hessIdealOracle, hessSimOracle]
  refine CloseTo.bind_right (ROMSignature.oracle (P.G₀.Carrier d)
      (hessPairDecoder.decode req).1 h1) fun ⟨qid, h1'⟩ _ => ?_
  set id := (hessPairDecoder.decode req).1
  set msg := (hessPairDecoder.decode req).2
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [hessSimSign_relabel P d s id msg qid h1' h2 ext sgn]
  let ptOf (k : ZMod (P.G₀.order d)) : List Bool :=
    encodeHashPoint id msg (P.GT.encode d (k • P.GT.generator d))
  have hptInj : Function.Injective ptOf := fun k₁ k₂ h =>
    (P.GT.toFamily.smul_generator_bijective d).injective (P.GT.encode_injective d
      (congrArg (fun x : List Bool × List Bool × List Bool => x.2.2)
        (encodeHashPoint_injective
          (a₁ := (id, msg, P.GT.encode d (k₁ • P.GT.generator d)))
          (a₂ := (id, msg, P.GT.encode d (k₂ • P.GT.generator d))) h)))
  have hbad : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map
      fun k => decide (ptOf k ∈ h2.map Prod.fst)) true ≤
      (h2.length : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞) := by
    convert uniform_mem_list_le hptInj (h2.map Prod.fst) using 1
    · congr 2; funext k; exact Bool.eq_iff_iff.mpr (by simp)
    · rw [List.length_map, ZMod.card]
  refine (closeTo_bind_of_agree_outside (PMF.uniformOfFintype (ZMod (P.G₀.order d))) _ _
    (fun k => decide (ptOf k ∈ h2.map Prod.fst)) fun k hk => ?_).mono hbad
  have hnotMem : ptOf k ∉ h2.map Prod.fst := by simpa using hk
  have hnone : @List.lookup (List Bool) (ZMod (P.G₀.order d)) instBEqOfDecidableEq (ptOf k) h2 =
      none := by
    clear hk hbad
    induction h2 with
    | nil => rfl
    | cons p rest ih =>
        have hbeq : @BEq.beq (List Bool) instBEqOfDecidableEq (ptOf k) p.1 = false :=
          decide_eq_false fun h => hnotMem (by simp [h])
        simp only [List.lookup, hbeq, ih fun h => hnotMem (by simp [h])]
  have hor : ROMSignature.oracle (ZMod (P.G₀.order d)) (ptOf k) h2 =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun v => (v, (ptOf k, v) :: h2) := by
    unfold ROMSignature.oracle Cslib.memoize
    simp only [hnone, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    exact (PMF.bind_pure_comp _ _).symm
  dsimp only
  rw [hor, PMF.bind_map]
  rfl

/-- One-step `hessIdealOracle` vs `hessSimOracle` on any channel `q` when `h2.length ≤ B`. -/
private theorem closeTo_hessIdeal_sim_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) (B : ℕ)
    (q : HessOracleOp × List Bool) (st : HessGameState P d) (hlen : st.2.1.length ≤ B) :
    CloseTo
      (hessIdealOracle P d s q st)
      (hessSimOracle P d s q st)
      ((B : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) := by
  rcases q with ⟨op, req⟩
  cases op with
  | hashId => exact (CloseTo.refl _).mono (by simp)
  | hashMsg => exact (CloseTo.refl _).mono (by simp)
  | extract => exact (CloseTo.refl _).mono (by simp)
  | sign =>
      refine (closeTo_hessIdeal_sim_sign_step P d s req st).mono ?_
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr hlen) _

/-- Both `hessIdealOracle` and `hessSimOracle` add at most one entry to `h2` per call. -/
private theorem hessOracle_h2_length_step (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    (q : HessOracleOp × List Bool) (st : HessGameState P d) :
    (∀ res ∈ (hessIdealOracle P d s q st).support, res.2.2.1.length ≤ st.2.1.length + 1) ∧
    (∀ res ∈ (hessSimOracle P d s q st).support, res.2.2.1.length ≤ st.2.1.length + 1) := by
  have hro : ∀ (pt : List Bool) (h2 : List (List Bool × ZMod (P.G₀.order d))) res,
      res ∈ (ROMSignature.oracle (ZMod (P.G₀.order d)) pt h2).support →
        res.2.length ≤ h2.length + 1 := by
    intro pt h2 res hres
    unfold ROMSignature.oracle Cslib.memoize at hres
    dsimp only at hres
    cases h : @List.lookup (List Bool) (ZMod (P.G₀.order d)) instBEqOfDecidableEq pt h2 with
    | some v =>
        simp only [h, PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hres
        rw [hres]; dsimp only; omega
    | none =>
        simp only [h, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
        obtain ⟨_, _, rfl⟩ := hres
        simp
  rcases q with ⟨op, req⟩
  rcases st with ⟨h1, h2, ext, sgn⟩
  constructor <;> cases op <;> intro res hres
  · simp only [hessIdealOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    rcases hres with ⟨⟨qid, h1'⟩, _, rfl⟩; dsimp only; omega
  · simp only [hessIdealOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    rcases hres with ⟨r, hr, rfl⟩
    exact hro req h2 r hr
  · simp only [hessIdealOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    rcases hres with ⟨⟨qid, h1'⟩, _, rfl⟩; dsimp only; omega
  · simp only [hessIdealOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    rcases hres with ⟨⟨qid, h1'⟩, _, k, _, r, hr, rfl⟩
    exact hro _ h2 r hr
  · simp only [hessSimOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    rcases hres with ⟨⟨qid, h1'⟩, _, rfl⟩; dsimp only; omega
  · simp only [hessSimOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    rcases hres with ⟨r, hr, rfl⟩
    exact hro req h2 r hr
  · simp only [hessSimOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    rcases hres with ⟨⟨qid, h1'⟩, _, rfl⟩; dsimp only; omega
  · simp only [hessSimOracle, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    rcases hres with ⟨⟨qid, h1'⟩, _, a, _, v, _, rfl⟩
    simp

/-- **Game 1 → Game 2 (ZK signing simulation across `B` queries)**: on any `B`-query-bounded
program starting from empty `h2`, replacing `hessIdealOracle` with `hessSimOracle` changes the
joint output and state by at most `B ^ 2 / q`. -/
private theorem closeTo_runWith_hessIdeal_sim (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {α : Type}
    {prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) α} {B : ℕ}
    (hB : prog.IsQueryBounded B) :
    CloseTo
      (OracleComp.runWith (hessIdealOracle P d s) prog ([], [], [], []))
      (OracleComp.runWith (hessSimOracle P d s) prog ([], [], [], []))
      ((B * B : ℕ) / (P.G₀.order d : ℝ≥0∞)) := by
  have h := closeTo_runWith_of_inv
    (left := hessIdealOracle P d s) (right := hessSimOracle P d s)
    (inv := fun k (st : HessGameState P d) => st.2.1.length + k ≤ B)
    (ε := (B : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞))
    (fun k q st hinv => by
      have hle : st.2.1.length ≤ B := by omega
      obtain ⟨hl, hr⟩ := hessOracle_h2_length_step P d s q st
      exact ⟨closeTo_hessIdeal_sim_step P d s B q st hle,
        fun res hres => by have := hl res hres; omega,
        fun res hres => by have := hr res hres; omega⟩)
    hB ([], [], [], []) (by simp)
  simpa only [Nat.cast_mul, mul_div_assoc] using h

/-! ### Section 5: Native word-level forking pass and uniform strict oracle-PPT BLS forger -/

/-- Cached entry of the `H₂` oracle table during a native forking pass. `tag = 0` marks an entry
programmed by a simulated signing call; `tag = i + 1` marks the pass's `i`-th fresh `H₂` query. -/
private structure HessH2Entry where
  point : List Bool
  chal : List Bool
  tag : ℕ

private enc_structure encHessH2Entry : HessH2Entry where
  point : encBits, chal : encBits, tag : encUnary

/-- Mutable state of one native Hess IBS forking pass. -/
private structure HessForkState where
  h2Table : List HessH2Entry
  extracted : List (List Bool)
  signed : List (List Bool × List Bool)
  h2Count : ℕ
  used : ℕ

private enc_structure encHessForkState : HessForkState where
  h2Table : (encList encHessH2Entry),
  extracted : (encList encBits),
  signed : (encList encWordPair),
  h2Count : encUnary,
  used : encUnary

/-- Full caller bundle passed into one native Hess IBS forking pass. -/
private structure HessForkCaller (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  mpkWord : List Bool
  coins : List Bool
  simA : List ℕ
  simV : List ℕ
  h2Bank : List ℕ

private enc_structure encHessForkCaller (P : PairingGroupFamily) : HessForkCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  mpkWord : encBits,
  coins : encBits,
  simA : (encList encNat),
  simV : (encList encNat),
  h2Bank : (encList encNat)

/-- Output of one native Hess IBS forking pass: `tag = j + 1` on a winning pass naming `H₂` query
index `j`, or `tag = 0` otherwise, alongside the candidate identity and decoded signature words. -/
private structure HessPassResult where
  tag : ℕ
  idStar : List Bool
  uWord : List Bool
  vWord : List Bool

private enc_structure encHessPassResult : HessPassResult where
  tag : encUnary, idStar : encBits, uWord : encBits, vWord : encBits

/-- Polynomial upper bound on canonical `P.G₀.encode d x` lengths computed in unary from `d`. -/
private def encLim (encC encD : ℕ) (P : PairingGroupFamily) (d : P.G₀.Desc) : ℕ :=
  encC * ((P.G₀.encDesc d).length + 1) ^ encD

private theorem computableInPolyTime_encLim (encC encD : ℕ) (P : PairingGroupFamily) :
    ComputableInPolyTime (encLim encC encD P) P.G₀.encDesc encUnary := by
  unfold encLim
  have hlen : ComputableInPolyTime (fun d => (P.G₀.encDesc d).length) P.G₀.encDesc encUnary :=
    ComputableInPolyTime.encoding_length P.G₀.encDesc
  fun_prop

/-- Pure helper for the `.hashMsg` channel of one native forking pass. -/
private def hessForkHashMsgStep (P : PairingGroupFamily) (caller : HessForkCaller P)
    (pt : List Bool) (st : HessForkState) : List Bool × HessForkState :=
  match st.h2Table.find? (fun e => e.point == pt) with
  | some e => (e.chal, { st with used := st.used + 1 })
  | none =>
      match caller.h2Bank[st.h2Count]? with
      | some vNat =>
          let vWord := (vNat % P.G₀.order caller.groupParameters).bits
          (vWord, ⟨⟨pt, vWord, st.h2Count + 1⟩ :: st.h2Table, st.extracted, st.signed,
            st.h2Count + 1, st.used + 1⟩)
      | none => ([], { st with used := st.used + 1 })

/-- Pure helper for the `.sign` channel once `qidWord` has been obtained from the outer BLS
hash oracle. -/
private def hessForkSignPost (P : PairingGroupFamily) (caller : HessForkCaller P)
    (req qidWord : List Bool) (st : HessForkState) : List Bool × HessForkState :=
  let (id, msg) := hessPairDecoder.decode req
  let aNat := caller.simA.getD st.used 0
  let vNat := caller.simV.getD st.used 0
  let vWord := (vNat % P.G₀.order caller.groupParameters).bits
  let uWord := P.G₀.smul (caller.groupParameters, aNat,
    P.G₀.encode caller.groupParameters (P.G₀.generator caller.groupParameters))
  let rWord := hessRecoverCommitWord P caller.groupParameters caller.mpkWord qidWord uWord vWord
  let pt := encodeHashPoint id msg rWord
  (encWordPair (uWord, vWord),
    ⟨⟨pt, vWord, 0⟩ :: st.h2Table, st.extracted, (id, msg) :: st.signed, st.h2Count, st.used + 1⟩)

/-- One oracle step of a native Hess IBS forking pass, calling the outer BLS oracle (`Bool`:
`true` for `H_BLS`, `false` for `Sign_BLS`) with replies truncated at `encLim`. -/
private def hessForkStep (P : PairingGroupFamily) (encC encD : ℕ) (caller : HessForkCaller P)
    (request : HessOracleOp × List Bool) (st : HessForkState) :
    WordOracleComp Bool (List Bool × HessForkState) :=
  let lim := encLim encC encD P caller.groupParameters
  match request.1 with
  | .hashId =>
      (fun qidWord => (qidWord, ⟨st.h2Table, st.extracted, st.signed, st.h2Count, st.used + 1⟩)) <$>
        (List.take lim <$> ProbOracleComp.query (true, request.2))
  | .hashMsg =>
      pure (hessForkHashMsgStep P caller request.2 st)
  | .extract =>
      (fun skWord => (skWord, ⟨st.h2Table, request.2 :: st.extracted, st.signed, st.h2Count,
        st.used + 1⟩)) <$> (List.take lim <$> ProbOracleComp.query (false, request.2))
  | .sign =>
      (fun qidWord => hessForkSignPost P caller request.2 qidWord st) <$>
        (List.take lim <$> ProbOracleComp.query (true, (hessPairDecoder.decode request.2).1))

/-- Pure post-processing for `hessForkFinish` once `qidWord` has been queried for `idStar`. -/
private def hessForkFinishPost (P : DecodablePairingGroupFamily)
    (caller : HessForkCaller P.toPairingGroupFamily) (outWord qidWord : List Bool)
    (st : HessForkState) : HessPassResult :=
  let (idStar, msgStar, sigStar) := hessTripleDecoder.decode outWord
  let (uWord, vWord) := hessPairDecoder.decode sigStar
  let d := caller.groupParameters
  let rWord := hessRecoverCommitWord P.toPairingGroupFamily d caller.mpkWord qidWord uWord vWord
  let pt := encodeHashPoint idStar msgStar rWord
  let (h2Word, rawTag) :=
    match st.h2Table.find? (fun e => e.point == pt) with
    | some e => (e.chal, e.tag)
    | none =>
        match caller.h2Bank[st.h2Count]? with
        | some vNat => ((vNat % P.G₀.order d).bits, st.h2Count + 1)
        | none => ([], 0)
  let won := hessVerifyCheckWord P d sigStar h2Word &&
    !st.extracted.contains idStar && !st.signed.contains (idStar, msgStar)
  ⟨if won then rawTag else 0, idStar, uWord, vWord⟩

/-- Final check of one native forking pass: queries `H_BLS(idStar)` once and runs
`hessForkFinishPost`. -/
private def hessForkFinish (P : DecodablePairingGroupFamily) (encC encD : ℕ)
    (caller : HessForkCaller P.toPairingGroupFamily) (outWord : List Bool)
    (st : HessForkState) : WordOracleComp Bool HessPassResult :=
  let idStar := (hessTripleDecoder.decode outWord).1
  let lim := encLim encC encD P.toPairingGroupFamily caller.groupParameters
  (fun qidWord => hessForkFinishPost P caller outWord qidWord st) <$>
    (List.take lim <$> ProbOracleComp.query (true, idStar))

/-- Input word prepared for the compiled saved-coin replay machine inside `hessForkPass`. -/
private def hessForkPrepare (P : PairingGroupFamily) (c e : ℕ) (caller : HessForkCaller P) :
    List Bool × List Bool :=
  let inp := encProd encUnary encBits (caller.secParam, caller.mpkWord)
  (caller.coins.take (c * (inp.length + 1) ^ e), inp)

/-- One complete native Hess IBS forking pass calling the outer BLS oracle (`Bool`). -/
private def hessForkPass (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e encC encD : ℕ) (caller : HessForkCaller P.toPairingGroupFamily) :
    WordOracleComp Bool HessPassResult := do
  let prep := hessForkPrepare P.toPairingGroupFamily c e caller
  let (outWord, st) ← (OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (hessForkStep P.toPairingGroupFamily encC encD caller))
    (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) prep.1 prep.2)).run
    ⟨[], [], [], 0, 0⟩
  hessForkFinish P encC encD caller outWord st

/-- **Explicit uniform strict oracle-PPT BLS word forger** built from a compiled saved-coin Hess
IBS forger: samples the forger's coins, signing simulation banks, and two `H₂` answer banks, runs
one native forking pass, splices `H₂` at the named fork index, runs a second pass on the spliced
bank, and extracts a BLS signature via `hessExtractKeyWord`. -/
noncomputable def hessToBlsForger (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD encC encD : ℕ) :
    ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool) :=
  fun n mpkWord => do
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    let coins ← ProbOracleComp.sample (BitString.sampleList B)
    let simA ← ProbOracleComp.sample (OracleComp.replicate B (P.G₀.sampleExp n d))
    let simV ← ProbOracleComp.sample (OracleComp.replicate B (P.G₀.sampleExp n d))
    let h2Bank1 ← ProbOracleComp.sample (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))
    let h2Bank2 ← ProbOracleComp.sample (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))
    let res1 ← hessForkPass P machine c e encC encD ⟨n, d, mpkWord, coins, simA, simV, h2Bank1⟩
    if res1.tag = 0 then
      return ([], [])
    else
      let j := res1.tag - 1
      let h2Splice := h2Bank1.take j ++ h2Bank2.drop j
      (fun res2 => (res1.idStar, hessExtractKeyWord P.toPairingGroupFamily d
        res1.uWord res1.vWord res2.uWord res2.vWord)) <$>
        hessForkPass P machine c e encC encD ⟨n, d, mpkWord, coins, simA, simV, h2Splice⟩

/-! ### Polynomial-time and uniform strict oracle-PPT certificates for `hessToBlsForger` -/

private abbrev HessStepInput (P : PairingGroupFamily) : Type :=
  HessForkCaller P × (HessOracleOp × List Bool) × HessForkState

private abbrev encHessStepInput (P : PairingGroupFamily) : HessStepInput P ↪ List Bool :=
  encHandlerCall (encHessForkCaller P) encHessOracleOp encHessForkState

private theorem computableInPolyTime_hessForkHashMsgStep (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : HessStepInput P => hessForkHashMsgStep P x.1 x.2.1.2 x.2.2)
      (encHessStepInput P) (encProd encBits encHessForkState) := by
  let E := encHessStepInput P
  have hfind : ComputableInPolyTime
      (fun x : HessStepInput P => x.2.2.h2Table.find? (fun e => e.point == x.2.1.2))
      E (encOption encHessH2Entry) :=
    ComputableInPolyTime.findWithInput
      (show ComputableInPolyTime (fun x : HessStepInput P => x.2.2.h2Table) E
        (encList encHessH2Entry) by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
      (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
  have hbank : ComputableInPolyTime
      (fun x : HessStepInput P => x.1.h2Bank[x.2.2.h2Count]?) E (encOption encNat) :=
    ComputableInPolyTime.getElem? (encA := encNat)
      (show ComputableInPolyTime (fun x : HessStepInput P => x.1.h2Bank) E (encList encNat) by
        dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
      (show ComputableInPolyTime (fun x : HessStepInput P => x.2.2.h2Count) E encUnary by
        dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
  have hskip : ComputableInPolyTime
      (fun x : HessStepInput P => (([] : List Bool), { x.2.2 with used := x.2.2.used + 1 }))
      E (encProd encBits encHessForkState) := by
    dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop
  have hfresh : ComputableInPolyTime
      (fun p : HessStepInput P × ℕ =>
        let vWord := (p.2 % P.G₀.order p.1.1.groupParameters).bits
        (vWord, ⟨⟨p.1.2.1.2, vWord, p.1.2.2.h2Count + 1⟩ :: p.1.2.2.h2Table,
          p.1.2.2.extracted, p.1.2.2.signed, p.1.2.2.h2Count + 1, p.1.2.2.used + 1⟩))
      (encProd E encNat) (encProd encBits encHessForkState) := by
    have hord : ComputableInPolyTime
        (fun p : HessStepInput P × ℕ => P.G₀.order p.1.1.groupParameters)
        (encProd E encNat) encNat :=
      P.G₀.computableInPolyTime_order.comp
        (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
    have hmod : ComputableInPolyTime
        (fun p : HessStepInput P × ℕ => p.2 % P.G₀.order p.1.1.groupParameters)
        (encProd E encNat) encNat :=
      ComputableInPolyTime.binary_mod' (by fun_prop) hord
    have hvWord : ComputableInPolyTime
        (fun p : HessStepInput P × ℕ => (p.2 % P.G₀.order p.1.1.groupParameters).bits)
        (encProd E encNat) encBits := hmod.of_enc_eq fun _ => rfl
    dsimp only [E, encHessStepInput, encHandlerCall]
    fun_prop
  have hmiss := ComputableInPolyTime.optionElimWithInput hbank hskip
    (body := fun x vNat =>
      let vWord := (vNat % P.G₀.order x.1.groupParameters).bits
      (vWord, ⟨⟨x.2.1.2, vWord, x.2.2.h2Count + 1⟩ :: x.2.2.h2Table,
        x.2.2.extracted, x.2.2.signed, x.2.2.h2Count + 1, x.2.2.used + 1⟩)) hfresh
  have hhit : ComputableInPolyTime
      (fun p : HessStepInput P × HessH2Entry =>
        (p.2.chal, { p.1.2.2 with used := p.1.2.2.used + 1 }))
      (encProd E encHessH2Entry) (encProd encBits encHessForkState) := by
    dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop
  have hall := ComputableInPolyTime.optionElimWithInput hfind hmiss
    (body := fun x e => (e.chal, { x.2.2 with used := x.2.2.used + 1 })) hhit
  refine hall.of_enc_eq fun x => congrArg _ ?_
  unfold hessForkHashMsgStep
  cases x.2.2.h2Table.find? (fun e => e.point == x.2.1.2) with
  | some _ => rfl
  | none => cases x.1.h2Bank[x.2.2.h2Count]? <;> rfl

private theorem computableInPolyTime_hessForkSign_uv (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : HessStepInput P × List Bool =>
        (P.G₀.smul (p.1.1.groupParameters, p.1.1.simA.getD p.1.2.2.used 0,
          P.G₀.encode p.1.1.groupParameters (P.G₀.generator p.1.1.groupParameters)),
          (p.1.1.simV.getD p.1.2.2.used 0 % P.G₀.order p.1.1.groupParameters).bits))
      (encProd (encHessStepInput P) encBits) (encProd encBits encBits) := by
  let E := encProd (encHessStepInput P) encBits
  have hd : ComputableInPolyTime (fun p : HessStepInput P × List Bool => p.1.1.groupParameters)
      E P.G₀.encDesc := by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop
  have ha : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool => p.1.1.simA.getD p.1.2.2.used 0) E encNat :=
    ComputableInPolyTime.listGetDWithInput
      (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
      (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop) 0
  have hvNat : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool => p.1.1.simV.getD p.1.2.2.used 0) E encNat :=
    ComputableInPolyTime.listGetDWithInput
      (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
      (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop) 0
  have hord := P.G₀.computableInPolyTime_order.comp hd
  have hvWord : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool =>
        (p.1.1.simV.getD p.1.2.2.used 0 % P.G₀.order p.1.1.groupParameters).bits) E encBits :=
    (ComputableInPolyTime.binary_mod' hvNat hord).of_enc_eq fun _ => rfl
  have hgen := P.G₀.computableInPolyTime_generator.comp hd
  exact (P.G₀.computableInPolyTime_smul.comp (hd.prod (ha.prod hgen))).prod hvWord

private theorem computableInPolyTime_hessForkSignPost (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : HessStepInput P × List Bool => hessForkSignPost P p.1.1 p.1.2.1.2 p.2 p.1.2.2)
      (encProd (encHessStepInput P) encBits) (encProd encBits encHessForkState) := by
  let E := encProd (encHessStepInput P) encBits
  have hd : ComputableInPolyTime (fun p : HessStepInput P × List Bool => p.1.1.groupParameters)
      E P.G₀.encDesc := by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop
  have huv := computableInPolyTime_hessForkSign_uv P
  have huWord : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool =>
        P.G₀.smul (p.1.1.groupParameters, p.1.1.simA.getD p.1.2.2.used 0,
          P.G₀.encode p.1.1.groupParameters (P.G₀.generator p.1.1.groupParameters))) E encBits :=
    (ComputableInPolyTime.fst (enc₁ := encBits) (enc₂ := encBits)).comp huv
  have hvWord : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool =>
        (p.1.1.simV.getD p.1.2.2.used 0 % P.G₀.order p.1.1.groupParameters).bits) E encBits :=
    (ComputableInPolyTime.snd (enc₁ := encBits) (enc₂ := encBits)).comp huv
  have hdec := hessPairDecoder.computableInPolyTime.comp
    (show ComputableInPolyTime (fun p : HessStepInput P × List Bool => p.1.2.1.2) E encBits by
      dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
  have hmpk : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool => p.1.1.mpkWord) E encBits := by
    dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop
  have hqid : ComputableInPolyTime (fun p : HessStepInput P × List Bool => p.2) E encBits := by
    fun_prop
  have hrWord := (computableInPolyTime_hessRecoverCommitWord P).comp
    (hd.prod (hmpk.prod (hqid.prod huv)))
  have hid : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool => (hessPairDecoder.decode p.1.2.1.2).1) E encBits := by
    fun_prop
  have hmsg : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool => (hessPairDecoder.decode p.1.2.1.2).2) E encBits := by
    fun_prop
  have hpt : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool =>
        encodeHashPoint (hessPairDecoder.decode p.1.2.1.2).1 (hessPairDecoder.decode p.1.2.1.2).2
          (hessRecoverCommitWord P p.1.1.groupParameters p.1.1.mpkWord p.2
            (P.G₀.smul (p.1.1.groupParameters, p.1.1.simA.getD p.1.2.2.used 0,
              P.G₀.encode p.1.1.groupParameters (P.G₀.generator p.1.1.groupParameters)))
            (p.1.1.simV.getD p.1.2.2.used 0 % P.G₀.order p.1.1.groupParameters).bits)) E encBits :=
    ComputableInPolyTime.encoding_comp (hid.prod (hmsg.prod hrWord))
  have hrep : ComputableInPolyTime
      (fun p : HessStepInput P × List Bool =>
        encWordPair
          (P.G₀.smul (p.1.1.groupParameters, p.1.1.simA.getD p.1.2.2.used 0,
            P.G₀.encode p.1.1.groupParameters (P.G₀.generator p.1.1.groupParameters)),
            (p.1.1.simV.getD p.1.2.2.used 0 % P.G₀.order p.1.1.groupParameters).bits)) E encBits :=
    ComputableInPolyTime.encoding_comp huv
  unfold hessForkSignPost
  dsimp only [E, encHessStepInput, encHandlerCall] at *
  fun_prop

private theorem isOraclePPTOn_hessForkStep_branch (P : PairingGroupFamily) (encC encD : ℕ)
    (op : HessOracleOp) :
    IsOraclePPTOn (encHessStepInput P) (encProd encBits encHessForkState)
      (fun x : HessStepInput P => hessForkStep P encC encD x.1 (op, x.2.1.2) x.2.2) := by
  let E := encHessStepInput P
  have hlim : ComputableInPolyTime
      (fun x : HessStepInput P => encLim encC encD P x.1.groupParameters) E encUnary :=
    (computableInPolyTime_encLim encC encD P).comp
      (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
  cases op with
  | hashId =>
      have hpost : ComputableInPolyTime
          (fun p : HessStepInput P × List Bool =>
            (p.2, HessForkState.mk p.1.2.2.h2Table p.1.2.2.extracted p.1.2.2.signed
              p.1.2.2.h2Count (p.1.2.2.used + 1)))
          (encProd E encBits) (encProd encBits encHessForkState) := by
        dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop
      exact (IsOraclePPTOn.query_take true
        (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop) hlim).map_with hpost
  | hashMsg =>
      exact (computableInPolyTime_hessForkHashMsgStep P).isPPTOn.isOraclePPTOn (Operation := Bool)
  | extract =>
      have hpost : ComputableInPolyTime
          (fun p : HessStepInput P × List Bool =>
            (p.2, HessForkState.mk p.1.2.2.h2Table (p.1.2.1.2 :: p.1.2.2.extracted)
              p.1.2.2.signed p.1.2.2.h2Count (p.1.2.2.used + 1)))
          (encProd E encBits) (encProd encBits encHessForkState) := by
        dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop
      exact (IsOraclePPTOn.query_take false
        (by dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop) hlim).map_with hpost
  | sign =>
      have hdec := hessPairDecoder.computableInPolyTime.comp
        (show ComputableInPolyTime (fun x : HessStepInput P => x.2.1.2) E encBits by
          dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop)
      have hsignId : ComputableInPolyTime
          (fun x : HessStepInput P => (hessPairDecoder.decode x.2.1.2).1) E encBits := by fun_prop
      exact (IsOraclePPTOn.query_take true hsignId hlim).map_with
        (computableInPolyTime_hessForkSignPost P)

private theorem isOraclePPTOn_hessForkStep (P : PairingGroupFamily) (encC encD : ℕ) :
    IsOraclePPTOn (encHessStepInput P) (encProd encBits encHessForkState)
      (fun x : HessStepInput P => hessForkStep P encC encD x.1 x.2.1 x.2.2) := by
  let E := encHessStepInput P
  have htag : ComputableInPolyTime (fun x : HessStepInput P => x.2.1.1) E encHessOracleOp := by
    dsimp only [E, encHessStepInput, encHandlerCall]; fun_prop
  refine (IsOraclePPTOn.finite_cases
    (branch := fun op (x : HessStepInput P) => hessForkStep P encC encD x.1 (op, x.2.1.2) x.2.2)
    htag (isOraclePPTOn_hessForkStep_branch P encC encD)).congr fun x _ _ _ => ?_
  rcases x with ⟨caller, ⟨op, w⟩, st⟩
  rfl

private abbrev HessFinishInput (P : PairingGroupFamily) :=
  (HessForkCaller P × List Bool × HessForkState) × List Bool

private def encHessFinishInput (P : PairingGroupFamily) : HessFinishInput P ↪ List Bool :=
  encProd (encProd (encHessForkCaller P) (encProd encBits encHessForkState)) encBits

private def hessForkFinishPoint (P : PairingGroupFamily) (p : HessFinishInput P) : List Bool :=
  let tri := hessTripleDecoder.decode p.1.2.1
  let uv := hessPairDecoder.decode tri.2.2
  encodeHashPoint tri.1 tri.2.1
    (hessRecoverCommitWord P p.1.1.groupParameters p.1.1.mpkWord p.2 uv.1 uv.2)

private theorem computableInPolyTime_hessForkFinishPoint (P : PairingGroupFamily) :
    ComputableInPolyTime (hessForkFinishPoint P) (encHessFinishInput P) encBits := by
  let E := encHessFinishInput P
  have hd : ComputableInPolyTime (fun p : HessFinishInput P => p.1.1.groupParameters)
      E P.G₀.encDesc := by dsimp only [E, encHessFinishInput]; fun_prop
  have htri : ComputableInPolyTime
      (fun p : HessFinishInput P => hessTripleDecoder.decode p.1.2.1) E encWordTriple :=
    hessTripleDecoder.computableInPolyTime.comp (by dsimp only [E, encHessFinishInput]; fun_prop)
  have hsig : ComputableInPolyTime
      (fun p : HessFinishInput P => (hessTripleDecoder.decode p.1.2.1).2.2) E encBits := by
    dsimp only [encWordTriple, encWordPair] at htri; fun_prop
  have huv := hessPairDecoder.computableInPolyTime.comp hsig
  have hrec := (computableInPolyTime_hessRecoverCommitWord P).comp
    (hd.prod ((by dsimp only [E, encHessFinishInput]; fun_prop :
      ComputableInPolyTime (fun p : HessFinishInput P => p.1.1.mpkWord) E encBits).prod
      ((by dsimp only [E, encHessFinishInput]; fun_prop :
        ComputableInPolyTime (fun p : HessFinishInput P => p.2) E encBits).prod huv)))
  have hid : ComputableInPolyTime
      (fun p : HessFinishInput P => (hessTripleDecoder.decode p.1.2.1).1) E encBits := by
    dsimp only [encWordTriple, encWordPair] at htri; fun_prop
  have hmsg : ComputableInPolyTime
      (fun p : HessFinishInput P => (hessTripleDecoder.decode p.1.2.1).2.1) E encBits := by
    dsimp only [encWordTriple, encWordPair] at htri; fun_prop
  exact ComputableInPolyTime.encoding_comp (hid.prod (hmsg.prod hrec))

private def hessForkFinishChalTag (P : PairingGroupFamily) (p : HessFinishInput P) :
    List Bool × ℕ :=
  (p.1.2.2.h2Table.find? (fun e => e.point == hessForkFinishPoint P p)).elim
    ((p.1.1.h2Bank[p.1.2.2.h2Count]?).elim ([], 0)
      fun vNat => ((vNat % P.G₀.order p.1.1.groupParameters).bits, p.1.2.2.h2Count + 1))
    fun e => (e.chal, e.tag)

private theorem computableInPolyTime_hessForkFinishChalTag (P : PairingGroupFamily) :
    ComputableInPolyTime (hessForkFinishChalTag P) (encHessFinishInput P)
      (encProd encBits encUnary) := by
  let E := encHessFinishInput P
  have hd : ComputableInPolyTime (fun p : HessFinishInput P => p.1.1.groupParameters)
      E P.G₀.encDesc := by dsimp only [E, encHessFinishInput]; fun_prop
  have hpt := computableInPolyTime_hessForkFinishPoint P
  have hfindTest : ComputableInPolyTime
      (fun q : HessFinishInput P × HessH2Entry => q.2.point == hessForkFinishPoint P q.1)
      (encProd E encHessH2Entry) encBool := by
    have hpt1 := hpt.comp (ComputableInPolyTime.fst (enc₁ := E) (enc₂ := encHessH2Entry))
    fun_prop
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun x y => y.point == hessForkFinishPoint P x)
    (show ComputableInPolyTime (fun p : HessFinishInput P => p.1.2.2.h2Table) E
      (encList encHessH2Entry) by dsimp only [E, encHessFinishInput]; fun_prop)
    hfindTest
  have hbank := ComputableInPolyTime.getElem? (encA := encNat)
    (show ComputableInPolyTime (fun p : HessFinishInput P => p.1.1.h2Bank) E
      (encList encNat) by dsimp only [E, encHessFinishInput]; fun_prop)
    (show ComputableInPolyTime (fun p : HessFinishInput P => p.1.2.2.h2Count) E
      encUnary by dsimp only [E, encHessFinishInput]; fun_prop)
  have hord : ComputableInPolyTime
      (fun q : HessFinishInput P × ℕ => P.G₀.order q.1.1.1.groupParameters)
      (encProd E encNat) encNat := P.G₀.computableInPolyTime_order.comp (hd.comp (by fun_prop))
  have hmod : ComputableInPolyTime
      (fun q : HessFinishInput P × ℕ => (q.2 % P.G₀.order q.1.1.1.groupParameters).bits)
      (encProd E encNat) encBits :=
    (ComputableInPolyTime.binary_mod' (by fun_prop) hord).of_enc_eq fun _ => rfl
  have hmiss := ComputableInPolyTime.optionElimWithInput hbank
    (ComputableInPolyTime.const (([], 0) : List Bool × ℕ))
    (body := fun p vNat => ((vNat % P.G₀.order p.1.1.groupParameters).bits, p.1.2.2.h2Count + 1))
    (show ComputableInPolyTime (fun q : HessFinishInput P × ℕ =>
      ((q.2 % P.G₀.order q.1.1.1.groupParameters).bits, q.1.1.2.2.h2Count + 1))
      (encProd E encNat) (encProd encBits encUnary) by
        dsimp only [E, encHessFinishInput] at *; fun_prop)
  exact ComputableInPolyTime.optionElimWithInput hfind hmiss (body := fun _ e => (e.chal, e.tag))
    (show ComputableInPolyTime (fun q : HessFinishInput P × HessH2Entry => (q.2.chal, q.2.tag))
      (encProd E encHessH2Entry) (encProd encBits encUnary) by fun_prop)

private theorem hessForkFinishPost_eq_chalTag (P : DecodablePairingGroupFamily)
    (p : HessFinishInput P.toPairingGroupFamily) :
    hessForkFinishPost P p.1.1 p.1.2.1 p.2 p.1.2.2 =
      let ct := hessForkFinishChalTag P.toPairingGroupFamily p
      let tri := hessTripleDecoder.decode p.1.2.1
      let uv := hessPairDecoder.decode tri.2.2
      let won := hessVerifyCheckWord P p.1.1.groupParameters tri.2.2 ct.1 &&
        !p.1.2.2.extracted.any (fun y => y == tri.1) &&
        !p.1.2.2.signed.any (fun y => y == (tri.1, tri.2.1))
      ⟨if won then ct.2 else 0, tri.1, uv.1, uv.2⟩ := by
  have hc1 : p.1.2.2.extracted.contains (hessTripleDecoder.decode p.1.2.1).1 =
      p.1.2.2.extracted.any (fun y => y == (hessTripleDecoder.decode p.1.2.1).1) := by
    rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
  have hc2 : p.1.2.2.signed.contains
      ((hessTripleDecoder.decode p.1.2.1).1, (hessTripleDecoder.decode p.1.2.1).2.1) =
      p.1.2.2.signed.any (fun y => y == ((hessTripleDecoder.decode p.1.2.1).1,
        (hessTripleDecoder.decode p.1.2.1).2.1)) := by
    rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
  set ct0 := match p.1.2.2.h2Table.find?
      (fun e => e.point == hessForkFinishPoint P.toPairingGroupFamily p) with
    | some e => (e.chal, e.tag)
    | none => match p.1.1.h2Bank[p.1.2.2.h2Count]? with
      | some vNat => ((vNat % P.G₀.order p.1.1.groupParameters).bits, p.1.2.2.h2Count + 1)
      | none => ([], 0)
  have hctEq : ct0 = hessForkFinishChalTag P.toPairingGroupFamily p := by
    dsimp only [ct0, hessForkFinishChalTag]
    cases p.1.2.2.h2Table.find? _ with
    | some _ => rfl
    | none => cases p.1.1.h2Bank[p.1.2.2.h2Count]? <;> rfl
  change HessPassResult.mk (if (hessVerifyCheckWord P p.1.1.groupParameters
      (hessTripleDecoder.decode p.1.2.1).2.2 ct0.1 &&
      !p.1.2.2.extracted.contains (hessTripleDecoder.decode p.1.2.1).1 &&
      !p.1.2.2.signed.contains
        ((hessTripleDecoder.decode p.1.2.1).1, (hessTripleDecoder.decode p.1.2.1).2.1)) = true
    then ct0.2 else 0) _ _ _ = _
  rw [hc1, hc2, hctEq]

private theorem computableInPolyTime_hessForkFinishPost (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : HessFinishInput P.toPairingGroupFamily =>
        hessForkFinishPost P p.1.1 p.1.2.1 p.2 p.1.2.2)
      (encHessFinishInput P.toPairingGroupFamily) encHessPassResult := by
  let E := encHessFinishInput P.toPairingGroupFamily
  have hd : ComputableInPolyTime
      (fun p : HessFinishInput P.toPairingGroupFamily => p.1.1.groupParameters)
      E P.G₀.encDesc := by dsimp only [E, encHessFinishInput]; fun_prop
  have htri := hessTripleDecoder.computableInPolyTime.comp
    (show ComputableInPolyTime (fun p : HessFinishInput P.toPairingGroupFamily => p.1.2.1)
      E encBits by dsimp only [E, encHessFinishInput]; fun_prop)
  have hid : ComputableInPolyTime
      (fun p : HessFinishInput P.toPairingGroupFamily => (hessTripleDecoder.decode p.1.2.1).1)
      E encBits := by dsimp only [encWordTriple, encWordPair] at htri; fun_prop
  have hmsg : ComputableInPolyTime
      (fun p : HessFinishInput P.toPairingGroupFamily => (hessTripleDecoder.decode p.1.2.1).2.1)
      E encBits := by dsimp only [encWordTriple, encWordPair] at htri; fun_prop
  have hsig : ComputableInPolyTime
      (fun p : HessFinishInput P.toPairingGroupFamily => (hessTripleDecoder.decode p.1.2.1).2.2)
      E encBits := by dsimp only [encWordTriple, encWordPair] at htri; fun_prop
  have huv := hessPairDecoder.computableInPolyTime.comp hsig
  have hct := computableInPolyTime_hessForkFinishChalTag P.toPairingGroupFamily
  have hver := (computableInPolyTime_hessVerifyCheckWord P).comp
    (hd.prod (hsig.prod
      ((ComputableInPolyTime.fst (enc₁ := encBits) (enc₂ := encUnary)).comp hct)))
  have hext := ComputableInPolyTime.anyWithInput
    (test := fun x y => y == (hessTripleDecoder.decode x.1.2.1).1)
    (show ComputableInPolyTime (fun p : HessFinishInput P.toPairingGroupFamily => p.1.2.2.extracted)
      E (encList encBits) by dsimp only [E, encHessFinishInput]; fun_prop) (by fun_prop)
  have hsgn := ComputableInPolyTime.anyWithInput
    (test := fun x y => y == ((hessTripleDecoder.decode x.1.2.1).1,
      (hessTripleDecoder.decode x.1.2.1).2.1))
    (show ComputableInPolyTime (fun p : HessFinishInput P.toPairingGroupFamily => p.1.2.2.signed)
      E (encList encWordPair) by dsimp only [E, encHessFinishInput]; fun_prop) (by fun_prop)
  have hwon : ComputableInPolyTime
      (fun p : HessFinishInput P.toPairingGroupFamily =>
        hessVerifyCheckWord P p.1.1.groupParameters (hessTripleDecoder.decode p.1.2.1).2.2
          (hessForkFinishChalTag P.toPairingGroupFamily p).1 &&
          !(p.1.2.2.extracted.any (fun y => y == (hessTripleDecoder.decode p.1.2.1).1)) &&
          !(p.1.2.2.signed.any (fun y => y == ((hessTripleDecoder.decode p.1.2.1).1,
            (hessTripleDecoder.decode p.1.2.1).2.1)))) E encBool := by fun_prop
  have htagOut := ComputableInPolyTime.ite hwon
    ((ComputableInPolyTime.snd (enc₁ := encBits) (enc₂ := encUnary)).comp hct)
    (ComputableInPolyTime.const 0)
  have hu := (ComputableInPolyTime.fst (enc₁ := encBits) (enc₂ := encBits)).comp huv
  have hv := (ComputableInPolyTime.snd (enc₁ := encBits) (enc₂ := encBits)).comp huv
  have hmk : ComputableInPolyTime
      (fun q : ℕ × List Bool × List Bool × List Bool => HessPassResult.mk q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBits encBits)))
      encHessPassResult := by fun_prop
  exact (hmk.comp (htagOut.prod (hid.prod (hu.prod hv)))).of_enc_eq fun p =>
    congrArg encHessPassResult (hessForkFinishPost_eq_chalTag P p)

private theorem isOraclePPTOn_hessForkFinish (P : DecodablePairingGroupFamily) (encC encD : ℕ) :
    IsOraclePPTOn
      (encProd (encHessForkCaller P.toPairingGroupFamily) (encProd encBits encHessForkState))
      encHessPassResult
      (fun p => hessForkFinish P encC encD p.1 p.2.1 p.2.2) := by
  let E0 := encProd (encHessForkCaller P.toPairingGroupFamily) (encProd encBits encHessForkState)
  have htri : ComputableInPolyTime
      (fun p : HessForkCaller P.toPairingGroupFamily × List Bool × HessForkState =>
        hessTripleDecoder.decode p.2.1) E0 encWordTriple :=
    hessTripleDecoder.computableInPolyTime.comp (by dsimp only [E0]; fun_prop)
  have hid : ComputableInPolyTime
      (fun p : HessForkCaller P.toPairingGroupFamily × List Bool × HessForkState =>
        (hessTripleDecoder.decode p.2.1).1) E0 encBits := by
    dsimp only [encWordTriple, encWordPair] at htri; fun_prop
  have hlim : ComputableInPolyTime
      (fun p : HessForkCaller P.toPairingGroupFamily × List Bool × HessForkState =>
        encLim encC encD P.toPairingGroupFamily p.1.groupParameters) E0 encUnary :=
    (computableInPolyTime_encLim encC encD P.toPairingGroupFamily).comp
      (by dsimp only [E0]; fun_prop)
  exact (IsOraclePPTOn.query_take true hid hlim).map_with
    (computableInPolyTime_hessForkFinishPost P)

/-- State invariant for `hessForkStep`: every stored challenge has length at most
`((P.G₀.order d).bits.length)` and `st.h2Count ≤ caller.h2Bank.length`. -/
private def hessForkInv (P : PairingGroupFamily) (caller : HessForkCaller P)
    (st : HessForkState) : Prop :=
  (∀ e ∈ st.h2Table, e.chal.length ≤ (P.G₀.order caller.groupParameters).bits.length) ∧
    st.h2Count ≤ caller.h2Bank.length

private theorem length_mod_bits_le (a : ℕ) {q : ℕ} (hq : 0 < q) :
    (a % q).bits.length ≤ q.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size (le_of_lt (Nat.mod_lt a hq))

private theorem polyTime_length_le {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ C D : ℕ, ∀ a, (encOut (f a)).length ≤ C * ((encIn a).length + 1) ^ D := by
  obtain ⟨C, D, h⟩ := hf.isPPTOn.length_le
  exact ⟨C, D, fun a => h a (f a) (by simp)⟩

private theorem hessForkHashMsgStep_polyBound (P : PairingGroupFamily)
    (caller : HessForkCaller P) (w : List Bool) (st : HessForkState)
    (hinv : hessForkInv P caller st) (sOrd R : ℕ)
    (hwLe : w.length ≤ (encProd (encHessForkCaller P) encBits (caller, w)).length + 1)
    (hbankLe : caller.h2Bank.length ≤
      (encProd (encHessForkCaller P) encBits (caller, w)).length + 1)
    (hordBits : (P.G₀.order caller.groupParameters).bits.length ≤ sOrd)
    (hR : 64 * ((encProd (encHessForkCaller P) encBits (caller, w)).length + 1) + 64 * sOrd + 128 ≤
      R) :
    let res := hessForkHashMsgStep P caller w st
    hessForkInv P caller res.2 ∧ res.1.length ≤ R ∧
      (encHessForkState res.2).length ≤ (encHessForkState st).length + R := by
  rcases hinv with ⟨hchal, hcnt⟩
  unfold hessForkHashMsgStep
  cases hfind : st.h2Table.find? (fun e => e.point == w) with
  | some e =>
      have heMem : e ∈ st.h2Table := List.mem_of_find?_eq_some hfind
      refine ⟨⟨hchal, hcnt⟩, (hchal e heMem).trans (hordBits.trans (by omega)), ?_⟩
      enc_len [encHessForkState_apply]
  | none =>
      cases hget : caller.h2Bank[st.h2Count]? with
      | none =>
          refine ⟨⟨hchal, hcnt⟩, by simp, ?_⟩
          enc_len [encHessForkState_apply]
      | some vNat =>
          have hlt : st.h2Count < caller.h2Bank.length := (List.getElem?_eq_some_iff.mp hget).1
          have hvLen : (vNat % P.G₀.order caller.groupParameters).bits.length ≤
              (P.G₀.order caller.groupParameters).bits.length :=
            length_mod_bits_le vNat (P.G₀.prime_order _).pos
          refine ⟨⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hvLen) (hchal e),
            by dsimp only; omega⟩, hvLen.trans (hordBits.trans (by omega)), ?_⟩
          enc_len [encHessForkState_apply, encHessH2Entry_apply]

private theorem hessForkSignPost_polyBound (P : PairingGroupFamily)
    (caller : HessForkCaller P) (w qidW : List Bool) (st : HessForkState)
    (hinv : hessForkInv P caller st) (sLim sOrd sDec sU sR R : ℕ)
    (hordBits : (P.G₀.order caller.groupParameters).bits.length ≤ sOrd)
    (huLen : (P.G₀.smul (caller.groupParameters, caller.simA.getD st.used 0,
      P.G₀.encode caller.groupParameters (P.G₀.generator caller.groupParameters))).length ≤ sU)
    (hrLen : (hessRecoverCommitWord P caller.groupParameters caller.mpkWord qidW
      (P.G₀.smul (caller.groupParameters, caller.simA.getD st.used 0,
        P.G₀.encode caller.groupParameters (P.G₀.generator caller.groupParameters)))
      (caller.simV.getD st.used 0 % P.G₀.order caller.groupParameters).bits).length ≤ sR)
    (hdecLen : (encWordPair (hessPairDecoder.decode w)).length ≤ sDec)
    (hR : 64 * sLim + 64 * sOrd + 64 * sDec + 64 * sU + 64 * sR + 128 ≤ R) :
    let res := hessForkSignPost P caller w qidW st
    hessForkInv P caller res.2 ∧ res.1.length ≤ R ∧
      (encHessForkState res.2).length ≤ (encHessForkState st).length + R := by
  rcases hinv with ⟨hchal, hcnt⟩
  have hvLen : (caller.simV.getD st.used 0 % P.G₀.order caller.groupParameters).bits.length ≤
      (P.G₀.order caller.groupParameters).bits.length :=
    length_mod_bits_le _ (P.G₀.prime_order _).pos
  set dm := hessPairDecoder.decode w
  have hidLen : dm.1.length ≤ sDec := (length_le_encProd_left encBits encBits dm).trans hdecLen
  have hmsgLen : dm.2.length ≤ sDec := (length_le_encProd_right encBits encBits dm).trans hdecLen
  refine ⟨⟨fun e he => (List.mem_cons.mp he).elim (· ▸ hvLen) (hchal e), hcnt⟩, ?_, ?_⟩
  · unfold hessForkSignPost; enc_len [encodeSig, encWordPair]
  · unfold hessForkSignPost
    change (encHessForkState ⟨⟨encodeHashPoint dm.1 dm.2 _, _, 0⟩ :: st.h2Table,
      st.extracted, (dm.1, dm.2) :: st.signed, st.h2Count, st.used + 1⟩).length ≤ _
    enc_len [encHessForkState_apply, encHessH2Entry_apply, encodeHashPoint,
      encWordTriple, encWordPair]

private theorem hessForkStep_sign_polyBound (P : PairingGroupFamily) (encC encD : ℕ)
    (caller : HessForkCaller P) (w reply : List Bool) (st : HessForkState)
    (hinv : hessForkInv P caller st)
    (sz sLim sOrd sDec sGen sU sR R : ℕ)
    (cSmul dSmul cRec dRec : ℕ)
    (hSmul : ∀ x, (P.G₀.smul x).length ≤
      cSmul * ((encProd P.G₀.encDesc (encProd encNat encBits) x).length + 1) ^ dSmul)
    (hRec : ∀ x, (hessRecoverCommitWord P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).length ≤
      cRec * ((encDescFourWords P x).length + 1) ^ dRec)
    (hdescLe : (P.G₀.encDesc caller.groupParameters).length ≤ sz)
    (hmpkLe : caller.mpkWord.length ≤ sz)
    (hsimALe : (encList encNat caller.simA).length ≤ sz)
    (hordBits : (P.G₀.order caller.groupParameters).bits.length ≤ sOrd)
    (hgenLen : (P.G₀.encode caller.groupParameters
      (P.G₀.generator caller.groupParameters)).length ≤ sGen)
    (hDec : (encWordPair (hessPairDecoder.decode w)).length ≤ sDec)
    (hsLim : encLim encC encD P caller.groupParameters = sLim)
    (hsU : cSmul * (4 * sz + 4 * sGen + 8) ^ dSmul = sU)
    (hsR : cRec * (8 * sz + 8 * sLim + 8 * sU + 8 * sOrd + 16) ^ dRec = sR)
    (hR : 64 * sLim + 64 * sOrd + 64 * sDec + 64 * sU + 64 * sR + 128 ≤ R) :
    let qidW := reply.take (encLim encC encD P caller.groupParameters)
    let res := hessForkSignPost P caller w qidW st
    hessForkInv P caller res.2 ∧ res.1.length ≤ R ∧
      (encHessForkState res.2).length ≤ (encHessForkState st).length + R := by
  intro qidW
  have hqidLen : qidW.length ≤ sLim := hsLim ▸ List.length_take_le _ _
  have hvLen : (caller.simV.getD st.used 0 % P.G₀.order caller.groupParameters).bits.length ≤
      (P.G₀.order caller.groupParameters).bits.length :=
    length_mod_bits_le _ (P.G₀.prime_order _).pos
  have haLen : (caller.simA.getD st.used 0).bits.length ≤ sz := by
    have h1 : (encNat (caller.simA.getD st.used 0)).length ≤
        (encList encNat caller.simA).length := by
      cases hget : caller.simA[st.used]? with
      | none => rw [List.getD_eq_getElem?_getD, hget]; simp [encNat_apply]
      | some a =>
          rw [List.getD_eq_getElem?_getD, hget]
          exact SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
            caller.simA a (List.mem_of_getElem? hget)
    simp only [encNat_apply] at h1; omega
  have huLen : (P.G₀.smul (caller.groupParameters, caller.simA.getD st.used 0,
      P.G₀.encode caller.groupParameters (P.G₀.generator caller.groupParameters))).length ≤ sU := by
    rw [← hsU]
    exact (hSmul (caller.groupParameters, caller.simA.getD st.used 0,
      P.G₀.encode caller.groupParameters (P.G₀.generator caller.groupParameters))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by simp only [length_encProd, encNat_apply, encBits_apply]; omega) _))
  have hrLen : (hessRecoverCommitWord P caller.groupParameters caller.mpkWord qidW
      (P.G₀.smul (caller.groupParameters, caller.simA.getD st.used 0,
        P.G₀.encode caller.groupParameters (P.G₀.generator caller.groupParameters)))
      (caller.simV.getD st.used 0 % P.G₀.order caller.groupParameters).bits).length ≤ sR := by
    rw [← hsR]
    exact (hRec (caller.groupParameters, caller.mpkWord, qidW,
      P.G₀.smul (caller.groupParameters, caller.simA.getD st.used 0,
        P.G₀.encode caller.groupParameters (P.G₀.generator caller.groupParameters)),
      (caller.simV.getD st.used 0 % P.G₀.order caller.groupParameters).bits)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by simp only [encDescFourWords, encWordPair, length_encProd, encBits_apply]; omega) _))
  exact hessForkSignPost_polyBound P caller w qidW st hinv sLim sOrd sDec sU sR R
    hordBits huLen hrLen hDec hR

private theorem polyBounded_hessForkStep_bound (P : PairingGroupFamily)
    (encC encD cOrd dOrd cDec dDec cSmul dSmul cGen dGen cRec dRec : ℕ) :
    let sz (caller : HessForkCaller P) (w : List Bool) :=
      (encProd (encHessForkCaller P) encBits (caller, w)).length + 1
    let sOrd (caller : HessForkCaller P) :=
      cOrd * ((P.G₀.encDesc caller.groupParameters).length + 1) ^ dOrd
    let sLim (caller : HessForkCaller P) := encLim encC encD P caller.groupParameters
    let sDec (w : List Bool) := cDec * (w.length + 1) ^ dDec
    let sGen (caller : HessForkCaller P) :=
      cGen * ((P.G₀.encDesc caller.groupParameters).length + 1) ^ dGen
    let sU (caller : HessForkCaller P) (w : List Bool) :=
      cSmul * (4 * sz caller w + 4 * sGen caller + 8) ^ dSmul
    let sR (caller : HessForkCaller P) (w : List Bool) :=
      cRec * (8 * sz caller w + 8 * sLim caller + 8 * sU caller w + 8 * sOrd caller + 16) ^ dRec
    PolyBounded (fun p : HessForkCaller P × List Bool =>
        (encProd (encHessForkCaller P) encBits p).length)
      (fun p => 64 * sz p.1 p.2 + 64 * sLim p.1 + 64 * sOrd p.1 + 64 * sDec p.2 +
        64 * sU p.1 p.2 + 64 * sR p.1 p.2 + 128) := by
  intro sz sOrd sLim sDec sGen sU sR
  let poly (N : ℕ) : ℕ :=
    64 * (N + 1) + 64 * (encC * (N + 1) ^ encD) + 64 * (cOrd * (N + 1) ^ dOrd) +
      64 * (cDec * (N + 1) ^ dDec) +
      64 * (cSmul * (4 * (N + 1) + 4 * (cGen * (N + 1) ^ dGen) + 8) ^ dSmul) +
      64 * (cRec * (8 * (N + 1) + 8 * (encC * (N + 1) ^ encD) +
        8 * (cSmul * (4 * (N + 1) + 4 * (cGen * (N + 1) ^ dGen) + 8) ^ dSmul) +
        8 * (cOrd * (N + 1) ^ dOrd) + 16) ^ dRec) + 128
  refine ⟨poly, by fun_prop, fun ⟨caller, w⟩ => ?_⟩
  set N := (encProd (encHessForkCaller P) encBits (caller, w)).length
  have hdesc : (P.G₀.encDesc caller.groupParameters).length ≤ N := by
    dsimp only [N]; enc_len [encHessForkCaller_apply]
  have hw : w.length ≤ N := by dsimp only [N]; enc_len
  have hlo : sOrd caller ≤ cOrd * (N + 1) ^ dOrd :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hll : sLim caller ≤ encC * (N + 1) ^ encD :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hld : sDec w ≤ cDec * (N + 1) ^ dDec :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hlg : sGen caller ≤ cGen * (N + 1) ^ dGen :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hlu : sU caller w ≤ cSmul * (4 * (N + 1) + 4 * (cGen * (N + 1) ^ dGen) + 8) ^ dSmul :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [sz]; omega) _)
  have hlr : sR caller w ≤ cRec * (8 * (N + 1) + 8 * (encC * (N + 1) ^ encD) +
      8 * (cSmul * (4 * (N + 1) + 4 * (cGen * (N + 1) ^ dGen) + 8) ^ dSmul) +
      8 * (cOrd * (N + 1) ^ dOrd) + 16) ^ dRec :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [sz]; omega) _)
  dsimp only [poly, sz]; dsimp only [N] at hlo hll hld hlu hlr; omega

private theorem exists_hessForkStep_polyBound (P : PairingGroupFamily) (encC encD : ℕ) :
    ∃ R : HessForkCaller P → List Bool → ℕ,
      PolyBounded (fun p => (encProd (encHessForkCaller P) encBits p).length)
        (fun p => R p.1 p.2) ∧
      ∀ caller req st, hessForkInv P caller st →
        ∀ res ∈ OracleComp.support (hessForkStep P encC encD caller req st),
          hessForkInv P caller res.2 ∧ res.1.length ≤ R caller req.2 ∧
          (encHessForkState res.2).length ≤ (encHessForkState st).length + R caller req.2 := by
  obtain ⟨cOrd, dOrd, hOrd⟩ := polyTime_length_le P.G₀.computableInPolyTime_order
  obtain ⟨cDec, dDec, hDec⟩ := polyTime_length_le hessPairDecoder.computableInPolyTime
  obtain ⟨cSmul, dSmul, hSmul⟩ := polyTime_length_le P.G₀.computableInPolyTime_smul
  obtain ⟨cGen, dGen, hGen⟩ := polyTime_length_le P.G₀.computableInPolyTime_generator
  obtain ⟨cRec, dRec, hRec⟩ := polyTime_length_le (computableInPolyTime_hessRecoverCommitWord P)
  let sz (caller : HessForkCaller P) (w : List Bool) :=
    (encProd (encHessForkCaller P) encBits (caller, w)).length + 1
  let sOrd (caller : HessForkCaller P) :=
    cOrd * ((P.G₀.encDesc caller.groupParameters).length + 1) ^ dOrd
  let sLim (caller : HessForkCaller P) := encLim encC encD P caller.groupParameters
  let sDec (w : List Bool) := cDec * (w.length + 1) ^ dDec
  let sGen (caller : HessForkCaller P) :=
    cGen * ((P.G₀.encDesc caller.groupParameters).length + 1) ^ dGen
  let sU (caller : HessForkCaller P) (w : List Bool) :=
    cSmul * (4 * sz caller w + 4 * sGen caller + 8) ^ dSmul
  let sR (caller : HessForkCaller P) (w : List Bool) :=
    cRec * (8 * sz caller w + 8 * sLim caller + 8 * sU caller w + 8 * sOrd caller + 16) ^ dRec
  let R (caller : HessForkCaller P) (w : List Bool) :=
    64 * sz caller w + 64 * sLim caller + 64 * sOrd caller + 64 * sDec w +
      64 * sU caller w + 64 * sR caller w + 128
  refine ⟨R, polyBounded_hessForkStep_bound P encC encD cOrd dOrd cDec dDec
    cSmul dSmul cGen dGen cRec dRec, ?_⟩
  intro caller ⟨op, w⟩ st hinv res hres
  have hdescLe : (P.G₀.encDesc caller.groupParameters).length ≤ sz caller w := by
    dsimp only [sz]; enc_len [encHessForkCaller_apply]
  have hwLe : w.length ≤ sz caller w := by dsimp only [sz]; enc_len
  have hmpkLe : caller.mpkWord.length ≤ sz caller w := by
    dsimp only [sz]; enc_len [encHessForkCaller_apply]
  have hsimALe : (encList encNat caller.simA).length ≤ sz caller w := by
    dsimp only [sz]; enc_len [encHessForkCaller_apply]
  have hbankLe : caller.h2Bank.length ≤ sz caller w :=
    (length_le_length_encList encNat caller.h2Bank).trans
      (by dsimp only [sz]; enc_len [encHessForkCaller_apply])
  have hordBits : (P.G₀.order caller.groupParameters).bits.length ≤ sOrd caller := by
    simpa only [encNat_apply] using hOrd caller.groupParameters
  cases op with
  | hashId | extract =>
      obtain ⟨_, hq, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
      exact ⟨hinv, (List.length_take_le _ _).trans (by dsimp only [R, sLim]; omega),
        by dsimp only [R]; enc_len [encHessForkState_apply]⟩
  | hashMsg =>
      have hEq := OracleComp.eq_of_mem_supportWith_pure hres
      subst hEq
      exact hessForkHashMsgStep_polyBound P caller w st hinv (sOrd caller) (R caller w)
        hwLe hbankLe hordBits (by dsimp only [R, sz]; omega)
  | sign =>
      obtain ⟨_, hq, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hq
      exact hessForkStep_sign_polyBound P encC encD caller w reply st hinv
        (sz caller w) (sLim caller) (sOrd caller) (sDec w) (sGen caller)
        (sU caller w) (sR caller w) (R caller w) cSmul dSmul cRec dRec hSmul hRec
        hdescLe hmpkLe hsimALe hordBits (hGen caller.groupParameters) (hDec w)
        rfl rfl rfl (by dsimp only [R]; omega)

private theorem isOraclePPTOn_hessForkPass (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e encC encD : ℕ)
    (hreplay : IsOraclePPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2)) :
    IsOraclePPTOn (encHessForkCaller P.toPairingGroupFamily) encHessPassResult
      (hessForkPass P machine c e encC encD) := by
  have hprep : ComputableInPolyTime (hessForkPrepare P.toPairingGroupFamily c e)
      (encHessForkCaller P.toPairingGroupFamily) (encProd encBits encBits) := by
    unfold hessForkPrepare
    have hinp : ComputableInPolyTime
        (fun caller : HessForkCaller P.toPairingGroupFamily =>
          encProd encUnary encBits (caller.secParam, caller.mpkWord))
        (encHessForkCaller P.toPairingGroupFamily) encBits :=
      ComputableInPolyTime.encoding_comp (by fun_prop)
    have hclk : ComputableInPolyTime
        (fun caller : HessForkCaller P.toPairingGroupFamily =>
          c * ((encProd encUnary encBits (caller.secParam, caller.mpkWord)).length + 1) ^ e)
        (encHessForkCaller P.toPairingGroupFamily) encUnary :=
      (by fun_prop : ComputableInPolyTime (fun m => c * (m + 1) ^ e) encUnary encUnary).comp
        (ComputableInPolyTime.length_bits.comp hinp)
    have htake : ComputableInPolyTime
        (fun caller : HessForkCaller P.toPairingGroupFamily =>
          caller.coins.take
            (c * ((encProd encUnary encBits (caller.secParam, caller.mpkWord)).length + 1) ^ e))
        (encHessForkCaller P.toPairingGroupFamily) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (by fun_prop) hclk
    exact htake.prod hinp
  obtain ⟨R, hRpoly, hRpres⟩ := exists_hessForkStep_polyBound P.toPairingGroupFamily encC encD
  have hrun := hreplay.run_interpret_preprocess_open_of_polyBounded
    (operationEncoding := encHessOracleOp) (stateEncoding := encHessForkState)
    (handler := hessForkStep P.toPairingGroupFamily encC encD)
    hprep (isOraclePPTOn_hessForkStep P.toPairingGroupFamily encC encD)
    (ComputableInPolyTime.const (⟨[], [], [], 0, 0⟩ : HessForkState))
    (hessForkInv P.toPairingGroupFamily)
    (fun _ => ⟨fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _⟩)
    hRpoly hRpres
  exact hrun.bind_with (isOraclePPTOn_hessForkFinish P encC encD)

private abbrev HessBlsPass2Input :=
  ((((((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ) × List ℕ) × List ℕ) × HessPassResult

private def encHessBlsPass2Input : HessBlsPass2Input ↪ List Bool :=
  encProd (encProd (encProd (encProd (encProd (encProd (encProd encUnary encBits) encBits)
    (encList encNat)) (encList encNat)) (encList encNat)) (encList encNat)) encHessPassResult

private theorem isOraclePPTOn_hessBlsPass2Branch (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e encC encD : ℕ)
    (hpass : IsOraclePPTOn (encHessForkCaller P.toPairingGroupFamily) encHessPassResult
      (hessForkPass P machine c e encC encD)) :
    IsOraclePPTOn encHessBlsPass2Input (encProd encBits encBits)
      (fun q : HessBlsPass2Input =>
        if q.2.tag = 0 then pure ([], [])
        else (fun res2 => (q.2.idStar, hessExtractKeyWord P.toPairingGroupFamily
          (description q.1.1.1.1.1.1.1) q.2.uWord q.2.vWord res2.uWord res2.vWord)) <$>
          hessForkPass P machine c e encC encD
            ⟨q.1.1.1.1.1.1.1, description q.1.1.1.1.1.1.1, q.1.1.1.1.1.1.2,
              q.1.1.1.1.1.2, q.1.1.1.1.2, q.1.1.1.2,
              q.1.1.2.take (q.2.tag - 1) ++ q.1.2.drop (q.2.tag - 1)⟩) := by
  let E6 := encHessBlsPass2Input
  have hcal2 : ComputableInPolyTime
      (fun q : HessBlsPass2Input =>
        let j := q.2.tag - 1
        HessForkCaller.mk q.1.1.1.1.1.1.1 (description q.1.1.1.1.1.1.1) q.1.1.1.1.1.1.2
          q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 (q.1.1.2.take j ++ q.1.2.drop j))
      E6 (encHessForkCaller P.toPairingGroupFamily) := by
    have hd6 : ComputableInPolyTime (fun q : HessBlsPass2Input => description q.1.1.1.1.1.1.1)
        E6 P.G₀.encDesc := hdesc.comp (by dsimp only [E6, encHessBlsPass2Input]; fun_prop)
    have hj : ComputableInPolyTime (fun q : HessBlsPass2Input => q.2.tag - 1) E6 encUnary := by
      dsimp only [E6, encHessBlsPass2Input]; fun_prop
    have htake := ComputableInPolyTime.listTakeWithInput
      (show ComputableInPolyTime (fun q : HessBlsPass2Input => q.1.1.2) E6 (encList encNat) by
        dsimp only [E6, encHessBlsPass2Input]; fun_prop) hj
    have hdrop := ComputableInPolyTime.listDropWithInput
      (show ComputableInPolyTime (fun q : HessBlsPass2Input => q.1.2) E6 (encList encNat) by
        dsimp only [E6, encHessBlsPass2Input]; fun_prop) hj
    have hspl := (ComputableInPolyTime.listAppend encNat).comp (htake.prod hdrop)
    dsimp only [E6, encHessBlsPass2Input]; fun_prop
  have hextract : ComputableInPolyTime
      (fun r : HessBlsPass2Input × HessPassResult =>
        (r.1.2.idStar, hessExtractKeyWord P.toPairingGroupFamily
          (description r.1.1.1.1.1.1.1.1) r.1.2.uWord r.1.2.vWord r.2.uWord r.2.vWord))
      (encProd E6 encHessPassResult) (encProd encBits encBits) := by
    have hd7 : ComputableInPolyTime
        (fun r : HessBlsPass2Input × HessPassResult => description r.1.1.1.1.1.1.1.1)
        (encProd E6 encHessPassResult) P.G₀.encDesc :=
      hdesc.comp (by dsimp only [E6, encHessBlsPass2Input]; fun_prop)
    have hu1 : ComputableInPolyTime (fun r : HessBlsPass2Input × HessPassResult => r.1.2.uWord)
        (encProd E6 encHessPassResult) encBits := by
      dsimp only [E6, encHessBlsPass2Input]; fun_prop
    have hv1 : ComputableInPolyTime (fun r : HessBlsPass2Input × HessPassResult => r.1.2.vWord)
        (encProd E6 encHessPassResult) encBits := by
      dsimp only [E6, encHessBlsPass2Input]; fun_prop
    have hu2 : ComputableInPolyTime (fun r : HessBlsPass2Input × HessPassResult => r.2.uWord)
        (encProd E6 encHessPassResult) encBits := by fun_prop
    have hv2 : ComputableInPolyTime (fun r : HessBlsPass2Input × HessPassResult => r.2.vWord)
        (encProd E6 encHessPassResult) encBits := by fun_prop
    have hsig := (computableInPolyTime_hessExtractKeyWord P.toPairingGroupFamily).comp
      (hd7.prod (hu1.prod (hv1.prod (hu2.prod hv2))))
    exact (by dsimp only [E6, encHessBlsPass2Input]; fun_prop :
      ComputableInPolyTime (fun r : HessBlsPass2Input × HessPassResult => r.1.2.idStar)
        (encProd E6 encHessPassResult) encBits).prod hsig
  exact IsOraclePPTOn.ite (by dsimp only [E6, encHessBlsPass2Input]; fun_prop)
    (ComputableInPolyTime.const (([], []) : List Bool × List Bool)).isPPTOn.isOraclePPTOn
    ((hpass.preprocess hcal2).map_with hextract)

/-- **`hessToBlsForger` is uniform strict oracle-PPT** (`IsOraclePPT (encProd encBits encBits)`):
all bank sampling, both native forking passes, splicing, and key extraction run in strict
oracle-PPT whenever `description` is computable in polynomial time. -/
theorem isOraclePPT_hessToBlsForger (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD encC encD : ℕ)
    (hreplay : IsOraclePPTOn (encProd encBits encBits) encBits
      (fun p : List Bool × List Bool =>
        machine.runCoins (fun op word => ProbOracleComp.query (op, word)) p.1 p.2)) :
    IsOraclePPT (encProd encBits encBits)
      (hessToBlsForger P description machine c e keyC keyD encC encD) := by
  let E0 := encProd encUnary encBits
  have hn0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) E0 encUnary := by fun_prop
  have hd0 := hdesc.comp hn0
  have hB0 := (computableInPolyTime_savedCoinBudget c e keyC keyD).comp hn0
  have hB1 : ComputableInPolyTime (fun p : ℕ × List Bool => savedCoinBudget c e keyC keyD p.1 + 1)
      E0 encUnary := by fun_prop
  have hcoins : IsOraclePPTOn E0 encBits (fun p : ℕ × List Bool =>
      (ProbOracleComp.sample (BitString.sampleList (savedCoinBudget c e keyC keyD p.1)) :
        WordOracleComp Bool (List Bool))) :=
    (isPPTOn_sampleList.preprocess hB0).isOraclePPTOn (Operation := Bool)
  let E1 := encProd E0 encBits
  have hsimA : IsOraclePPTOn E1 (encList encNat) (fun p : (ℕ × List Bool) × List Bool =>
      (ProbOracleComp.sample (OracleComp.replicate (savedCoinBudget c e keyC keyD p.1.1)
        (P.G₀.sampleExp p.1.1 (description p.1.1))) : WordOracleComp Bool (List ℕ))) :=
    ((P.G₀.isPPTOn_sampleExp (hn0.comp (by fun_prop)) (hd0.comp (by fun_prop))).replicate
      (hB0.comp (by fun_prop))).isOraclePPTOn (Operation := Bool)
  let E2 := encProd E1 (encList encNat)
  have hsimV : IsOraclePPTOn E2 (encList encNat) (fun p : ((ℕ × List Bool) × List Bool) × List ℕ =>
      (ProbOracleComp.sample (OracleComp.replicate (savedCoinBudget c e keyC keyD p.1.1.1)
        (P.G₀.sampleExp p.1.1.1 (description p.1.1.1))) : WordOracleComp Bool (List ℕ))) :=
    ((P.G₀.isPPTOn_sampleExp (hn0.comp (by fun_prop)) (hd0.comp (by fun_prop))).replicate
      (hB0.comp (by fun_prop))).isOraclePPTOn (Operation := Bool)
  let E3 := encProd E2 (encList encNat)
  have hh21 : IsOraclePPTOn E3 (encList encNat)
      (fun p : (((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ =>
        (ProbOracleComp.sample (OracleComp.replicate (savedCoinBudget c e keyC keyD p.1.1.1.1 + 1)
          (P.G₀.sampleExp p.1.1.1.1 (description p.1.1.1.1))) : WordOracleComp Bool (List ℕ))) :=
    ((P.G₀.isPPTOn_sampleExp (hn0.comp (by fun_prop)) (hd0.comp (by fun_prop))).replicate
      (hB1.comp (by fun_prop))).isOraclePPTOn (Operation := Bool)
  let E4 := encProd E3 (encList encNat)
  have hh22 : IsOraclePPTOn E4 (encList encNat)
      (fun p : ((((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ) × List ℕ =>
        (ProbOracleComp.sample (OracleComp.replicate
          (savedCoinBudget c e keyC keyD p.1.1.1.1.1 + 1)
          (P.G₀.sampleExp p.1.1.1.1.1 (description p.1.1.1.1.1))) :
          WordOracleComp Bool (List ℕ))) :=
    ((P.G₀.isPPTOn_sampleExp (hn0.comp (by fun_prop)) (hd0.comp (by fun_prop))).replicate
      (hB1.comp (by fun_prop))).isOraclePPTOn (Operation := Bool)
  let E5 := encProd E4 (encList encNat)
  have hpass := isOraclePPTOn_hessForkPass P machine c e encC encD hreplay
  have hcal1 : ComputableInPolyTime
      (fun p : (((((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ) × List ℕ) × List ℕ =>
        HessForkCaller.mk p.1.1.1.1.1.1 (description p.1.1.1.1.1.1) p.1.1.1.1.1.2
          p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2)
      E5 (encHessForkCaller P.toPairingGroupFamily) := by
    have hd5 : ComputableInPolyTime
        (fun p : (((((ℕ × List Bool) × List Bool) × List ℕ) × List ℕ) × List ℕ) × List ℕ =>
          description p.1.1.1.1.1.1) E5 P.G₀.encDesc :=
      hdesc.comp (by dsimp only [E5, E4, E3, E2, E1, E0]; fun_prop)
    dsimp only [E5, E4, E3, E2, E1, E0]; fun_prop
  exact hcoins.bind_with (hsimA.bind_with (hsimV.bind_with (hh21.bind_with
    (hh22.bind_with ((hpass.preprocess hcal1).bind_with
      (isOraclePPTOn_hessBlsPass2Branch P hdesc machine c e encC encD hpass))))))

/-! ### Section 6: Presampling, deterministic forking, and key extraction -/

private theorem val_mod_bits_eq_encScalar (P : PairingGroupFamily) (d : P.G₀.Desc)
    (v : ZMod (P.G₀.order d)) :
    (v.val % P.G₀.order d).bits = P.G₀.encScalar d v := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [Nat.mod_eq_of_lt (ZMod.val_lt v)]
  rfl

private theorem smul_val_generator_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (a : ZMod (P.G₀.order d)) :
    P.G₀.smul (d, a.val, P.G₀.encode d (P.G₀.generator d)) =
      P.G₀.encode d (a • P.G₀.generator d) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [P.G₀.smul_encode, ZMod.natCast_zmod_val]

/-- Peeling one coordinate `idx` from a uniform `Fin N → α` draw when the continuation does not
depend on that coordinate. -/
private theorem uniform_pi_peel {N : ℕ} {α γ : Type} [Fintype α] [Nonempty α]
    (idx : Fin N) (F : α → (Fin N → α) → PMF γ)
    (hindep : ∀ x g₁ g₂, (∀ i ≠ idx, g₁ i = g₂ i) → F x g₁ = F x g₂) :
    (PMF.uniformOfFintype (Fin N → α)).bind (fun g => F (g idx) g) =
      (PMF.uniformOfFintype α).bind fun x =>
        (PMF.uniformOfFintype (Fin N → α)).bind fun g => F x g := by
  have hstep : ∀ g : Fin N → α,
      F (g idx) g = (PMF.uniformOfFintype α).bind (fun x => F (g idx) (Function.update g idx x)) :=
    fun g => by
      have heq : (fun x => F (g idx) (Function.update g idx x)) = fun _ => F (g idx) g :=
        funext fun x => hindep _ _ _ fun i hi => Function.update_of_ne hi x g
      rw [heq, PMF.bind_const]
  simp_rw [hstep]
  have hbij : Function.Bijective (fun p : (Fin N → α) × α =>
      (Function.update p.1 idx p.2, p.1 idx)) := by
    refine Function.Involutive.bijective fun ⟨g, x⟩ => Prod.ext ?_ (by simp)
    funext i; by_cases hi : i = idx <;> simp [hi]
  have hprod := Probability.PMF.uniformOfFintype_prod (α := Fin N → α) (β := α)
  have hbind : (PMF.uniformOfFintype ((Fin N → α) × α)).bind
      (fun p => F (p.1 idx) (Function.update p.1 idx p.2)) =
      (PMF.uniformOfFintype ((Fin N → α) × α)).bind (fun p => F p.2 p.1) :=
    PMF.uniformOfFintype_bind_bijective hbij (fun _ => rfl)
  have hL : ((PMF.uniformOfFintype (Fin N → α)).bind fun g =>
      (PMF.uniformOfFintype α).bind fun x => F (g idx) (Function.update g idx x)) =
      (PMF.uniformOfFintype ((Fin N → α) × α)).bind
        (fun p => F (p.1 idx) (Function.update p.1 idx p.2)) := by
    rw [← hprod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
  have hR : ((PMF.uniformOfFintype α).bind fun x =>
      (PMF.uniformOfFintype (Fin N → α)).bind fun g => F x g) =
      (PMF.uniformOfFintype ((Fin N → α) × α)).bind (fun p => F p.2 p.1) := by
    rw [PMF.bind_comm, ← hprod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
  rw [hL, hR, hbind]

/-- Canonical `HessForkCaller` constructed from typed `ZMod q` banks. -/
private def hessSimCaller (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
    HessForkCaller P :=
  ⟨0, d, P.G₁.encode d (s • P.G₁.generator d), [],
    List.ofFn (fun i => (simA i).val),
    List.ofFn (fun i => (simV i).val),
    List.ofFn (fun i => (h2 i).val)⟩

/-- One step of the single-pass `H₁`-only program matching `hessForkStep` on typed banks. -/
private def hessPassH1Step (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (req : HessOracleOp × List Bool) (st : HessForkState) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (List Bool × HessForkState) :=
  let caller := hessSimCaller P d s simA simV h2
  match req.1 with
  | .hashId =>
      (fun qid => (P.G₀.encode d qid,
        ⟨st.h2Table, st.extracted, st.signed, st.h2Count, st.used + 1⟩)) <$>
        OracleComp.query req.2
  | .hashMsg => pure (hessForkHashMsgStep P caller req.2 st)
  | .extract =>
      (fun qid => (P.G₀.encode d (s • qid),
        ⟨st.h2Table, req.2 :: st.extracted, st.signed, st.h2Count, st.used + 1⟩)) <$>
        OracleComp.query req.2
  | .sign =>
      (fun qid => hessForkSignPost P caller req.2 (P.G₀.encode d qid) st) <$>
        OracleComp.query (hessPairDecoder.decode req.2).1

/-- Recursive `H₁`-only execution loop over a fixed-coin `OracleComp` forger. -/
private def hessPassH1Loop (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
    OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool) →
    HessForkState →
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (List Bool × HessForkState)
  | .pure out, st => pure (out, st)
  | .liftBind req k, st => do
      let (ans, st') ← hessPassH1Step P d s simA simV h2 req st
      hessPassH1Loop P d s simA simV h2 (k ans) st'

/-- Final `H₁`-only finish step returning `(HessPassResult, extracted)`. -/
private def hessPassH1Finish (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (outWord : List Bool) (st : HessForkState) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (HessPassResult × List (List Bool)) :=
  (fun qid => (hessForkFinishPost P (hessSimCaller P.toPairingGroupFamily d s simA simV h2)
    outWord (P.G₀.encode d qid) st, st.extracted)) <$>
    OracleComp.query (hessTripleDecoder.decode outWord).1

/-- Recursive `H₁`-only execution of a fixed-coin forger followed by `hessPassH1Finish`. -/
private def hessPassH1From (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
    OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool) →
    HessForkState →
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (HessPassResult × List (List Bool))
  | .pure out, st => hessPassH1Finish P d s simA simV h2 out st
  | .liftBind req k, st => do
      let (ans, st') ← hessPassH1Step P.toPairingGroupFamily d s simA simV h2 req st
      hessPassH1From P d s simA simV h2 (k ans) st'

/-- Complete single-pass `H₁`-only program from an empty `HessForkState`. -/
private def hessPassH1Prog (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) (HessPassResult × List (List Bool)) :=
  hessPassH1From P d s simA simV h2 prog ⟨[], [], [], 0, 0⟩

private theorem hessPassH1From_eq_loop_bind (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    hessPassH1From P d s simA simV h2 prog st =
      (hessPassH1Loop P.toPairingGroupFamily d s simA simV h2 prog st >>=
        fun p => hessPassH1Finish P d s simA simV h2 p.1 p.2) := by
  induction prog generalizing st with
  | pure out => simp [hessPassH1From, hessPassH1Loop]
  | liftBind req k ih =>
      simp only [hessPassH1From, hessPassH1Loop, bind_assoc]
      exact congrArg (Bind.bind _) (funext fun p => ih p.1 p.2)

private theorem hessPassH1Step_indep (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    {simA₁ simA₂ simV₁ simV₂ : Fin B → ZMod (P.G₀.order d)}
    {h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d)}
    (req : HessOracleOp × List Bool) (st : HessForkState)
    (hA : ∀ i : Fin B, st.used ≤ i.val → simA₁ i = simA₂ i)
    (hV : ∀ i : Fin B, st.used ≤ i.val → simV₁ i = simV₂ i)
    (hH : ∀ j : Fin (B + 1), st.h2Count ≤ j.val → h2₁ j = h2₂ j) :
    hessPassH1Step P d s simA₁ simV₁ h2₁ req st =
      hessPassH1Step P d s simA₂ simV₂ h2₂ req st := by
  rcases req with ⟨op, w⟩
  cases op with
  | hashId => rfl
  | extract => rfl
  | hashMsg =>
      simp only [hessPassH1Step, hessForkHashMsgStep, hessSimCaller]
      cases st.h2Table.find? (fun e => e.point == w) with
      | some _ => rfl
      | none =>
          by_cases hlt : st.h2Count < B + 1
          · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, hH ⟨st.h2Count, hlt⟩ le_rfl]
          · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte]
  | sign =>
      simp only [hessPassH1Step, hessForkSignPost, hessSimCaller, List.getD_eq_getElem?_getD]
      by_cases hlt : st.used < B
      · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
          hA ⟨st.used, hlt⟩ le_rfl, hV ⟨st.used, hlt⟩ le_rfl]
      · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte]

private theorem hessPassH1Finish_indep (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    {simA₁ simA₂ simV₁ simV₂ : Fin B → ZMod (P.G₀.order d)}
    {h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d)}
    (outWord : List Bool) (st : HessForkState)
    (hH : ∀ j : Fin (B + 1), st.h2Count ≤ j.val → h2₁ j = h2₂ j) :
    hessPassH1Finish P d s simA₁ simV₁ h2₁ outWord st =
      hessPassH1Finish P d s simA₂ simV₂ h2₂ outWord st := by
  simp only [hessPassH1Finish, hessForkFinishPost, hessSimCaller]
  by_cases hlt : st.h2Count < B + 1
  · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, hH ⟨st.h2Count, hlt⟩ le_rfl]
  · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte]

private theorem hessPassH1From_indep (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    {simA₁ simA₂ simV₁ simV₂ : Fin B → ZMod (P.G₀.order d)}
    {h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d)}
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState)
    (hA : ∀ i : Fin B, st.used ≤ i.val → simA₁ i = simA₂ i)
    (hV : ∀ i : Fin B, st.used ≤ i.val → simV₁ i = simV₂ i)
    (hH : ∀ j : Fin (B + 1), st.h2Count ≤ j.val → h2₁ j = h2₂ j) :
    hessPassH1From P d s simA₁ simV₁ h2₁ prog st =
      hessPassH1From P d s simA₂ simV₂ h2₂ prog st := by
  induction prog generalizing st with
  | pure out => exact hessPassH1Finish_indep P d s out st hH
  | liftBind req k ih =>
      simp only [hessPassH1From]
      rw [hessPassH1Step_indep P.toPairingGroupFamily d s req st hA hV hH]
      rcases req with ⟨op, w⟩
      cases op with
      | hashId =>
          simp only [hessPassH1Step, map_eq_bind_pure_comp, bind_assoc]
          exact congrArg (OracleComp.query w >>= ·) (funext fun qid =>
            ih _ _ (fun i hi => hA i (by dsimp only at hi; omega))
              (fun i hi => hV i (by dsimp only at hi; omega)) hH)
      | extract =>
          simp only [hessPassH1Step, map_eq_bind_pure_comp, bind_assoc]
          exact congrArg (OracleComp.query w >>= ·) (funext fun qid =>
            ih _ _ (fun i hi => hA i (by dsimp only at hi; omega))
              (fun i hi => hV i (by dsimp only at hi; omega)) hH)
      | sign =>
          simp only [hessPassH1Step, map_eq_bind_pure_comp, bind_assoc]
          exact congrArg (OracleComp.query (hessPairDecoder.decode w).1 >>= ·) (funext fun qid =>
            ih _ _ (fun i hi => hA i (by dsimp only [hessForkSignPost] at hi; omega))
              (fun i hi => hV i (by dsimp only [hessForkSignPost] at hi; omega))
              (fun j hj => hH j (by dsimp only [hessForkSignPost] at hj; exact hj)))
      | hashMsg =>
          simp only [hessPassH1Step, pure_bind, hessForkHashMsgStep]
          cases st.h2Table.find? (fun e => e.point == w) with
          | some _ =>
              exact ih _ _ (fun i hi => hA i (by dsimp only at hi; omega))
                (fun i hi => hV i (by dsimp only at hi; omega)) hH
          | none =>
              cases (hessSimCaller P.toPairingGroupFamily d s simA₂ simV₂ h2₂).h2Bank[st.h2Count]?
              · exact ih _ _ (fun i hi => hA i (by dsimp only at hi; omega))
                  (fun i hi => hV i (by dsimp only at hi; omega)) hH
              · exact ih _ _ (fun i hi => hA i (by dsimp only at hi; omega))
                  (fun i hi => hV i (by dsimp only at hi; omega))
                  (fun j hj => hH j (by dsimp only at hj; omega))

/-- Correspondence between the word-level `h2Table` in `HessForkState` and the typed `h2` cache in
`HessGameState`, plus tag invariants guaranteeing every valid fresh forgery receives a nonzero tag
in `{1, ..., B + 1}`. -/
private structure HessForkH2Rel (P : PairingGroupFamily) (d : P.G₀.Desc) {B : ℕ}
    (st : HessForkState) (h2Cache : List (List Bool × ZMod (P.G₀.order d))) : Prop where
  map_eq : st.h2Table.map (fun e => (e.point, e.chal)) =
    h2Cache.map (fun p => (p.1, P.G₀.encScalar d p.2))
  zero_signed : ∀ e ∈ st.h2Table,
    e.tag = 0 → ∃ id msg r, e.point = encodeHashPoint id msg r ∧ (id, msg) ∈ st.signed
  tag_le : ∀ e ∈ st.h2Table, e.tag ≤ st.h2Count
  count_le : st.h2Count ≤ B

private theorem find?_eq_lookup_of_rel {P : PairingGroupFamily} {d : P.G₀.Desc} {B : ℕ}
    {st : HessForkState} {h2Cache : List (List Bool × ZMod (P.G₀.order d))}
    (hrel : HessForkH2Rel P d (B := B) st h2Cache) (pt : List Bool) :
    (match st.h2Table.find? (fun e => e.point == pt) with
      | some e => some e.chal
      | none => none) =
    (match @List.lookup _ _ instBEqOfDecidableEq pt h2Cache with
      | some v => some (P.G₀.encScalar d v)
      | none => none) := by
  have h := hrel.map_eq
  clear hrel
  generalize st.h2Table = tbl at h ⊢
  induction tbl generalizing h2Cache with
  | nil =>
      cases h2Cache with
      | nil => rfl
      | cons _ _ => simp at h
  | cons e es ih =>
      cases h2Cache with
      | nil => simp at h
      | cons p ps =>
          simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨hp, hc⟩, htail⟩ := h
          simp only [List.find?_cons, List.lookup]
          by_cases hpt : e.point = pt
          · have h1 : (e.point == pt) = true := beq_iff_eq.mpr hpt
            have h2 : (@BEq.beq _ instBEqOfDecidableEq pt p.1) = true := by
              simp [BEq.beq, hp.symm, hpt]
            rw [h1, h2]
            exact congrArg some hc
          · have h1 : (e.point == pt) = false := beq_false_of_ne hpt
            have h2 : (@BEq.beq _ instBEqOfDecidableEq pt p.1) = false := by
              have hne : pt ≠ p.1 := fun heq => hpt (hp.trans heq.symm)
              simp [BEq.beq, hne]
            rw [h1, h2]
            exact ih htail

private theorem hessPassH1Finish_eq_simFinish_some (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (outWord : List Bool) (qid : P.G₀.Carrier d)
    (st : HessForkState) (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hrel : HessForkH2Rel P.toPairingGroupFamily d (B := B) st h2Cache)
    (e : HessH2Entry) (v : ZMod (P.G₀.order d))
    (hfind : st.h2Table.find? (fun e => e.point ==
      encodeHashPoint (hessTripleDecoder.decode outWord).1 (hessTripleDecoder.decode outWord).2.1
        (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
          (P.G₀.encode d qid) (hessPairDecoder.decode (hessTripleDecoder.decode outWord).2.2).1
          (hessPairDecoder.decode (hessTripleDecoder.decode outWord).2.2).2)) = some e)
    (hce : e.chal = P.G₀.encScalar d v) :
    ((PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
      PMF.pure (decide ((hessForkFinishPost P
        (hessSimCaller P.toPairingGroupFamily d s simA simV h2)
        outWord (P.G₀.encode d qid) st).tag ≠ 0))) =
      PMF.pure (hessVerifyCheckWord P d (hessTripleDecoder.decode outWord).2.2
        (P.G₀.encScalar d v) &&
        !st.extracted.contains (hessTripleDecoder.decode outWord).1 &&
        !st.signed.contains ((hessTripleDecoder.decode outWord).1,
          (hessTripleDecoder.decode outWord).2.1)) := by
  set tri := hessTripleDecoder.decode outWord
  set uv := hessPairDecoder.decode tri.2.2
  set rWord := hessRecoverCommitWord P.toPairingGroupFamily d
    (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid) uv.1 uv.2
  set pt := encodeHashPoint tri.1 tri.2.1 rWord
  have heMem : e ∈ st.h2Table := List.mem_of_find?_eq_some hfind
  have hpe : e.point = pt := beq_iff_eq.mp
    (List.find?_some (p := fun e : HessH2Entry => e.point == pt) hfind)
  have hpost : ∀ h2 : Fin (B + 1) → ZMod (P.G₀.order d),
      (hessForkFinishPost P (hessSimCaller P.toPairingGroupFamily d s simA simV h2)
        outWord (P.G₀.encode d qid) st).tag =
      if (hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d v) &&
          !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) = true
      then e.tag else 0 := fun h2 => by
    unfold hessForkFinishPost hessSimCaller
    change (if (hessVerifyCheckWord P d tri.2.2
        (match st.h2Table.find? (fun e : HessH2Entry => e.point == pt) with
          | some e => (e.chal, e.tag) | none => _).1 &&
        !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) = true
      then (match st.h2Table.find? (fun e : HessH2Entry => e.point == pt) with
          | some e => (e.chal, e.tag) | none => _).2 else 0) = _
    simp only [hfind, hce]
  simp only [hpost, PMF.bind_const]
  congr 1
  cases hwon : (hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d v) &&
      !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) with
  | true =>
      have hnsgn : (tri.1, tri.2.1) ∉ st.signed := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwon
        exact mt List.contains_iff_mem.mpr (by rw [hwon.2]; decide)
      have htagNe : e.tag ≠ 0 := by
        intro h0
        obtain ⟨id', msg', r', hpt', hmem'⟩ := hrel.zero_signed e heMem h0
        have hinj := Prod.mk.inj (encodeHashPoint_injective
          (a₁ := (tri.1, tri.2.1, rWord)) (a₂ := (id', msg', r')) (hpe.symm.trans hpt'))
        exact hnsgn (hinj.1 ▸ (Prod.mk.inj hinj.2).1 ▸ hmem')
      simp [htagNe]
  | false => simp

private theorem hessPassH1Finish_eq_simFinish_none (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (outWord : List Bool) (qid : P.G₀.Carrier d)
    (st : HessForkState) (hcnt : st.h2Count ≤ B)
    (hfind : st.h2Table.find? (fun e => e.point ==
      encodeHashPoint (hessTripleDecoder.decode outWord).1 (hessTripleDecoder.decode outWord).2.1
        (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
          (P.G₀.encode d qid) (hessPairDecoder.decode (hessTripleDecoder.decode outWord).2.2).1
          (hessPairDecoder.decode (hessTripleDecoder.decode outWord).2.2).2)) = none) :
    ((PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
      PMF.pure (decide ((hessForkFinishPost P
        (hessSimCaller P.toPairingGroupFamily d s simA simV h2)
        outWord (P.G₀.encode d qid) st).tag ≠ 0))) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        PMF.pure (hessVerifyCheckWord P d (hessTripleDecoder.decode outWord).2.2
          (P.G₀.encScalar d v) &&
          !st.extracted.contains (hessTripleDecoder.decode outWord).1 &&
          !st.signed.contains ((hessTripleDecoder.decode outWord).1,
            (hessTripleDecoder.decode outWord).2.1)) := by
  set tri := hessTripleDecoder.decode outWord
  set uv := hessPairDecoder.decode tri.2.2
  set pt := encodeHashPoint tri.1 tri.2.1 (hessRecoverCommitWord P.toPairingGroupFamily d
    (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid) uv.1 uv.2)
  have hlt : st.h2Count < B + 1 := Nat.lt_succ_of_le hcnt
  have hpost : ∀ h2 : Fin (B + 1) → ZMod (P.G₀.order d),
      (hessForkFinishPost P (hessSimCaller P.toPairingGroupFamily d s simA simV h2)
        outWord (P.G₀.encode d qid) st).tag =
      if (hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩)) &&
          !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) = true
      then st.h2Count + 1 else 0 := fun h2 => by
    unfold hessForkFinishPost hessSimCaller
    change (if (hessVerifyCheckWord P d tri.2.2
        (match st.h2Table.find? (fun e : HessH2Entry => e.point == pt) with
          | some e => (e.chal, e.tag)
          | none => match (List.ofFn fun i => (h2 i).val)[st.h2Count]? with
            | some vNat => ((vNat % P.G₀.order d).bits, st.h2Count + 1)
            | none => ([], 0)).1 &&
        !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) = true
      then (match st.h2Table.find? (fun e : HessH2Entry => e.point == pt) with
          | some e => (e.chal, e.tag)
          | none => match (List.ofFn fun i => (h2 i).val)[st.h2Count]? with
            | some vNat => ((vNat % P.G₀.order d).bits, st.h2Count + 1)
            | none => ([], 0)).2 else 0) = _
    rw [hfind, List.getElem?_ofFn]
    simp only [hlt, ↓reduceDIte, val_mod_bits_eq_encScalar]
  simp only [hpost]
  rw [uniform_pi_peel (⟨st.h2Count, hlt⟩ : Fin (B + 1))
    (fun v _ => PMF.pure (decide ((if (hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d v) &&
      !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) = true
      then st.h2Count + 1 else 0) ≠ 0)))
    (fun _ _ _ _ => rfl)]
  refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
  rw [PMF.bind_const]; congr 1
  cases (hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d v) &&
    !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) <;> simp

private theorem hessPassH1Finish_eq_simFinish (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B : ℕ}
    (outWord : List Bool) (h1 : List (List Bool × P.G₀.Carrier d))
    (st : HessForkState) (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hrel : HessForkH2Rel P.toPairingGroupFamily d (B := B) st h2Cache) :
    ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
          (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
            (hessPassH1Finish P d s simA simV h2 outWord st) h1).map
            fun p => decide (p.1.1.tag ≠ 0)) =
      hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
        (hessTripleDecoder.decode outWord, (h1, h2Cache, st.extracted, st.signed)) := by
  set tri := hessTripleDecoder.decode outWord
  set uv := hessPairDecoder.decode tri.2.2
  simp only [hessPassH1Finish, hessGameFinish, OracleComp.runWith_map, OracleComp.runWith_query,
    ← PMF.bind_pure_comp, Function.comp_def, Prod.map,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  have hinner : ∀ simA simV : Fin B → ZMod (P.G₀.order d),
      (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind (fun h2 =>
        (ROMSignature.oracle (P.G₀.Carrier d) tri.1 h1).bind fun qh =>
          PMF.pure (decide ((hessForkFinishPost P
            (hessSimCaller P.toPairingGroupFamily d s simA simV h2)
            outWord (P.G₀.encode d qh.1) st).tag ≠ 0))) =
      (ROMSignature.oracle (P.G₀.Carrier d) tri.1 h1).bind fun qh =>
        (ROMSignature.oracle (ZMod (P.G₀.order d))
          (encodeHashPoint tri.1 tri.2.1
            (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
              (P.G₀.encode d qh.1) uv.1 uv.2)) h2Cache).bind fun p =>
          PMF.pure (hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d p.1) &&
            !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) := by
    intro simA simV
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
    rcases qh with ⟨qid, h1'⟩
    set pt := encodeHashPoint tri.1 tri.2.1 (hessRecoverCommitWord P.toPairingGroupFamily d
      (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid) uv.1 uv.2)
    have hfl := find?_eq_lookup_of_rel hrel pt
    conv_rhs => unfold ROMSignature.oracle Cslib.memoize
    cases hfind : st.h2Table.find? (fun e => e.point == pt) with
    | some e =>
        rw [hfind] at hfl
        cases hlook : @List.lookup _ _ instBEqOfDecidableEq pt h2Cache with
        | none => rw [hlook] at hfl; cases hfl
        | some v =>
            rw [hlook] at hfl
            simpa only [PMF.monad_pure_eq_pure, PMF.pure_bind] using
              hessPassH1Finish_eq_simFinish_some P d s simA simV outWord qid st h2Cache hrel e v
                hfind (Option.some.inj hfl)
    | none =>
        rw [hfind] at hfl
        cases hlook : @List.lookup _ _ instBEqOfDecidableEq pt h2Cache with
        | some v => rw [hlook] at hfl; cases hfl
        | none =>
            simpa only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
              PMF.pure_bind] using
              hessPassH1Finish_eq_simFinish_none P d s simA simV outWord qid st hrel.count_le hfind
  conv_lhs =>
    enter [2, simA, 2, simV]
    rw [hinner simA simV]
  simp only [PMF.bind_const]; rfl

/-- Average probability distribution of `hessPassH1From` over uniform `(simA, simV, h2)` banks. -/
private noncomputable def hessPassH1Avg (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) (B : ℕ)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h1 : List (List Bool × P.G₀.Carrier d)) (st : HessForkState) : PMF Bool :=
  (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
    (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
      (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
        (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (hessPassH1From P d s simA simV h2 prog st) h1).map
          fun p => decide (p.1.1.tag ≠ 0)

private theorem hessPassH1Avg_bind_comm_outer {α : Type} (μ : PMF α)
    {B : ℕ} {q : ℕ} [NeZero q] (F : α → (Fin B → ZMod q) → (Fin B → ZMod q) →
      (Fin (B + 1) → ZMod q) → PMF Bool) :
    ((PMF.uniformOfFintype (Fin B → ZMod q)).bind fun simA =>
      (PMF.uniformOfFintype (Fin B → ZMod q)).bind fun simV =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod q)).bind fun h2 =>
          μ.bind fun a => F a simA simV h2) =
    μ.bind fun a =>
      (PMF.uniformOfFintype (Fin B → ZMod q)).bind fun simA =>
        (PMF.uniformOfFintype (Fin B → ZMod q)).bind fun simV =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod q)).bind fun h2 => F a simA simV h2 := by
  have h1 : ∀ simA simV,
      ((PMF.uniformOfFintype (Fin (B + 1) → ZMod q)).bind fun h2 =>
        μ.bind fun a => F a simA simV h2) =
      μ.bind fun a => (PMF.uniformOfFintype (Fin (B + 1) → ZMod q)).bind fun h2 =>
        F a simA simV h2 := fun _ _ => PMF.bind_comm _ _ _
  simp_rw [h1]
  have h2 : ∀ simA,
      ((PMF.uniformOfFintype (Fin B → ZMod q)).bind fun simV =>
        μ.bind fun a => (PMF.uniformOfFintype (Fin (B + 1) → ZMod q)).bind fun h2 =>
          F a simA simV h2) =
      μ.bind fun a => (PMF.uniformOfFintype (Fin B → ZMod q)).bind fun simV =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod q)).bind fun h2 => F a simA simV h2 :=
    fun _ => PMF.bind_comm _ _ _
  simp_rw [h2]
  exact PMF.bind_comm _ _ _

private theorem hessForkH2Rel_cons_fresh (P : PairingGroupFamily) (d : P.G₀.Desc) {B : ℕ}
    (st : HessForkState) (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hrel : HessForkH2Rel P d (B := B) st h2Cache) (w : List Bool) (v : ZMod (P.G₀.order d))
    (hcnt : st.h2Count + 1 ≤ B) :
    HessForkH2Rel P d (B := B)
      ⟨⟨w, P.G₀.encScalar d v, st.h2Count + 1⟩ :: st.h2Table,
        st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩
      ((w, v) :: h2Cache) := by
  refine ⟨by simp [hrel.map_eq], ?_, ?_, hcnt⟩
  · intro e he h0
    rcases List.mem_cons.mp he with rfl | he'
    · exact absurd h0 (Nat.succ_ne_zero _)
    · exact hrel.zero_signed e he' h0
  · intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact le_rfl
    · exact (hrel.tag_le e he').trans (Nat.le_succ _)

private theorem hessPassH1Avg_peel_h2 (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B : ℕ}
    (w : List Bool) (k : List Bool → OracleComp (fun _ : HessOracleOp × List Bool => List Bool)
      (List Bool))
    (h1 : List (List Bool × P.G₀.Carrier d)) (st : HessForkState) (hlt : st.h2Count < B + 1) :
    ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
          (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
            (hessPassH1From P d s simA simV h2 (k (P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩)))
              ⟨⟨w, P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩), st.h2Count + 1⟩ :: st.h2Table,
                st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩) h1).map
            fun p => decide (p.1.1.tag ≠ 0)) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        hessPassH1Avg P d s B (k (P.G₀.encScalar d v)) h1
          ⟨⟨w, P.G₀.encScalar d v, st.h2Count + 1⟩ :: st.h2Table,
            st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩ := by
  have hpeel : ∀ simA simV : Fin B → ZMod (P.G₀.order d),
      (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind (fun h2 =>
        (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (hessPassH1From P d s simA simV h2 (k (P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩)))
            ⟨⟨w, P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩), st.h2Count + 1⟩ :: st.h2Table,
              st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩) h1).map
          fun p => decide (p.1.1.tag ≠ 0)) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
          (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
            (hessPassH1From P d s simA simV h2 (k (P.G₀.encScalar d v))
              ⟨⟨w, P.G₀.encScalar d v, st.h2Count + 1⟩ :: st.h2Table,
                st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩) h1).map
            fun p => decide (p.1.1.tag ≠ 0) := fun simA simV =>
    uniform_pi_peel (⟨st.h2Count, hlt⟩ : Fin (B + 1))
      (fun v h2 => (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessPassH1From P d s simA simV h2 (k (P.G₀.encScalar d v))
          ⟨⟨w, P.G₀.encScalar d v, st.h2Count + 1⟩ :: st.h2Table,
            st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩) h1).map
        fun p => decide (p.1.1.tag ≠ 0))
      fun v g₁ g₂ hg => by
        congr 2
        exact hessPassH1From_indep P d s (k _) _ (fun _ _ => rfl) (fun _ _ => rfl)
          fun j hj => hg j fun hEq => by have hv := congrArg Fin.val hEq; dsimp only at hj hv; omega
  conv_lhs =>
    enter [2, simA, 2, simV]
    rw [hpeel simA simV]
  have hsw1 : ∀ simA : Fin B → ZMod (P.G₀.order d),
      ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
            (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
              (hessPassH1From P d s simA simV h2 (k (P.G₀.encScalar d v))
                ⟨⟨w, P.G₀.encScalar d v, st.h2Count + 1⟩ :: st.h2Table,
                  st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩) h1).map
              fun p => decide (p.1.1.tag ≠ 0)) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
            (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
              (hessPassH1From P d s simA simV h2 (k (P.G₀.encScalar d v))
                ⟨⟨w, P.G₀.encScalar d v, st.h2Count + 1⟩ :: st.h2Table,
                  st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩) h1).map
              fun p => decide (p.1.1.tag ≠ 0) := fun _ => PMF.bind_comm _ _ _
  simp_rw [hsw1]
  exact PMF.bind_comm _ _ _

private theorem hessPassH1From_eq_simGame_hashMsg (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (w : List Bool) (k : List Bool → OracleComp (fun _ : HessOracleOp × List Bool => List Bool)
      (List Bool))
    (h1 : List (List Bool × P.G₀.Carrier d)) (st : HessForkState)
    (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hused : st.used + (rem + 1) ≤ B) (hcnt : st.h2Count + (rem + 1) ≤ B)
    (hrel : HessForkH2Rel P.toPairingGroupFamily d (B := B) st h2Cache)
    (ih : ∀ (a : List Bool) (h1' : List (List Bool × P.G₀.Carrier d)) (st' : HessForkState)
      (h2' : List (List Bool × ZMod (P.G₀.order d))),
      st'.used + rem ≤ B → st'.h2Count + rem ≤ B →
      HessForkH2Rel P.toPairingGroupFamily d (B := B) st' h2' →
      hessPassH1Avg P d s B (k a) h1' st' =
        (OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) (k a)
          (h1', h2', st'.extracted, st'.signed)).bind fun p =>
          hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
            (hessTripleDecoder.decode p.1, p.2)) :
    hessPassH1Avg P d s B (PFunctor.FreeM.liftBind (.hashMsg, w) k) h1 st =
      ((hessSimOracle P.toPairingGroupFamily d s (.hashMsg, w)
          (h1, h2Cache, st.extracted, st.signed)).bind fun res =>
        OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) (k res.1) res.2).bind
        fun p => hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
          (hessTripleDecoder.decode p.1, p.2) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hfl := find?_eq_lookup_of_rel hrel w
  simp only [hessPassH1Avg, hessPassH1From, hessPassH1Step, hessForkHashMsgStep,
    hessSimCaller, hessSimOracle, pure_bind, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  conv_rhs => unfold ROMSignature.oracle Cslib.memoize
  cases hfind : st.h2Table.find? (fun e => e.point == w) with
  | some e =>
      rw [hfind] at hfl
      cases hlook : @List.lookup _ _ instBEqOfDecidableEq w h2Cache with
      | none => rw [hlook] at hfl; cases hfl
      | some v =>
          rw [hlook] at hfl
          have hce : e.chal = P.G₀.encScalar d v := Option.some.inj hfl
          simp only [hce, PMF.monad_pure_eq_pure, PMF.pure_bind]
          exact ih (P.G₀.encScalar d v) h1 _ h2Cache (by dsimp only; omega) (by dsimp only; omega)
            ⟨hrel.map_eq, hrel.zero_signed, hrel.tag_le, hrel.count_le⟩
  | none =>
      rw [hfind] at hfl
      cases hlook : @List.lookup _ _ instBEqOfDecidableEq w h2Cache with
      | some v => rw [hlook] at hfl; cases hfl
      | none =>
          have hlt : st.h2Count < B + 1 := by omega
          simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, val_mod_bits_eq_encScalar,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
          rw [hessPassH1Avg_peel_h2 P d s w k h1 st hlt]
          refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
          exact ih (P.G₀.encScalar d v) h1 _ _ (by dsimp only; omega) (by dsimp only; omega)
            (hessForkH2Rel_cons_fresh P.toPairingGroupFamily d st h2Cache hrel w v (by omega))

private theorem hessForkH2Rel_cons_sign (P : PairingGroupFamily) (d : P.G₀.Desc) {B : ℕ}
    (st : HessForkState) (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hrel : HessForkH2Rel P d (B := B) st h2Cache)
    (id msg rWord : List Bool) (v : ZMod (P.G₀.order d)) :
    HessForkH2Rel P d (B := B)
      ⟨⟨encodeHashPoint id msg rWord, P.G₀.encScalar d v, 0⟩ :: st.h2Table,
        st.extracted, (id, msg) :: st.signed, st.h2Count, st.used + 1⟩
      ((encodeHashPoint id msg rWord, v) :: h2Cache) := by
  refine ⟨by simp [hrel.map_eq], ?_, ?_, hrel.count_le⟩
  · intro e he h0
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨id, msg, rWord, rfl, List.mem_cons_self⟩
    · obtain ⟨id', msg', r', hpt', hmem'⟩ := hrel.zero_signed e he' h0
      exact ⟨id', msg', r', hpt', List.mem_cons_of_mem _ hmem'⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact Nat.zero_le _
    · exact hrel.tag_le e he'

private theorem hessPassH1Avg_peel_simAV (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B : ℕ}
    (dm : List Bool × List Bool)
    (k : List Bool → OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (qid : P.G₀.Carrier d) (h1' : List (List Bool × P.G₀.Carrier d)) (st : HessForkState)
    (hlt : st.used < B) :
    let nextSt (a v : ZMod (P.G₀.order d)) : HessForkState :=
      let uW := P.G₀.encode d (a • P.G₀.generator d)
      let vW := P.G₀.encScalar d v
      let rW := hessRecoverCommitWord P.toPairingGroupFamily d
        (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d qid) uW vW
      ⟨⟨encodeHashPoint dm.1 dm.2 rW, vW, 0⟩ :: st.h2Table,
        st.extracted, (dm.1, dm.2) :: st.signed, st.h2Count, st.used + 1⟩
    ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
          (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
            (hessPassH1From P d s simA simV h2
              (k (encWordPair (P.G₀.encode d (simA ⟨st.used, hlt⟩ • P.G₀.generator d),
                P.G₀.encScalar d (simV ⟨st.used, hlt⟩))))
              (nextSt (simA ⟨st.used, hlt⟩) (simV ⟨st.used, hlt⟩))) h1').map
            fun p => decide (p.1.1.tag ≠ 0)) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
          hessPassH1Avg P d s B
            (k (encWordPair (P.G₀.encode d (a • P.G₀.generator d), P.G₀.encScalar d v)))
            h1' (nextSt a v) := by
  intro nextSt
  let stepF (a v : ZMod (P.G₀.order d))
      (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
      PMF Bool :=
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1From P d s simA simV h2
        (k (encWordPair (P.G₀.encode d (a • P.G₀.generator d), P.G₀.encScalar d v)))
        (nextSt a v)) h1').map fun p => decide (p.1.1.tag ≠ 0)
  have hpeelV : ∀ simA : Fin B → ZMod (P.G₀.order d),
      ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
          stepF (simA ⟨st.used, hlt⟩) (simV ⟨st.used, hlt⟩) simA simV h2) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
            stepF (simA ⟨st.used, hlt⟩) v simA simV h2 := fun simA =>
    uniform_pi_peel (⟨st.used, hlt⟩ : Fin B)
      (fun v simV => (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
        stepF (simA ⟨st.used, hlt⟩) v simA simV h2)
      fun v g₁ g₂ hg => PMF.bind_congr_on_support _ _ _ fun h2 _ => by
        dsimp only [stepF]; congr 2
        exact hessPassH1From_indep P d s (k _) _ (fun _ _ => rfl)
          (fun i hi => hg i fun hEq => by
            have hv := congrArg Fin.val hEq; dsimp only [nextSt] at hi hv; omega)
          (fun _ _ => rfl)
  change ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
    (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
      (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
        stepF (simA ⟨st.used, hlt⟩) (simV ⟨st.used, hlt⟩) simA simV h2) = _
  conv_lhs =>
    enter [2, simA]
    rw [hpeelV simA]
  rw [uniform_pi_peel (⟨st.used, hlt⟩ : Fin B)
    (fun a simA => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v =>
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
          stepF a v simA simV h2)
    fun a g₁ g₂ hg => PMF.bind_congr_on_support _ _ _ fun v _ =>
      PMF.bind_congr_on_support _ _ _ fun simV _ =>
        PMF.bind_congr_on_support _ _ _ fun h2 _ => by
          dsimp only [stepF]; congr 2
          exact hessPassH1From_indep P d s (k _) _
            (fun i hi => hg i fun hEq => by
              have hv := congrArg Fin.val hEq; dsimp only [nextSt] at hi hv; omega)
            (fun _ _ => rfl) (fun _ _ => rfl)]
  refine PMF.bind_congr_on_support _ _ _ fun a _ => PMF.bind_comm _ _ _

private theorem hessPassH1From_eq_simGame_sign (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (w : List Bool) (k : List Bool → OracleComp (fun _ : HessOracleOp × List Bool => List Bool)
      (List Bool))
    (h1 : List (List Bool × P.G₀.Carrier d)) (st : HessForkState)
    (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hused : st.used + (rem + 1) ≤ B) (hcnt : st.h2Count + (rem + 1) ≤ B)
    (hrel : HessForkH2Rel P.toPairingGroupFamily d (B := B) st h2Cache)
    (ih : ∀ (a : List Bool) (h1' : List (List Bool × P.G₀.Carrier d)) (st' : HessForkState)
      (h2' : List (List Bool × ZMod (P.G₀.order d))),
      st'.used + rem ≤ B → st'.h2Count + rem ≤ B →
      HessForkH2Rel P.toPairingGroupFamily d (B := B) st' h2' →
      hessPassH1Avg P d s B (k a) h1' st' =
        (OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) (k a)
          (h1', h2', st'.extracted, st'.signed)).bind fun p =>
          hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
            (hessTripleDecoder.decode p.1, p.2)) :
    hessPassH1Avg P d s B (PFunctor.FreeM.liftBind (.sign, w) k) h1 st =
      ((hessSimOracle P.toPairingGroupFamily d s (.sign, w)
          (h1, h2Cache, st.extracted, st.signed)).bind fun res =>
        OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) (k res.1) res.2).bind
        fun p => hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
          (hessTripleDecoder.decode p.1, p.2) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hlt : st.used < B := by omega
  set dm := hessPairDecoder.decode w
  simp only [hessPassH1Avg, hessPassH1From, hessPassH1Step, hessForkSignPost,
    hessSimCaller, hessSimOracle, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt,
    ↓reduceDIte, Option.getD_some, val_mod_bits_eq_encScalar, smul_val_generator_eq,
    map_eq_bind_pure_comp, bind_assoc, OracleComp.runWith_bind, OracleComp.runWith_query,
    OracleComp.runWith_pure, Function.comp_apply, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
  rw [hessPassH1Avg_bind_comm_outer (ROMSignature.oracle (P.G₀.Carrier d) dm.1 h1)]
  refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
  rcases qh with ⟨qid, h1'⟩
  rw [hessPassH1Avg_peel_simAV P d s dm k qid h1' st hlt]
  refine PMF.bind_congr_on_support _ _ _ fun a _ =>
    PMF.bind_congr_on_support _ _ _ fun v _ => ?_
  exact ih _ h1' _ _ (by dsimp only; omega) (by dsimp only; omega)
    (hessForkH2Rel_cons_sign P.toPairingGroupFamily d st h2Cache hrel dm.1 dm.2 _ v)

private theorem hessPassH1From_eq_simGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : OracleComp.IsQueryBounded prog rem)
    (h1 : List (List Bool × P.G₀.Carrier d))
    (st : HessForkState) (h2Cache : List (List Bool × ZMod (P.G₀.order d)))
    (hused : st.used + rem ≤ B) (hcnt : st.h2Count + rem ≤ B)
    (hrel : HessForkH2Rel P.toPairingGroupFamily d (B := B) st h2Cache) :
    hessPassH1Avg P d s B prog h1 st =
      (OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) prog
        (h1, h2Cache, st.extracted, st.signed)).bind fun p =>
        hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
          (hessTripleDecoder.decode p.1, p.2) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  induction hb generalizing h1 st h2Cache with
  | pure out _ =>
      simp only [hessPassH1Avg, OracleComp.runWith_pure, PMF.pure_bind]
      exact hessPassH1Finish_eq_simFinish P d s out h1 st h2Cache hrel
  | liftBind req k rem _ ih =>
      rcases req with ⟨op, w⟩
      have hrunSim :
          OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s)
            (PFunctor.FreeM.liftBind (op, w) k) (h1, h2Cache, st.extracted, st.signed) =
          (hessSimOracle P.toPairingGroupFamily d s (op, w)
            (h1, h2Cache, st.extracted, st.signed)).bind fun res =>
            OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) (k res.1) res.2 := by
        change OracleComp.runWith _
          (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w) >>= k)
          _ = _
        rw [OracleComp.runWith_bind, OracleComp.runWith_query]
      change hessPassH1Avg P d s B (PFunctor.FreeM.liftBind (op, w) k) h1 st =
        (OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s)
          (PFunctor.FreeM.liftBind (op, w) k) _).bind _
      rw [hrunSim]
      cases op with
      | hashId =>
          simp only [hessPassH1Avg, hessPassH1From, hessPassH1Step, hessSimOracle,
            map_eq_bind_pure_comp, bind_assoc, OracleComp.runWith_bind, OracleComp.runWith_query,
            OracleComp.runWith_pure, Function.comp_apply, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
          rw [hessPassH1Avg_bind_comm_outer (ROMSignature.oracle (P.G₀.Carrier d) w h1)]
          refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
          rcases qh with ⟨qid, h1'⟩
          exact ih (P.G₀.encode d qid) h1' _ h2Cache (by dsimp only; omega) (by dsimp only; omega)
            ⟨hrel.map_eq, hrel.zero_signed, hrel.tag_le, hrel.count_le⟩
      | extract =>
          simp only [hessPassH1Avg, hessPassH1From, hessPassH1Step, hessSimOracle,
            map_eq_bind_pure_comp, bind_assoc, OracleComp.runWith_bind, OracleComp.runWith_query,
            OracleComp.runWith_pure, Function.comp_apply, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
          rw [hessPassH1Avg_bind_comm_outer (ROMSignature.oracle (P.G₀.Carrier d) w h1)]
          refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
          rcases qh with ⟨qid, h1'⟩
          exact ih (P.G₀.encode d (s • qid)) h1' _ h2Cache (by dsimp only; omega)
            (by dsimp only; omega) ⟨hrel.map_eq, hrel.zero_signed, hrel.tag_le, hrel.count_le⟩
      | hashMsg =>
          exact hessPassH1From_eq_simGame_hashMsg P d s w k h1 st h2Cache hused hcnt hrel ih
      | sign =>
          exact hessPassH1From_eq_simGame_sign P d s w k h1 st h2Cache hused hcnt hrel ih

/-! ### Deterministic execution and fork extraction -/

/-- Deterministic one-step oracle evaluation against a fixed `H₁` function `f`. -/
private def hessDetStep (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (req : HessOracleOp × List Bool) (st : HessForkState) : List Bool × HessForkState :=
  let caller := hessSimCaller P d s simA simV h2
  match req.1 with
  | .hashId =>
      (P.G₀.encode d (f req.2), ⟨st.h2Table, st.extracted, st.signed, st.h2Count, st.used + 1⟩)
  | .hashMsg => hessForkHashMsgStep P caller req.2 st
  | .extract =>
      (P.G₀.encode d (s • f req.2),
        ⟨st.h2Table, req.2 :: st.extracted, st.signed, st.h2Count, st.used + 1⟩)
  | .sign =>
      hessForkSignPost P caller req.2 (P.G₀.encode d (f (hessPairDecoder.decode req.2).1)) st

/-- Deterministic execution loop of a fixed-coin `OracleComp` forger against fixed `f`. -/
private def hessDetLoop (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d) :
    OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool) →
    HessForkState → List Bool × HessForkState
  | .pure out, st => (out, st)
  | .liftBind req k, st =>
      let p := hessDetStep P d s simA simV h2 f req st
      hessDetLoop P d s simA simV h2 f (k p.1) p.2

/-- Deterministic finish returning `(HessPassResult, extracted)` against fixed `f`. -/
private def hessDetFinish (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d) (outWord : List Bool) (st : HessForkState) :
    HessPassResult × List (List Bool) :=
  let qid := f (hessTripleDecoder.decode outWord).1
  (hessForkFinishPost P (hessSimCaller P.toPairingGroupFamily d s simA simV h2)
    outWord (P.G₀.encode d qid) st, st.extracted)

/-- Deterministic single-pass algorithm in `Probability.Forking` format: returns `some j` when
`res.tag = j + 1 ≤ B + 1` and `none` otherwise. -/
private def hessDetPass (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :
    Option (Fin (B + 1)) × (HessPassResult × List (List Bool)) :=
  let p := hessDetLoop P.toPairingGroupFamily d s simA simV h2 f prog ⟨[], [], [], 0, 0⟩
  let out := hessDetFinish P d s simA simV h2 f p.1 p.2
  let idx := if h : 0 < out.1.tag ∧ out.1.tag - 1 < B + 1 then some ⟨out.1.tag - 1, h.2⟩ else none
  (idx, out)

private theorem detRunOracle_hessPassH1From (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    detRunOracle f (hessPassH1From P d s simA simV h2 prog st) =
      let p := hessDetLoop P.toPairingGroupFamily d s simA simV h2 f prog st
      hessDetFinish P d s simA simV h2 f p.1 p.2 := by
  induction prog generalizing st with
  | pure out =>
      simp only [hessPassH1From, hessPassH1Finish, hessDetLoop, hessDetFinish,
        map_eq_bind_pure_comp, detRunOracle_bind]
      rfl
  | liftBind req k ih =>
      rcases req with ⟨op, w⟩
      cases op with
      | hashId =>
          simp only [hessPassH1From, hessPassH1Step, hessDetLoop, hessDetStep,
            map_eq_bind_pure_comp, detRunOracle_bind, ih]
          rfl
      | extract =>
          simp only [hessPassH1From, hessPassH1Step, hessDetLoop, hessDetStep,
            map_eq_bind_pure_comp, detRunOracle_bind, ih]
          rfl
      | sign =>
          simp only [hessPassH1From, hessPassH1Step, hessDetLoop, hessDetStep,
            map_eq_bind_pure_comp, detRunOracle_bind, ih]
          rfl
      | hashMsg =>
          simp only [hessPassH1From, hessPassH1Step, hessDetLoop, hessDetStep,
            pure_bind, ih]

/-- Structural invariant on `st.h2Table` during `hessDetLoop`: every nonzero tag uniquely names a
prior `H₂` query point and carries `P.G₀.encScalar d (h2 j)`, while every zero tag corresponds to
a signed `(id, msg)` pair. -/
private structure HessForkTableInv (P : PairingGroupFamily) (d : P.G₀.Desc) {B : ℕ}
    (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) (st : HessForkState) : Prop where
  count_le : st.h2Count ≤ B + 1
  entries : ∀ e ∈ st.h2Table,
    (e.tag = 0 ∧ ∃ id msg r, e.point = encodeHashPoint id msg r ∧ (id, msg) ∈ st.signed) ∨
    (∃ j : Fin (B + 1), e.tag = j.val + 1 ∧ j.val < st.h2Count ∧
      e.chal = P.G₀.encScalar d (h2 j))
  point_unique : ∀ e₁ ∈ st.h2Table, ∀ e₂ ∈ st.h2Table,
    e₁.tag ≠ 0 → e₁.tag = e₂.tag → e₁.point = e₂.point

private theorem hessDetStep_inv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d) (req : HessOracleOp × List Bool) (st : HessForkState)
    (hinv : HessForkTableInv P d h2 st) :
    let st' := (hessDetStep P d s simA simV h2 f req st).2
    HessForkTableInv P d h2 st' ∧
      (∀ e ∈ st.h2Table, e ∈ st'.h2Table) ∧
      st.h2Count ≤ st'.h2Count ∧ st'.h2Count ≤ st.h2Count + 1 := by
  rcases req with ⟨op, w⟩
  cases op with
  | hashId =>
      exact ⟨⟨hinv.count_le, hinv.entries, hinv.point_unique⟩, fun _ h => h, le_rfl, Nat.le_succ _⟩
  | extract =>
      exact ⟨⟨hinv.count_le, hinv.entries, hinv.point_unique⟩, fun _ h => h, le_rfl, Nat.le_succ _⟩
  | sign =>
      refine ⟨⟨hinv.count_le, ?_, ?_⟩, fun _ h => List.mem_cons_of_mem _ h, le_rfl, Nat.le_succ _⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact Or.inl ⟨rfl, _, _, _, rfl, List.mem_cons_self⟩
        · rcases hinv.entries e he' with ⟨h0, id, msg, r, hpt, hmem⟩ | hpos
          · exact Or.inl ⟨h0, id, msg, r, hpt, List.mem_cons_of_mem _ hmem⟩
          · exact Or.inr hpos
      · intro e₁ he₁ e₂ he₂ hne heq
        rcases List.mem_cons.mp he₁ with rfl | he₁'
        · exact absurd rfl hne
        · rcases List.mem_cons.mp he₂ with rfl | he₂'
          · exact absurd heq hne
          · exact hinv.point_unique e₁ he₁' e₂ he₂' hne heq
  | hashMsg =>
      simp only [hessDetStep, hessForkHashMsgStep, hessSimCaller]
      cases hfind : st.h2Table.find? (fun e => e.point == w) with
      | some _ =>
          exact ⟨⟨hinv.count_le, hinv.entries, hinv.point_unique⟩, fun _ h => h, le_rfl,
            Nat.le_succ _⟩
      | none =>
          by_cases hlt : st.h2Count < B + 1
          · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, val_mod_bits_eq_encScalar]
            refine ⟨⟨Nat.succ_le_of_lt hlt, ?_, ?_⟩, fun _ h => List.mem_cons_of_mem _ h,
              Nat.le_succ _, le_rfl⟩
            · intro e he
              rcases List.mem_cons.mp he with rfl | he'
              · exact Or.inr ⟨⟨st.h2Count, hlt⟩, rfl, Nat.lt_succ_self _, rfl⟩
              · rcases hinv.entries e he' with h0 | ⟨j, htj, hjl, hcj⟩
                · exact Or.inl h0
                · exact Or.inr ⟨j, htj, Nat.lt_succ_of_lt hjl, hcj⟩
            · intro e₁ he₁ e₂ he₂ hne heq
              rcases List.mem_cons.mp he₁ with rfl | he₁'
              · rcases List.mem_cons.mp he₂ with rfl | he₂'
                · rfl
                · rcases hinv.entries e₂ he₂' with ⟨h0, _⟩ | ⟨j, htj, hjl, _⟩
                  · exact absurd (heq.trans h0) (Nat.succ_ne_zero _)
                  · exact absurd (htj.symm.trans heq.symm) (by dsimp only; omega)
              · rcases List.mem_cons.mp he₂ with rfl | he₂'
                · rcases hinv.entries e₁ he₁' with ⟨h0, _⟩ | ⟨j, htj, hjl, _⟩
                  · exact absurd h0 hne
                  · exact absurd (htj.symm.trans heq) (by dsimp only; omega)
                · exact hinv.point_unique e₁ he₁' e₂ he₂' hne heq
          · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte]
            exact ⟨⟨hinv.count_le, hinv.entries, hinv.point_unique⟩, fun _ h => h, le_rfl,
              Nat.le_succ _⟩

private theorem hessDetLoop_inv (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B rem : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : OracleComp.IsQueryBounded prog rem) (st : HessForkState)
    (hinv : HessForkTableInv P d h2 st) :
    let st' := (hessDetLoop P d s simA simV h2 f prog st).2
    HessForkTableInv P d h2 st' ∧
      (∀ e ∈ st.h2Table, e ∈ st'.h2Table) ∧
      st.h2Count ≤ st'.h2Count ∧ st'.h2Count ≤ st.h2Count + rem := by
  induction hb generalizing st with
  | pure out _ => exact ⟨hinv, fun _ h => h, le_rfl, Nat.le_add_right _ _⟩
  | liftBind req k rem _ ih =>
      obtain ⟨hinv1, hsub1, hle1, hinc1⟩ := hessDetStep_inv P d s simA simV h2 f req st hinv
      obtain ⟨hinv2, hsub2, hle2, hinc2⟩ := ih _ _ hinv1
      refine ⟨hinv2, fun e he => hsub2 e (hsub1 e he), le_trans hle1 hle2, ?_⟩
      exact hinc2.trans (by omega)

private theorem hessDetLoop_mono (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) (hinv : HessForkTableInv P d h2 st) :
    let st' := (hessDetLoop P d s simA simV h2 f prog st).2
    (∀ e ∈ st.h2Table, e ∈ st'.h2Table) ∧ st.h2Count ≤ st'.h2Count := by
  induction prog generalizing st with
  | pure out => exact ⟨fun _ h => h, le_rfl⟩
  | liftBind req k ih =>
      obtain ⟨hinv1, hsub1, hle1, _⟩ := hessDetStep_inv P d s simA simV h2 f req st hinv
      obtain ⟨hsub2, hle2⟩ := ih _ _ hinv1
      exact ⟨fun e he => hsub2 e (hsub1 e he), le_trans hle1 hle2⟩

/-- **Prefix-agreement lemma for `hessDetLoop`**: if `h2₁` and `h2₂` agree on all indices `< j`,
then two deterministic runs sharing `(s, simA, simV, f)` either never reach `h2Count > j` (ending in
identical outputs and states) or both first consume index `j` on the exact same `H₂` query point
`pt`. -/
private theorem hessDetLoop_prefix_agree (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d) (j : Fin (B + 1))
    (hpre : ∀ i : Fin (B + 1), i < j → h2₁ i = h2₂ i)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) (hcnt : st.h2Count ≤ j.val)
    (hinv₁ : HessForkTableInv P d h2₁ st) (hinv₂ : HessForkTableInv P d h2₂ st) :
    let p₁ := hessDetLoop P d s simA simV h2₁ f prog st
    let p₂ := hessDetLoop P d s simA simV h2₂ f prog st
    (p₁ = p₂ ∧ p₁.2.h2Count ≤ j.val) ∨
      (∃ pt : List Bool, j.val < p₁.2.h2Count ∧ j.val < p₂.2.h2Count ∧
        (∃ e₁ ∈ p₁.2.h2Table, e₁.tag = j.val + 1 ∧ e₁.point = pt) ∧
        (∃ e₂ ∈ p₂.2.h2Table, e₂.tag = j.val + 1 ∧ e₂.point = pt)) := by
  induction prog generalizing st with
  | pure out => exact Or.inl ⟨rfl, hcnt⟩
  | liftBind req k ih =>
      rcases req with ⟨op, w⟩
      cases op with
      | hashId =>
          exact ih _ _ hcnt ⟨hinv₁.count_le, hinv₁.entries, hinv₁.point_unique⟩
            ⟨hinv₂.count_le, hinv₂.entries, hinv₂.point_unique⟩
      | extract =>
          exact ih _ _ hcnt ⟨hinv₁.count_le, hinv₁.entries, hinv₁.point_unique⟩
            ⟨hinv₂.count_le, hinv₂.entries, hinv₂.point_unique⟩
      | sign =>
          have ⟨h1, _, _, _⟩ := hessDetStep_inv P d s simA simV h2₁ f (.sign, w) st hinv₁
          have ⟨h2', _, _, _⟩ := hessDetStep_inv P d s simA simV h2₂ f (.sign, w) st hinv₂
          exact ih _ _ hcnt h1 h2'
      | hashMsg =>
          cases hfind : st.h2Table.find? (fun e => e.point == w) with
          | some e =>
              have hstep : ∀ h2 : Fin (B + 1) → ZMod (P.G₀.order d),
                  hessDetStep P d s simA simV h2 f (.hashMsg, w) st =
                    (e.chal, { st with used := st.used + 1 }) := by
                intro h2; simp [hessDetStep, hessForkHashMsgStep, hfind]
              simp only [hessDetLoop, hstep]
              exact ih e.chal { st with used := st.used + 1 } hcnt
                ⟨hinv₁.count_le, hinv₁.entries, hinv₁.point_unique⟩
                ⟨hinv₂.count_le, hinv₂.entries, hinv₂.point_unique⟩
          | none =>
              have hlt : st.h2Count < B + 1 := Nat.lt_of_le_of_lt hcnt j.isLt
              have hstep : ∀ h2 : Fin (B + 1) → ZMod (P.G₀.order d),
                  hessDetStep P d s simA simV h2 f (.hashMsg, w) st =
                    (P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩),
                      ⟨⟨w, P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩), st.h2Count + 1⟩ :: st.h2Table,
                        st.extracted, st.signed, st.h2Count + 1, st.used + 1⟩) := by
                intro h2
                simp only [hessDetStep, hessForkHashMsgStep, hessSimCaller, hfind,
                  List.getElem?_ofFn, hlt, ↓reduceDIte, val_mod_bits_eq_encScalar]
              by_cases hltj : st.h2Count < j.val
              · have heqH : h2₁ ⟨st.h2Count, hlt⟩ = h2₂ ⟨st.h2Count, hlt⟩ := hpre _ hltj
                have ⟨h1, _, _, _⟩ := hessDetStep_inv P d s simA simV h2₁ f (.hashMsg, w) st hinv₁
                have ⟨h2', _, _, _⟩ := hessDetStep_inv P d s simA simV h2₂ f (.hashMsg, w) st hinv₂
                simp only [hessDetLoop, hstep, heqH] at h1 h2' ⊢
                exact ih _ _ hltj h1 h2'
              · have heqJ : st.h2Count = j.val := Nat.le_antisymm hcnt (not_lt.mp hltj)
                have ⟨h1, _, _, _⟩ := hessDetStep_inv P d s simA simV h2₁ f (.hashMsg, w) st hinv₁
                have ⟨h2', _, _, _⟩ := hessDetStep_inv P d s simA simV h2₂ f (.hashMsg, w) st hinv₂
                have ⟨hsub1, hle1⟩ := hessDetLoop_mono P d s simA simV h2₁ f
                  (k (hessDetStep P d s simA simV h2₁ f (.hashMsg, w) st).1)
                  (hessDetStep P d s simA simV h2₁ f (.hashMsg, w) st).2 h1
                have ⟨hsub2, hle2⟩ := hessDetLoop_mono P d s simA simV h2₂ f
                  (k (hessDetStep P d s simA simV h2₂ f (.hashMsg, w) st).1)
                  (hessDetStep P d s simA simV h2₂ f (.hashMsg, w) st).2 h2'
                simp only [hessDetLoop, hstep] at hsub1 hle1 hsub2 hle2 ⊢
                refine Or.inr ⟨w, by omega, by omega,
                  ⟨_, hsub1 _ List.mem_cons_self, by dsimp only; omega, rfl⟩,
                  ⟨_, hsub2 _ List.mem_cons_self, by dsimp only; omega, rfl⟩⟩

private theorem hessForkFinishPost_tag_spec (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d) (outWord : List Bool) (st : HessForkState)
    (hinv : HessForkTableInv P.toPairingGroupFamily d h2 st) (j : Fin (B + 1))
    (htag : (hessDetFinish P d s simA simV h2 f outWord st).1.tag = j.val + 1) :
    let tri := hessTripleDecoder.decode outWord
    let uv := hessPairDecoder.decode tri.2.2
    let rW := hessRecoverCommitWord P.toPairingGroupFamily d
      (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d (f tri.1)) uv.1 uv.2
    let pt := encodeHashPoint tri.1 tri.2.1 rW
    hessVerifyCheckWord P d tri.2.2 (P.G₀.encScalar d (h2 j)) = true ∧
      tri.1 ∉ st.extracted ∧
      ((j.val = st.h2Count) ∨
        (∃ e ∈ st.h2Table, e.point = pt ∧ e.tag = j.val + 1)) := by
  set tri := hessTripleDecoder.decode outWord
  set uv := hessPairDecoder.decode tri.2.2
  set rW := hessRecoverCommitWord P.toPairingGroupFamily d
    (P.G₁.encode d (s • P.G₁.generator d)) (P.G₀.encode d (f tri.1)) uv.1 uv.2
  set pt := encodeHashPoint tri.1 tri.2.1 rW
  change (if (hessVerifyCheckWord P d tri.2.2
      (match st.h2Table.find? (fun e : HessH2Entry => e.point == pt) with
        | some e => (e.chal, e.tag)
        | none => match (List.ofFn fun i => (h2 i).val)[st.h2Count]? with
          | some vNat => ((vNat % P.G₀.order d).bits, st.h2Count + 1)
          | none => ([], 0)).1 &&
      !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) = true
    then (match st.h2Table.find? (fun e : HessH2Entry => e.point == pt) with
        | some e => (e.chal, e.tag)
        | none => match (List.ofFn fun i => (h2 i).val)[st.h2Count]? with
          | some vNat => ((vNat % P.G₀.order d).bits, st.h2Count + 1)
          | none => ([], 0)).2 else 0) = j.val + 1 at htag
  cases hfind : st.h2Table.find? (fun e => e.point == pt) with
  | some e =>
      rw [hfind] at htag
      have heMem : e ∈ st.h2Table := List.mem_of_find?_eq_some hfind
      have hpeB : (e.point == pt) = true :=
        List.find?_some (p := fun e : HessH2Entry => e.point == pt) hfind
      have hpe : e.point = pt := beq_iff_eq.mp hpeB
      cases hwon : (hessVerifyCheckWord P d tri.2.2 e.chal &&
          !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) with
      | true =>
          simp only [hwon, ↓reduceIte] at htag
          rcases hinv.entries e heMem with ⟨h0, _⟩ | ⟨j', htj', _, hcj'⟩
          · exact absurd (h0.symm.trans htag) (Nat.zero_ne_add_one _)
          · have hjEq : j' = j := Fin.ext (by omega)
            subst hjEq
            rw [hcj'] at hwon
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwon
            exact ⟨hwon.1.1, mt List.contains_iff_mem.mpr (by rw [hwon.1.2]; decide),
              Or.inr ⟨e, heMem, hpe, htag⟩⟩
      | false =>
          simp only [hwon, Bool.false_eq_true, ↓reduceIte] at htag
          exact absurd htag (Nat.zero_ne_add_one _)
  | none =>
      rw [hfind] at htag
      by_cases hlt : st.h2Count < B + 1
      · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, val_mod_bits_eq_encScalar] at htag
        cases hwon : (hessVerifyCheckWord P d tri.2.2
            (P.G₀.encScalar d (h2 ⟨st.h2Count, hlt⟩)) &&
            !st.extracted.contains tri.1 && !st.signed.contains (tri.1, tri.2.1)) with
        | true =>
            simp only [hwon, ↓reduceIte] at htag
            have hjVal : st.h2Count = j.val := Nat.succ.inj htag
            have hjEq : (⟨st.h2Count, hlt⟩ : Fin (B + 1)) = j := Fin.ext hjVal
            rw [hjEq] at hwon
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwon
            exact ⟨hwon.1.1, mt List.contains_iff_mem.mpr (by rw [hwon.1.2]; decide),
              Or.inl hjVal.symm⟩
        | false =>
            simp only [hwon, Bool.false_eq_true, ↓reduceIte] at htag
            exact absurd htag (Nat.zero_ne_add_one _)
      · simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, ite_self] at htag
        exact absurd htag (Nat.zero_ne_add_one _)

private theorem hessDetPass_tag_of_eq_some (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) (j : Fin (B + 1))
    (hidx : (hessDetPass P d s simA simV f prog h2).1 = some j) :
    let p := hessDetLoop P.toPairingGroupFamily d s simA simV h2 f prog ⟨[], [], [], 0, 0⟩
    (hessDetFinish P d s simA simV h2 f p.1 p.2).1.tag = j.val + 1 := by
  intro p
  unfold hessDetPass at hidx
  change (if h : 0 < (hessDetFinish P d s simA simV h2 f p.1 p.2).1.tag ∧
      (hessDetFinish P d s simA simV h2 f p.1 p.2).1.tag - 1 < B + 1 then
    some ⟨(hessDetFinish P d s simA simV h2 f p.1 p.2).1.tag - 1, h.2⟩ else none) = some j at hidx
  split_ifs at hidx with hc
  have hval := congrArg Fin.val (Option.some.inj hidx)
  dsimp only at hval
  omega

private theorem hessDetPass_fork_point_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h2₁ h2S : Fin (B + 1) → ZMod (P.G₀.order d)) (j₁ : Fin (B + 1))
    (hpre : ∀ i : Fin (B + 1), i < j₁ → h2₁ i = h2S i)
    (hinv₁ : HessForkTableInv P.toPairingGroupFamily d h2₁
      (hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog ⟨[], [], [], 0, 0⟩).2)
    (hinv₂ : HessForkTableInv P.toPairingGroupFamily d h2S
      (hessDetLoop P.toPairingGroupFamily d s simA simV h2S f prog ⟨[], [], [], 0, 0⟩).2)
    (hloc₁ : j₁.val = (hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog
        ⟨[], [], [], 0, 0⟩).2.h2Count ∨
      ∃ e ∈ (hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog
          ⟨[], [], [], 0, 0⟩).2.h2Table,
        e.point = encodeHashPoint
          (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog
            ⟨[], [], [], 0, 0⟩).1).1
          (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog
            ⟨[], [], [], 0, 0⟩).1).2.1
          (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
            (P.G₀.encode d (f (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily d s
              simA simV h2₁ f prog ⟨[], [], [], 0, 0⟩).1).1))
            (hessPairDecoder.decode (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily
              d s simA simV h2₁ f prog ⟨[], [], [], 0, 0⟩).1).2.2).1
            (hessPairDecoder.decode (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily
              d s simA simV h2₁ f prog ⟨[], [], [], 0, 0⟩).1).2.2).2) ∧
        e.tag = j₁.val + 1)
    (hloc₂ : j₁.val = (hessDetLoop P.toPairingGroupFamily d s simA simV h2S f prog
        ⟨[], [], [], 0, 0⟩).2.h2Count ∨
      ∃ e ∈ (hessDetLoop P.toPairingGroupFamily d s simA simV h2S f prog
          ⟨[], [], [], 0, 0⟩).2.h2Table,
        e.point = encodeHashPoint
          (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily d s simA simV h2S f prog
            ⟨[], [], [], 0, 0⟩).1).1
          (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily d s simA simV h2S f prog
            ⟨[], [], [], 0, 0⟩).1).2.1
          (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
            (P.G₀.encode d (f (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily d s
              simA simV h2S f prog ⟨[], [], [], 0, 0⟩).1).1))
            (hessPairDecoder.decode (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily
              d s simA simV h2S f prog ⟨[], [], [], 0, 0⟩).1).2.2).1
            (hessPairDecoder.decode (hessTripleDecoder.decode (hessDetLoop P.toPairingGroupFamily
              d s simA simV h2S f prog ⟨[], [], [], 0, 0⟩).1).2.2).2) ∧
        e.tag = j₁.val + 1) :
    let p₁ := hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog ⟨[], [], [], 0, 0⟩
    let p₂ := hessDetLoop P.toPairingGroupFamily d s simA simV h2S f prog ⟨[], [], [], 0, 0⟩
    encodeHashPoint (hessTripleDecoder.decode p₁.1).1 (hessTripleDecoder.decode p₁.1).2.1
      (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
        (P.G₀.encode d (f (hessTripleDecoder.decode p₁.1).1))
        (hessPairDecoder.decode (hessTripleDecoder.decode p₁.1).2.2).1
        (hessPairDecoder.decode (hessTripleDecoder.decode p₁.1).2.2).2) =
    encodeHashPoint (hessTripleDecoder.decode p₂.1).1 (hessTripleDecoder.decode p₂.1).2.1
      (hessRecoverCommitWord P.toPairingGroupFamily d (P.G₁.encode d (s • P.G₁.generator d))
        (P.G₀.encode d (f (hessTripleDecoder.decode p₂.1).1))
        (hessPairDecoder.decode (hessTripleDecoder.decode p₂.1).2.2).1
        (hessPairDecoder.decode (hessTripleDecoder.decode p₂.1).2.2).2) := by
  intro p₁ p₂
  have hinv0₁ : HessForkTableInv P.toPairingGroupFamily d h2₁ ⟨[], [], [], 0, 0⟩ :=
    ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  have hinv0₂ : HessForkTableInv P.toPairingGroupFamily d h2S ⟨[], [], [], 0, 0⟩ :=
    ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  have hpa := hessDetLoop_prefix_agree P.toPairingGroupFamily d s simA simV h2₁ h2S f j₁
    hpre prog ⟨[], [], [], 0, 0⟩ (Nat.zero_le _) hinv0₁ hinv0₂
  change (p₁ = p₂ ∧ p₁.2.h2Count ≤ j₁.val) ∨
    (∃ pt, j₁.val < p₁.2.h2Count ∧ j₁.val < p₂.2.h2Count ∧
      (∃ e₁ ∈ p₁.2.h2Table, e₁.tag = j₁.val + 1 ∧ e₁.point = pt) ∧
      (∃ e₂ ∈ p₂.2.h2Table, e₂.tag = j₁.val + 1 ∧ e₂.point = pt)) at hpa
  rcases hpa with ⟨hpEq, _⟩ | ⟨pt, hlt₁, hlt₂, ⟨e₁, he₁, ht₁, hp₁⟩, ⟨e₂, he₂, ht₂, hp₂⟩⟩
  · rw [hpEq]
  · rcases hloc₁ with hj₁ | ⟨e₁', he₁', hpt₁, ht₁'⟩
    · dsimp only [p₁] at hlt₁; omega
    · rcases hloc₂ with hj₂ | ⟨e₂', he₂', hpt₂, ht₂'⟩
      · dsimp only [p₂] at hlt₂; omega
      · have h1p := hinv₁.point_unique e₁' he₁' e₁ he₁ (by omega) (ht₁'.trans ht₁.symm)
        have h2p := hinv₂.point_unique e₂' he₂' e₂ he₂ (by omega) (ht₂'.trans ht₂.symm)
        exact hpt₁.symm.trans (h1p.trans (hp₁.trans (hp₂.symm.trans (h2p.symm.trans hpt₂))))

/-- **Deterministic fork key extraction**: whenever `Probability.Forking.onTapes` succeeds on
`hessDetPass`, both passes forge on the exact same identity `idStar` (never extracted in either
pass), and `hessExtractKeyWord` recovers `P.G₀.encode d (s • f idStar)`. -/
private theorem hessDetPass_fork_extract (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : OracleComp.IsQueryBounded prog B)
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    {j : Fin (B + 1)} {r₁ r₂ : HessPassResult} {ext₁ ext₂ : List (List Bool)}
    (hfork : Probability.Forking.onTapes (fun _ : Unit => hessDetPass P d s simA simV f prog) ()
      h2₁ h2₂ = some (j, (r₁, ext₁), (r₂, ext₂))) :
    r₁.idStar = r₂.idStar ∧ r₁.idStar ∉ ext₁ ∧ r₁.idStar ∉ ext₂ ∧
      hessExtractKeyWord P.toPairingGroupFamily d r₁.uWord r₁.vWord r₂.uWord r₂.vWord =
        P.G₀.encode d (s • f r₁.idStar) := by
  set h2S := Probability.Forking.splice j h2₁ h2₂
  set p₁ := hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog ⟨[], [], [], 0, 0⟩
  set p₂ := hessDetLoop P.toPairingGroupFamily d s simA simV h2S f prog ⟨[], [], [], 0, 0⟩
  have hinv₁ := (hessDetLoop_inv P.toPairingGroupFamily d s simA simV h2₁ f prog hb
    ⟨[], [], [], 0, 0⟩ ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩).1
  have hinv₂ := (hessDetLoop_inv P.toPairingGroupFamily d s simA simV h2S f prog hb
    ⟨[], [], [], 0, 0⟩ ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩).1
  unfold Probability.Forking.onTapes at hfork; dsimp only at hfork
  cases hidx₁ : (hessDetPass P d s simA simV f prog h2₁).1 with
  | none => rw [hidx₁] at hfork; cases hfork
  | some j₁ =>
      rw [hidx₁] at hfork; dsimp only at hfork
      by_cases h3 : (hessDetPass P d s simA simV f prog
          (Probability.Forking.splice j₁ h2₁ h2₂)).1 = some j₁ ∧ h2₁ j₁ ≠ h2₂ j₁
      · simp only [h3.1, h3.2, true_and, ne_eq, not_false_eq_true, ↓reduceIte] at hfork
        have hEq := Option.some.inj hfork
        obtain rfl : j₁ = j := congrArg Prod.fst hEq
        have h1Eq : (hessDetPass P d s simA simV f prog h2₁).2 = (r₁, ext₁) :=
          congrArg (fun x => x.2.1) hEq
        have h2Eq : (hessDetPass P d s simA simV f prog h2S).2 = (r₂, ext₂) :=
          congrArg (fun x => x.2.2) hEq
        obtain ⟨hver₁, hne₁, hloc₁⟩ := hessForkFinishPost_tag_spec P d s simA simV h2₁ f p₁.1 p₁.2
          hinv₁ j₁ (hessDetPass_tag_of_eq_some P d s simA simV f prog h2₁ j₁ hidx₁)
        obtain ⟨hver₂, hne₂, hloc₂⟩ := hessForkFinishPost_tag_spec P d s simA simV h2S f p₂.1 p₂.2
          hinv₂ j₁ (hessDetPass_tag_of_eq_some P d s simA simV f prog h2S j₁ h3.1)
        have hptEq := hessDetPass_fork_point_eq P d s simA simV f prog h2₁ h2S j₁
          (fun i hi => by simp [h2S, Probability.Forking.splice, hi]) hinv₁ hinv₂ hloc₁ hloc₂
        have hinj := Prod.mk.inj (encodeHashPoint_injective
          (a₁ := (_, _, _)) (a₂ := (_, _, _)) hptEq)
        have hneV : h2₁ j₁ ≠ h2S j₁ := by simpa [h2S, Probability.Forking.splice] using h3.2
        have hrec := hessExtractKeyWord_of_fork P d s (f (hessTripleDecoder.decode p₁.1).1)
          hver₁ hver₂ (hinj.1.symm ▸ (Prod.mk.inj hinj.2).2) hneV
        simp only [hessDetPass, hessDetFinish, hessForkFinishPost, Prod.mk.injEq] at h1Eq h2Eq
        rcases h1Eq with ⟨rfl, rfl⟩; rcases h2Eq with ⟨rfl, rfl⟩
        exact ⟨hinj.1, hne₁, hinj.1 ▸ hne₂, hrec⟩
      · simp only [h3, ↓reduceIte] at hfork; cases hfork

/-! ### Section 7: Reduction to BLS EUF-CMA and main theorem `CoCDH.hessIBSEufIdCma` -/

/-- Logged BLS world handler on `Bool × List Bool` queries under secret key `s`. -/
private noncomputable def blsLoggedHandler (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) :
    Bool × List Bool →
    StateT (List (List Bool × P.G₀.Carrier d) × List (List Bool × List Bool)) PMF (List Bool)
  | (true, id), (h1, pairs) =>
      (ROMSignature.oracle (P.G₀.Carrier d) id h1).map fun p => (P.G₀.encode d p.1, (p.2, pairs))
  | (false, id), (h1, pairs) =>
      (ROMSignature.oracle (P.G₀.Carrier d) id h1).map fun p =>
        (P.G₀.encode d (s • p.1), (p.2, (id, P.G₀.encode d (s • p.1)) :: pairs))

private theorem smul_ofBits_encScalar_G1 (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) (h : P.G₀.Carrier d) :
    P.G₀.smul (d, ofBits (P.G₁.toFamily.encScalar d s), P.G₀.encode d h) =
      P.G₀.encode d (s • h) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [P.G₀.smul_encode]
  change P.G₀.encode d (((ofBits s.val.bits : ℕ) : ZMod (P.G₀.order d)) • h) = _
  dsimp only [ofBits]
  rw [Nat.foldr_bit_bits, ZMod.natCast_zmod_val]

private theorem blsLoggedHandler_step_eq (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    (req : Bool × List Bool) (h1 : List (List Bool × P.G₀.Carrier d))
    (pairs : List (List Bool × List Bool)) :
    let hOuter : (q : List Bool ⊕ List Bool) →
        StateT (List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d)) PMF
          (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q) :=
      fun q state =>
        (ProbOracleComp.runWith
          (forgerWorldImpl (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d s))
          ((ROMSignature.logSigning q).run state.1) state.2).map
          fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
    OracleComp.interpret hOuter
        (wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req.1 req.2) (pairs, h1) =
      (blsLoggedHandler P.toPairingGroupFamily d s req (h1, pairs)).map
        fun ⟨a, h1', pairs'⟩ => (a, pairs', h1') := by
  intro hOuter
  rcases req with ⟨b, w⟩
  cases b with
  | true =>
      unfold wordQuery
      rw [OracleComp.interpret_map, OracleComp.interpret_query]
      change (hOuter (.inr w) (pairs, h1)).bind (fun p => PMF.pure (P.G₀.encode d p.1, p.2)) = _
      simp only [hOuter, StateT.run, ROMSignature.logSigning, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, forgerWorldImpl,
        OracleComp.sumHandler, blsLoggedHandler, ← PMF.bind_pure_comp, Function.comp_def,
        PMF.bind_bind, PMF.pure_bind]
  | false =>
      unfold wordQuery
      rw [OracleComp.interpret_query]
      have hsign : forgerWorldImpl (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d s)
          (.inl w) h1 =
          (ROMSignature.oracle (P.G₀.Carrier d) w h1).map
            fun p => (P.G₀.encode d (s • p.1), p.2) := by
        simp only [forgerWorldImpl, OracleComp.sumHandler,
          DecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.interpret_map,
          OracleComp.interpret_query, PMF.monad_bind_eq_bind, PMF.pure_bind]
        change (ROMSignature.oracle (P.G₀.Carrier d) w h1).bind
          (fun p => PMF.pure (P.G₀.smul (d, ofBits (P.G₁.toFamily.encScalar d s),
            P.G₀.encode d p.1), p.2)) = _
        simp only [smul_ofBits_encScalar_G1 P.toPairingGroupFamily]
        exact PMF.bind_pure_comp _ _
      simp only [hOuter, StateT.run, ROMSignature.logSigning, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hsign, blsLoggedHandler,
        PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.map_comp, Function.comp_def]
      exact PMF.bind_pure_comp _ _

private theorem runWith_blsLogged_eq_world (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {α : Type}
    (prog : WordOracleComp Bool α) (h1 : List (List Bool × P.G₀.Carrier d))
    (pairs : List (List Bool × List Bool)) :
    ProbOracleComp.runWith
        (forgerWorldImpl (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d s))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            ROMSignature.logSigning)
          (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ prog)).run pairs) h1 =
      (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s) prog (h1, pairs)).map
        fun p => ((p.1, p.2.2), p.2.1) := by
  rw [ProbOracleComp.runWith_run_interpret, run_interpret_routeWordProgram]
  let hOuter : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d)) PMF
        (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q) :=
    fun q state =>
      (ProbOracleComp.runWith
        (forgerWorldImpl (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d s))
        ((ROMSignature.logSigning q).run state.1) state.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c)
  suffices ∀ (prog : WordOracleComp Bool α) (h1 : List (List Bool × P.G₀.Carrier d))
      (pairs : List (List Bool × List Bool)),
      (ProbOracleComp.runWith
        (fun req => OracleComp.interpret hOuter
          (wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req.1 req.2))
        prog (pairs, h1)).map (fun ⟨a, b, c⟩ => ((a, b), c)) =
      (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s) prog (h1, pairs)).map
        fun p => ((p.1, p.2.2), p.2.1) from this prog h1 pairs
  intro prog
  induction prog using OracleComp.induction with
  | pure a => intro h1 pairs; simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | query_bind q k ih =>
      intro h1 pairs
      rw [PFunctor.FreeM.bind_eq_bind]
      rcases q with m | req
      · change (ProbOracleComp.runWith _
            (ProbOracleComp.sample (ProbComp.unifFin m) >>= k) _).map _ =
          (ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= k) _).map _
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          PMF.map_bind, PMF.bind_map]
        exact PMF.bind_congr_on_support _ _ _ fun r _ => ih r h1 pairs
      · change (ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= k)
            _).map _ =
          (ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req >>= k)
            _).map _
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
        rw [blsLoggedHandler_step_eq P n d s req h1 pairs, PMF.bind_map]
        exact PMF.bind_congr_on_support _ _ _ fun res _ => ih res.1 res.2.1 res.2.2

private theorem liftRight_hessForkStep_bind (P : PairingGroupFamily) (encC encD : ℕ)
    (caller : HessForkCaller P) (op : HessOracleOp) (w : List Bool)
    (k : List Bool → OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) :
    ((OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (hessForkStep P encC encD caller))
      (OracleComp.liftRight
        (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
          (op, w) >>= k))).run st) =
    (hessForkStep P encC encD caller (op, w) st >>= fun res =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (hessForkStep P encC encD caller))
        (OracleComp.liftRight (k res.1))).run res.2) := by
  simp only [OracleComp.liftRight, OracleComp.substitute_eq_interpret,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
    StateT.run_bind]
  rfl

private theorem runWith_blsLogged_hessForkLoop_aux (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B encC encD : ℕ}
    (hencLim : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ encLim encC encD P d)
    (n : ℕ) (coins : List Bool)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) (h1 : List (List Bool × P.G₀.Carrier d))
    (pairs : List (List Bool × List Bool)) (base : List (List Bool))
    (hlog : pairs.map Prod.fst = st.extracted ++ base) :
    let caller : HessForkCaller P :=
      ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins,
        List.ofFn (fun i => (simA i).val),
        List.ofFn (fun i => (simV i).val),
        List.ofFn (fun i => (h2 i).val)⟩
    (ProbOracleComp.runWith (blsLoggedHandler P d s)
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (hessForkStep P encC encD caller))
        (OracleComp.liftRight prog)).run st) (h1, pairs)).map
      (fun p => (p.1.1, p.1.2, p.2.1, p.2.2.map Prod.fst)) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1Loop P d s simA simV h2 prog st) h1).map
      (fun p => (p.1.1, p.1.2, p.2, p.1.2.extracted ++ base)) := by
  intro caller
  induction prog using OracleComp.induction generalizing st h1 pairs with
  | pure out =>
      change (ProbOracleComp.runWith _ _ _).map _ =
        (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (hessPassH1Loop P d s simA simV h2 (.pure out) st) h1).map _
      simp only [hessPassH1Loop, OracleComp.liftRight, OracleComp.substitute_eq_interpret,
        OracleComp.interpret_pure, StateT.run_pure, ProbOracleComp.runWith_pure,
        OracleComp.runWith_pure, PMF.pure_map, hlog]
  | query_bind req k ih =>
      rw [PFunctor.FreeM.bind_eq_bind]
      rcases req with ⟨op, w⟩
      have hloopStep :
          hessPassH1Loop P d s simA simV h2
            (OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
              (op, w) >>= k) st =
          (hessPassH1Step P d s simA simV h2 (op, w) st >>= fun res =>
            hessPassH1Loop P d s simA simV h2 (k res.1) res.2) := rfl
      rw [liftRight_hessForkStep_bind, hloopStep, ProbOracleComp.runWith_bind]
      cases op with
      | hashId =>
          simp only [hessForkStep, hessPassH1Step, map_eq_bind_pure_comp, bind_assoc, pure_bind,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
            OracleComp.runWith_bind, OracleComp.runWith_query, blsLoggedHandler, PMF.map_bind,
            PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
          refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
          rw [List.take_of_length_le (hencLim qh.1)]
          exact ih (P.G₀.encode d qh.1) _ qh.2 pairs hlog
      | extract =>
          simp only [hessForkStep, hessPassH1Step, map_eq_bind_pure_comp, bind_assoc, pure_bind,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
            OracleComp.runWith_bind, OracleComp.runWith_query, blsLoggedHandler, PMF.map_bind,
            PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
          refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
          rw [List.take_of_length_le (hencLim (s • qh.1))]
          exact ih (P.G₀.encode d (s • qh.1)) _ qh.2 ((w, P.G₀.encode d (s • qh.1)) :: pairs)
            (by simp [hlog])
      | hashMsg =>
          simp only [hessForkStep, hessPassH1Step, pure_bind, ProbOracleComp.runWith_pure,
            PMF.pure_bind]
          change (ProbOracleComp.runWith _ _ _).map _ = (OracleComp.runWith _
            (hessPassH1Loop P d s simA simV h2 (k (hessForkHashMsgStep P
              (hessSimCaller P d s simA simV h2) w st).1)
              (hessForkHashMsgStep P (hessSimCaller P d s simA simV h2) w st).2) h1).map _
          exact ih _ _ h1 pairs (by
            unfold hessForkHashMsgStep
            cases st.h2Table.find? (fun e => e.point == w) with
            | some _ => exact hlog
            | none => cases caller.h2Bank[st.h2Count]? <;> exact hlog)
      | sign =>
          simp only [hessForkStep, hessPassH1Step, map_eq_bind_pure_comp, bind_assoc, pure_bind,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
            OracleComp.runWith_bind, OracleComp.runWith_query, blsLoggedHandler, PMF.map_bind,
            PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
          refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
          rw [List.take_of_length_le (hencLim qh.1)]
          exact ih _ _ qh.2 pairs hlog

private theorem runWith_blsLogged_hessForkFinish (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B encC encD : ℕ}
    (hencLim : ∀ x : P.G₀.Carrier d,
      (P.G₀.encode d x).length ≤ encLim encC encD P.toPairingGroupFamily d)
    (n : ℕ) (coins : List Bool)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (outWord : List Bool) (st : HessForkState)
    (h1' : List (List Bool × P.G₀.Carrier d)) (pairs' : List (List Bool × List Bool)) :
    let caller : HessForkCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins,
        List.ofFn (fun i => (simA i).val), List.ofFn (fun i => (simV i).val),
        List.ofFn (fun i => (h2 i).val)⟩
    (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
      (hessForkFinish P encC encD caller outWord st) (h1', pairs')).map
      (fun p => (p.1, p.2.1, p.2.2.map Prod.fst)) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1Finish P d s simA simV h2 outWord st) h1').map
      (fun p => (p.1.1, p.2, pairs'.map Prod.fst)) := by
  intro caller
  simp only [hessForkFinish, hessPassH1Finish, map_eq_bind_pure_comp, bind_assoc, pure_bind,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    OracleComp.runWith_bind, OracleComp.runWith_query, OracleComp.runWith_pure,
    blsLoggedHandler, PMF.map_bind, PMF.bind_map, PMF.pure_map, Function.comp_apply]
  refine PMF.bind_congr_on_support _ _ _ fun qh _ => ?_
  rw [List.take_of_length_le (hencLim qh.1)]; rfl

private theorem runWith_blsLogged_hessForkPass (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e encC encD : ℕ}
    (hencLim : ∀ x : P.G₀.Carrier d,
      (P.G₀.encode d x).length ≤ encLim encC encD P.toPairingGroupFamily d)
    (n : ℕ) (coins : List Bool)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (h1 : List (List Bool × P.G₀.Carrier d)) (pairs : List (List Bool × List Bool)) :
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let inp := encProd encUnary encBits (n, mpkWord)
    let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
      (coins.take (c * (inp.length + 1) ^ e)) inp
    let caller : HessForkCaller P.toPairingGroupFamily :=
      ⟨n, d, mpkWord, coins,
        List.ofFn (fun i => (simA i).val),
        List.ofFn (fun i => (simV i).val),
        List.ofFn (fun i => (h2 i).val)⟩
    (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
      (hessForkPass P machine c e encC encD caller) (h1, pairs)).map
      (fun p => (p.1, p.2.1, p.2.2.map Prod.fst)) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1Prog P d s simA simV h2 prog) h1).map
      (fun p => (p.1.1, p.2, p.1.2 ++ pairs.map Prod.fst)) := by
  intro mpkWord inp prog caller
  have hlift :
      machine.runCoins
        (fun op w => ProbOracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
          (op, w))
        (coins.take (c * (inp.length + 1) ^ e)) inp =
      OracleComp.liftRight prog := by
    dsimp only [prog]
    rw [OracleComp.liftRight, OracleComp.substitute_eq_interpret,
      Turing.MultiTapePTM.interpret_runCoins]; rfl
  unfold hessForkPass
  change (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
    ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (hessForkStep P.toPairingGroupFamily encC encD caller))
        (machine.runCoins
          (fun op w => ProbOracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
            (op, w))
          (coins.take (c * (inp.length + 1) ^ e)) inp)).run ⟨[], [], [], 0, 0⟩ >>=
      fun p => hessForkFinish P encC encD caller p.1 p.2) (h1, pairs)).map _ = _
  rw [hlift, ProbOracleComp.runWith_bind, PMF.map_bind]
  have hloop := runWith_blsLogged_hessForkLoop_aux P.toPairingGroupFamily d s hencLim n coins
    simA simV h2 prog ⟨[], [], [], 0, 0⟩ h1 pairs (pairs.map Prod.fst) rfl
  have hfin : ∀ (outWord : List Bool) (st : HessForkState)
      (h1' : List (List Bool × P.G₀.Carrier d)) (pairs' : List (List Bool × List Bool)),
      (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
        (hessForkFinish P encC encD caller outWord st) (h1', pairs')).map
        (fun p => (p.1, p.2.1, p.2.2.map Prod.fst)) =
      (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessPassH1Finish P d s simA simV h2 outWord st) h1').map
        (fun p => (p.1.1, p.2, pairs'.map Prod.fst)) :=
    runWith_blsLogged_hessForkFinish P d s hencLim n coins simA simV h2
  simp_rw [hfin]
  have hmap1 :
      (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (hessForkStep P.toPairingGroupFamily encC encD caller))
          (OracleComp.liftRight prog)).run ⟨[], [], [], 0, 0⟩) (h1, pairs)).bind
        (fun a => (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (hessPassH1Finish P d s simA simV h2 a.1.1 a.1.2) a.2.1).map
          fun p => (p.1.1, p.2, a.2.2.map Prod.fst)) =
      ((ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (hessForkStep P.toPairingGroupFamily encC encD caller))
          (OracleComp.liftRight prog)).run ⟨[], [], [], 0, 0⟩) (h1, pairs)).map
          fun p => (p.1.1, p.1.2, p.2.1, p.2.2.map Prod.fst)).bind
        fun q => (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (hessPassH1Finish P d s simA simV h2 q.1 q.2.1) q.2.2.1).map
          fun p => (p.1.1, p.2, q.2.2.2) := by
    rw [PMF.bind_map]; rfl
  rw [hmap1, hloop, PMF.bind_map]
  simp only [hessPassH1Prog, hessPassH1From_eq_loop_bind, OracleComp.runWith_bind, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun q _ => ?_
  simp only [hessPassH1Finish, OracleComp.runWith_map, OracleComp.runWith_query, PMF.map_comp,
    Function.comp_def]; rfl

/-- Two-pass + BLS-verify `H₁`-only program matching `hessToBlsForger` on ideal banks. -/
private def hessTwoPassH1Prog (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d))
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool)) :
    OracleComp (fun _ : List Bool => P.G₀.Carrier d) Bool := do
  let (r₁, ext₁) ← hessPassH1Prog P d s simA simV h2₁ prog
  if h : 0 < r₁.tag ∧ r₁.tag - 1 < B + 1 then
    let j : Fin (B + 1) := ⟨r₁.tag - 1, h.2⟩
    let (r₂, ext₂) ← hessPassH1Prog P d s simA simV (Probability.Forking.splice j h2₁ h2₂) prog
    let sigW := hessExtractKeyWord P.toPairingGroupFamily d r₁.uWord r₁.vWord r₂.uWord r₂.vWord
    let qid ← OracleComp.query r₁.idStar
    let mpkW := P.G₁.encode d (s • P.G₁.generator d)
    let ver := P.isElem₀ (d, sigW) &&
      decide (P.pairEncoded (d, P.G₀.encode d qid, mpkW) =
        P.pairEncoded (d, sigW, P.G₁.encode d (P.G₁.generator d)))
    return ver && !(ext₂ ++ ext₁).contains r₁.idStar
  else
    let qid ← OracleComp.query ([] : List Bool)
    let mpkW := P.G₁.encode d (s • P.G₁.generator d)
    let ver := P.isElem₀ (d, []) &&
      decide (P.pairEncoded (d, P.G₀.encode d qid, mpkW) =
        P.pairEncoded (d, [], P.G₁.encode d (P.G₁.generator d)))
    return ver && !ext₁.contains ([] : List Bool)

private theorem onTapes_hessDetPass_unpack (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    {j : Fin (B + 1)} {r₁ r₂ : HessPassResult} {ext₁ ext₂ : List (List Bool)}
    (hsome : Probability.Forking.onTapes (fun _ : Unit => hessDetPass P d s simA simV f prog) ()
      h2₁ h2₂ = some (j, (r₁, ext₁), (r₂, ext₂))) :
    detRunOracle f (hessPassH1Prog P d s simA simV h2₁ prog) = (r₁, ext₁) ∧
      detRunOracle f (hessPassH1Prog P d s simA simV (Probability.Forking.splice j h2₁ h2₂) prog) =
        (r₂, ext₂) ∧ r₁.tag = j.val + 1 := by
  unfold Probability.Forking.onTapes at hsome; dsimp only at hsome
  cases hidx : (hessDetPass P d s simA simV f prog h2₁).1 with
  | none => rw [hidx] at hsome; cases hsome
  | some j₁ =>
      rw [hidx] at hsome; dsimp only at hsome
      split_ifs at hsome with h3
      have hEq := Option.some.inj hsome
      obtain rfl : j₁ = j := congrArg Prod.fst hEq
      have hr1Eq : (hessDetPass P d s simA simV f prog h2₁).2 = (r₁, ext₁) :=
        congrArg (fun x => x.2.1) hEq
      have hr2Eq : (hessDetPass P d s simA simV f prog
          (Probability.Forking.splice j₁ h2₁ h2₂)).2 = (r₂, ext₂) :=
        congrArg (fun x => x.2.2) hEq
      have htag := hessDetPass_tag_of_eq_some P d s simA simV f prog h2₁ j₁ hidx
      dsimp only at htag
      have hrt : (hessDetFinish P d s simA simV h2₁ f
          (hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog ⟨[], [], [], 0, 0⟩).1
          (hessDetLoop P.toPairingGroupFamily d s simA simV h2₁ f prog ⟨[], [], [], 0, 0⟩).2).1 =
          r₁ := congrArg Prod.fst hr1Eq
      rw [hrt] at htag
      refine ⟨?_, ?_, htag⟩
      · rw [hessPassH1Prog, detRunOracle_hessPassH1From]; exact hr1Eq
      · rw [hessPassH1Prog, detRunOracle_hessPassH1From]; exact hr2Eq

private theorem detRunOracle_hessTwoPassH1Prog_of_fork (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : OracleComp.IsQueryBounded prog B)
    (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (hfork : (Probability.Forking.onTapes (fun _ : Unit => hessDetPass P d s simA simV f prog) ()
      h2₁ h2₂).isSome = true) :
    detRunOracle f (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) = true := by
  obtain ⟨⟨j, ⟨r₁, ext₁⟩, ⟨r₂, ext₂⟩⟩, hsome⟩ := Option.isSome_iff_exists.mp hfork
  obtain ⟨hidEq, hne₁, hne₂, hextr⟩ :=
    hessDetPass_fork_extract P d s simA simV f prog hb h2₁ h2₂ hsome
  obtain ⟨h1Eq, h2Eq, htag₁⟩ := onTapes_hessDetPass_unpack P d s simA simV f prog h2₁ h2₂ hsome
  have hcond : 0 < r₁.tag ∧ r₁.tag - 1 < B + 1 := ⟨by omega, by omega⟩
  have hjFin : ∀ h' : r₁.tag - 1 < B + 1, (⟨r₁.tag - 1, h'⟩ : Fin (B + 1)) = j :=
    fun _ => Fin.ext (by dsimp only; omega)
  unfold hessTwoPassH1Prog
  rw [detRunOracle_bind, h1Eq]; dsimp only
  simp only [hcond.1, hcond.2, and_self, ↓reduceDIte]
  rw [hjFin, detRunOracle_bind, h2Eq, hextr]
  have hqId : detRunOracle f (OracleComp.query r₁.idStar) = f r₁.idStar := rfl
  rw [detRunOracle_bind, hqId]
  change (P.isElem₀ (d, P.G₀.encode d (s • f r₁.idStar)) &&
    decide (P.pairEncoded (d, P.G₀.encode d (f r₁.idStar), P.G₁.encode d (s • P.G₁.generator d)) =
      P.pairEncoded (d, P.G₀.encode d (s • f r₁.idStar), P.G₁.encode d (P.G₁.generator d))) &&
    !(ext₂ ++ ext₁).contains r₁.idStar) = true
  have helem : P.isElem₀ (d, P.G₀.encode d (s • f r₁.idStar)) = true := by
    change (P.decode₀ d (P.G₀.encode d (s • f r₁.idStar))).isSome = true
    rw [P.decode₀_encode]; rfl
  have hpair : P.pairEncoded (d, P.G₀.encode d (f r₁.idStar),
      P.G₁.encode d (s • P.G₁.generator d)) =
      P.pairEncoded (d, P.G₀.encode d (s • f r₁.idStar), P.G₁.encode d (P.G₁.generator d)) := by
    rw [P.pairEncoded_encode, P.pairEncoded_encode, map_smul, map_smul, LinearMap.smul_apply]
  have hfresh : (!(ext₂ ++ ext₁).contains r₁.idStar) = true := by
    have hnot : r₁.idStar ∉ ext₂ ++ ext₁ := fun h => (List.mem_append.mp h).elim hne₂ hne₁
    rw [Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hnot)]; rfl
  simp only [helem, hpair, decide_true, Bool.and_true, hfresh]

private theorem hessForkHashMsgStep_mod_eq (P : PairingGroupFamily)
    (caller₁ caller₂ : HessForkCaller P) (pt : List Bool) (st : HessForkState)
    (hd : caller₁.groupParameters = caller₂.groupParameters)
    (hh2 : caller₁.h2Bank.map (fun k => k % P.G₀.order caller₁.groupParameters) =
      caller₂.h2Bank.map (fun k => k % P.G₀.order caller₂.groupParameters)) :
    hessForkHashMsgStep P caller₁ pt st = hessForkHashMsgStep P caller₂ pt st := by
  rcases caller₁ with ⟨n₁, d₁, m₁, c₁, a₁, v₁, h₁⟩
  rcases caller₂ with ⟨n₂, d₂, m₂, c₂, a₂, v₂, h₂⟩
  dsimp only at hd hh2
  subst hd
  unfold hessForkHashMsgStep
  cases st.h2Table.find? (fun e => e.point == pt) with
  | some _ => rfl
  | none =>
      have hget := congrArg (fun l => l[st.h2Count]?) hh2
      simp only [List.getElem?_map] at hget
      cases h1 : h₁[st.h2Count]? <;> cases h2 : h₂[st.h2Count]? <;>
        simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
          Option.some.injEq] at hget
      · rfl
      · dsimp only; rw [hget]

private theorem hessForkSignPost_mod_eq (P : PairingGroupFamily)
    (caller₁ caller₂ : HessForkCaller P) (req qidWord : List Bool) (st : HessForkState)
    (hd : caller₁.groupParameters = caller₂.groupParameters)
    (hmpk : caller₁.mpkWord = caller₂.mpkWord)
    (hA : caller₁.simA.map (fun k => k % P.G₀.order caller₁.groupParameters) =
      caller₂.simA.map (fun k => k % P.G₀.order caller₂.groupParameters))
    (hV : caller₁.simV.map (fun k => k % P.G₀.order caller₁.groupParameters) =
      caller₂.simV.map (fun k => k % P.G₀.order caller₂.groupParameters)) :
    hessForkSignPost P caller₁ req qidWord st = hessForkSignPost P caller₂ req qidWord st := by
  rcases caller₁ with ⟨n₁, d₁, m₁, c₁, a₁, v₁, h₁⟩
  rcases caller₂ with ⟨n₂, d₂, m₂, c₂, a₂, v₂, h₂⟩
  dsimp only at hd hmpk hA hV
  subst hd; subst hmpk
  unfold hessForkSignPost
  have hgetA := congrArg (fun l => l[st.used]?) hA
  have hgetV := congrArg (fun l => l[st.used]?) hV
  simp only [List.getElem?_map] at hgetA hgetV
  have hAmod : a₁.getD st.used 0 % P.G₀.order d₁ = a₂.getD st.used 0 % P.G₀.order d₁ := by
    simp only [List.getD_eq_getElem?_getD]
    cases h1 : a₁[st.used]? <;> cases h2 : a₂[st.used]? <;>
      simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Option.getD_none, Option.getD_some, Nat.zero_mod] at hgetA ⊢
    exact hgetA
  have hVmod : v₁.getD st.used 0 % P.G₀.order d₁ = v₂.getD st.used 0 % P.G₀.order d₁ := by
    simp only [List.getD_eq_getElem?_getD]
    cases h1 : v₁[st.used]? <;> cases h2 : v₂[st.used]? <;>
      simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Option.getD_none, Option.getD_some, Nat.zero_mod] at hgetV ⊢
    exact hgetV
  have hsmul : P.G₀.smul (d₁, a₁.getD st.used 0, P.G₀.encode d₁ (P.G₀.generator d₁)) =
      P.G₀.smul (d₁, a₂.getD st.used 0, P.G₀.encode d₁ (P.G₀.generator d₁)) := by
    rw [P.G₀.smul_encode, P.G₀.smul_encode, ← ZMod.natCast_mod (a₁.getD st.used 0),
      ← ZMod.natCast_mod (a₂.getD st.used 0), hAmod]
  dsimp only
  rw [hsmul, hVmod]

private theorem hessForkPass_mod_eq (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e encC encD : ℕ) (caller₁ caller₂ : HessForkCaller P.toPairingGroupFamily)
    (hn : caller₁.secParam = caller₂.secParam)
    (hd : caller₁.groupParameters = caller₂.groupParameters)
    (hmpk : caller₁.mpkWord = caller₂.mpkWord)
    (hcoins : caller₁.coins = caller₂.coins)
    (hA : caller₁.simA.map (fun m => m % P.G₀.order caller₁.groupParameters) =
      caller₂.simA.map (fun m => m % P.G₀.order caller₂.groupParameters))
    (hV : caller₁.simV.map (fun m => m % P.G₀.order caller₁.groupParameters) =
      caller₂.simV.map (fun m => m % P.G₀.order caller₂.groupParameters))
    (hh2 : caller₁.h2Bank.map (fun m => m % P.G₀.order caller₁.groupParameters) =
      caller₂.h2Bank.map (fun m => m % P.G₀.order caller₂.groupParameters)) :
    hessForkPass P machine c e encC encD caller₁ =
      hessForkPass P machine c e encC encD caller₂ := by
  rcases caller₁ with ⟨n₁, d₁, m₁, c₁, a₁, v₁, h₁⟩
  rcases caller₂ with ⟨n₂, d₂, m₂, c₂, a₂, v₂, h₂⟩
  dsimp only at hn hd hmpk hcoins hA hV hh2
  subst hn; subst hd; subst hmpk; subst hcoins
  have hstep : hessForkStep P.toPairingGroupFamily encC encD ⟨n₁, d₁, m₁, c₁, a₁, v₁, h₁⟩ =
      hessForkStep P.toPairingGroupFamily encC encD ⟨n₁, d₁, m₁, c₁, a₂, v₂, h₂⟩ := by
    funext ⟨op, w⟩ st
    cases op with
    | hashId => rfl
    | extract => rfl
    | hashMsg =>
        exact congrArg pure (hessForkHashMsgStep_mod_eq P.toPairingGroupFamily _ _ w st rfl hh2)
    | sign =>
        simp only [hessForkStep]
        congr 1; funext qidW
        exact hessForkSignPost_mod_eq P.toPairingGroupFamily _ _ w qidW st rfl rfl hA hV
  have hfin : hessForkFinish P encC encD ⟨n₁, d₁, m₁, c₁, a₁, v₁, h₁⟩ =
      hessForkFinish P encC encD ⟨n₁, d₁, m₁, c₁, a₂, v₂, h₂⟩ := by
    funext outWord st
    simp only [hessForkFinish]
    congr 1; funext qidW
    unfold hessForkFinishPost
    dsimp only
    cases st.h2Table.find? _ with
    | some _ => rfl
    | none =>
        have hget := congrArg (fun l => l[st.h2Count]?) hh2
        simp only [List.getElem?_map] at hget
        cases h1 : h₁[st.h2Count]? <;> cases h2 : h₂[st.h2Count]? <;>
          simp only [h1, h2, Option.map_none, Option.map_some, reduceCtorEq,
            Option.some.injEq] at hget
        · rfl
        · simp only [hget]
  simp only [hessForkPass, hessForkPrepare, hstep, hfin]

private theorem closeTo_replicate_sampleExp (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (m : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order d))).map
        fun f => List.ofFn fun i => (f i).val)
      ((ProbComp.eval (OracleComp.replicate m (P.G₀.sampleExp n d))).map
        (List.map fun k : ℕ => k % P.G₀.order d))
      (m * (1 / 2 ^ n : ℝ≥0∞)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  induction m with
  | zero =>
      simp only [OracleComp.replicate_zero, ProbComp.eval_pure, Nat.cast_zero, zero_mul]
      have h0 : ((PMF.uniformOfFintype (Fin 0 → ZMod (P.G₀.order d))).map
          fun f => List.ofFn fun i => (f i).val) = PMF.pure [] := by
        simp [PMF.map, Function.comp_def, PMF.bind_const]
      have h1 : (PMF.pure ([] : List ℕ)).map (List.map fun k : ℕ => k % P.G₀.order d) =
          PMF.pure [] := by
        simp [PMF.map]
      rw [h0, h1]
      exact CloseTo.refl _
  | succ m ih =>
      rw [← Probability.PMF.iid_uniformOfFintype (α := ZMod (P.G₀.order d)) (m + 1),
        Probability.PMF.iid, OracleComp.replicate_succ, ProbComp.eval_bind]
      simp only [ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp,
        Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.map_cons]
      have h1 : CloseTo
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val)
          ((ProbComp.eval (P.G₀.sampleExp n d)).map fun k => k % P.G₀.order d)
          (1 / 2 ^ n : ℝ≥0∞) := by
        have hc := (P.G₀.closeTo_uniform_sampleExp n d).map ZMod.val
        rw [PMF.map_comp] at hc
        simpa only [Function.comp_def, ZMod.val_natCast,
          ENNReal.coe_div (pow_ne_zero n two_ne_zero),
          ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat] using hc
      have hL :
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
            (Probability.PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) m).map fun f =>
              x.val :: List.ofFn fun i => (f i).val) =
          ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val).bind fun xv =>
            ((PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order d))).map
              fun f => List.ofFn fun i => (f i).val).map (List.cons xv) := by
        rw [PMF.bind_map, Probability.PMF.iid_uniformOfFintype]
        simp only [PMF.map_comp, Function.comp_def]
      have hR :
          ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun x =>
            (ProbComp.eval (OracleComp.replicate m (P.G₀.sampleExp n d))).map fun l =>
              x % P.G₀.order d :: l.map (fun k => k % P.G₀.order d)) =
          ((ProbComp.eval (P.G₀.sampleExp n d)).map fun k => k % P.G₀.order d).bind fun xv =>
            ((ProbComp.eval (OracleComp.replicate m (P.G₀.sampleExp n d))).map
              (List.map fun k => k % P.G₀.order d)).map (List.cons xv) := by
        rw [PMF.bind_map]
        simp only [PMF.map_comp, Function.comp_def]
      rw [hL, hR]
      have hbind := h1.bind fun xv _ => ih.map (List.cons xv)
      have hcast : ((m + 1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0∞) =
          (1 / 2 ^ n : ℝ≥0∞) + m * (1 / 2 ^ n : ℝ≥0∞) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      rw [hcast]
      exact hbind

/-- Ideal-key, ideal-bank BLS game matching `hessTwoPassH1Prog`. -/
private noncomputable def hessIdealBlsGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ) : Game :=
  let B := savedCoinBudget c e keyC keyD n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (PMF.uniformOfFintype (BitString B)).bind fun coins =>
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
            (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
              let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
              let inp := encProd encUnary encBits (n, mpkWord)
              let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
                ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp
              (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
                (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) []).map Prod.fst

/-- Inner two-pass BLS forging game body under fixed key `s`, coin tape `coins`, and banks. -/
private noncomputable def hessBlsForgerBody (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e encC encD : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool)
    (simA simV h2₁ h2₂ : List ℕ) : Game :=
  let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
  let forger : WordOracleComp Bool (List Bool × List Bool) := do
    let res1 ← hessForkPass P machine c e encC encD ⟨n, d, mpkWord, coins, simA, simV, h2₁⟩
    if res1.tag = 0 then return ([], [])
    else
      let j := res1.tag - 1
      let h2Splice := h2₁.take j ++ h2₂.drop j
      (fun res2 => (res1.idStar, hessExtractKeyWord P.toPairingGroupFamily d
        res1.uWord res1.vWord res2.uWord res2.vWord)) <$>
        hessForkPass P machine c e encC encD ⟨n, d, mpkWord, coins, simA, simV, h2Splice⟩
  (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s) forger ([], [])).bind
    fun out =>
      (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        ((P.blsNativeROMScheme n d).verify mpkWord out.1.1 out.1.2) out.2.1).map fun v =>
          v.1 && !(out.2.2.map Prod.fst).contains out.1.1

private theorem wordEufCmaGame_hessToBlsForger_closeTo_uniform_key
    (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD encC encD n : ℕ) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        (BitString.uniformList B).bind fun coins =>
          (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simA =>
            (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simV =>
              (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind fun h2₁ =>
                (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind
                  fun h2₂ => hessBlsForgerBody P n d machine c e encC encD s coins
                    simA simV h2₁ h2₂)
      (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (hessToBlsForger P description machine c e keyC keyD encC encD n))
      (1 / 2 ^ n : ℝ≥0∞) := by
  intro d B
  have hkey := P.G₁.toFamily.closeTo_schnorrSigKeyGen n d
  rw [PrimeOrderGroupFamily.schnorrIdealKeyGen] at hkey
  have hcont : ∀ (s : ZMod (P.G₀.order d)),
      Interactive.World.eval
        (ROMSignature.world (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d s))
        (ROMSignature.worldRealize (P.blsNativeROMScheme n d)
          (P.G₁.encode d (s • P.G₁.generator d))
          (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
            (hessToBlsForger P description machine c e keyC keyD encC encD n
              (P.G₁.encode d (s • P.G₁.generator d))))
          (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)) =
      ((BitString.uniformList B).bind fun coins =>
        (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simA =>
          (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simV =>
            (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind fun h2₁ =>
              (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind
                fun h2₂ => hessBlsForgerBody P n d machine c e encC encD s coins
                  simA simV h2₁ h2₂) := by
    intro s
    rw [ROMSignature.eval_world_worldRealize, ROMSignature.runLoggedForger,
      runWith_blsLogged_eq_world]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
      OracleComp.runWith_eq_run_interpret, PMF.map_bind, hessToBlsForger,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
      PMF.bind_bind, Function.comp_def, hessBlsForgerBody]
    rfl
  unfold wordEufCmaGame ROMSignature.worldGame
  have hcl := hkey.bind_left (fun keys =>
    Interactive.World.eval (ROMSignature.world (P.blsNativeROMScheme n d) keys.2)
      (ROMSignature.worldRealize (P.blsNativeROMScheme n d) keys.1
        (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
          (hessToBlsForger P description machine c e keyC keyD encC encD n keys.1))
        (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)))
  rw [PMF.bind_map] at hcl
  have hkg : (P.blsNativeROMScheme n d).keyGen = (P.G₁.toFamily.schnorrSigKeyGen n d).eval := rfl
  simpa only [PMF.monad_bind_eq_bind, Function.comp_def, hcont, hkg,
    ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
    ENNReal.coe_ofNat] using hcl

private theorem hessBlsForgerBody_mod_eq (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e encC encD : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool)
    (simA simV h2₁ h2₂ : List ℕ) :
    hessBlsForgerBody P n d machine c e encC encD s coins simA simV h2₁ h2₂ =
      hessBlsForgerBody P n d machine c e encC encD s coins
        (simA.map (· % P.G₀.order d)) (simV.map (· % P.G₀.order d))
        (h2₁.map (· % P.G₀.order d)) (h2₂.map (· % P.G₀.order d)) := by
  have hmodId : ∀ l : List ℕ,
      (l.map (· % P.G₀.order d)).map (· % P.G₀.order d) = l.map (· % P.G₀.order d) := fun l => by
    simp [List.map_map, Function.comp_def]
  have hp1 := hessForkPass_mod_eq P machine c e encC encD
    ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins, simA, simV, h2₁⟩
    ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins, simA.map (· % P.G₀.order d),
      simV.map (· % P.G₀.order d), h2₁.map (· % P.G₀.order d)⟩
    rfl rfl rfl rfl (hmodId simA).symm (hmodId simV).symm (hmodId h2₁).symm
  have hp2 : ∀ j : ℕ,
      hessForkPass P machine c e encC encD
        ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins, simA, simV, h2₁.take j ++ h2₂.drop j⟩ =
      hessForkPass P machine c e encC encD
        ⟨n, d, P.G₁.encode d (s • P.G₁.generator d), coins, simA.map (· % P.G₀.order d),
          simV.map (· % P.G₀.order d),
          (h2₁.map (· % P.G₀.order d)).take j ++ (h2₂.map (· % P.G₀.order d)).drop j⟩ := fun j =>
    hessForkPass_mod_eq P machine c e encC encD _ _ rfl rfl rfl rfl
      (hmodId simA).symm (hmodId simV).symm
      (by simp [List.map_append, List.map_take, List.map_drop, hmodId])
  dsimp only [hessBlsForgerBody]
  simp_rw [hp1, hp2]

private theorem hessPassH1Step_tag_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (req : HessOracleOp × List Bool) (st : HessForkState) (p : List Bool × HessForkState)
    (hst : ∀ e ∈ st.h2Table, e.tag ≤ B + 1)
    (hp : p ∈ OracleComp.support (hessPassH1Step P d s simA simV h2 req st)) :
    ∀ e ∈ p.2.h2Table, e.tag ≤ B + 1 := by
  rcases req with ⟨op, w⟩
  intro e he
  cases op with
  | hashId | extract =>
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hp; exact hst e he
  | sign =>
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hp
      rcases List.mem_cons.mp he with rfl | he'
      · exact Nat.zero_le _
      · exact hst e he'
  | hashMsg =>
      dsimp only [hessPassH1Step] at hp
      have hEq := OracleComp.eq_of_mem_supportWith_pure hp
      subst hEq
      unfold hessForkHashMsgStep at he; dsimp only at he
      cases hfind : st.h2Table.find? (fun e => e.point == w) with
      | some _ => rw [hfind] at he; exact hst e he
      | none =>
          rw [hfind] at he
          by_cases hlt : st.h2Count < B + 1
          · simp only [hessSimCaller, List.getElem?_ofFn, hlt, ↓reduceDIte] at he
            rcases List.mem_cons.mp he with rfl | he'
            · exact Nat.succ_le_of_lt hlt
            · exact hst e he'
          · simp only [hessSimCaller, List.getElem?_ofFn, hlt, ↓reduceDIte] at he; exact hst e he

private theorem hessPassH1From_tag_le (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (pr : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (st : HessForkState) (h1 : List (List Bool × P.G₀.Carrier d))
    (p : (HessPassResult × List (List Bool)) × List (List Bool × P.G₀.Carrier d))
    (hst : ∀ e ∈ st.h2Table, e.tag ≤ B + 1)
    (hp : p ∈ (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessPassH1From P d s simA simV h2 pr st) h1).support) :
    p.1.1.tag ≤ B + 1 := by
  induction pr generalizing st h1 with
  | pure out =>
      simp only [hessPassH1From, hessPassH1Finish, OracleComp.runWith_map,
        OracleComp.runWith_query, PMF.mem_support_map_iff] at hp
      obtain ⟨qh, _, rfl⟩ := hp
      unfold hessForkFinishPost; change (if _ then _ else 0) ≤ B + 1
      split_ifs
      · cases hfind : st.h2Table.find? _ with
        | some e => exact hst e (List.mem_of_find?_eq_some hfind)
        | none =>
            by_cases hlt : st.h2Count < B + 1
            · simp only [hessSimCaller, List.getElem?_ofFn, hlt, ↓reduceDIte]
              exact Nat.succ_le_of_lt hlt
            · simp only [hessSimCaller, List.getElem?_ofFn, hlt, ↓reduceDIte]
              exact Nat.zero_le _
      · exact Nat.zero_le _
  | liftBind req k ih =>
      simp only [hessPassH1From, OracleComp.runWith_bind, PMF.mem_support_bind_iff] at hp
      obtain ⟨⟨⟨ans, st'⟩, h1'⟩, h1s, h2s⟩ := hp
      have hsupp : (ans, st') ∈ OracleComp.support
          (hessPassH1Step P.toPairingGroupFamily d s simA simV h2 req st) := by
        rcases req with ⟨op, w⟩
        cases op with
        | hashId | extract | sign =>
            simp only [hessPassH1Step, OracleComp.runWith_map, OracleComp.runWith_query,
              PMF.mem_support_map_iff] at h1s
            obtain ⟨qh, _, hEq⟩ := h1s
            rw [← (Prod.mk.inj hEq).1]
            exact OracleComp.mem_supportWith_map_iff.mpr ⟨qh.1, by simp, rfl⟩
        | hashMsg =>
            simp only [hessPassH1Step, OracleComp.runWith_pure, PMF.mem_support_pure_iff] at h1s
            simp only [hessPassH1Step, (Prod.mk.inj h1s).1, OracleComp.supportWith_pure,
              Set.mem_singleton_iff]
      exact ih ans st' h1' (hessPassH1Step_tag_le P.toPairingGroupFamily d s simA simV h2
        req st (ans, st') hst hsupp) h2s

private theorem runWith_blsLogged_hessTwoPass_branch (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e encC encD : ℕ}
    (hencLim : ∀ x : P.G₀.Carrier d,
      (P.G₀.encode d x).length ≤ encLim encC encD P.toPairingGroupFamily d)
    (s : ZMod (P.G₀.order d)) (coins : BitString B)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d))
    (r₁ : HessPassResult) (h1' : List (List Bool × P.G₀.Carrier d))
    (pairs' : List (List Bool × List Bool)) (hle : r₁.tag ≤ B + 1) :
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let inp := encProd encUnary encBits (n, mpkWord)
    let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
      ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp
    (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
      (if r₁.tag = 0 then return ([], [])
       else (fun res2 => (r₁.idStar, hessExtractKeyWord P.toPairingGroupFamily d
         r₁.uWord r₁.vWord res2.uWord res2.vWord)) <$>
         hessForkPass P machine c e encC encD
           ⟨n, d, mpkWord, List.ofFn coins, List.ofFn fun i => (simA i).val,
             List.ofFn fun i => (simV i).val,
             (List.ofFn fun i => (h2₁ i).val).take (r₁.tag - 1) ++
               (List.ofFn fun i => (h2₂ i).val).drop (r₁.tag - 1)⟩)
      (h1', pairs')).bind (fun out =>
        (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          ((P.blsNativeROMScheme n d).verify mpkWord out.1.1 out.1.2) out.2.1).map fun v =>
            v.1 && !(out.2.2.map Prod.fst).contains out.1.1) =
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (if h : 0 < r₁.tag ∧ r₁.tag - 1 < B + 1 then
        let j : Fin (B + 1) := ⟨r₁.tag - 1, h.2⟩
        do
          let (r₂, ext₂) ← hessPassH1Prog P d s simA simV
            (Probability.Forking.splice j h2₁ h2₂) prog
          let sigW := hessExtractKeyWord P.toPairingGroupFamily d r₁.uWord r₁.vWord
            r₂.uWord r₂.vWord
          let qid ← OracleComp.query r₁.idStar
          let ver := P.isElem₀ (d, sigW) &&
            decide (P.pairEncoded (d, P.G₀.encode d qid, mpkWord) =
              P.pairEncoded (d, sigW, P.G₁.encode d (P.G₁.generator d)))
          return ver && !(ext₂ ++ pairs'.map Prod.fst).contains r₁.idStar
      else do
        let qid ← OracleComp.query ([] : List Bool)
        let ver := P.isElem₀ (d, []) &&
          decide (P.pairEncoded (d, P.G₀.encode d qid, mpkWord) =
            P.pairEncoded (d, [], P.G₁.encode d (P.G₁.generator d)))
        return ver && !(pairs'.map Prod.fst).contains ([] : List Bool)) h1').map Prod.fst := by
  intro mpkWord inp prog
  by_cases h0 : r₁.tag = 0
  · simp only [h0, ↓reduceIte, lt_self_iff_false, false_and, ↓reduceDIte,
      ProbOracleComp.runWith_pure, PMF.pure_bind, DecodablePairingGroupFamily.blsNativeROMScheme,
      OracleComp.runWith_bind, OracleComp.runWith_map, OracleComp.runWith_query,
      OracleComp.runWith_pure, PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def,
      Prod.map]; rfl
  · have hpos : 0 < r₁.tag ∧ r₁.tag - 1 < B + 1 := ⟨Nat.pos_of_ne_zero h0, by omega⟩
    set j : Fin (B + 1) := ⟨r₁.tag - 1, hpos.2⟩
    have hspl : (List.ofFn fun i => (h2₁ i).val).take (r₁.tag - 1) ++
        (List.ofFn fun i => (h2₂ i).val).drop (r₁.tag - 1) =
        List.ofFn fun i => (Probability.Forking.splice j h2₁ h2₂ i).val := by
      rw [← Probability.Forking.ofFn_splice j (fun i => (h2₁ i).val) (fun i => (h2₂ i).val)]
      congr 1; funext i; dsimp only [Probability.Forking.splice]; split_ifs <;> rfl
    simp only [h0, ↓reduceIte, hpos.1, hpos.2, and_self, ↓reduceDIte, hspl,
      ProbOracleComp.runWith_map, PMF.bind_map, Function.comp_def,
      DecodablePairingGroupFamily.blsNativeROMScheme, OracleComp.runWith_bind,
      OracleComp.runWith_map, OracleComp.runWith_query, OracleComp.runWith_pure,
      PMF.map_bind, PMF.map_comp, PMF.pure_map, Prod.map, id_eq]
    have hp2 := runWith_blsLogged_hessForkPass P d s machine (c := c) (e := e)
      (encC := encC) (encD := encD) hencLim n (List.ofFn coins)
      simA simV (Probability.Forking.splice j h2₁ h2₂) h1' pairs'
    have hrew :
        (ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
          (hessForkPass P machine c e encC encD
            ⟨n, d, mpkWord, List.ofFn coins, List.ofFn fun i => (simA i).val,
              List.ofFn fun i => (simV i).val,
              List.ofFn fun i => (Probability.Forking.splice j h2₁ h2₂ i).val⟩) (h1', pairs')).bind
          (fun q => (ROMSignature.oracle (P.G₀.Carrier d) r₁.idStar q.2.1).map fun qid =>
            let sigW := hessExtractKeyWord P.toPairingGroupFamily d r₁.uWord r₁.vWord
              q.1.uWord q.1.vWord
            (P.isElem₀ (d, sigW) && decide (P.pairEncoded (d, P.G₀.encode d qid.1, mpkWord) =
              P.pairEncoded (d, sigW, P.G₁.encode d (P.G₁.generator d)))) &&
              !(q.2.2.map Prod.fst).contains r₁.idStar) =
        ((ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
          (hessForkPass P machine c e encC encD
            ⟨n, d, mpkWord, List.ofFn coins, List.ofFn fun i => (simA i).val,
              List.ofFn fun i => (simV i).val,
              List.ofFn fun i => (Probability.Forking.splice j h2₁ h2₂ i).val⟩) (h1', pairs')).map
          fun p => (p.1, p.2.1, p.2.2.map Prod.fst)).bind fun q =>
            (ROMSignature.oracle (P.G₀.Carrier d) r₁.idStar q.2.1).map fun qid =>
              let sigW := hessExtractKeyWord P.toPairingGroupFamily d r₁.uWord r₁.vWord
                q.1.uWord q.1.vWord
              (P.isElem₀ (d, sigW) && decide (P.pairEncoded (d, P.G₀.encode d qid.1, mpkWord) =
                P.pairEncoded (d, sigW, P.G₁.encode d (P.G₁.generator d)))) &&
                !q.2.2.contains r₁.idStar := by
      rw [PMF.bind_map]; rfl
    rw [hrew, hp2, PMF.bind_map]; rfl

private theorem hessBlsForgerBody_eq_twoPass (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    {B c e encC encD : ℕ}
    (hencLim : ∀ x : P.G₀.Carrier d,
      (P.G₀.encode d x).length ≤ encLim encC encD P.toPairingGroupFamily d)
    (s : ZMod (P.G₀.order d)) (coins : BitString B)
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d)) :
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let inp := encProd encUnary encBits (n, mpkWord)
    let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
      ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp
    (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
      (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) []).map Prod.fst =
    hessBlsForgerBody P n d machine c e encC encD s (List.ofFn coins)
      (List.ofFn fun i => (simA i).val) (List.ofFn fun i => (simV i).val)
      (List.ofFn fun i => (h2₁ i).val) (List.ofFn fun i => (h2₂ i).val) := by
  intro mpkWord inp prog
  dsimp only [hessBlsForgerBody]
  simp only [ProbOracleComp.runWith_bind, PMF.bind_bind]
  have hp1 := runWith_blsLogged_hessForkPass P d s machine (c := c) (e := e)
    (encC := encC) (encD := encD) hencLim n (List.ofFn coins) simA simV h2₁ [] []
  have hLHS :
      (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ prog) []).map Prod.fst =
      ((OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessPassH1Prog P d s simA simV h2₁ prog) []).map
        fun p => (p.1.1, p.2, p.1.2 ++ ([] : List (List Bool × List Bool)).map Prod.fst)).bind
        fun q =>
          (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
            (if h : 0 < q.1.tag ∧ q.1.tag - 1 < B + 1 then
              let j : Fin (B + 1) := ⟨q.1.tag - 1, h.2⟩
              do
                let (r₂, ext₂) ← hessPassH1Prog P d s simA simV
                  (Probability.Forking.splice j h2₁ h2₂) prog
                let sigW := hessExtractKeyWord P.toPairingGroupFamily d q.1.uWord q.1.vWord
                  r₂.uWord r₂.vWord
                let qid ← OracleComp.query q.1.idStar
                let ver := P.isElem₀ (d, sigW) &&
                  decide (P.pairEncoded (d, P.G₀.encode d qid, mpkWord) =
                    P.pairEncoded (d, sigW, P.G₁.encode d (P.G₁.generator d)))
                return ver && !(ext₂ ++ q.2.2).contains q.1.idStar
            else do
              let qid ← OracleComp.query ([] : List Bool)
              let ver := P.isElem₀ (d, []) &&
                decide (P.pairEncoded (d, P.G₀.encode d qid, mpkWord) =
                  P.pairEncoded (d, [], P.G₁.encode d (P.G₁.generator d)))
              return ver && !q.2.2.contains ([] : List Bool)) q.2.1).map Prod.fst := by
    simp only [hessTwoPassH1Prog, OracleComp.runWith_bind, PMF.map_bind, PMF.bind_map,
      List.map_nil, List.append_nil, Function.comp_def]; rfl
  rw [hLHS, ← hp1, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun q hq => ?_
  have hqTag : q.1.tag ≤ B + 1 := by
    have hmem : (q.1, q.2.1, q.2.2.map Prod.fst) ∈
        ((ProbOracleComp.runWith (blsLoggedHandler P.toPairingGroupFamily d s)
          (hessForkPass P machine c e encC encD
            ⟨n, d, mpkWord, List.ofFn coins, List.ofFn fun i => (simA i).val,
              List.ofFn fun i => (simV i).val, List.ofFn fun i => (h2₁ i).val⟩) ([], [])).map
          fun p => (p.1, p.2.1, p.2.2.map Prod.fst)).support := by
      rw [PMF.mem_support_map_iff]; exact ⟨q, hq, rfl⟩
    rw [hp1, PMF.mem_support_map_iff] at hmem
    obtain ⟨p, hp, hEq⟩ := hmem
    rw [← congrArg Prod.fst hEq]
    exact hessPassH1From_tag_le P d s simA simV h2₁ prog ⟨[], [], [], 0, 0⟩ [] p
      (fun _ h => False.elim (List.not_mem_nil h)) hp
  exact (runWith_blsLogged_hessTwoPass_branch P n d machine hencLim s coins simA simV h2₁ h2₂
    q.1 q.2.1 q.2.2 hqTag).symm

private theorem hessIdealBlsGame_closeTo_sampleExp_banks (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD encC encD n : ℕ)
    (hencLim : ∀ x : P.G₀.Carrier d,
      (P.G₀.encode d x).length ≤ encLim encC encD P.toPairingGroupFamily d) :
    let B := savedCoinBudget c e keyC keyD n
    CloseTo
      (hessIdealBlsGame P d machine c e keyC keyD n)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        (BitString.uniformList B).bind fun coins =>
          (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simA =>
            (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simV =>
              (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind fun h2₁ =>
                (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind
                  fun h2₂ => hessBlsForgerBody P n d machine c e encC encD s coins
                    simA simV h2₁ h2₂)
      ((4 * B + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0∞)) := by
  intro B
  have hclB := closeTo_replicate_sampleExp P.toPairingGroupFamily n d B
  have hclB1 := closeTo_replicate_sampleExp P.toPairingGroupFamily n d (B + 1)
  unfold hessIdealBlsGame
  refine CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun s _ => ?_
  rw [show BitString.uniformList B = (PMF.uniformOfFintype (BitString B)).map List.ofFn from rfl,
    PMF.bind_map]
  refine CloseTo.bind_right (PMF.uniformOfFintype (BitString B)) fun coins _ => ?_
  simp_rw [hessBlsForgerBody_eq_twoPass P n d machine hencLim]
  have hRrew :
      ((ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simA =>
        (ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).bind fun simV =>
          (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind fun h2₁ =>
            (ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).bind fun h2₂ =>
              hessBlsForgerBody P n d machine c e encC encD s (List.ofFn coins)
                simA simV h2₁ h2₂) =
      ((ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).map
          (List.map (· % P.G₀.order d))).bind fun simA =>
        ((ProbComp.eval (OracleComp.replicate B (P.G₀.sampleExp n d))).map
            (List.map (· % P.G₀.order d))).bind fun simV =>
          ((ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).map
              (List.map (· % P.G₀.order d))).bind fun h2₁ =>
            ((ProbComp.eval (OracleComp.replicate (B + 1) (P.G₀.sampleExp n d))).map
                (List.map (· % P.G₀.order d))).bind fun h2₂ =>
              hessBlsForgerBody P n d machine c e encC encD s (List.ofFn coins)
                simA simV h2₁ h2₂ := by
    simp only [PMF.bind_map]
    exact PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_congr_on_support _ _ _ fun _ _ =>
      PMF.bind_congr_on_support _ _ _ fun _ _ => PMF.bind_congr_on_support _ _ _ fun _ _ =>
        hessBlsForgerBody_mod_eq P n d machine c e encC encD s _ _ _ _ _
  have hLrew :
      ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
            (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
              hessBlsForgerBody P n d machine c e encC encD s (List.ofFn coins)
                (List.ofFn fun i => (simA i).val) (List.ofFn fun i => (simV i).val)
                (List.ofFn fun i => (h2₁ i).val) (List.ofFn fun i => (h2₂ i).val)) =
      ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).map
          fun f => List.ofFn fun i => (f i).val).bind fun simA =>
        ((PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).map
            fun f => List.ofFn fun i => (f i).val).bind fun simV =>
          ((PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).map
              fun f => List.ofFn fun i => (f i).val).bind fun h2₁ =>
            ((PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).map
                fun f => List.ofFn fun i => (f i).val).bind fun h2₂ =>
              hessBlsForgerBody P n d machine c e encC encD s (List.ofFn coins)
                simA simV h2₁ h2₂ := by
    simp only [PMF.bind_map, Function.comp_def]
  dsimp only [Function.comp_def]
  rw [hLrew, hRrew]
  refine (hclB.bind fun _ _ => hclB.bind fun _ _ => hclB1.bind fun _ _ => hclB1.bind_left _).mono ?_
  exact le_of_eq (by push_cast; ring)

private theorem wordEufCmaGame_hessToBlsForger_eq_ideal_banks (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD encC encD n : ℕ)
    (hencLim : ∀ x : P.G₀.Carrier (description n),
      (P.G₀.encode (description n) x).length ≤
        encLim encC encD P.toPairingGroupFamily (description n)) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    CloseTo
      (hessIdealBlsGame P d machine c e keyC keyD n)
      (wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (hessToBlsForger P description machine c e keyC keyD encC encD n))
      ((((4 * B + 3 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro d B
  have hstep1 := wordEufCmaGame_hessToBlsForger_closeTo_uniform_key P description machine
    c e keyC keyD encC encD n
  have hstep2 := hessIdealBlsGame_closeTo_sampleExp_banks P d machine c e keyC keyD encC encD n
    hencLim
  refine (hstep2.trans hstep1).mono ?_
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  exact le_of_eq (by rw [div_eq_mul_inv, div_eq_mul_inv]; push_cast; ring)

/-- Game 2 (simulated signing) for a fixed compiled saved-coin machine `machine`. -/
private noncomputable def hessSimGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ) : Game :=
  let B := savedCoinBudget c e keyC keyD n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (BitString.uniformList B).bind fun coins =>
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      let inp := encProd encUnary encBits (n, mpkWord)
      let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
        (coins.take (c * (inp.length + 1) ^ e)) inp
      (OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) prog ([], [], [], [])).bind
        fun p => hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2)

private theorem hessRunCoins_isQueryBounded (P : PairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ) (s : ZMod (P.G₀.order d)) (coins : List Bool)
    (hkeyLen : (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD)
    (hclk : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤ savedCoinBudget c e keyC keyD n) :
    let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    let inp := encProd encUnary encBits (n, mpkWord)
    OracleComp.IsQueryBounded
      (machine.runCoins
        (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
          (op, w))
        (coins.take (c * (inp.length + 1) ^ e)) inp)
      (savedCoinBudget c e keyC keyD n) := by
  intro mpkWord inp
  have hcost := machine.isCostBounded_runCoins
    (cost := fun _ : HessOracleOp × List Bool => 1)
    (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
    1 (fun op w => OracleComp.IsCostBounded.query (op, w))
    (coins.take (c * (inp.length + 1) ^ e)) inp
  exact hcost.mono (by rw [mul_one]; exact (List.length_take_le _ _).trans (hclk mpkWord hkeyLen))

private theorem hessDetPass_tag_le (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (s : ZMod (P.G₀.order d)) {B : ℕ}
    (simA simV : Fin B → ZMod (P.G₀.order d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d))
    (f : List Bool → P.G₀.Carrier d)
    (prog : OracleComp (fun _ : HessOracleOp × List Bool => List Bool) (List Bool))
    (hb : OracleComp.IsQueryBounded prog B) :
    let p := hessDetLoop P.toPairingGroupFamily d s simA simV h2 f prog ⟨[], [], [], 0, 0⟩
    (hessDetFinish P d s simA simV h2 f p.1 p.2).1.tag ≤ B + 1 := by
  intro p
  have hinv0 : HessForkTableInv P.toPairingGroupFamily d h2 ⟨[], [], [], 0, 0⟩ :=
    ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  have hinv := (hessDetLoop_inv P.toPairingGroupFamily d s simA simV h2 f prog hb _ hinv0).1
  unfold hessDetFinish hessForkFinishPost; dsimp only
  split_ifs
  · cases hfind : p.2.h2Table.find? _ with
    | some e =>
        dsimp only
        rcases hinv.entries e (List.mem_of_find?_eq_some hfind) with ⟨h0, _⟩ | ⟨j, htj, _, _⟩
        · omega
        · omega
    | none =>
        by_cases hlt : p.2.h2Count < B + 1
        · simp only [hessSimCaller, List.getElem?_ofFn, hlt, ↓reduceDIte]
          exact Nat.succ_le_of_lt hlt
        · simp only [hessSimCaller, List.getElem?_ofFn, hlt, ↓reduceDIte]; exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem decide_tag_ne_zero_eq_isSome (tag B : ℕ) (htb : tag ≤ B + 1) :
    decide (tag ≠ 0) =
      (if h : 0 < tag ∧ tag - 1 < B + 1 then
        some (⟨tag - 1, h.2⟩ : Fin (B + 1)) else none).isSome := by
  cases tag with
  | zero => simp
  | succ t =>
      have hlt : t ≤ B := by omega
      simp [hlt]

private theorem hessSimGame_eq_forking_accept (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ)
    (dom : Finset (List Bool))
    (hqb : ∀ (s : ZMod (P.G₀.order d)) (coins : BitString (savedCoinBudget c e keyC keyD n)),
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      let inp := encProd encUnary encBits (n, mpkWord)
      OracleComp.IsQueryBounded
        (machine.runCoins
          (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
            (op, w))
          ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp)
        (savedCoinBudget c e keyC keyD n))
    (hq1 : ∀ (s : ZMod (P.G₀.order d)) (coins : BitString (savedCoinBudget c e keyC keyD n))
      (simA simV : Fin (savedCoinBudget c e keyC keyD n) → ZMod (P.G₀.order d))
      (h2 : Fin (savedCoinBudget c e keyC keyD n + 1) → ZMod (P.G₀.order d)),
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      let inp := encProd encUnary encBits (n, mpkWord)
      QueriesIn dom (hessPassH1Prog P d s simA simV h2
        (machine.runCoins
          (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
            (op, w))
          ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp))) :
    let B := savedCoinBudget c e keyC keyD n
    let First := ZMod (P.G₀.order d) × BitString B ×
      (Fin B → ZMod (P.G₀.order d)) × (Fin B → ZMod (P.G₀.order d))
    let liftF (fDom : dom → P.G₀.Carrier d) : List Bool → P.G₀.Carrier d :=
      fun q => if hq : q ∈ dom then fDom ⟨q, hq⟩ else 0
    let A (st : First × (dom → P.G₀.Carrier d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :=
      let inp := encProd encUnary encBits (n, P.G₁.encode d (st.1.1 • P.G₁.generator d))
      hessDetPass P d st.1.1 st.1.2.2.1 st.1.2.2.2 (liftF st.2)
        (machine.runCoins (fun op w => OracleComp.query (op, w))
          ((List.ofFn st.1.2.1).take (c * (inp.length + 1) ^ e)) inp) h2
    hessSimGame P d machine c e keyC keyD n =
      Probability.Forking.accept (PMF.uniformOfFintype (First × (dom → P.G₀.Carrier d))) A := by
  intro B First liftF A
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  unfold hessSimGame Probability.Forking.accept; dsimp only
  rw [show BitString.uniformList B = (PMF.uniformOfFintype (BitString B)).map List.ofFn from rfl]
  simp only [PMF.bind_map]
  let mkProg (s : ZMod (P.G₀.order d)) (coins : BitString B) :=
    let inp := encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d))
    machine.runCoins
      (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
      ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp
  change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (PMF.uniformOfFintype (BitString B)).bind fun coins =>
      (OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) (mkProg s coins)
        ([], [], [], [])).bind fun p =>
          hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
            (hessTripleDecoder.decode p.1, p.2)) = _
  have hpre : ∀ (s : ZMod (P.G₀.order d)) (coins : BitString B),
      ((OracleComp.runWith (hessSimOracle P.toPairingGroupFamily d s) (mkProg s coins)
        ([], [], [], [])).bind fun p =>
          hessGameFinish P d (P.G₁.encode d (s • P.G₁.generator d))
            (hessTripleDecoder.decode p.1, p.2)) =
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
          (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
            (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2 =>
              PMF.pure (A ((s, coins, simA, simV), fDom) h2).1.isSome := by
    intro s coins
    rw [← hessPassH1From_eq_simGame P d s (B := B) (mkProg s coins) (hqb s coins) []
      ⟨[], [], [], 0, 0⟩ [] (by dsimp only [B]; omega) (by dsimp only [B]; omega)
      ⟨rfl, fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _⟩]
    unfold hessPassH1Avg
    refine PMF.bind_congr_on_support _ _ _ fun simA _ =>
      PMF.bind_congr_on_support _ _ _ fun simV _ => ?_
    have hrand : ∀ h2 : Fin (B + 1) → ZMod (P.G₀.order d),
        (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
          (hessPassH1From P d s simA simV h2 (mkProg s coins) ⟨[], [], [], 0, 0⟩) []).map
          (fun p => decide (p.1.1.tag ≠ 0)) =
        (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
          PMF.pure (A ((s, coins, simA, simV), fDom) h2).1.isSome := by
      intro h2
      set p1 := hessPassH1Prog P d s simA simV h2 (mkProg s coins)
      have hm := map_fst_runWith_oracle_eq_uniform_fun dom p1 (hq1 s coins simA simV h2)
      rw [show hessPassH1From P d s simA simV h2 (mkProg s coins) ⟨[], [], [], 0, 0⟩ = p1 from rfl,
        show (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d)) p1 []).map
          (fun p => decide (p.1.1.tag ≠ 0)) =
          ((OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d)) p1 []).map Prod.fst).map
            fun r => decide (r.1.tag ≠ 0) by rw [PMF.map_comp]; rfl,
        hm [] 0, PMF.map_comp, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_on_support _ _ _ fun fDom _ => ?_
      dsimp only [Function.comp_def, A, hessDetPass, p1]
      rw [hessPassH1Prog, detRunOracle_hessPassH1From]
      exact congrArg PMF.pure (decide_tag_ne_zero_eq_isSome _ B
        (hessDetPass_tag_le P d s simA simV h2 (liftF fDom) (mkProg s coins) (hqb s coins)))
    simp_rw [hrand]; exact PMF.bind_comm _ _ _
  simp_rw [hpre]
  simp only [First, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map, Function.comp_def]

private theorem hessIdealBlsGame_eq_det_twoPass (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ)
    (dom : Finset (List Bool))
    (hq2 : ∀ (s : ZMod (P.G₀.order d)) (coins : BitString (savedCoinBudget c e keyC keyD n))
      (simA simV : Fin (savedCoinBudget c e keyC keyD n) → ZMod (P.G₀.order d))
      (h2₁ h2₂ : Fin (savedCoinBudget c e keyC keyD n + 1) → ZMod (P.G₀.order d)),
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      let inp := encProd encUnary encBits (n, mpkWord)
      QueriesIn dom (hessTwoPassH1Prog P d s simA simV h2₁ h2₂
        (machine.runCoins
          (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool)
            (op, w))
          ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp))) :
    let B := savedCoinBudget c e keyC keyD n
    let First := ZMod (P.G₀.order d) × BitString B ×
      (Fin B → ZMod (P.G₀.order d)) × (Fin B → ZMod (P.G₀.order d))
    let liftF (fDom : dom → P.G₀.Carrier d) : List Bool → P.G₀.Carrier d :=
      fun q => if hq : q ∈ dom then fDom ⟨q, hq⟩ else 0
    hessIdealBlsGame P d machine c e keyC keyD n =
      (PMF.uniformOfFintype (First × (dom → P.G₀.Carrier d))).bind fun st =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
            let inp := encProd encUnary encBits (n, P.G₁.encode d (st.1.1 • P.G₁.generator d))
            PMF.pure (detRunOracle (liftF st.2)
              (hessTwoPassH1Prog P d st.1.1 st.1.2.2.1 st.1.2.2.2 h2₁ h2₂
                (machine.runCoins (fun op w => OracleComp.query (op, w))
                  ((List.ofFn st.1.2.1).take (c * (inp.length + 1) ^ e)) inp))) := by
  intro B First liftF
  unfold hessIdealBlsGame
  let mkProg (s : ZMod (P.G₀.order d)) (coins : BitString B) :=
    let inp := encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d))
    machine.runCoins
      (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
      ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp
  change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (PMF.uniformOfFintype (BitString B)).bind fun coins =>
      (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simA =>
        (PMF.uniformOfFintype (Fin B → ZMod (P.G₀.order d))).bind fun simV =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
            (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
              (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
                (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins)) []).map Prod.fst) = _
  have hrand2 : ∀ (s : ZMod (P.G₀.order d)) (coins : BitString B)
      (simA simV : Fin B → ZMod (P.G₀.order d)) (h2₁ h2₂ : Fin (B + 1) → ZMod (P.G₀.order d)),
      (OracleComp.runWith (ROMSignature.oracle (P.G₀.Carrier d))
        (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins)) []).map Prod.fst =
      (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
        PMF.pure (detRunOracle (liftF fDom)
          (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins))) :=
    fun s coins simA simV h2₁ h2₂ => by
      rw [map_fst_runWith_oracle_eq_uniform_fun dom _ (hq2 s coins simA simV h2₁ h2₂),
        ← PMF.bind_pure_comp]; rfl
  simp_rw [hrand2]
  have hswap : ∀ (s : ZMod (P.G₀.order d)) (coins : BitString B)
      (simA simV : Fin B → ZMod (P.G₀.order d)),
      ((PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
          (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
            PMF.pure (detRunOracle (liftF fDom)
              (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins)))) =
      (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
        (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₁ =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
            PMF.pure (detRunOracle (liftF fDom)
              (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins))) := by
    intro s coins simA simV
    have h1 : ∀ h2₁,
        ((PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
          (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
            PMF.pure (detRunOracle (liftF fDom)
              (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins)))) =
        (PMF.uniformOfFintype (dom → P.G₀.Carrier d)).bind fun fDom =>
          (PMF.uniformOfFintype (Fin (B + 1) → ZMod (P.G₀.order d))).bind fun h2₂ =>
            PMF.pure (detRunOracle (liftF fDom)
              (hessTwoPassH1Prog P d s simA simV h2₁ h2₂ (mkProg s coins))) :=
      fun _ => PMF.bind_comm _ _ _
    simp_rw [h1]; exact PMF.bind_comm _ _ _
  simp_rw [hswap]
  simp only [First, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  rfl

/-- **Forking bound from Game 2 (`hessSimGame`) to `hessIdealBlsGame`**: combines presampling
(`hessPassH1From_eq_simGame`), lazy-oracle-to-random-function equivalence
(`map_fst_runWith_oracle_eq_uniform_fun`), `Probability.Forking.le_add_sqrt_fork`, and
deterministic key extraction (`detRunOracle_hessTwoPassH1Prog_of_fork`). -/
private theorem succProbability_hessSimGame_le_idealBlsGame (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD n : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order d),
      (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD)
    (hclk : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤ savedCoinBudget c e keyC keyD n) :
    let B := savedCoinBudget c e keyC keyD n
    (Game.succProbability (hessSimGame P d machine c e keyC keyD n) : ℝ) ≤
      ((B + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
        Real.sqrt (((B + 1 : ℕ) : ℝ) *
          (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ)) := by
  intro B
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let mkProg (s : ZMod (P.G₀.order d)) (coins : BitString B) :=
    let inp := encProd encUnary encBits (n, P.G₁.encode d (s • P.G₁.generator d))
    machine.runCoins
      (fun op w => OracleComp.query (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
      ((List.ofFn coins).take (c * (inp.length + 1) ^ e)) inp
  have hqb : ∀ s coins, OracleComp.IsQueryBounded (mkProg s coins) B := fun s coins =>
    hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s
      (List.ofFn coins) (hkeyLen s) hclk
  let First : Type := ZMod (P.G₀.order d) × BitString B ×
    (Fin B → ZMod (P.G₀.order d)) × (Fin B → ZMod (P.G₀.order d))
  let dom : Finset (List Bool) :=
    (Finset.univ : Finset (First × (Fin (B + 1) → ZMod (P.G₀.order d)) ×
      (Fin (B + 1) → ZMod (P.G₀.order d)))).biUnion fun p =>
      queryFinset (hessPassH1Prog P d p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1 (mkProg p.1.1 p.1.2.1)) ∪
      queryFinset (hessTwoPassH1Prog P d p.1.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2
        (mkProg p.1.1 p.1.2.1))
  let liftF (fDom : dom → P.G₀.Carrier d) : List Bool → P.G₀.Carrier d :=
    fun q => if hq : q ∈ dom then fDom ⟨q, hq⟩ else 0
  let firstPMF := PMF.uniformOfFintype (First × (dom → P.G₀.Carrier d))
  let A (st : First × (dom → P.G₀.Carrier d)) (h2 : Fin (B + 1) → ZMod (P.G₀.order d)) :=
    hessDetPass P d st.1.1 st.1.2.2.1 st.1.2.2.2 (liftF st.2) (mkProg st.1.1 st.1.2.1) h2
  have hfork := Probability.Forking.le_add_sqrt_fork firstPMF A
  rw [ZMod.card] at hfork
  have hacc := hessSimGame_eq_forking_accept P d machine c e keyC keyD n dom hqb
    fun s coins simA simV h2 => queriesIn_mono (fun q hq => Finset.mem_biUnion.mpr
      ⟨((s, coins, simA, simV), h2, h2), Finset.mem_univ _, Finset.mem_union_left _ hq⟩)
      (queriesIn_queryFinset _)
  have hblsEq := hessIdealBlsGame_eq_det_twoPass P d machine c e keyC keyD n dom
    fun s coins simA simV h2₁ h2₂ => queriesIn_mono (fun q hq => Finset.mem_biUnion.mpr
      ⟨((s, coins, simA, simV), h2₁, h2₂), Finset.mem_univ _, Finset.mem_union_right _ hq⟩)
      (queriesIn_queryFinset _)
  have hfrkLe : ((Probability.Forking.fork firstPMF A).map Option.isSome true).toReal ≤
      (Game.succProbability (hessIdealBlsGame P d machine c e keyC keyD n) : ℝ) := by
    rw [Game.coe_succProbability]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    rw [hblsEq]; unfold Probability.Forking.fork
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun st _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun h2₁ _ =>
        Probability.PMF.bind_apply_mono_on_support _ _ fun h2₂ _ => ?_
    cases hf : (Probability.Forking.onTapes A st h2₁ h2₂).isSome with
    | false => simp [PMF.pure_apply]
    | true =>
        have hdet := detRunOracle_hessTwoPassH1Prog_of_fork P d st.1.1 st.1.2.2.1 st.1.2.2.2
          (liftF st.2) (mkProg st.1.1 st.1.2.1) (hqb st.1.1 st.1.2.1) h2₁ h2₂ hf
        dsimp only [mkProg, liftF] at hdet
        change PMF.pure true true ≤ PMF.pure (detRunOracle _ _) true
        rw [hdet]
  rw [Game.coe_succProbability, hacc]
  exact hfork.trans (add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfrkLe
    (Nat.cast_nonneg _))))

/-- Game 1 (ideal uniform key + ideal uniform signing randomness) for saved-coin `machine`. -/
private noncomputable def hessIdealGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control HessOracleOp) (c e keyC keyD n : ℕ) : Game :=
  let B := savedCoinBudget c e keyC keyD n
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
    (BitString.uniformList B).bind fun coins =>
      let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
      let inp := encProd encUnary encBits (n, mpkWord)
      let prog := machine.runCoins (fun op w => OracleComp.query (op, w))
        (coins.take (c * (inp.length + 1) ^ e)) inp
      (OracleComp.runWith (hessIdealOracle P.toPairingGroupFamily d s) prog
        ([], [], [], [])).bind fun p =>
          hessGameFinish P d mpkWord (hessTripleDecoder.decode p.1, p.2)

private theorem closeTo_hessIBSEufIdCmaGame_idealGame (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : HessIBSForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order d),
      (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD)
    (hclk : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤ savedCoinBudget c e keyC keyD n)
    (hreplayEq : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : HessOracleOp × List Bool → StateT Store PMF (List Bool)) st,
      ProbOracleComp.runWith oracle (encHessForgery <$> A n d pk) st =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
              (encProd encUnary encBits (n, pk))) st) :
    let B := savedCoinBudget c e keyC keyD n
    CloseTo (hessIBSEufIdCmaGame P n d A) (hessIdealGame P d machine c e keyC keyD n)
      ((((B + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro B
  have hstep0 : CloseTo (hessIBSEufIdCmaGame P n d A)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
        (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (A n d mpkWord) ([], [], [], [])).bind fun out => hessGameFinish P d mpkWord out)
      (1 / 2 ^ n : ℝ≥0∞) := by
    unfold hessIBSEufIdCmaGame
    have hbind := (closeTo_hessSetupWord P.toPairingGroupFamily n d).bind_left fun keys =>
      (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d keys.2)
        (A n d keys.1) ([], [], [], [])).bind fun out => hessGameFinish P d keys.1 out
    rw [PMF.bind_map] at hbind
    simpa only [PMF.monad_bind_eq_bind, Function.comp_def,
      ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using hbind
  have hstep1 : CloseTo
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        let mpkWord := P.G₁.encode d (s • P.G₁.generator d)
        (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (A n d mpkWord) ([], [], [], [])).bind fun out => hessGameFinish P d mpkWord out)
      (hessIdealGame P d machine c e keyC keyD n) (B * (1 / 2 ^ n : ℝ≥0∞)) := by
    refine CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun s _ => ?_
    set mpkWord := P.G₁.encode d (s • P.G₁.generator d)
    have hdecA :
        ((ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (A n d mpkWord) ([], [], [], [])).bind fun out => hessGameFinish P d mpkWord out) =
        (ProbOracleComp.runWith (hessGameOracle P.toPairingGroupFamily n d (P.G₀.encScalar d s))
          (encHessForgery <$> A n d mpkWord) ([], [], [], [])).bind fun out =>
            hessGameFinish P d mpkWord (hessTripleDecoder.decode out.1, out.2) := by
      rw [ProbOracleComp.runWith_map, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun out _ => ?_
      dsimp only [Function.comp_def]
      exact congrArg (hessGameFinish P d mpkWord)
        (Prod.ext (hessTripleDecoder.decode_enc out.1).symm rfl)
    rw [hdecA, hreplayEq mpkWord (hkeyLen s), PMF.bind_bind]
    refine CloseTo.bind_right (BitString.uniformList B) fun coins _ => ?_
    have hlift :
        machine.runCoins (fun op w => ProbOracleComp.query
          (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
          (coins.take (c * ((encProd encUnary encBits (n, mpkWord)).length + 1) ^ e))
          (encProd encUnary encBits (n, mpkWord)) =
        OracleComp.liftRight (machine.runCoins (fun op w => OracleComp.query
          (spec := fun _ : HessOracleOp × List Bool => List Bool) (op, w))
          (coins.take (c * ((encProd encUnary encBits (n, mpkWord)).length + 1) ^ e))
          (encProd encUnary encBits (n, mpkWord))) := by
      rw [OracleComp.liftRight, OracleComp.substitute_eq_interpret,
        Turing.MultiTapePTM.interpret_runCoins]; rfl
    rw [hlift, ProbOracleComp.runWith_liftRight]
    exact (closeTo_runWith_of_inv (inv := fun _ _ => True) (ε := (1 / 2 ^ n : ℝ≥0∞))
      (fun _ q st _ => ⟨by simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one,
          ENNReal.coe_pow, ENNReal.coe_ofNat] using
          closeTo_hessGameOracle_ideal_step P.toPairingGroupFamily n d s q st,
        fun _ _ => trivial, fun _ _ => trivial⟩)
      (hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s coins
        (hkeyLen s) hclk)
      ([], [], [], []) trivial).bind_left _
  refine (hstep0.trans hstep1).mono ?_
  rw [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat]
  exact le_of_eq (by rw [div_eq_mul_inv, div_eq_mul_inv]; push_cast; ring)

/-- Game 0 (`hessIBSEufIdCmaGame`) is within `(B + 1) / 2 ^ n + B ^ 2 / q` of Game 2
(`hessSimGame`). -/
private theorem succProbability_hessIBSEufIdCmaGame_le_simGame (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : HessIBSForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control HessOracleOp)
    (c e keyC keyD : ℕ)
    (hkeyLen : ∀ s : ZMod (P.G₀.order d),
      (P.G₁.encode d (s • P.G₁.generator d)).length ≤ keyC * (n + 1) ^ keyD)
    (hclk : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e ≤ savedCoinBudget c e keyC keyD n)
    (hreplayEq : ∀ pk : List Bool, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : HessOracleOp × List Bool → StateT Store PMF (List Bool)) st,
      ProbOracleComp.runWith oracle (encHessForgery <$> A n d pk) st =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
              (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
              (encProd encUnary encBits (n, pk))) st) :
    let B := savedCoinBudget c e keyC keyD n
    (Game.succProbability (hessIBSEufIdCmaGame P n d A) : ℝ) ≤
      (Game.succProbability (hessSimGame P d machine c e keyC keyD n) : ℝ) +
        ((B + 1 : ℕ) : ℝ) / 2 ^ n + ((B * B : ℕ) : ℝ) / (P.G₀.order d : ℝ) := by
  intro B
  have h01 := closeTo_hessIBSEufIdCmaGame_idealGame P n d A machine c e keyC keyD
    hkeyLen hclk hreplayEq
  have h12 : CloseTo (hessIdealGame P d machine c e keyC keyD n)
      (hessSimGame P d machine c e keyC keyD n)
      ((((B * B : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have hcl : CloseTo (hessIdealGame P d machine c e keyC keyD n)
        (hessSimGame P d machine c e keyC keyD n)
        (((B * B : ℕ) : ℝ≥0∞) / (P.G₀.order d : ℝ≥0∞)) :=
      CloseTo.bind_right (PMF.uniformOfFintype (ZMod (P.G₀.order d))) fun s _ =>
        CloseTo.bind_right (BitString.uniformList B) fun coins _ =>
          (closeTo_runWith_hessIdeal_sim P.toPairingGroupFamily d s
            (hessRunCoins_isQueryBounded P.toPairingGroupFamily d machine c e keyC keyD n s coins
              (hkeyLen s) hclk)).bind_left _
    have hqne : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
    simpa only [ENNReal.coe_div hqne, ENNReal.coe_natCast] using hcl
  have ha01 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp h01))
  have ha12 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp h12))
  push_cast at ha01 ha12 ⊢
  linarith

end Cslib.Crypto.Protocols.HessIBS

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HessIBS
open Cslib.Crypto.Protocols.ROMSignature Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

private theorem hessIBSEufIdCma_negligible_bound (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc)
    (B : ℕ → ℕ) (hBpoly : PolynomiallyBounded B) (blsProb : ℕ → ℝ≥0)
    (hblsNeg : Negligible blsProb)
    (hinvQ : Negligible fun n => ((P.G₀.order (description n) : ℝ≥0))⁻¹) :
    Negligible fun n =>
      ((B n + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((B n * B n : ℕ) : ℝ≥0) * ((P.G₀.order (description n) : ℝ≥0))⁻¹ +
      ((B n + 1 : ℕ) : ℝ≥0) * ((P.G₀.order (description n) : ℝ≥0))⁻¹ +
      NNReal.sqrt (((B n + 1 : ℕ) : ℝ≥0) *
        (blsProb n + ((4 * B n + 3 : ℕ) : ℝ≥0) / 2 ^ n)) := by
  have h1 : Negligible fun n => ((B n + 1 : ℕ) : ℝ≥0) / 2 ^ n :=
    Negligible.polynomiallyBounded_div (by fun_prop) negligible_inv_two_pow
  have h2 : Negligible fun n =>
      ((B n * B n : ℕ) : ℝ≥0) * ((P.G₀.order (description n) : ℝ≥0))⁻¹ :=
    hinvQ.polynomiallyBounded_mul (by fun_prop)
  have h3 : Negligible fun n =>
      ((B n + 1 : ℕ) : ℝ≥0) * ((P.G₀.order (description n) : ℝ≥0))⁻¹ :=
    hinvQ.polynomiallyBounded_mul (by fun_prop)
  have h4 : Negligible fun n =>
      ((B n + 1 : ℕ) : ℝ≥0) * (blsProb n + ((4 * B n + 3 : ℕ) : ℝ≥0) / 2 ^ n) :=
    (hblsNeg.add (Negligible.polynomiallyBounded_div (by fun_prop)
      negligible_inv_two_pow)).polynomiallyBounded_mul (by fun_prop)
  exact ((h1.add h2).add h3).add h4.sqrt

/-- **Asymptotic adaptive EUF-ID-CMA security of word-level Hess IBS under co-CDH**:
if `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` holds for a polynomial-time computable
sequence of pairing-group descriptions `description`, then word-level Hess IBS
(`hessIBSEufIdCmaGame`) is adaptively existentially unforgeable under chosen-identity and
chosen-message attack (`HessIBSEufIdCma`) in the random-oracle model with zero additional hardness
assumptions. -/
theorem CoCDH.hessIBSEufIdCma (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    HessIBSEufIdCma P description := by
  intro A hA
  obtain ⟨encC, encD, hencLim⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨c₂, k₂, hlen₂⟩ := polyTime_length_le hdesc
  have hdescPoly : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr ⟨c₂, k₂, fun n => by
      simpa only [encUnary_apply, List.length_replicate] using hlen₂ n⟩
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁ by fun_prop)
  have hkeyLen : ∀ n (s : ZMod (P.G₀.order (description n))),
      (P.G₁.encode (description n) (s • P.G₁.generator (description n))).length ≤
        keyC * (n + 1) ^ keyD := fun n s => by
    have h2 : (P.G₀.encDesc (description n)).length ≤ c₂ * (n + 1) ^ k₂ := by
      simpa only [encUnary_apply, List.length_replicate] using hlen₂ n
    exact (hlen₁ _ _).trans ((Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left
      (Nat.succ_le_succ h2) k₁)).trans (hkeyBound n))
  have hA' : IsOraclePPT encHessForgery (fun n mpk => A n (description n) mpk) := by
    refine hA.preprocess (prepare := fun p : ℕ × List Bool => (p.1, description p.1, p.2)) ?_
    have hd : ComputableInPolyTime (fun p : ℕ × List Bool => description p.1)
        (encProd encUnary encBits) P.G₀.encDesc := hdesc.comp (by fun_prop)
    dsimp only [encHessInput]; fun_prop
  obtain ⟨k, Control, hfinite, machine, c, e, hreplay, hclk, hrun⟩ :=
    hA'.exists_savedCoins_of_length_le keyC keyD
  let blsForger := hessToBlsForger P description machine c e keyC keyD encC encD
  let blsProb (n : ℕ) : ℝ≥0 := Game.succProbability (wordEufCmaGame
    ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
    (P.blsNativeROMScheme n (description n)) (blsForger n))
  have hblsNeg : Negligible blsProb :=
    (CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescPoly).negligible
      blsForger (isOraclePPT_hessToBlsForger P hdesc machine c e keyC keyD encC encD hreplay)
  let B : ℕ → ℕ := savedCoinBudget c e keyC keyD
  refine negligible_of_le (hessIBSEufIdCma_negligible_bound P description B
    (polynomiallyBounded_savedCoinBudget c e keyC keyD) blsProb hblsNeg
    hCoCDH.cdh.negligible_inv_order) fun n => ?_
  rw [← NNReal.coe_le_coe]
  have h02 := succProbability_hessIBSEufIdCmaGame_le_simGame P n (description n) A machine
    c e keyC keyD (hkeyLen n) (hclk n) (hrun n)
  have hfork := succProbability_hessSimGame_le_idealBlsGame P (description n) machine
    c e keyC keyD n (hkeyLen n) (hclk n)
  have hblsStep := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp
      (wordEufCmaGame_hessToBlsForger_eq_ideal_banks P description machine
        c e keyC keyD encC encD n (fun x => hencLim (description n) x))))
  have hsqrt :
      Real.sqrt (((B n + 1 : ℕ) : ℝ) *
        (Game.succProbability (hessIdealBlsGame P (description n) machine c e keyC keyD n) : ℝ)) ≤
      Real.sqrt (((B n + 1 : ℕ) : ℝ) * ((blsProb n : ℝ) + ((4 * B n + 3 : ℕ) : ℝ) / 2 ^ n)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (by simpa only [blsProb, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
        NNReal.coe_ofNat] using hblsStep)
      (Nat.cast_nonneg _))
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_sqrt, div_eq_mul_inv] at h02 hfork hsqrt ⊢
  linarith

end Cslib.Crypto.PrimeOrderGroupFamily
