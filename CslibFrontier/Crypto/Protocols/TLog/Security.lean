/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.TLog.PolyTime.Core
import CslibFrontier.Crypto.Protocols.TLog.PolyTime
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Probabilistic Security Games and CRHF Reductions for RFC 6962 / Tiled Transparency Logs

This module lifts the deterministic collision extractors of
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog` and
`CslibFrontier.Crypto.Protocols.TLog.MerkleLog.Tree` to canonical probabilistic security games
(`Cslib.Crypto.Game`) with certified uniform strict-PPT reductions to setup-parameterized
collision resistance (`Cslib.Crypto.collisionGameFor`, `Cslib.Crypto.CollisionResistantForOn` in
`CslibFrontier.Crypto.Computational.CollisionResistant`).

Given a public setup distribution `setup : ℕ → PMF Param`, a parameterized bit-string hash family
`H : Param → List Bool → D` evaluated on byte strings via canonical 8-bit big-endian serialization
`byteHash H d xs := H d (encBytes xs)`, and an injective-pair digest serializer
`toBytes : D → List UInt8`, we formalize three standard transparency-log security games and prove
exact zero-loss reductions to `collisionGameFor`:

1. **Inclusion-forgery security (`tlogInclusionForgeryGame`, `TLogInclusionUnforgeable`):** the
   adversary outputs `(leaves, index, forgedLeaf, proof)` and wins iff `index < leaves.length`,
   `forgedLeaf ≠ leaves[index]`, and `verifyInclusion` accepts `forgedLeaf` against `mth leaves`.
   The explicit reduction `inclusionForgerToCollisionFinder` invokes `extractInclusionCollision`,
   achieves zero probability loss (`succProbability_tlogInclusionForgeryGame_le_collisionGameFor`),
   is certified uniform strict PPT (`isPPTOn_inclusionForgerToCollisionFinder`), and transfers
   `CollisionResistantForOn` to `TLogInclusionUnforgeable`
   (`inclusionUnforgeable_of_collisionResistantForOn`).
2. **Append-only consistency equivocation (`tlogConsistencyEquivocationGame`,
   `TLogConsistencySound`):** the adversary outputs `(firstLeaves, secondLeaves, proof)` and wins
   iff `0 < firstLeaves.length ≤ secondLeaves.length`, `firstLeaves` is not a prefix of
   `secondLeaves`, and `verifyConsistency` accepts `proof` between `mth firstLeaves` and
   `mth secondLeaves`. The explicit reduction `consistencyEquivocatorToCollisionFinder` invokes
   `extractConsistencyCollision`, achieves zero loss
   (`succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor`), is certified uniform
   strict PPT (`isPPTOn_consistencyEquivocatorToCollisionFinder`), and transfers
   `CollisionResistantForOn` to `TLogConsistencySound`
   (`consistencySound_of_collisionResistantForOn`).
3. **Tiled-log root collision resistance (`tlogTiledCollisionGame`,
   `TLogTiledRootCollisionResistant`):** for any tile height `1 ≤ tileHeight`, the adversary outputs
   two distinct leaf sequences with equal `c2sp.org/tlog-tiles` multi-level `tiledMth` roots.
   Combining `tiledMth_eq_mth` with `extractMthCollision` yields the zero-loss, strict-PPT reduction
   `tiledCollisionFinderToHashCollision`
   (`succProbability_tlogTiledCollisionGame_le_collisionGameFor`,
   `isPPTOn_tiledCollisionFinderToHashCollision`, and
   `tiledRootCollisionResistant_of_collisionResistantForOn`).

**Model scope.** Adversaries are uniform strict PPT (`IsPPTOn`) over `encProd encUnary encParam`
with byte strings serialized via `encBytes` and indices in unary (`encUnary`), matching
`CollisionResistantForOn` and `MerklePositionBinding`. The reductions assume only the standard
assumption `CollisionResistantForOn`, polynomial-time computability of `H` and `toBytes`, a
polynomial bound on `H`'s encoded digest length in `(encParam d).length`, digest pair-concatenation
injectivity `hpair`, and membership of byte-aligned inputs in `valid`. Fixed-length RFC 6962 digests
(e.g., 32-byte SHA-256) directly instantiate the concrete zero-loss bounds
`succProbability_*_le_collisionGameFor`, whereas the asymptotic `*_of_collisionResistantForOn`
theorems over a parameter-independent digest type `D` with global `hpair` require a variable-length
digest family with self-delimiting `toBytes` (e.g., `delimitedToBytes`).

## Main definitions

* `Cslib.Crypto.Protocols.TLog.InclusionForgeryOutput`,
  `Cslib.Crypto.Protocols.TLog.encInclusionForgeryOutput`,
  `Cslib.Crypto.Protocols.TLog.InclusionForger`,
  `Cslib.Crypto.Protocols.TLog.isInclusionForgery`,
  `Cslib.Crypto.Protocols.TLog.tlogInclusionForgeryGame`,
  `Cslib.Crypto.Protocols.TLog.TLogInclusionUnforgeable`,
  `Cslib.Crypto.Protocols.TLog.inclusionForgerToCollisionFinder`: inclusion-forgery game, security
  notion, and explicit collision reduction.
* `Cslib.Crypto.Protocols.TLog.ConsistencyEquivocationOutput`,
  `Cslib.Crypto.Protocols.TLog.encConsistencyEquivocationOutput`,
  `Cslib.Crypto.Protocols.TLog.ConsistencyEquivocator`,
  `Cslib.Crypto.Protocols.TLog.isConsistencyEquivocation`,
  `Cslib.Crypto.Protocols.TLog.tlogConsistencyEquivocationGame`,
  `Cslib.Crypto.Protocols.TLog.TLogConsistencySound`,
  `Cslib.Crypto.Protocols.TLog.consistencyEquivocatorToCollisionFinder`: append-only split-view
  consistency game, security notion, and explicit collision reduction.
* `Cslib.Crypto.Protocols.TLog.TiledCollisionOutput`,
  `Cslib.Crypto.Protocols.TLog.encTiledCollisionOutput`,
  `Cslib.Crypto.Protocols.TLog.TiledCollisionFinder`,
  `Cslib.Crypto.Protocols.TLog.isTiledCollision`,
  `Cslib.Crypto.Protocols.TLog.tlogTiledCollisionGame`,
  `Cslib.Crypto.Protocols.TLog.TLogTiledRootCollisionResistant`,
  `Cslib.Crypto.Protocols.TLog.tiledCollisionFinderToHashCollision`: tiled-log root collision game,
  security notion, and explicit collision reduction.

## Main results

* `Cslib.Crypto.Protocols.TLog.TLogInclusionUnforgeable.negligible`,
  `Cslib.Crypto.Protocols.TLog.TLogInclusionUnforgeable.of_negligible`,
  `Cslib.Crypto.Protocols.TLog.succProbability_tlogInclusionForgeryGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.TLog.isPPTOn_inclusionForgerToCollisionFinder`,
  `Cslib.Crypto.Protocols.TLog.inclusionUnforgeable_of_collisionResistantForOn`: inclusion-forgery
  API and zero-loss, certified PPT reduction to `CollisionResistantForOn`.
* `Cslib.Crypto.Protocols.TLog.TLogConsistencySound.negligible`,
  `Cslib.Crypto.Protocols.TLog.TLogConsistencySound.of_negligible`,
  `Cslib.Crypto.Protocols.TLog.succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.TLog.isPPTOn_consistencyEquivocatorToCollisionFinder`,
  `Cslib.Crypto.Protocols.TLog.consistencySound_of_collisionResistantForOn`: append-only consistency
  API and zero-loss, certified PPT reduction to `CollisionResistantForOn`.
* `Cslib.Crypto.Protocols.TLog.TLogTiledRootCollisionResistant.negligible`,
  `Cslib.Crypto.Protocols.TLog.TLogTiledRootCollisionResistant.of_negligible`,
  `Cslib.Crypto.Protocols.TLog.succProbability_tlogTiledCollisionGame_le_collisionGameFor`,
  `Cslib.Crypto.Protocols.TLog.isPPTOn_tiledCollisionFinderToHashCollision`,
  `Cslib.Crypto.Protocols.TLog.tiledRootCollisionResistant_of_collisionResistantForOn`: tiled-log
  root-collision API and zero-loss, certified PPT reduction (`1 ≤ tileHeight`) to
  `CollisionResistantForOn`.

## References

* [B. Laurie, A. Langley, E. Kasper, *Certificate Transparency*, RFC 6962][RFC6962],
  Sections 2.1, 2.1.1, and 2.1.2.
* [B. Laurie, E. Messeri, R. Stradling, *Certificate Transparency Version 2.0*,
  RFC 9162][RFC9162], Sections 2.1.3.2 and 2.1.4.2.
* [Community Cryptography Specification Project, *Transparency Log Proofs*][C2SPTLogProof],
  "Format" and "Verifying a tlog proof".
* [Community Cryptography Specification Project, *Tiled Transparency Logs*][C2SPTLogTiles],
  "Merkle Tree" and "Partial Tiles".
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.1.1 (Attack Game 8.1 and Definitions 8.1–8.2).
-/

public section

namespace Cslib.Crypto.Protocols.TLog

open Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared option-to-collision-pair helper -/

private def unwrapCollisionPair (opt : Option (List UInt8 × List UInt8)) :
    List Bool × List Bool :=
  opt.elim ([], []) fun uv => (encBytes uv.1, encBytes uv.2)

private theorem computableInPolyTime_unwrapCollisionPair :
    ComputableInPolyTime unwrapCollisionPair
      encByteCollisionOption (encProd encBits encBits) := by
  have _ : ComputableInPolyTime (fun xs : List UInt8 => encBytes xs) encBytes encBits :=
    computableInPolyTime_encBytes .id'
  realize_ppt [unwrapCollisionPair]

private theorem isCollisionFor_unwrapCollisionPair {Param D : Type} [DecidableEq D]
    {H : Param → List Bool → D} {valid : ℕ → Param → List Bool → Bool}
    {n : ℕ} {d : Param} {opt : Option (List UInt8 × List UInt8)}
    (hvalid : ∀ xs : List UInt8, valid n d (encBytes xs) = true)
    (hex : ∃ u v, opt = some (u, v) ∧ u ≠ v ∧ byteHash H d u = byteHash H d v) :
    isCollisionFor (Digest := fun _ => D) H valid n d
      (unwrapCollisionPair opt).1 (unwrapCollisionPair opt).2 = true := by
  obtain ⟨u, v, rfl, hne, heq⟩ := hex
  rw [isCollisionFor_eq_true_iff]
  exact ⟨hvalid u, hvalid v, encBytes.injective.ne hne, heq⟩

/-! ### Game 1: Log inclusion-forgery security -/

/-- Output of a transparency-log inclusion-forgery adversary: a committed leaf list `leaves`, a
zero-based target leaf position `index`, a claimed forged leaf `forgedLeaf`, and a claimed
RFC 6962 / `c2sp.org/tlog-proof` inclusion audit path `proof`. -/
@[ext]
structure InclusionForgeryOutput (D : Type) where
  /-- The committed log leaf sequence. -/
  leaves : List (List UInt8)
  /-- Zero-based target leaf index (encoded in unary). -/
  index : ℕ
  /-- Claimed forged leaf byte string at `index`. -/
  forgedLeaf : List UInt8
  /-- Claimed inclusion proof digests. -/
  proof : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `InclusionForgeryOutput D`: framed byte-string leaves, unary index, forged leaf
bytes, and framed digest proof list. -/
enc_structure encInclusionForgeryOutput (D : Type) (encD : D ↪ List Bool) :
    InclusionForgeryOutput D where
  leaves : (encList encBytes), index : encUnary, forgedLeaf : encBytes, proof : (encList encD)

/-- A transparency-log inclusion-forgery adversary receives the unary security parameter `n` and
public parameter `d : Param` and outputs an `InclusionForgeryOutput D`. -/
abbrev InclusionForger (Param D : Type) :=
  ℕ → Param → ProbComp (InclusionForgeryOutput D)

/-- Winning condition for the inclusion-forgery game: `out.index < out.leaves.length`,
`out.forgedLeaf ≠ out.leaves[out.index]`, and `verifyInclusion` accepts `out.forgedLeaf` against
`mth out.leaves`. -/
@[expose] def isInclusionForgery {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : InclusionForgeryOutput D) : Bool :=
  if hi : out.index < out.leaves.length then
    (out.forgedLeaf != out.leaves[out.index]) &&
      verifyInclusion H toBytes out.index out.leaves.length out.forgedLeaf out.proof
        (mth H toBytes out.leaves)
  else false

/-- Propositional characterization of `isInclusionForgery`. -/
@[simp]
theorem isInclusionForgery_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : InclusionForgeryOutput D} :
    isInclusionForgery H toBytes out = true ↔
      ∃ hi : out.index < out.leaves.length,
        out.forgedLeaf ≠ out.leaves[out.index] ∧
        verifyInclusion H toBytes out.index out.leaves.length out.forgedLeaf out.proof
          (mth H toBytes out.leaves) = true := by
  unfold isInclusionForgery
  split_ifs with hi
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩
  · simp [hi]

/-- **Log inclusion-forgery security game**: draw `d ← setup n`, run `adversary n d`, and accept
when its output satisfies `isInclusionForgery` under `byteHash H d`. -/
@[expose] noncomputable def tlogInclusionForgeryGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : InclusionForger Param D) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isInclusionForgery (byteHash H d) toBytes out

/-- Asymptotic inclusion unforgeability of RFC 6962 transparency logs under `H` and `setup`,
a notion novel to this library: every uniform strict-PPT `InclusionForger` wins
`tlogInclusionForgeryGame` with negligible probability. Follows from `CollisionResistantForOn` via
`inclusionUnforgeable_of_collisionResistantForOn`. -/
@[expose] def TLogInclusionUnforgeable {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) : Prop :=
  Game.Indistinguishable
    (tlogInclusionForgeryGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) (encInclusionForgeryOutput D encD)
        (fun p => adversary p.1 p.2))

section InclusionUnforgeableAPI

variable {Param D : Type} [DecidableEq D] {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
  {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}

/-- Inclusion unforgeability yields negligible winning probability for every strict PPT forger. -/
theorem TLogInclusionUnforgeable.negligible
    (h : TLogInclusionUnforgeable encParam encD setup H toBytes)
    (adversary : InclusionForger Param D)
    (hAdv : IsPPTOn (encProd encUnary encParam) (encInclusionForgeryOutput D encD)
      (fun p => adversary p.1 p.2)) :
    Negligible (fun n =>
      Game.succProbability (tlogInclusionForgeryGame setup H toBytes adversary n)) :=
  Game.Indistinguishable.negligible_succProbability h adversary hAdv

/-- Establish inclusion unforgeability by bounding every strict PPT forger's winning probability. -/
theorem TLogInclusionUnforgeable.of_negligible
    (h : ∀ adversary : InclusionForger Param D,
      IsPPTOn (encProd encUnary encParam) (encInclusionForgeryOutput D encD)
        (fun p => adversary p.1 p.2) →
      Negligible (fun n =>
        Game.succProbability (tlogInclusionForgeryGame setup H toBytes adversary n))) :
    TLogInclusionUnforgeable encParam encD setup H toBytes :=
  Game.Indistinguishable.of_negligible_succProbability h

end InclusionUnforgeableAPI

/-- Explicit collision-finding reduction from an `InclusionForger`: run `adversary n d` and invoke
`extractInclusionCollision`, serializing any extracted byte collision via `encBytes`. -/
def inclusionForgerToCollisionFinder {Param D : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : InclusionForger Param D) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractInclusionCollision (byteHash H d) toBytes
      out.leaves out.index out.forgedLeaf out.proof)

/-- **Zero-loss inclusion-forgery reduction**: for every security parameter `n` and every
`InclusionForger`, the inclusion-forgery winning probability is at most the `collisionGameFor`
winning probability of `inclusionForgerToCollisionFinder`. -/
theorem succProbability_tlogInclusionForgeryGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2))
    (adversary : InclusionForger Param D) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encBytes xs) = true) :
    Game.succProbability (tlogInclusionForgeryGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (inclusionForgerToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [tlogInclusionForgeryGame, collisionGameFor, Game.withSetup, collisionExperiment,
    inclusionForgerToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isInclusionForgery (byteHash H d) toBytes out
  · simp
  · obtain ⟨hi, hne, hver⟩ := isInclusionForgery_eq_true_iff.mp hwin
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractInclusionCollision_spec hpair hi hver hne)
    simp [hcol]

/-- **PPT efficiency witness for `inclusionForgerToCollisionFinder`**: if `H` and `toBytes` are
computable in polynomial time, `H`'s encoded digests are polynomially bounded in `encParam d`, and
`adversary` is uniform strict PPT, then `inclusionForgerToCollisionFinder H toBytes adversary` is
uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_inclusionForgerToCollisionFinder {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {adversary : InclusionForger Param D}
    (hAdv : IsPPTOn (encProd encUnary encParam) (encInclusionForgeryOutput D encD)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => inclusionForgerToCollisionFinder H toBytes adversary p.1 p.2) := by
  have hd := (ComputableInPolyTime.snd encUnary encParam).comp
    (ComputableInPolyTime.fst (encProd encUnary encParam) (encInclusionForgeryOutput D encD))
  have hout := ComputableInPolyTime.snd (encProd encUnary encParam)
    (encInclusionForgeryOutput D encD)
  exact hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (computableInPolyTime_extractInclusionCollision hH hDlen htoBytes hd
      (encInclusionForgeryOutput_leaves_polyTime D encD hout)
      (encInclusionForgeryOutput_index_polyTime D encD hout)
      (encInclusionForgeryOutput_forgedLeaf_polyTime D encD hout)
      (encInclusionForgeryOutput_proof_polyTime D encD hout)))

/-- **Asymptotic inclusion unforgeability from collision resistance**: if `H` is
`CollisionResistantForOn` under `setup` on a domain `valid` eventually containing all byte-aligned
inputs, `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests, and
digest pair concatenation `toBytes l ++ toBytes r` is injective, then RFC 6962 inclusion proofs
are unforgeable (`TLogInclusionUnforgeable`). -/
theorem inclusionUnforgeable_of_collisionResistantForOn {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encBytes xs) = true) :
    TLogInclusionUnforgeable encParam encD setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (inclusionForgerToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_inclusionForgerToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_tlogInclusionForgeryGame_le_collisionGameFor setup H toBytes valid hpair
        adversary n hn

/-! ### Game 2: Log append-only consistency equivocation (split-view) security -/

/-- Output of a transparency-log consistency-equivocation adversary: an earlier log `firstLeaves`,
a later log `secondLeaves`, and a claimed RFC 6962 / RFC 9162 consistency proof `proof`. -/
@[ext]
structure ConsistencyEquivocationOutput (D : Type) where
  /-- Claimed earlier log sequence `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Claimed later log sequence `L₂`. -/
  secondLeaves : List (List UInt8)
  /-- Claimed consistency proof digests. -/
  proof : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `ConsistencyEquivocationOutput D`: framed `L₁`, framed `L₂`, and framed proof
digests. -/
enc_structure encConsistencyEquivocationOutput (D : Type) (encD : D ↪ List Bool) :
    ConsistencyEquivocationOutput D where
  firstLeaves : (encList encBytes), secondLeaves : (encList encBytes), proof : (encList encD)

/-- A transparency-log consistency-equivocation adversary receives `(n, d)` and outputs a
`ConsistencyEquivocationOutput D`. -/
abbrev ConsistencyEquivocator (Param D : Type) :=
  ℕ → Param → ProbComp (ConsistencyEquivocationOutput D)

/-- Winning condition for the append-only consistency-equivocation game:
`0 < firstLeaves.length ≤ secondLeaves.length`, `firstLeaves` is not a prefix of `secondLeaves`,
and `verifyConsistency` accepts `proof` between `mth firstLeaves` and `mth secondLeaves`. -/
@[expose] def isConsistencyEquivocation {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (out : ConsistencyEquivocationOutput D) : Bool :=
  decide (0 < out.firstLeaves.length ∧ out.firstLeaves.length ≤ out.secondLeaves.length ∧
    out.firstLeaves ≠ out.secondLeaves.take out.firstLeaves.length) &&
    verifyConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
      (mth H toBytes out.firstLeaves) (mth H toBytes out.secondLeaves) out.proof

/-- Propositional characterization of `isConsistencyEquivocation`. -/
@[simp]
theorem isConsistencyEquivocation_eq_true_iff {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {out : ConsistencyEquivocationOutput D} :
    isConsistencyEquivocation H toBytes out = true ↔
      0 < out.firstLeaves.length ∧ out.firstLeaves.length ≤ out.secondLeaves.length ∧
      out.firstLeaves ≠ out.secondLeaves.take out.firstLeaves.length ∧
      verifyConsistency H toBytes out.firstLeaves.length out.secondLeaves.length
        (mth H toBytes out.firstLeaves) (mth H toBytes out.secondLeaves) out.proof = true := by
  simp only [isConsistencyEquivocation, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **Log append-only consistency equivocation game**: draw `d ← setup n`, run `adversary n d`,
and accept when its output satisfies `isConsistencyEquivocation` under `byteHash H d`. -/
@[expose] noncomputable def tlogConsistencyEquivocationGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : ConsistencyEquivocator Param D) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isConsistencyEquivocation (byteHash H d) toBytes out

/-- Asymptotic append-only consistency soundness of RFC 6962 transparency logs under `H` and
`setup`, a notion novel to this library: every uniform strict-PPT `ConsistencyEquivocator` wins
`tlogConsistencyEquivocationGame` with negligible probability. Follows from
`CollisionResistantForOn` via `consistencySound_of_collisionResistantForOn`. -/
@[expose] def TLogConsistencySound {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) : Prop :=
  Game.Indistinguishable
    (tlogConsistencyEquivocationGame setup H toBytes)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) (encConsistencyEquivocationOutput D encD)
        (fun p => adversary p.1 p.2))

section ConsistencySoundAPI

variable {Param D : Type} [DecidableEq D] {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
  {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}

/-- Append-only consistency soundness yields negligible winning probability for every strict PPT
equivocator. -/
theorem TLogConsistencySound.negligible
    (h : TLogConsistencySound encParam encD setup H toBytes)
    (adversary : ConsistencyEquivocator Param D)
    (hAdv : IsPPTOn (encProd encUnary encParam) (encConsistencyEquivocationOutput D encD)
      (fun p => adversary p.1 p.2)) :
    Negligible (fun n =>
      Game.succProbability (tlogConsistencyEquivocationGame setup H toBytes adversary n)) :=
  Game.Indistinguishable.negligible_succProbability h adversary hAdv

/-- Establish append-only consistency soundness by bounding every strict PPT equivocator's winning
probability. -/
theorem TLogConsistencySound.of_negligible
    (h : ∀ adversary : ConsistencyEquivocator Param D,
      IsPPTOn (encProd encUnary encParam) (encConsistencyEquivocationOutput D encD)
        (fun p => adversary p.1 p.2) →
      Negligible (fun n =>
        Game.succProbability (tlogConsistencyEquivocationGame setup H toBytes adversary n))) :
    TLogConsistencySound encParam encD setup H toBytes :=
  Game.Indistinguishable.of_negligible_succProbability h

end ConsistencySoundAPI

/-- Explicit collision-finding reduction from a `ConsistencyEquivocator`: run `adversary n d` and
invoke `extractConsistencyCollision`, serializing any extracted byte collision via `encBytes`. -/
def consistencyEquivocatorToCollisionFinder {Param D : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : ConsistencyEquivocator Param D) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractConsistencyCollision (byteHash H d) toBytes
      out.firstLeaves out.secondLeaves out.proof)

/-- **Zero-loss consistency-equivocation reduction**: for every security parameter `n` and every
`ConsistencyEquivocator`, the split-view equivocation probability is at most the
`collisionGameFor` winning probability of `consistencyEquivocatorToCollisionFinder`. -/
theorem succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool)
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2))
    (adversary : ConsistencyEquivocator Param D) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encBytes xs) = true) :
    Game.succProbability (tlogConsistencyEquivocationGame setup H toBytes adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (consistencyEquivocatorToCollisionFinder H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [tlogConsistencyEquivocationGame, collisionGameFor, Game.withSetup,
    collisionExperiment, consistencyEquivocatorToCollisionFinder, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isConsistencyEquivocation (byteHash H d) toBytes out
  · simp
  · obtain ⟨_, _, hne, hver⟩ := isConsistencyEquivocation_eq_true_iff.mp hwin
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractConsistencyCollision_spec hpair hver hne)
    simp [hcol]

/-- **PPT efficiency witness for `consistencyEquivocatorToCollisionFinder`**: if `H` and `toBytes`
are computable in polynomial time, `H`'s encoded digests are polynomially bounded in `encParam d`,
and `adversary` is uniform strict PPT, then `consistencyEquivocatorToCollisionFinder` is uniform
strict PPT. -/
@[program_certificate]
theorem isPPTOn_consistencyEquivocatorToCollisionFinder {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {adversary : ConsistencyEquivocator Param D}
    (hAdv : IsPPTOn (encProd encUnary encParam) (encConsistencyEquivocationOutput D encD)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => consistencyEquivocatorToCollisionFinder H toBytes adversary p.1 p.2) := by
  have hd := (ComputableInPolyTime.snd encUnary encParam).comp
    (ComputableInPolyTime.fst (encProd encUnary encParam)
      (encConsistencyEquivocationOutput D encD))
  have hout := ComputableInPolyTime.snd (encProd encUnary encParam)
    (encConsistencyEquivocationOutput D encD)
  exact hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (computableInPolyTime_extractConsistencyCollision hH hDlen htoBytes hd
      (encConsistencyEquivocationOutput_firstLeaves_polyTime D encD hout)
      (encConsistencyEquivocationOutput_secondLeaves_polyTime D encD hout)
      (encConsistencyEquivocationOutput_proof_polyTime D encD hout)))

/-- **Asymptotic append-only consistency soundness from collision resistance**: if `H` is
`CollisionResistantForOn` under `setup` on a domain `valid` eventually containing all byte-aligned
inputs, `H` and `toBytes` are polynomial-time with polynomially bounded encoded digests, and
digest pair concatenation is injective, then RFC 6962 consistency proofs are split-view sound
(`TLogConsistencySound`). -/
theorem consistencySound_of_collisionResistantForOn {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool}
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encBytes xs) = true) :
    TLogConsistencySound encParam encD setup H toBytes :=
  hCR.of_eventually_succProbability_reduction
    (consistencyEquivocatorToCollisionFinder H toBytes)
    (fun _ hAdv => isPPTOn_consistencyEquivocatorToCollisionFinder hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor setup H toBytes valid
        hpair adversary n hn

/-! ### Game 3: Tiled-log root collision security (`c2sp.org/tlog-tiles`) -/

/-- Output of a tiled-log root-collision adversary: two candidate byte-string leaf lists. -/
@[ext]
structure TiledCollisionOutput where
  /-- First candidate log `L₁`. -/
  firstLeaves : List (List UInt8)
  /-- Second candidate log `L₂`. -/
  secondLeaves : List (List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `TiledCollisionOutput`: framed `L₁` followed by framed `L₂`. -/
enc_structure encTiledCollisionOutput : TiledCollisionOutput where
  firstLeaves : (encList encBytes), secondLeaves : (encList encBytes)

/-- A tiled-log root-collision finder receives `(n, d)` and outputs a `TiledCollisionOutput`. -/
abbrev TiledCollisionFinder (Param : Type) :=
  ℕ → Param → ProbComp TiledCollisionOutput

/-- Winning condition for the tiled-log root-collision game: `firstLeaves ≠ secondLeaves` while
their `c2sp.org/tlog-tiles` height-`tileHeight` tiled roots agree. -/
@[expose] def isTiledCollision {D : Type*} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (tileHeight : ℕ) (out : TiledCollisionOutput) : Bool :=
  decide (out.firstLeaves ≠ out.secondLeaves ∧
    tiledMth H toBytes tileHeight out.firstLeaves =
      tiledMth H toBytes tileHeight out.secondLeaves)

/-- Propositional characterization of `isTiledCollision`. -/
@[simp]
theorem isTiledCollision_eq_true_iff {D : Type*} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} {tileHeight : ℕ} {out : TiledCollisionOutput} :
    isTiledCollision H toBytes tileHeight out = true ↔
      out.firstLeaves ≠ out.secondLeaves ∧
      tiledMth H toBytes tileHeight out.firstLeaves =
        tiledMth H toBytes tileHeight out.secondLeaves := by
  simp only [isTiledCollision, decide_eq_true_eq]

/-- **Tiled-log root-collision game**: draw `d ← setup n`, run `adversary n d`, and accept when
its two distinct logs yield the same height-`tileHeight` `tiledMth` root under `byteHash H d`. -/
@[expose] noncomputable def tlogTiledCollisionGame {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (tileHeight : ℕ) (adversary : TiledCollisionFinder Param) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isTiledCollision (byteHash H d) toBytes tileHeight out

/-- Asymptotic root collision resistance of `c2sp.org/tlog-tiles` height-`tileHeight` tiled logs
under `H` and `setup`, a notion novel to this library: every uniform strict-PPT
`TiledCollisionFinder` wins `tlogTiledCollisionGame` with negligible probability. Follows from
`CollisionResistantForOn` (for `1 ≤ tileHeight`) via
`tiledRootCollisionResistant_of_collisionResistantForOn`. -/
@[expose] def TLogTiledRootCollisionResistant {Param D : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
    (H : Param → List Bool → D) (toBytes : D → List UInt8) (tileHeight : ℕ) : Prop :=
  Game.Indistinguishable
    (tlogTiledCollisionGame setup H toBytes tileHeight)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam) encTiledCollisionOutput
        (fun p => adversary p.1 p.2))

section TiledCollisionAPI

variable {Param D : Type} [DecidableEq D] {encParam : Param ↪ List Bool}
  {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8} {tileHeight : ℕ}

/-- Tiled-log root collision resistance yields negligible winning probability for every strict PPT
collision finder. -/
theorem TLogTiledRootCollisionResistant.negligible
    (h : TLogTiledRootCollisionResistant encParam setup H toBytes tileHeight)
    (adversary : TiledCollisionFinder Param)
    (hAdv : IsPPTOn (encProd encUnary encParam) encTiledCollisionOutput
      (fun p => adversary p.1 p.2)) :
    Negligible (fun n =>
      Game.succProbability (tlogTiledCollisionGame setup H toBytes tileHeight adversary n)) :=
  Game.Indistinguishable.negligible_succProbability h adversary hAdv

/-- Establish tiled-log root collision resistance by bounding every strict PPT finder's winning
probability. -/
theorem TLogTiledRootCollisionResistant.of_negligible
    (h : ∀ adversary : TiledCollisionFinder Param,
      IsPPTOn (encProd encUnary encParam) encTiledCollisionOutput
        (fun p => adversary p.1 p.2) →
      Negligible (fun n =>
        Game.succProbability (tlogTiledCollisionGame setup H toBytes tileHeight adversary n))) :
    TLogTiledRootCollisionResistant encParam setup H toBytes tileHeight :=
  Game.Indistinguishable.of_negligible_succProbability h

end TiledCollisionAPI

/-- Explicit collision-finding reduction from a `TiledCollisionFinder`: run `adversary n d` and
invoke `extractMthCollision`, serializing any extracted byte collision via `encBytes`. -/
def tiledCollisionFinderToHashCollision {Param D : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : TiledCollisionFinder Param) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractMthCollision (byteHash H d) toBytes
      out.firstLeaves out.secondLeaves)

/-- **Zero-loss tiled-log root-collision reduction**: for every `1 ≤ tileHeight`, security
parameter `n`, and `TiledCollisionFinder`, combining `tiledMth_eq_mth` with
`extractMthCollision_spec` bounds the tiled-log root-collision probability by the
`collisionGameFor` winning probability of `tiledCollisionFinderToHashCollision`. -/
theorem succProbability_tlogTiledCollisionGame_le_collisionGameFor
    {Param D : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool) {tileHeight : ℕ} (hTile : 1 ≤ tileHeight)
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2))
    (adversary : TiledCollisionFinder Param) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encBytes xs) = true) :
    Game.succProbability (tlogTiledCollisionGame setup H toBytes tileHeight adversary n) ≤
      Game.succProbability (collisionGameFor (Digest := fun _ => D) setup H valid
        (tiledCollisionFinderToHashCollision H toBytes adversary) n) := by
  apply Game.succProbability_mono
  simp only [tlogTiledCollisionGame, collisionGameFor, Game.withSetup, collisionExperiment,
    tiledCollisionFinderToHashCollision, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun d hd =>
    PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases hwin : isTiledCollision (byteHash H d) toBytes tileHeight out
  · simp
  · obtain ⟨hne, htiled⟩ := isTiledCollision_eq_true_iff.mp hwin
    rw [tiledMth_eq_mth _ _ hTile, tiledMth_eq_mth _ _ hTile] at htiled
    have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
      (hvalid d hd) (extractMthCollision_spec hpair hne htiled)
    simp [hcol]

/-- **PPT efficiency witness for `tiledCollisionFinderToHashCollision`**: if `H` and `toBytes` are
computable in polynomial time, `H`'s encoded digests are polynomially bounded in `encParam d`, and
`adversary` is uniform strict PPT, then `tiledCollisionFinderToHashCollision` is uniform strict PPT.
-/
@[program_certificate]
theorem isPPTOn_tiledCollisionFinderToHashCollision {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    {adversary : TiledCollisionFinder Param}
    (hAdv : IsPPTOn (encProd encUnary encParam) encTiledCollisionOutput
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => tiledCollisionFinderToHashCollision H toBytes adversary p.1 p.2) := by
  have hd := (ComputableInPolyTime.snd encUnary encParam).comp
    (ComputableInPolyTime.fst (encProd encUnary encParam) encTiledCollisionOutput)
  have hout := ComputableInPolyTime.snd (encProd encUnary encParam) encTiledCollisionOutput
  exact hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (computableInPolyTime_extractMthCollision hH hDlen htoBytes hd
      (encTiledCollisionOutput_firstLeaves_polyTime hout)
      (encTiledCollisionOutput_secondLeaves_polyTime hout)))

/-- **Asymptotic tiled-log root collision resistance from hash collision resistance**: for every
tile height `1 ≤ tileHeight`, if `H` is `CollisionResistantForOn` under `setup` on a domain `valid`
eventually containing all byte-aligned inputs, `H` and `toBytes` are polynomial-time with
polynomially bounded encoded digests, and digest pair concatenation is injective, then
`c2sp.org/tlog-tiles` height-`tileHeight` tiled roots are collision-resistant
(`TLogTiledRootCollisionResistant`). -/
theorem tiledRootCollisionResistant_of_collisionResistantForOn {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool} {tileHeight : ℕ} (hTile : 1 ≤ tileHeight)
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encBytes)
    (hpair : Function.Injective (fun p : D × D => toBytes p.1 ++ toBytes p.2))
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encBytes xs) = true) :
    TLogTiledRootCollisionResistant encParam setup H toBytes tileHeight :=
  hCR.of_eventually_succProbability_reduction
    (tiledCollisionFinderToHashCollision H toBytes)
    (fun _ hAdv => isPPTOn_tiledCollisionFinderToHashCollision hH hDlen htoBytes hAdv)
    fun adversary _ => hvalid.mono fun n hn =>
      succProbability_tlogTiledCollisionGame_le_collisionGameFor setup H toBytes valid hTile hpair
        adversary n hn

/-! ### Checked non-vacuity and satisfiability witnesses -/

section SecurityWitnesses

-- Prefix-free byte encoding of bit strings (`false ↦ 0x02`, `true ↦ 0x03`, terminated by `0x04`)
-- so `toBytes l ++ toBytes r` is injective even for an injective hash `H () w = w`.
private def delimitedToBytes (w : List Bool) : List UInt8 :=
  w.map (fun b => if b then 0x03 else 0x02) ++ [0x04]

private theorem delimitedToBytes_pair_injective :
    Function.Injective (fun p : List Bool × List Bool =>
      delimitedToBytes p.1 ++ delimitedToBytes p.2) := by
  have hprefix : ∀ (a₁ a₂ : List Bool) (r₁ r₂ : List UInt8),
      delimitedToBytes a₁ ++ r₁ = delimitedToBytes a₂ ++ r₂ → a₁ = a₂ ∧ r₁ = r₂ := by
    intro a₁
    induction a₁ with
    | nil =>
      intro a₂ r₁ r₂ h
      cases a₂ with
      | nil =>
        simp only [delimitedToBytes, List.map_nil, List.nil_append, List.singleton_append,
          List.cons.injEq, true_and] at h
        exact ⟨rfl, h⟩
      | cons b bs =>
        simp only [delimitedToBytes, List.map_nil, List.nil_append, List.map_cons,
          List.cons_append, List.cons.injEq] at h
        cases b <;> exact absurd h.1 (by decide)
    | cons b₁ bs₁ ih =>
      intro a₂ r₁ r₂ h
      cases a₂ with
      | nil =>
        simp only [delimitedToBytes, List.map_nil, List.nil_append, List.map_cons,
          List.cons_append, List.cons.injEq] at h
        cases b₁ <;> exact absurd h.1 (by decide)
      | cons b₂ bs₂ =>
        simp only [delimitedToBytes, List.map_cons, List.cons_append, List.cons.injEq] at h
        have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h.1 (by decide)
        obtain ⟨hbs, hr⟩ := ih bs₂ r₁ r₂ h.2
        exact ⟨congrArg₂ List.cons hb hbs, hr⟩
  rintro ⟨l₁, r₁⟩ ⟨l₂, r₂⟩ h
  obtain ⟨hl, hr⟩ := hprefix l₁ l₂ (delimitedToBytes r₁) (delimitedToBytes r₂) h
  obtain ⟨hr', _⟩ := hprefix r₁ r₂ [] [] (by simpa using hr)
  exact Prod.ext hl hr'

-- Non-vacuity witness (injective hash): on `H () w = w` with `delimitedToBytes`, every adversary
-- in all three games (and every collision finder produced by the three reductions) achieves exact
-- winning probability `0 < 1` at every security parameter.
private example (A₁ : InclusionForger Unit (List Bool))
    (A₂ : ConsistencyEquivocator Unit (List Bool))
    (A₃ : TiledCollisionFinder Unit) (n : ℕ) :
    let setup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let H : Unit → List Bool → List Bool := fun _ w => w
    let valid : ℕ → Unit → List Bool → Bool := fun _ _ _ => true
    Game.succProbability (tlogInclusionForgeryGame setup H delimitedToBytes A₁ n) = 0 ∧
    Game.succProbability (tlogConsistencyEquivocationGame setup H delimitedToBytes A₂ n) = 0 ∧
    Game.succProbability (tlogTiledCollisionGame setup H delimitedToBytes 8 A₃ n) = 0 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => List Bool) setup H valid
      (inclusionForgerToCollisionFinder H delimitedToBytes A₁) n) < 1 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => List Bool) setup H valid
      (consistencyEquivocatorToCollisionFinder H delimitedToBytes A₂) n) < 1 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => List Bool) setup H valid
      (tiledCollisionFinderToHashCollision H delimitedToBytes A₃) n) < 1 := by
  intro setup H valid
  have hcol0 : ∀ F : CollisionFinderFor Unit,
      Game.succProbability (collisionGameFor (Digest := fun _ => List Bool) setup H valid F n) =
        0 := by
    intro F
    have hzero : ∀ p : List Bool × List Bool,
        isCollisionFor (Digest := fun _ => List Bool) H valid n () p.1 p.2 = false := fun p => by
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨_, _, hne, heq⟩ := isCollisionFor_eq_true_iff.mp hc
      exact hne heq
    simp [collisionGameFor, Game.withSetup, collisionExperiment, setup, Game.succProbability,
      hzero, pmf_norm]
  have h1 : Game.succProbability (tlogInclusionForgeryGame setup H delimitedToBytes A₁ n) = 0 :=
    le_antisymm
      ((succProbability_tlogInclusionForgeryGame_le_collisionGameFor setup H delimitedToBytes valid
        delimitedToBytes_pair_injective A₁ n (fun _ _ _ => rfl)).trans (hcol0 _).le)
      bot_le
  have h2 : Game.succProbability
      (tlogConsistencyEquivocationGame setup H delimitedToBytes A₂ n) = 0 :=
    le_antisymm
      ((succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor setup H delimitedToBytes
        valid delimitedToBytes_pair_injective A₂ n (fun _ _ _ => rfl)).trans (hcol0 _).le)
      bot_le
  have h3 : Game.succProbability (tlogTiledCollisionGame setup H delimitedToBytes 8 A₃ n) = 0 :=
    le_antisymm
      ((succProbability_tlogTiledCollisionGame_le_collisionGameFor setup H delimitedToBytes valid
        (by decide) delimitedToBytes_pair_injective A₃ n (fun _ _ _ => rfl)).trans (hcol0 _).le)
      bot_le
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩ <;> (rw [hcol0]; exact zero_lt_one)

-- Satisfiability witness (constant hash): on `H () _ = (0 : UInt8)` with `toBytes b = [b]`,
-- concrete adversaries win all three games with probability `1` and all three reductions extract
-- valid collisions with probability `1`.
private example (n : ℕ) :
    let setup : ℕ → PMF Unit := fun _ => PMF.pure ()
    let H : Unit → List Bool → UInt8 := fun _ _ => 0
    let toBytes : UInt8 → List UInt8 := fun b => [b]
    let valid : ℕ → Unit → List Bool → Bool := fun _ _ _ => true
    let L₁ : List (List UInt8) := [[0x10], [0x20]]
    let L₂ : List (List UInt8) := [[0x99], [0x20]]
    let A₁ : InclusionForger Unit UInt8 := fun _ _ =>
      pure ⟨L₁, 0, [0x99], inclusionProof (byteHash H ()) toBytes L₁ 0⟩
    let A₂ : ConsistencyEquivocator Unit UInt8 := fun _ _ =>
      pure ⟨[[0x10]], L₂, consistencyProof (byteHash H ()) toBytes L₂ 1⟩
    let A₃ : TiledCollisionFinder Unit := fun _ _ => pure ⟨L₁, L₂⟩
    Game.succProbability (tlogInclusionForgeryGame setup H toBytes A₁ n) = 1 ∧
    Game.succProbability (tlogConsistencyEquivocationGame setup H toBytes A₂ n) = 1 ∧
    Game.succProbability (tlogTiledCollisionGame setup H toBytes 8 A₃ n) = 1 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => UInt8) setup H valid
      (inclusionForgerToCollisionFinder H toBytes A₁) n) = 1 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => UInt8) setup H valid
      (consistencyEquivocatorToCollisionFinder H toBytes A₂) n) = 1 ∧
    Game.succProbability (collisionGameFor (Digest := fun _ => UInt8) setup H valid
      (tiledCollisionFinderToHashCollision H toBytes A₃) n) = 1 := by
  intro setup H toBytes valid L₁ L₂ A₁ A₂ A₃
  have hpair : Function.Injective (fun p : UInt8 × UInt8 => toBytes p.1 ++ toBytes p.2) :=
    injective_append_toBytes_of_fixed_length (d := 1) (fun _ => rfl)
      (fun _ _ h => List.head_eq_of_cons_eq h)
  have hwin1 : isInclusionForgery (byteHash H ()) toBytes
      ⟨L₁, 0, [0x99], inclusionProof (byteHash H ()) toBytes L₁ 0⟩ = true := by decide
  have hwin2 : isConsistencyEquivocation (byteHash H ()) toBytes
      ⟨[[0x10]], L₂, consistencyProof (byteHash H ()) toBytes L₂ 1⟩ = true := by decide
  have hwin3 : isTiledCollision (byteHash H ()) toBytes 8 ⟨L₁, L₂⟩ = true := by decide
  have hg1 : Game.succProbability (tlogInclusionForgeryGame setup H toBytes A₁ n) = 1 := by
    simp [tlogInclusionForgeryGame, Game.withSetup, setup, A₁, hwin1, Game.succProbability,
      pmf_norm]
  have hg2 : Game.succProbability (tlogConsistencyEquivocationGame setup H toBytes A₂ n) = 1 := by
    simp [tlogConsistencyEquivocationGame, Game.withSetup, setup, A₂, hwin2, Game.succProbability,
      pmf_norm]
  have hg3 : Game.succProbability (tlogTiledCollisionGame setup H toBytes 8 A₃ n) = 1 := by
    simp [tlogTiledCollisionGame, Game.withSetup, setup, A₃, hwin3, Game.succProbability, pmf_norm]
  refine ⟨hg1, hg2, hg3, ?_, ?_, ?_⟩
  · exact le_antisymm (Game.succProbability_le_one _)
      (hg1 ▸ succProbability_tlogInclusionForgeryGame_le_collisionGameFor setup H toBytes valid
        hpair A₁ n (fun _ _ _ => rfl))
  · exact le_antisymm (Game.succProbability_le_one _)
      (hg2 ▸ succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor setup H toBytes
        valid hpair A₂ n (fun _ _ _ => rfl))
  · exact le_antisymm (Game.succProbability_le_one _)
      (hg3 ▸ succProbability_tlogTiledCollisionGame_le_collisionGameFor setup H toBytes valid
        (by decide) hpair A₃ n (fun _ _ _ => rfl))

end SecurityWitnesses

end Cslib.Crypto.Protocols.TLog
