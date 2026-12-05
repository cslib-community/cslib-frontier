/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Scheme
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling.BitString
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Tactic.PPT

/-!
# Adaptive ROM unforgeability of BFKW09 linearly homomorphic signatures from co-CDH

Formalizes adaptive random-oracle unforgeability (`LHSSecure`) for the word-level BFKW09
linearly homomorphic signature scheme (`Scheme.lean`) over a `DecodablePairingGroupFamily` and
reduces it tightly via a uniform strict-PPT co-CDH adversary (`lhsToCoCDHAdversary`) to the
existing `PrimeOrderGroupFamily.CoCDH` assumption without introducing new hardness assumptions.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.LHSAdversary`: word-level adaptive ROM adversary.
* `Cslib.Crypto.LinearHomomorphicSig.lhsUnforgeabilityGame`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSSecure`: adaptive ROM unforgeability game and security
  predicate.
* `Cslib.Crypto.LinearHomomorphicSig.lhsToCoCDHAdversary`: uniform strict-PPT co-CDH reduction.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.isPPT_lhsToCoCDHAdversary`: uniform strict-PPT certificate
  for `lhsToCoCDHAdversary`.
* `Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsUnforgeabilityGame_le`: concrete security
  bound.
* `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure_of_description`: asymptotic adaptive
  unforgeability under `PrimeOrderGroupFamily.CoCDH`.
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Encoding length helpers -/

section LengthHelpers

private theorem length_encProd_apply {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) :
    (encProd e₁ e₂ (a, b)).length = 2 * (e₁ a).length + 1 + (e₂ b).length := by
  change (delimit (e₁ a) ++ e₂ b).length = _
  rw [List.length_append, length_delimit]

private theorem length_fst_le_encProd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) :
    (e₁ a).length ≤ (encProd e₁ e₂ (a, b)).length := by
  rw [length_encProd_apply]; omega

private theorem length_snd_le_encProd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (a : α) (b : β) :
    (e₂ b).length ≤ (encProd e₁ e₂ (a, b)).length := by
  rw [length_encProd_apply]; omega

private theorem length_encList_append {α : Type} (e : α ↪ List Bool) (xs ys : List α) :
    (encList e (xs ++ ys)).length = (encList e xs).length + (encList e ys).length := by
  change ((xs ++ ys).flatMap (delimit ∘ e)).length =
    (xs.flatMap (delimit ∘ e)).length + (ys.flatMap (delimit ∘ e)).length
  rw [List.flatMap_append, List.length_append]

private theorem length_encList_cons {α : Type} (e : α ↪ List Bool) (x : α) (xs : List α) :
    (encList e (x :: xs)).length = 2 * (e x).length + 1 + (encList e xs).length := by
  rw [encList_cons, List.length_append, length_delimit]

private theorem length_encList_le_const_sum {α : Type} (e : α ↪ List Bool) (xs : List α) (B : ℕ)
    (h : ∀ x ∈ xs, (e x).length ≤ B) :
    (encList e xs).length ≤ xs.length * (2 * B + 1) := by
  induction xs with
  | nil => change (List.flatMap (delimit ∘ e) []).length ≤ _; simp
  | cons y ys ih =>
    rw [length_encList_cons, List.length_cons, Nat.add_mul, one_mul]
    have hy := h y List.mem_cons_self
    have hys := ih fun x hx => h x (List.mem_cons_of_mem y hx)
    omega

end LengthHelpers

/-! ### Adaptive ROM unforgeability game and security definition -/

/-- Word-level adaptive chosen-ID adversary with access to a shared random oracle (channel
`true`) and basis signing oracle (channel `false`). -/
abbrev LHSAdversary := ℕ → List Bool → WordOracleComp Bool LHSWordForgery

/-- Real-game hash table entry recording whether `(fid, idx)` came from a direct `Hash` query
(`fromHash = true`) or a `Sign` query (`fromHash = false`). -/
structure LHSRealHashEntry (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) where
  /-- File identifier. -/
  fid : List Bool
  /-- Tag index `< m`. -/
  idx : ℕ
  /-- Group element `H(fid, idx)`. -/
  elem : P.G₀.Carrier desc
  /-- `true` when allocated by a `Hash` query rather than a `Sign` query. -/
  fromHash : Bool

/-- State of the real adaptive ROM unforgeability game. -/
structure LHSRealState (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Lazy random oracle table. -/
  hashTable : List (LHSRealHashEntry P desc)
  /-- Previously signed `(fid, basis)` records. -/
  signedTable : List (List Bool × List (List ℕ))
  /-- Distinct or seen file identifiers (for collision accounting). -/
  seenIds : List (List Bool)
  /-- Collision flag triggered when `Sign` samples an already seen identifier. -/
  collided : Bool

/-- Initial empty real-game oracle state. -/
@[expose] def lhsRealInit (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) :
    LHSRealState P desc :=
  ⟨[], [], [], false⟩

/-- Look up `(fid, idx)` in a real-game hash table. -/
@[expose] def lhsLookupRealHash {P : DecodablePairingGroupFamily} {desc : P.G₀.Desc}
    (table : List (LHSRealHashEntry P desc)) (fid : List Bool) (j : ℕ) :
    Option (LHSRealHashEntry P desc) :=
  table.find? fun e => e.fid == fid && e.idx == j

/-- Add `fid` to `seen` if not already present. -/
@[expose] def lhsInsertSeen (fid : List Bool) (seen : List (List Bool)) : List (List Bool) :=
  if seen.any (· == fid) then seen else fid :: seen

/-- Evaluate the tag map `H : List Bool → Fin m → P.G₀.Carrier desc` backed by `table`. -/
@[expose] def lhsRealTagMap {P : DecodablePairingGroupFamily} {desc : P.G₀.Desc} (m : ℕ)
    (table : List (LHSRealHashEntry P desc)) : List Bool → Fin m → P.G₀.Carrier desc :=
  fun fid j => match lhsLookupRealHash table fid j.val with
    | some e => e.elem
    | none => 0

/-- Lazily resolve `(fid, j)` against `st`, sampling a uniform `P.G₀.Carrier desc` element via
`ZMod (P.G₀.order desc)` if absent. -/
@[expose] noncomputable def lhsRealHashStep (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fromHash : Bool) (fid : List Bool) (j : ℕ) (st : LHSRealState P desc) :
    PMF (P.G₀.Carrier desc × LHSRealState P desc) :=
  match lhsLookupRealHash st.hashTable fid j with
  | some e => PMF.pure (e.elem, st)
  | none =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map fun y =>
      let h := y • P.G₀.generator desc
      (h, { st with
        hashTable := ⟨fid, j, h, fromHash⟩ :: st.hashTable
        seenIds := lhsInsertSeen fid st.seenIds })

/-- Populate `(fid, j)` for all indices `j ∈ js` in sequence via `lhsRealHashStep`. -/
@[expose] noncomputable def lhsRealFillTags (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fromHash : Bool) (fid : List Bool) :
    List ℕ → StateT (LHSRealState P desc) PMF (List (P.G₀.Carrier desc))
  | [] => fun st => PMF.pure ([], st)
  | j :: js => fun st =>
    (lhsRealHashStep P desc fromHash fid j st).bind fun ⟨h, st'⟩ =>
      (lhsRealFillTags P desc fromHash fid js st').map fun ⟨hs, st''⟩ => (h :: hs, st'')

/-- Partial decoder for `Hash` oracle requests `encProd encBits encUnary (fid, j)`. -/
@[expose] def lhsHashReqDecoder : PartialDecoder (encProd encBits encUnary) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.ofDecoder Decoder.unary)

/-- Partial decoder for `Sign` oracle requests `encList (encList encNat) basis`. -/
@[expose] def lhsSignReqDecoder : PartialDecoder (encList (encList encNat)) :=
  PartialDecoder.list (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat))

/-- Sample a uniform `idLen`-bit identifier as `List Bool`. -/
@[expose] noncomputable def lhsSampleId (idLen : ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (BitString idLen)).map (encBitString idLen)

/-- Real adaptive ROM oracle handler (`true` = `Hash`, `false` = `Sign`). -/
@[expose] noncomputable def lhsRealOracle (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    Bool × List Bool → StateT (LHSRealState P desc) PMF (List Bool) :=
  fun q st =>
    if q.1 then
      match lhsHashReqDecoder.decode q.2 with
      | some (fid, j) =>
        if j < m then
          (lhsRealHashStep P desc true fid j st).map fun ⟨h, st'⟩ =>
            (P.G₀.encode desc h, st')
        else PMF.pure ([], st)
      | none => PMF.pure ([], st)
    else
      match lhsSignReqDecoder.decode q.2 with
      | some basis =>
        if isValidBasis d m basis then
          (lhsSampleId idLen).bind fun fid =>
            let coll := st.seenIds.any (· == fid)
            let st0 := { st with collided := st.collided || coll }
            (lhsRealFillTags P desc false fid (List.range m) st0).map fun ⟨hs, st1⟩ =>
              let B := toBasis (q := P.G₀.order desc) d m basis
              let sigs := List.ofFn fun j : Fin m =>
                P.G₀.encode desc (sk • (∑ i : Fin d, B j i • gs i + hs.getD j.val 0))
              let st2 := { st1 with
                signedTable := (fid, basis) :: st1.signedTable
                seenIds := lhsInsertSeen fid st1.seenIds }
              (encLHSWordBasisSig ⟨fid, sigs⟩, st2)
        else PMF.pure ([], st)
      | none => PMF.pure ([], st)

/-- Collision-aborting variant of `lhsRealOracle` (`IdenticalUntilBad` up to `st.collided`). -/
@[expose] noncomputable def lhsNoCollOracle (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    Bool × List Bool → StateT (LHSRealState P desc) PMF (List Bool) :=
  fun q st =>
    if st.collided then PMF.pure ([], st)
    else if q.1 then
      match lhsHashReqDecoder.decode q.2 with
      | some (fid, j) =>
        if j < m then
          (lhsRealHashStep P desc true fid j st).map fun ⟨h, st'⟩ =>
            (P.G₀.encode desc h, st')
        else PMF.pure ([], st)
      | none => PMF.pure ([], st)
    else
      match lhsSignReqDecoder.decode q.2 with
      | some basis =>
        if isValidBasis d m basis then
          (lhsSampleId idLen).bind fun fid =>
            if st.seenIds.any (· == fid) then
              PMF.pure ([], { st with collided := true })
            else
              (lhsRealFillTags P desc false fid (List.range m) st).map fun ⟨hs, st1⟩ =>
                let B := toBasis (q := P.G₀.order desc) d m basis
                let sigs := List.ofFn fun j : Fin m =>
                  P.G₀.encode desc (sk • (∑ i : Fin d, B j i • gs i + hs.getD j.val 0))
                let st2 := { st1 with
                  signedTable := (fid, basis) :: st1.signedTable
                  seenIds := lhsInsertSeen fid st1.seenIds }
                (encLHSWordBasisSig ⟨fid, sigs⟩, st2)
        else PMF.pure ([], st)
      | none => PMF.pure ([], st)

/-- Winning forgery predicate against completed tag table `H` and signed basis history
`signedTable`: verification holds, `(w, α) ≠ (0, 0)`, and for every signed `(fid, basis)` matching
`forgery.id`, `w ∉ span (range (toBasis d m basis))`. -/
@[expose] noncomputable def lhsIsForgery (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (pk : LHSWordPublicKey P.G₀)
    (H : List Bool → Fin m → P.G₀.Carrier desc)
    (signedTable : List (List Bool × List (List ℕ))) (forgery : LHSWordForgery) : Bool :=
  open Classical in
  let tv := forgery.vec.toTaggedVec (P.G₀.order desc) d m
  lhsVerifyPred P desc d m pk H forgery &&
    decide (tv ≠ ⟨0, 0⟩) &&
    signedTable.all fun p =>
      !(p.1 == forgery.id) ||
        decide (tv.data ∉ Submodule.span (ZMod (P.G₀.order desc))
          (Set.range (toBasis (q := P.G₀.order desc) d m p.2)))

/-- Post-adversary evaluation completing `H(forgery.id, 0..m-1)` via `lhsRealFillTags` and
checking `lhsIsForgery`. -/
@[expose] noncomputable def lhsRealEvalForgery (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (pk : LHSWordPublicKey P.G₀)
    (out : LHSWordForgery × LHSRealState P desc) : Game :=
  (lhsRealFillTags P desc true out.1.id (List.range m) out.2).map fun ⟨_, stF⟩ =>
    lhsIsForgery P desc d m pk (lhsRealTagMap m stF.hashTable) stF.signedTable out.1

/-- Adaptive ROM unforgeability game for word-level BFKW09 signatures. -/
@[expose] noncomputable def lhsUnforgeabilityGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (dataDim tagDim idLen : ℕ → ℕ)
    (adversary : LHSAdversary) (n : ℕ) : Game :=
  (setup n).bind fun desc =>
    (ProbComp.eval (lhsWordKeyGen P dataDim n desc)).bind fun kp =>
      let d := dataDim n
      let m := tagDim n
      let gs := decode₀Fin P desc kp.publicKey.dataGenerators d
      let sk : ZMod (P.G₀.order desc) := (kp.secretKey : ZMod (P.G₀.order desc))
      let pkWord := encLHSWordPublicKey P.G₀ kp.publicKey
      (ProbOracleComp.runWith (lhsRealOracle P desc d m (idLen n) gs sk)
        (adversary n pkWord) (lhsRealInit P desc)).bind
        (lhsRealEvalForgery P desc d m kp.publicKey)

/-- Adaptive ROM unforgeability against all uniform oracle-PPT word adversaries. -/
@[expose] def LHSSecure (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    (dataDim tagDim idLen : ℕ → ℕ) : Prop :=
  ∀ adversary : LHSAdversary,
    IsOraclePPT encLHSWordForgery adversary →
      Negligible fun n =>
        (lhsUnforgeabilityGame P setup dataDim tagDim idLen adversary n).succProbability

/-! ### Co-CDH simulator data structures and word encodings -/

/-- Simulator hash-table entry storing `(fid, idx, cv, cg, elemWord)`. -/
structure LHSHashWordEntry where
  /-- File identifier. -/
  fid : List Bool
  /-- Tag index `< m`. -/
  idx : ℕ
  /-- Exponent on challenge element `v₀`. -/
  coeffV : ℕ
  /-- Exponent on generator `g₀`. -/
  coeffG : ℕ
  /-- Encoded `P.G₀` element `cv • v₀ + cg • g₀` (or `μ • g₀ - S` for signed IDs). -/
  elemWord : List Bool
  deriving DecidableEq

/-- Framed binary encoding of `LHSHashWordEntry`. -/
enc_structure encLHSHashWordEntry : LHSHashWordEntry where
  fid : encBits,
  idx : encUnary,
  coeffV : encNat,
  coeffG : encNat,
  elemWord : encBits

/-- Simulator signed-basis record storing `(fid, basis, sigs)`. -/
structure LHSSignedWordEntry where
  /-- File identifier. -/
  fid : List Bool
  /-- Signed basis matrix. -/
  basis : List (List ℕ)
  /-- Encoded `P.G₀` signatures `(μ_j • u₀)` for `j < m`. -/
  sigs : List (List Bool)
  deriving DecidableEq

/-- Framed binary encoding of `LHSSignedWordEntry`. -/
enc_structure encLHSSignedWordEntry : LHSSignedWordEntry where
  fid : encBits,
  basis : (encList (encList encNat)),
  sigs : (encList encBits)

/-- Oracle state maintained by the word-level co-CDH simulator. -/
structure LHSSimState where
  /-- Programmed hash entries. -/
  hashTable : List LHSHashWordEntry
  /-- Signed basis records. -/
  signedTable : List LHSSignedWordEntry
  /-- Seen file identifiers. -/
  seenIds : List (List Bool)
  /-- Collision abort flag. -/
  collided : Bool
  deriving DecidableEq

/-- Framed binary encoding of `LHSSimState`. -/
enc_structure encLHSSimState : LHSSimState where
  hashTable : (encList encLHSHashWordEntry),
  signedTable : (encList encLHSSignedWordEntry),
  seenIds : (encList encBits),
  collided : encBool

/-- Constant caller context passed into `runState` by the co-CDH reduction. -/
structure LHSSimCaller (P : DecodablePairingGroupFamily) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Pairing group description. -/
  desc : P.G₀.Desc
  /-- Encoded challenge `u₀ = α • g₀`. -/
  u₀Word : List Bool
  /-- Encoded challenge `u₁ = α • g₁`. -/
  u₁Word : List Bool
  /-- Encoded challenge `v₀ = β • g₀`. -/
  v₀Word : List Bool
  /-- Simulator exponents `a_0, ..., a_{d-1}` on `v₀`. -/
  aList : List ℕ
  /-- Simulator exponents `b_0, ..., b_{d-1}` on `g₀`. -/
  bList : List ℕ
  /-- Precomputed encoded data generators `g_i = a_i • v₀ + b_i • g₀`. -/
  gensEnc : List (List Bool)

/-- Framed binary encoding of `LHSSimCaller P`. -/
enc_structure encLHSSimCaller (P : DecodablePairingGroupFamily) : LHSSimCaller P where
  secParam : encUnary,
  desc : P.G₀.encDesc,
  u₀Word : encBits,
  u₁Word : encBits,
  v₀Word : encBits,
  aList : (encList encNat),
  bList : (encList encNat),
  gensEnc : (encList encBits)

/-! ### Encoding length lemmas for simulator structures -/

section SimEncLengths

private theorem length_encLHSHashWordEntry (e : LHSHashWordEntry) :
    (encLHSHashWordEntry e).length = 2 * e.fid.length + 1 +
      (2 * e.idx + 1 + (2 * (encNat e.coeffV).length + 1 +
        (2 * (encNat e.coeffG).length + 1 + e.elemWord.length))) := by
  change (encProd encBits (encProd encUnary (encProd encNat (encProd encNat encBits)))
    (e.fid, e.idx, e.coeffV, e.coeffG, e.elemWord)).length = _
  simp only [length_encProd_apply, encBits, Function.Embedding.refl_apply, encUnary_apply,
    List.length_replicate]

private theorem length_encLHSSignedWordEntry (e : LHSSignedWordEntry) :
    (encLHSSignedWordEntry e).length = 2 * e.fid.length + 1 +
      (2 * (encList (encList encNat) e.basis).length + 1 + (encList encBits e.sigs).length) := by
  change (encProd encBits (encProd (encList (encList encNat)) (encList encBits))
    (e.fid, e.basis, e.sigs)).length = _
  simp only [length_encProd_apply, encBits, Function.Embedding.refl_apply]

private theorem length_encLHSSimState (st : LHSSimState) :
    (encLHSSimState st).length = 2 * (encList encLHSHashWordEntry st.hashTable).length + 1 +
      (2 * (encList encLHSSignedWordEntry st.signedTable).length + 1 +
        (2 * (encList encBits st.seenIds).length + 1 + 1)) := by
  change (encProd (encList encLHSHashWordEntry) (encProd (encList encLHSSignedWordEntry)
    (encProd (encList encBits) encBool))
    (st.hashTable, st.signedTable, st.seenIds, st.collided)).length = _
  simp only [length_encProd_apply]
  have hbool : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  rw [hbool]

end SimEncLengths

/-! ### Word-level co-CDH simulator and reduction -/

/-- Pure word-level group linear combination `c • v₀ + e • g₀` guarding malformed words. -/
@[expose] def lhsHashWordOfExps (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (v₀Word : List Bool) (cv cg : ℕ) : List Bool :=
  let g₀Word := P.G₀.encode desc (P.G₀.generator desc)
  P.G₀.add (desc, P.G₀.smul (desc, cv, elem₀OrZero P desc v₀Word),
    P.G₀.smul (desc, cg, g₀Word))

@[fun_prop] private theorem computableInPolyTime_lhsHashWordOfExps
    (P : DecodablePairingGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {desc : α → P.G₀.Desc} {v₀ : α → List Bool} {cv cg : α → ℕ}
    (hd : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hv₀ : ComputableInPolyTime v₀ enc encBits)
    (hc : ComputableInPolyTime cv enc encNat)
    (hg : ComputableInPolyTime cg enc encNat) :
    ComputableInPolyTime (fun x => lhsHashWordOfExps P (desc x) (v₀ x) (cv x) (cg x)) enc
      encBits := by
  have hv₀G := computableInPolyTime_elem₀OrZero P hd hv₀
  have hg₀ := P.G₀.computableInPolyTime_encode_generator hd
  have ht₁ := P.G₀.computableInPolyTime_smul.comp (hd.prod (hc.prod hv₀G))
  have ht₂ := P.G₀.computableInPolyTime_smul.comp (hd.prod (hg.prod hg₀))
  exact (P.G₀.computableInPolyTime_add.comp (hd.prod (ht₁.prod ht₂))).of_enc_eq fun _ => rfl

private theorem lhsHashWordOfExps_eq_encode (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (v₀Word : List Bool) (cv cg : ℕ) :
    ∃ x : P.G₀.Carrier desc, lhsHashWordOfExps P desc v₀Word cv cg = P.G₀.encode desc x := by
  dsimp only [lhsHashWordOfExps]
  rw [elem₀OrZero_eq_encode, P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.add_encode]
  exact ⟨_, rfl⟩

/-- Look up `(fid, j)` in a simulator hash table using `filter.head?`. -/
@[expose] def lhsLookupSimHash (table : List LHSHashWordEntry) (fid : List Bool) (j : ℕ) :
    List LHSHashWordEntry :=
  table.filter fun e => decide (e.fid = fid) && decide (e.idx = j)

/-- Modulo `q` reduction helper (`0` if `q = 0`) preserving polynomial computability. -/
@[expose] def modOrder (q x : ℕ) : ℕ :=
  if q = 0 then 0 else x % q

@[fun_prop] private theorem computableInPolyTime_modOrder {α : Type} {enc : α ↪ List Bool}
    {q x : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => modOrder (q a) (x a)) enc encNat := by
  have hmod := ComputableInPolyTime.binary_mod' hx hq
  exact ((ComputableInPolyTime.decide_eq' hq (.const 0)).ite_decide (.const 0) hmod).of_enc_eq
    fun _ => rfl

/-- Negate a group element encoded in `P.G₀`: `P.G₀.smul (desc, q - 1, elemWord)`. -/
@[expose] def lhsNegWord₀ (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (w : List Bool) : List Bool :=
  let q := P.G₀.order desc
  P.G₀.smul (desc, q - 1, elem₀OrZero P desc w)

@[fun_prop] private theorem computableInPolyTime_lhsNegWord₀ (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → P.G₀.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => lhsNegWord₀ P (desc x) (w x)) enc encBits := by
  have hord : ComputableInPolyTime (fun x => P.G₀.order (desc x)) enc encNat :=
    P.G₀.computableInPolyTime_order.comp hd
  have hsub := ComputableInPolyTime.binary_sub' hord (.const 1)
  have hwG := computableInPolyTime_elem₀OrZero P hd hw
  exact (P.G₀.computableInPolyTime_smul.comp (hd.prod (hsub.prod hwG))).of_enc_eq fun _ => rfl

private theorem lhsNegWord₀_encode (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (x : P.G₀.Carrier desc) :
    lhsNegWord₀ P desc (P.G₀.encode desc x) = P.G₀.encode desc (-x) := by
  have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  have hsub : ((P.G₀.order desc - 1 : ℕ) : ZMod (P.G₀.order desc)) = -1 := by
    have h1 : (P.G₀.order desc - 1) + 1 = P.G₀.order desc := Nat.sub_add_cancel hq
    have hc : (((P.G₀.order desc - 1 : ℕ) : ZMod (P.G₀.order desc)) +
        ((1 : ℕ) : ZMod (P.G₀.order desc))) = 0 := by
      rw [← Nat.cast_add, h1, ZMod.natCast_self]
    simpa only [Nat.cast_one] using eq_neg_of_add_eq_zero_left hc
  dsimp only [lhsNegWord₀]
  rw [elem₀OrZero_encode, P.G₀.smul_encode, hsub, neg_one_smul]

/-- Compute programmed hash entries and basis signatures from `(μs, basis)` for a non-colliding
`Sign` query. -/
@[expose] def lhsSimSignEntries (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ) :
    List LHSHashWordEntry × List (List Bool) :=
  let g₀Word := P.G₀.encode c.desc (P.G₀.generator c.desc)
  let u₀G := elem₀OrZero P c.desc c.u₀Word
  let rows := (basis.zip μs).zipIdx
  let hEntries := rows.map fun ⟨⟨row, μ⟩, j⟩ =>
    let rowSum := wordLinearComb₀ P c.desc row c.gensEnc
    let hWord := P.G₀.add (c.desc, P.G₀.smul (c.desc, μ, g₀Word), lhsNegWord₀ P c.desc rowSum)
    ⟨fid, j, 0, 0, hWord⟩
  let sigs := μs.map fun μ => P.G₀.smul (c.desc, μ, u₀G)
  (hEntries, sigs)

@[fun_prop] private theorem computableInPolyTime_lhsSimSignEntries
    (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : LHSSimCaller P × List Bool × List (List ℕ) × List ℕ =>
        lhsSimSignEntries P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encLHSSimCaller P) (encProd encBits (encProd (encList (encList encNat))
        (encList encNat))))
      (encProd (encList encLHSHashWordEntry) (encList encBits)) := by
  let E := encProd (encLHSSimCaller P) (encProd encBits (encProd (encList (encList encNat))
    (encList encNat)))
  have hd : ComputableInPolyTime (fun p : _ => p.1.desc) E P.G₀.encDesc := by fun_prop
  have hfid : ComputableInPolyTime (fun p : _ => p.2.1) E encBits := by fun_prop
  have hgens : ComputableInPolyTime (fun p : _ => p.1.gensEnc) E (encList encBits) := by fun_prop
  have hμs : ComputableInPolyTime (fun p : _ => p.2.2.2) E (encList encNat) := by fun_prop
  have hu₀ : ComputableInPolyTime (fun p : _ => elem₀OrZero P p.1.desc p.1.u₀Word) E encBits :=
    computableInPolyTime_elem₀OrZero P hd (by fun_prop)
  have hbas : ComputableInPolyTime
      (fun p : LHSSimCaller P × List Bool × List (List ℕ) × List ℕ => p.2.2.1) E
      (encList (encList encNat)) := by fun_prop
  have hrows : ComputableInPolyTime (fun p : _ => (p.2.2.1.zip p.2.2.2).zipIdx) E
      (encList (encProd (encProd (encList encNat) encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx _).comp ((ComputableInPolyTime.zip _ _).comp (hbas.prod hμs))
  let PE := encProd P.G₀.encDesc (encProd encBits (encList encBits))
  have hpar : ComputableInPolyTime (fun p : _ => (p.1.desc, p.2.1, p.1.gensEnc)) E PE :=
    hd.prod (hfid.prod hgens)
  have hmapBody : ComputableInPolyTime
      (fun q : (P.G₀.Desc × List Bool × List (List Bool)) × ((List ℕ × ℕ) × ℕ) =>
        let rowSum := wordLinearComb₀ P q.1.1 q.2.1.1 q.1.2.2
        let hWord := P.G₀.add (q.1.1,
          P.G₀.smul (q.1.1, q.2.1.2, P.G₀.encode q.1.1 (P.G₀.generator q.1.1)),
          lhsNegWord₀ P q.1.1 rowSum)
        (⟨q.1.2.1, q.2.2, 0, 0, hWord⟩ : LHSHashWordEntry))
      (encProd PE (encProd (encProd (encList encNat) encNat) encUnary)) encLHSHashWordEntry := by
    let Q := encProd PE (encProd (encProd (encList encNat) encNat) encUnary)
    have qd : ComputableInPolyTime (fun q : _ => q.1.1) Q P.G₀.encDesc := by fun_prop
    have qfid : ComputableInPolyTime (fun q : _ => q.1.2.1) Q encBits := by fun_prop
    have qj : ComputableInPolyTime (fun q : _ => q.2.2) Q encUnary := by fun_prop
    have qrow : ComputableInPolyTime (fun q : _ => q.2.1.1) Q (encList encNat) := by fun_prop
    have qgens : ComputableInPolyTime (fun q : _ => q.1.2.2) Q (encList encBits) := by fun_prop
    have qμ : ComputableInPolyTime (fun q : _ => q.2.1.2) Q encNat := by fun_prop
    have qrowSum := computableInPolyTime_wordLinearComb₀ P qd qrow qgens
    have qg₀ := P.G₀.computableInPolyTime_encode_generator qd
    have qterm := P.G₀.computableInPolyTime_smul.comp (qd.prod (qμ.prod qg₀))
    have qhWord := P.G₀.computableInPolyTime_add.comp
      (qd.prod (qterm.prod (computableInPolyTime_lhsNegWord₀ P qd qrowSum)))
    exact encLHSHashWordEntry_mk_polyTime qfid qj (.const 0) (.const 0) qhWord
  have hhEntries := ComputableInPolyTime.mapWith hmapBody hpar hrows
  have hmbody : ComputableInPolyTime
      (fun q : (P.G₀.Desc × List Bool) × ℕ => P.G₀.smul (q.1.1, q.2, q.1.2))
      (encProd (encProd P.G₀.encDesc encBits) encNat) encBits :=
    P.G₀.computableInPolyTime_smul.comp
      ((by fun_prop : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × ℕ => q.1.1) _
          P.G₀.encDesc).prod
        ((by fun_prop : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × ℕ => q.2) _
            encNat).prod
          (by fun_prop : ComputableInPolyTime (fun q : (P.G₀.Desc × List Bool) × ℕ => q.1.2) _
            encBits)))
  have hsigs := ComputableInPolyTime.mapWith hmbody (hd.prod hu₀) hμs
  exact (hhEntries.prod hsigs).of_enc_eq fun _ => rfl

/-- Pure deterministic state transition of `lhsSimOracle` parameterized by pre-sampled randomness
`(r1, r2, fid, μs)`. -/
@[expose] def lhsSimStep (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) : List Bool × LHSSimState :=
  let m := tagDim c.secParam
  let q := P.G₀.order c.desc
  if st.collided then ([], st)
  else if req.1 then
    (lhsHashReqDecoder.decode req.2).elim ([], st) fun p =>
      if p.2 < m then
        let hits := lhsLookupSimHash st.hashTable p.1 p.2
        if hits.isEmpty then
          let cv := modOrder q r1
          let cg := modOrder q r2
          let hWord := lhsHashWordOfExps P c.desc c.v₀Word cv cg
          let seen' := lhsInsertSeen p.1 st.seenIds
          let st' := { st with
            hashTable := ⟨p.1, p.2, cv, cg, hWord⟩ :: st.hashTable
            seenIds := seen' }
          (hWord, st')
        else
          let w := (hits.headD ⟨[], 0, 0, 0, []⟩).elemWord
          (w, st)
      else ([], st)
  else
    (lhsSignReqDecoder.decode req.2).elim ([], st) fun basis =>
      if isValidBasis c.gensEnc.length m basis then
        if st.seenIds.any (· == fid) then
          ([], { st with collided := true })
        else
          let (hEntries, sigs) := lhsSimSignEntries P c fid basis μs
          let st' := { st with
            hashTable := hEntries ++ st.hashTable
            signedTable := ⟨fid, basis, sigs⟩ :: st.signedTable
            seenIds := lhsInsertSeen fid st.seenIds }
          (encLHSWordBasisSig ⟨fid, sigs⟩, st')
      else ([], st)

/-- Randomness sampler for one call to `lhsSimOracle`. -/
@[expose] noncomputable def lhsSimSample (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) : ProbComp (ℕ × ℕ × List Bool × List ℕ) := do
  let r1 ← P.G₀.sampleExp c.secParam c.desc
  let r2 ← P.G₀.sampleExp c.secParam c.desc
  let fid ← encBitString (idLen c.secParam) <$> ProbComp.uniform (BitString (idLen c.secParam))
  let μs ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
  return (r1, r2, fid, μs)

/-- Scalar `r2` component of `lhsSimSample` output. -/
abbrev lhsSimSampleR2 (r : ℕ × ℕ × List Bool × List ℕ) : ℕ := r.2.1
/-- File-identifier component of `lhsSimSample` output. -/
abbrev lhsSimSampleFid (r : ℕ × ℕ × List Bool × List ℕ) : List Bool := r.2.2.1
/-- Masking-scalar list component of `lhsSimSample` output. -/
abbrev lhsSimSampleMus (r : ℕ × ℕ × List Bool × List ℕ) : List ℕ := r.2.2.2

/-- Word-level stateful oracle handler for the co-CDH reduction. -/
@[expose] noncomputable def lhsSimOracle (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (req : Bool × List Bool) : StateT LHSSimState ProbComp (List Bool) :=
  fun st => (fun r => lhsSimStep tagDim P c req st r.1 (lhsSimSampleR2 r)
    (lhsSimSampleFid r) (lhsSimSampleMus r)) <$> lhsSimSample tagDim idLen P c

section SimOraclePPT

private theorem polyTime_cond_bool {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {c : α → Bool} {t e : α → β}
    (hc : ComputableInPolyTime c encIn encBool)
    (ht : ComputableInPolyTime t encIn encOut)
    (he : ComputableInPolyTime e encIn encOut) :
    ComputableInPolyTime (fun a => if c a then t a else e a) encIn encOut :=
  ComputableInPolyTime.ite_decide
    (hc.of_enc_eq fun a => by cases c a <;> rfl) ht he

@[fun_prop] private theorem computableInPolyTime_isValidBasis {α : Type} {enc : α ↪ List Bool}
    {d m : α → ℕ} {basis : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hb : ComputableInPolyTime basis enc (encList (encList encNat))) :
    ComputableInPolyTime (fun x => isValidBasis (d x) (m x) (basis x)) enc encBool := by
  have hlen := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list (encList encNat)).comp hb) hm
  have hneg : ComputableInPolyTime
      (fun x => (basis x).any fun row => !(row.length == d x)) enc encBool :=
    ComputableInPolyTime.anyWithInput hb
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_beq
          ((ComputableInPolyTime.length_list encNat).comp
            (by fun_prop : ComputableInPolyTime (fun q : _ × List ℕ => q.2)
              (encProd enc (encList encNat)) (encList encNat)))
          (hd.comp (by fun_prop))))
  have hall : ComputableInPolyTime
      (fun x => (basis x).all fun row => row.length == d x) enc encBool :=
    (ComputableInPolyTime.bool_not.comp hneg).of_enc_eq fun x => by
      simp [List.all_eq_not_any_not]
  exact (ComputableInPolyTime.bool_and' hlen hall).of_enc_eq fun _ => rfl

@[fun_prop] private theorem computableInPolyTime_lhsLookupSimHash {α : Type}
    {enc : α ↪ List Bool} {table : α → List LHSHashWordEntry}
    {fid : α → List Bool} {j : α → ℕ}
    (ht : ComputableInPolyTime table enc (encList encLHSHashWordEntry))
    (hf : ComputableInPolyTime fid enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => lhsLookupSimHash (table x) (fid x) (j x)) enc
      (encList encLHSHashWordEntry) := by
  let P' := encProd enc encLHSHashWordEntry
  have hf1 : ComputableInPolyTime (fun p : _ => p.2.fid) P' encBits := by fun_prop
  have hf2 : ComputableInPolyTime (fun p : _ => fid p.1) P' encBits := hf.comp (by fun_prop)
  have hi1 : ComputableInPolyTime (fun p : _ => p.2.idx) P' encUnary := by fun_prop
  have hi2 : ComputableInPolyTime (fun p : _ => j p.1) P' encUnary := hj.comp (by fun_prop)
  exact ComputableInPolyTime.filterWithInput ht
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_eq' hf1 hf2)
      (ComputableInPolyTime.decide_eq' hi1 hi2))

@[fun_prop] private theorem computableInPolyTime_lhsInsertSeen {α : Type}
    {enc : α ↪ List Bool} {fid : α → List Bool} {seen : α → List (List Bool)}
    (hf : ComputableInPolyTime fid enc encBits)
    (hs : ComputableInPolyTime seen enc (encList encBits)) :
    ComputableInPolyTime (fun x => lhsInsertSeen (fid x) (seen x)) enc (encList encBits) := by
  let P' := encProd enc encBits
  have h1 : ComputableInPolyTime (fun p : _ => p.2) P' encBits := by fun_prop
  have h2 : ComputableInPolyTime (fun p : _ => fid p.1) P' encBits := hf.comp (by fun_prop)
  have hany : ComputableInPolyTime (fun x => (seen x).any (· == fid x)) enc encBool :=
    ComputableInPolyTime.anyWithInput hs
      ((ComputableInPolyTime.decide_eq' h1 h2).of_enc_eq fun p => by
        by_cases h : p.2 = fid p.1 <;> simp [h])
  exact (polyTime_cond_bool hany hs ((ComputableInPolyTime.cons encBits).comp
    (hf.prod hs))).of_enc_eq fun x => by simp [lhsInsertSeen]

private theorem computableInPolyTime_lhsSimHashBody (tagDim : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary) (P : DecodablePairingGroupFamily) :
    let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
      (encProd encLHSSimState (encProd encNat (encProd encNat
        (encProd encBits (encList encNat))))))
    ComputableInPolyTime
      (fun q : (LHSSimCaller P × (Bool × List Bool) × LHSSimState ×
          ℕ × ℕ × List Bool × List ℕ) × (List Bool × ℕ) =>
        let st := q.1.2.2.1
        if q.2.2 < tagDim q.1.1.secParam then
          let hits := lhsLookupSimHash st.hashTable q.2.1 q.2.2
          if hits.isEmpty then
            let cv := modOrder (P.G₀.order q.1.1.desc) q.1.2.2.2.1
            let cg := modOrder (P.G₀.order q.1.1.desc) q.1.2.2.2.2.1
            let hWord := lhsHashWordOfExps P q.1.1.desc q.1.1.v₀Word cv cg
            let st' := { st with
              hashTable := ⟨q.2.1, q.2.2, cv, cg, hWord⟩ :: st.hashTable
              seenIds := lhsInsertSeen q.2.1 st.seenIds }
            (hWord, st')
          else ((hits.headD ⟨[], 0, 0, 0, []⟩).elemWord, st)
        else ([], st))
      (encProd E (encProd encBits encUnary)) (encProd encBits encLHSSimState) := by
  let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
    (encProd encLHSSimState (encProd encNat (encProd encNat (encProd encBits (encList encNat))))))
  let E' := encProd E (encProd encBits encUnary)
  let hq := ComputableInPolyTime.id' (encIn := E')
  have hc := hq.fst'.fst'
  have hst := hq.fst'.snd'.snd'.fst'
  have hr1 := hq.fst'.snd'.snd'.snd'.fst'
  have hr2 := hq.fst'.snd'.snd'.snd'.snd'.fst'
  have hfid := hq.snd'.fst'
  have hidx := hq.snd'.snd'
  have hsec := (by fun_prop : ComputableInPolyTime LHSSimCaller.secParam (encLHSSimCaller P)
    encUnary).comp hc
  have hd := (by fun_prop : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P)
    P.G₀.encDesc).comp hc
  have hv₀ := (by fun_prop : ComputableInPolyTime LHSSimCaller.v₀Word (encLHSSimCaller P)
    encBits).comp hc
  have hht := (by fun_prop : ComputableInPolyTime LHSSimState.hashTable encLHSSimState
    (encList encLHSHashWordEntry)).comp hst
  have hstbl := (by fun_prop : ComputableInPolyTime LHSSimState.signedTable encLHSSimState
    (encList encLHSSignedWordEntry)).comp hst
  have hseen := (by fun_prop : ComputableInPolyTime LHSSimState.seenIds encLHSSimState
    (encList encBits)).comp hst
  have hcol := (by fun_prop : ComputableInPolyTime LHSSimState.collided encLHSSimState
    encBool).comp hst
  have hlt := ComputableInPolyTime.unary_lt' hidx (hm.comp hsec)
  have hhits := computableInPolyTime_lhsLookupSimHash hht hfid hidx
  have hord := P.G₀.computableInPolyTime_order.comp hd
  have hcv := computableInPolyTime_modOrder hord hr1
  have hcg := computableInPolyTime_modOrder hord hr2
  have hword := computableInPolyTime_lhsHashWordOfExps P hd hv₀ hcv hcg
  have hent := encLHSHashWordEntry_mk_polyTime hfid hidx hcv hcg hword
  have hstMiss := encLHSSimState_mk_polyTime
    ((ComputableInPolyTime.cons encLHSHashWordEntry).comp (hent.prod hht))
    hstbl (computableInPolyTime_lhsInsertSeen hfid hseen) hcol
  have hhd := ComputableInPolyTime.listHeadDWithInput hhits
    (ComputableInPolyTime.const (⟨[], 0, 0, 0, []⟩ : LHSHashWordEntry))
  have hhitOut := (by fun_prop : ComputableInPolyTime LHSHashWordEntry.elemWord
    encLHSHashWordEntry encBits).comp hhd
  have hEmpty := (ComputableInPolyTime.listIsEmpty (encA := encLHSHashWordEntry)).comp hhits
  have hbranch := polyTime_cond_bool hEmpty (hword.prod hstMiss) (hhitOut.prod hst)
  have hfb := (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod hst
  exact (ComputableInPolyTime.ite_decide hlt hbranch hfb).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lhsSimHashBranch (tagDim : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary) (P : DecodablePairingGroupFamily) :
    let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
      (encProd encLHSSimState (encProd encNat (encProd encNat
        (encProd encBits (encList encNat))))))
    ComputableInPolyTime
      (fun x : LHSSimCaller P × (Bool × List Bool) × LHSSimState × ℕ × ℕ × List Bool × List ℕ =>
        let st := x.2.2.1
        (lhsHashReqDecoder.decode x.2.1.2).elim ([], st) fun p =>
          if p.2 < tagDim x.1.secParam then
            let hits := lhsLookupSimHash st.hashTable p.1 p.2
            if hits.isEmpty then
              let cv := modOrder (P.G₀.order x.1.desc) x.2.2.2.1
              let cg := modOrder (P.G₀.order x.1.desc) x.2.2.2.2.1
              let hWord := lhsHashWordOfExps P x.1.desc x.1.v₀Word cv cg
              let st' := { st with
                hashTable := ⟨p.1, p.2, cv, cg, hWord⟩ :: st.hashTable
                seenIds := lhsInsertSeen p.1 st.seenIds }
              (hWord, st')
            else ((hits.headD ⟨[], 0, 0, 0, []⟩).elemWord, st)
          else ([], st))
      E (encProd encBits encLHSSimState) := by
  let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
    (encProd encLHSSimState (encProd encNat (encProd encNat (encProd encBits (encList encNat))))))
  let hx := ComputableInPolyTime.id' (encIn := E)
  have hdec := lhsHashReqDecoder.computable.comp hx.snd'.fst'.snd'
  have hfb := (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
    hx.snd'.snd'.fst'
  exact (ComputableInPolyTime.optionElimWithInput hdec hfb
    (computableInPolyTime_lhsSimHashBody tagDim hm P)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lhsSimSignBody (tagDim : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary) (P : DecodablePairingGroupFamily) :
    let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
      (encProd encLHSSimState (encProd encNat (encProd encNat
        (encProd encBits (encList encNat))))))
    ComputableInPolyTime
      (fun q : (LHSSimCaller P × (Bool × List Bool) × LHSSimState ×
          ℕ × ℕ × List Bool × List ℕ) × List (List ℕ) =>
        let st := q.1.2.2.1
        if isValidBasis q.1.1.gensEnc.length (tagDim q.1.1.secParam) q.2 then
          if st.seenIds.any (· == q.1.2.2.2.2.2.1) then
            ([], { st with collided := true })
          else
            let (hEntries, sigs) :=
              lhsSimSignEntries P q.1.1 q.1.2.2.2.2.2.1 q.2 q.1.2.2.2.2.2.2
            let st' := { st with
              hashTable := hEntries ++ st.hashTable
              signedTable := ⟨q.1.2.2.2.2.2.1, q.2, sigs⟩ :: st.signedTable
              seenIds := lhsInsertSeen q.1.2.2.2.2.2.1 st.seenIds }
            (encLHSWordBasisSig ⟨q.1.2.2.2.2.2.1, sigs⟩, st')
        else ([], st))
      (encProd E (encList (encList encNat))) (encProd encBits encLHSSimState) := by
  let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
    (encProd encLHSSimState (encProd encNat (encProd encNat (encProd encBits (encList encNat))))))
  let E' := encProd E (encList (encList encNat))
  let hq := ComputableInPolyTime.id' (encIn := E')
  have hc := hq.fst'.fst'
  have hst := hq.fst'.snd'.snd'.fst'
  have hfid := hq.fst'.snd'.snd'.snd'.snd'.snd'.fst'
  have hmus := hq.fst'.snd'.snd'.snd'.snd'.snd'.snd'
  have hbas := hq.snd'
  have hsec := (by fun_prop : ComputableInPolyTime LHSSimCaller.secParam (encLHSSimCaller P)
    encUnary).comp hc
  have hgens := (by fun_prop : ComputableInPolyTime LHSSimCaller.gensEnc (encLHSSimCaller P)
    (encList encBits)).comp hc
  have hht := (by fun_prop : ComputableInPolyTime LHSSimState.hashTable encLHSSimState
    (encList encLHSHashWordEntry)).comp hst
  have hstbl := (by fun_prop : ComputableInPolyTime LHSSimState.signedTable encLHSSimState
    (encList encLHSSignedWordEntry)).comp hst
  have hseen := (by fun_prop : ComputableInPolyTime LHSSimState.seenIds encLHSSimState
    (encList encBits)).comp hst
  have hcol := (by fun_prop : ComputableInPolyTime LHSSimState.collided encLHSSimState
    encBool).comp hst
  have hval := computableInPolyTime_isValidBasis
    ((ComputableInPolyTime.length_list encBits).comp hgens) (hm.comp hsec) hbas
  have heq : ComputableInPolyTime (fun p : _ × List Bool => p.2 == p.1.1.2.2.2.2.2.1)
      (encProd E' encBits) encBool :=
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd E' encBits)
      (hfid.comp (ComputableInPolyTime.fst E' encBits))).of_enc_eq fun p => by
        by_cases h : p.2 = p.1.1.2.2.2.2.2.1 <;> simp [h]
  have hcollBool := ComputableInPolyTime.anyWith heq ComputableInPolyTime.id' hseen
  have hres := (computableInPolyTime_lhsSimSignEntries P).comp
    (hc.prod (hfid.prod (hbas.prod hmus)))
  have hstColl := encLHSSimState_mk_polyTime hht hstbl hseen (.const true)
  have hse := encLHSSignedWordEntry_mk_polyTime hfid hbas hres.snd'
  have hstOk := encLHSSimState_mk_polyTime
    ((ComputableInPolyTime.listAppend encLHSHashWordEntry).comp (hres.fst'.prod hht))
    ((ComputableInPolyTime.cons encLHSSignedWordEntry).comp (hse.prod hstbl))
    (computableInPolyTime_lhsInsertSeen hfid hseen) hcol
  have hwordOk := ComputableInPolyTime.encoding_comp (encLHSWordBasisSig_mk_polyTime hfid hres.snd')
  have hfb := (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod hst
  have hcollPair := (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod hstColl
  exact (polyTime_cond_bool hval (polyTime_cond_bool hcollBool hcollPair (hwordOk.prod hstOk))
    hfb).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lhsSimSignBranch (tagDim : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary) (P : DecodablePairingGroupFamily) :
    let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
      (encProd encLHSSimState (encProd encNat (encProd encNat
        (encProd encBits (encList encNat))))))
    ComputableInPolyTime
      (fun x : LHSSimCaller P × (Bool × List Bool) × LHSSimState × ℕ × ℕ × List Bool × List ℕ =>
        let st := x.2.2.1
        (lhsSignReqDecoder.decode x.2.1.2).elim ([], st) fun basis =>
          if isValidBasis x.1.gensEnc.length (tagDim x.1.secParam) basis then
            if st.seenIds.any (· == x.2.2.2.2.2.1) then
              ([], { st with collided := true })
            else
              let (hEntries, sigs) := lhsSimSignEntries P x.1 x.2.2.2.2.2.1 basis x.2.2.2.2.2.2
              let st' := { st with
                hashTable := hEntries ++ st.hashTable
                signedTable := ⟨x.2.2.2.2.2.1, basis, sigs⟩ :: st.signedTable
                seenIds := lhsInsertSeen x.2.2.2.2.2.1 st.seenIds }
              (encLHSWordBasisSig ⟨x.2.2.2.2.2.1, sigs⟩, st')
          else ([], st))
      E (encProd encBits encLHSSimState) := by
  let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
    (encProd encLHSSimState (encProd encNat (encProd encNat (encProd encBits (encList encNat))))))
  let hx := ComputableInPolyTime.id' (encIn := E)
  have hdec := lhsSignReqDecoder.computable.comp hx.snd'.fst'.snd'
  have hfb := (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
    hx.snd'.snd'.fst'
  exact (ComputableInPolyTime.optionElimWithInput hdec hfb
    (computableInPolyTime_lhsSimSignBody tagDim hm P)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lhsSimStep (tagDim : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary) (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : (LHSSimCaller P × (Bool × List Bool) × LHSSimState) ×
          (ℕ × ℕ × List Bool × List ℕ) =>
        lhsSimStep tagDim P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encProd (encHandlerCall (encLHSSimCaller P) encBool encLHSSimState)
        (encProd encNat (encProd encNat (encProd encBits (encList encNat)))))
      (encProd encBits encLHSSimState) := by
  let E := encProd (encLHSSimCaller P) (encProd (encProd encBool encBits)
    (encProd encLHSSimState (encProd encNat (encProd encNat (encProd encBits (encList encNat))))))
  let E₀ := encProd (encHandlerCall (encLHSSimCaller P) encBool encLHSSimState)
    (encProd encNat (encProd encNat (encProd encBits (encList encNat))))
  let hx := ComputableInPolyTime.id' (encIn := E₀)
  have hreass : ComputableInPolyTime
      (fun x : (LHSSimCaller P × (Bool × List Bool) × LHSSimState) ×
          (ℕ × ℕ × List Bool × List ℕ) =>
        (x.1.1, x.1.2.1, x.1.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) E₀ E :=
    hx.fst'.fst'.prod (hx.fst'.snd'.fst'.prod (hx.fst'.snd'.snd'.prod
      (hx.snd'.fst'.prod (hx.snd'.snd'.fst'.prod (hx.snd'.snd'.snd'.fst'.prod
        hx.snd'.snd'.snd'.snd')))))
  let hy := ComputableInPolyTime.id' (encIn := E)
  have hcolPair := (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).prod
    hy.snd'.snd'.fst'
  have hreq := hy.snd'.fst'.fst'
  have hcol := (by fun_prop : ComputableInPolyTime LHSSimState.collided encLHSSimState
    encBool).comp hy.snd'.snd'.fst'
  have hbody1 := polyTime_cond_bool hreq
    (computableInPolyTime_lhsSimHashBranch tagDim hm P)
    (computableInPolyTime_lhsSimSignBranch tagDim hm P)
  have hbody2 := polyTime_cond_bool hcol hcolPair hbody1
  exact (hbody2.comp hreass).of_enc_eq fun _ => rfl

private theorem isPPTOn_lhsSimTail (tagDim idLen : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    (P : DecodablePairingGroupFamily) :
    IsPPTOn (encLHSSimCaller P)
      (encProd encNat (encProd encBits (encList encNat)))
      (fun c : LHSSimCaller P => do
        let r2 ← P.G₀.sampleExp c.secParam c.desc
        let fid ← encBitString (idLen c.secParam) <$>
          ProbComp.uniform (BitString (idLen c.secParam))
        let μs ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
        return (r2, fid, μs)) := by
  let hsec : ComputableInPolyTime LHSSimCaller.secParam (encLHSSimCaller P) encUnary := by
    fun_prop
  let hdesc : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P) P.G₀.encDesc := by
    fun_prop
  have hr := P.G₀.isPPTOn_sampleExp hsec hdesc
  have hfid := ComputableInPolyTime.uniformBitString (hidLen.comp hsec)
  have hμs := IsPPTOn.replicate hr (hm.comp hsec)
  have hstep3 := (hμs.preprocess (ComputableInPolyTime.fst (encLHSSimCaller P) encBits)).pair
    (ComputableInPolyTime.snd (encLHSSimCaller P) encBits)
  have hstep2 := hfid.keep_input.bind hstep3
  have hstep1 := (hstep2.preprocess (ComputableInPolyTime.fst (encLHSSimCaller P) encNat)).pair
    (ComputableInPolyTime.snd (encLHSSimCaller P) encNat)
  refine (hr.keep_input.bind hstep1).congr fun c => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]

private theorem isPPTOn_lhsSimSample (tagDim idLen : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    (P : DecodablePairingGroupFamily) :
    IsPPTOn (encHandlerCall (encLHSSimCaller P) encBool encLHSSimState)
      (encProd encNat (encProd encNat (encProd encBits (encList encNat))))
      (fun x : LHSSimCaller P × (Bool × List Bool) × LHSSimState =>
        lhsSimSample tagDim idLen P x.1) := by
  let hsec : ComputableInPolyTime LHSSimCaller.secParam (encLHSSimCaller P) encUnary := by
    fun_prop
  let hdesc : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P) P.G₀.encDesc := by
    fun_prop
  have hr := P.G₀.isPPTOn_sampleExp hsec hdesc
  have htail := isPPTOn_lhsSimTail tagDim idLen hm hidLen P
  have hstep0 := (htail.preprocess (ComputableInPolyTime.fst (encLHSSimCaller P) encNat)).pair
    (ComputableInPolyTime.snd (encLHSSimCaller P) encNat)
  have hcaller : IsPPTOn (encLHSSimCaller P)
      (encProd encNat (encProd encNat (encProd encBits (encList encNat))))
      (lhsSimSample tagDim idLen P) := by
    refine (hr.keep_input.bind hstep0).congr fun c => ?_
    dsimp only [lhsSimSample]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
      Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  exact hcaller.preprocess (ComputableInPolyTime.fst (encLHSSimCaller P)
    (encProd (encProd encBool encBits) encLHSSimState))

private theorem isPPTOn_lhsSimOracle (tagDim idLen : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    (P : DecodablePairingGroupFamily) :
    IsPPTOn (encHandlerCall (encLHSSimCaller P) encBool encLHSSimState)
      (encProd encBits encLHSSimState)
      (fun x : LHSSimCaller P × (Bool × List Bool) × LHSSimState =>
        lhsSimOracle tagDim idLen P x.1 x.2.1 x.2.2) :=
  (isPPTOn_lhsSimSample tagDim idLen hm hidLen P).map_with
    (computableInPolyTime_lhsSimStep tagDim hm P)

/-- Polynomial length upper bound `c₀ * ((encDesc desc).length + 1) ^ k₀` for encoded `P.G₀`
elements. -/
@[expose] def encBound₀Fn (P : DecodablePairingGroupFamily) (c₀ k₀ : ℕ)
    (desc : P.G₀.Desc) : ℕ :=
  c₀ * ((P.G₀.encDesc desc).length + 1) ^ k₀

/-- Resource allowance for one call to `lhsSimOracle`. -/
@[expose] def lhsSimRes (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily) (c₀ k₀ : ℕ)
    (caller : LHSSimCaller P) (req : List Bool) : ℕ :=
  32 * req.length + 32 * (tagDim caller.secParam + 1) *
    (idLen caller.secParam + tagDim caller.secParam +
      (encNat (P.G₀.order caller.desc)).length + encBound₀Fn P c₀ k₀ caller.desc + 8) + 64

private theorem computableInPolyTime_lhsSimRes (tagDim idLen : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    (P : DecodablePairingGroupFamily) (c₀ k₀ : ℕ) :
    ComputableInPolyTime (fun p : LHSSimCaller P × List Bool =>
      lhsSimRes tagDim idLen P c₀ k₀ p.1 p.2)
      (encProd (encLHSSimCaller P) encBits) encUnary := by
  let E := encProd (encLHSSimCaller P) encBits
  have hreq : ComputableInPolyTime (fun p : _ => p.2.length) E encUnary :=
    (ComputableInPolyTime.encoding_length encBits).comp (by fun_prop)
  have hsec : ComputableInPolyTime (fun p : _ => p.1.secParam) E encUnary := by fun_prop
  have hdesc : ComputableInPolyTime (fun p : _ => p.1.desc) E P.G₀.encDesc := by fun_prop
  have hordLen : ComputableInPolyTime (fun p : _ => (encNat (P.G₀.order p.1.desc)).length) E
      encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp
      (P.G₀.computableInPolyTime_order.comp hdesc)
  have hbnd : ComputableInPolyTime (fun p : _ => encBound₀Fn P c₀ k₀ p.1.desc) E encUnary :=
    ComputableInPolyTime.unary_mul' (.const c₀) ((ComputableInPolyTime.unary_pow k₀).comp
      (.unary_add' ((ComputableInPolyTime.encoding_length P.G₀.encDesc).comp hdesc) (.const 1)))
  have hm' := hm.comp hsec
  have hid' := hidLen.comp hsec
  have hinner := hid' |>.unary_add' hm' |>.unary_add' hordLen |>.unary_add' hbnd |>.unary_add'
    (.const 8)
  exact ((ComputableInPolyTime.unary_mul' (.const 32) hreq).unary_add'
    ((ComputableInPolyTime.unary_mul' (.const 32) (hm'.unary_add' (.const 1))).unary_mul'
      hinner)).unary_add' (.const 64) |>.of_enc_eq fun _ => rfl

private theorem lhsSimSignEntries_spec (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ) (c₀ k₀ : ℕ)
    (hlen : ∀ x : P.G₀.Carrier c.desc, (P.G₀.encode c.desc x).length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (hblen : basis.length = μs.length) :
    let res := lhsSimSignEntries P c fid basis μs
    res.1.length ≤ μs.length ∧
    (∀ e ∈ res.1, e.fid = fid ∧ e.idx < μs.length ∧ e.coeffV = 0 ∧ e.coeffG = 0 ∧
      e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc) ∧
    res.2.length = μs.length ∧
    (∀ s ∈ res.2, s.length ≤ encBound₀Fn P c₀ k₀ c.desc) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lhsSimSignEntries, hblen]
  · intro e he
    simp only [lhsSimSignEntries, List.mem_map] at he
    rcases he with ⟨⟨⟨row, μ⟩, j⟩, hmem, rfl⟩
    have hj : j < (basis.zip μs).length := by
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩
      have hk' : k < (basis.zip μs).length := by simpa [List.length_zipIdx] using hk
      have hje := congrArg Prod.snd heq
      simp only [List.getElem_zipIdx, Nat.zero_add] at hje
      omega
    have hjμ : j < μs.length := by simpa [hblen] using hj
    refine ⟨rfl, hjμ, rfl, rfl, ?_⟩
    rw [wordLinearComb₀_eq_fold, lhsNegWord₀_encode, P.G₀.smul_encode, P.G₀.add_encode]
    exact hlen _
  · simp [lhsSimSignEntries]
  · intro s hs
    simp only [lhsSimSignEntries, List.mem_map] at hs
    rcases hs with ⟨μ, _, rfl⟩
    rw [elem₀OrZero_eq_encode, P.G₀.smul_encode]
    exact hlen _

private theorem length_modOrder_le {q x : ℕ} (hq : 0 < q) :
    (encNat (modOrder q x)).length ≤ (encNat q).length :=
  length_encNat_mono (by simp [modOrder, hq.ne', (Nat.mod_lt x hq).le])

private theorem length_lhsInsertSeen_le (fid : List Bool) (seen : List (List Bool)) :
    (encList encBits (lhsInsertSeen fid seen)).length ≤
      (encList encBits seen).length + (2 * fid.length + 1) := by
  dsimp only [lhsInsertSeen]
  split_ifs
  · exact Nat.le_add_right _ _
  · rw [length_encList_cons]; simp [encBits]; omega

private theorem length_encLHSSimState_mono {ht₁ ht₂ : List LHSHashWordEntry}
    {st₁ st₂ : List LHSSignedWordEntry} {si₁ si₂ : List (List Bool)} {c₁ c₂ : Bool}
    (dh ds di : ℕ)
    (hh : (encList encLHSHashWordEntry ht₁).length ≤ (encList encLHSHashWordEntry ht₂).length + dh)
    (hs : (encList encLHSSignedWordEntry st₁).length ≤
      (encList encLHSSignedWordEntry st₂).length + ds)
    (hi : (encList encBits si₁).length ≤ (encList encBits si₂).length + di) :
    (encLHSSimState ⟨ht₁, st₁, si₁, c₁⟩).length ≤
      (encLHSSimState ⟨ht₂, st₂, si₂, c₂⟩).length + 2 * dh + 2 * ds + 2 * di := by
  rw [length_encLHSSimState, length_encLHSSimState]
  dsimp only
  omega

private theorem mem_support_lhsSimSample {tagDim idLen : ℕ → ℕ}
    {P : DecodablePairingGroupFamily} {c : LHSSimCaller P} {r : ℕ × ℕ × List Bool × List ℕ}
    (hr : r ∈ (ProbComp.eval (lhsSimSample tagDim idLen P c)).support) :
    r.2.2.1.length = idLen c.secParam ∧ r.2.2.2.length = tagDim c.secParam := by
  simp only [lhsSimSample, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    PMF.support_bind, PMF.support_map, PMF.support_pure, Set.mem_iUnion, Set.mem_image,
    Set.mem_singleton_iff] at hr
  rcases hr with ⟨_, _, _, _, fid, ⟨f, _, rfl⟩, μs, hμs, rfl⟩
  rw [ProbComp.eval_replicate_iid, PMF.support_map] at hμs
  rcases hμs with ⟨v, _, rfl⟩
  simp [encBitString]

private theorem mem_headD_of_ne_nil {α : Type} {xs : List α} {d : α} (h : xs ≠ []) :
    xs.headD d ∈ xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons a _ => simp

private theorem lhsSimOracle_preserves_hash_miss (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState) (p : List Bool × ℕ)
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (r1 r2 : ℕ) (hdec : lhsHashReqDecoder.decode reqB = some p) (hlt : p.2 < tagDim c.secParam) :
    let q := P.G₀.order c.desc
    let hWord := lhsHashWordOfExps P c.desc c.v₀Word (modOrder q r1) (modOrder q r2)
    let st' := { st with
      hashTable := ⟨p.1, p.2, modOrder q r1, modOrder q r2, hWord⟩ :: st.hashTable
      seenIds := lhsInsertSeen p.1 st.seenIds }
    (∀ e ∈ st'.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc) ∧
    hWord.length ≤ lhsSimRes tagDim idLen P c₀ k₀ c reqB ∧
    (encLHSSimState st').length ≤
      (encLHSSimState st).length + lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
  have henc : encProd encBits encUnary p = reqB :=
    (lhsHashReqDecoder.decode_eq_some_iff reqB p).mp hdec
  have hfp : p.1.length ≤ reqB.length := by
    simpa only [← henc, encBits, Function.Embedding.refl_apply] using
      length_fst_le_encProd encBits encUnary p.1 p.2
  have hsp : p.2 ≤ reqB.length := by
    simpa only [← henc, encUnary_apply, List.length_replicate] using
      length_snd_le_encProd encBits encUnary p.1 p.2
  obtain ⟨hx, hxw⟩ := lhsHashWordOfExps_eq_encode P c.desc c.v₀Word
    (modOrder (P.G₀.order c.desc) r1) (modOrder (P.G₀.order c.desc) r2)
  have hwl : (lhsHashWordOfExps P c.desc c.v₀Word _ _).length ≤ encBound₀Fn P c₀ k₀ c.desc :=
    hxw.symm ▸ hlen c.desc hx
  have hq : 0 < P.G₀.order c.desc := (P.G₀.prime_order c.desc).pos
  have hcv := length_modOrder_le (x := r1) hq
  have hcg := length_modOrder_le (x := r2) hq
  let ent : LHSHashWordEntry :=
    ⟨p.1, p.2, modOrder (P.G₀.order c.desc) r1, modOrder (P.G₀.order c.desc) r2,
      lhsHashWordOfExps P c.desc c.v₀Word
        (modOrder (P.G₀.order c.desc) r1) (modOrder (P.G₀.order c.desc) r2)⟩
  have heLen : (encLHSHashWordEntry ent).length ≤ 2 * reqB.length + 2 * reqB.length +
      4 * (encNat (P.G₀.order c.desc)).length + encBound₀Fn P c₀ k₀ c.desc + 4 := by
    rw [length_encLHSHashWordEntry]; dsimp only [ent]; omega
  have hstLen := length_encLHSSimState_mono (ht₁ := ent :: st.hashTable) (ht₂ := st.hashTable)
    (st₁ := st.signedTable) (st₂ := st.signedTable)
    (si₁ := lhsInsertSeen p.1 st.seenIds) (si₂ := st.seenIds)
    (c₁ := st.collided) (c₂ := st.collided)
    (2 * (encLHSHashWordEntry ent).length + 1) 0 (2 * p.1.length + 1)
    (by rw [length_encList_cons]; omega) le_rfl (length_lhsInsertSeen_le _ _)
  have hb1 : encBound₀Fn P c₀ k₀ c.desc ≤ lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
    dsimp only [lhsSimRes]; nlinarith
  have hb2 : 2 * (2 * (encLHSHashWordEntry ent).length + 1) + 2 * 0 + 2 * (2 * p.1.length + 1) ≤
      lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
    dsimp only [lhsSimRes]; nlinarith
  have hstEq : (⟨st.hashTable, st.signedTable, st.seenIds, st.collided⟩ : LHSSimState) = st := rfl
  refine ⟨fun e he => ?_, hwl.trans hb1, hstLen.trans (by rw [hstEq]; omega)⟩
  rcases List.mem_cons.mp he with rfl | hm
  · exact hwl
  · exact hinv e hm

private theorem lhsSimOracle_preserves_hash (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState)
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) :
    let out := lhsSimStep tagDim P c (true, reqB) st r1 r2 fid μs
    (∀ e ∈ out.2.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc) ∧
    out.1.length ≤ lhsSimRes tagDim idLen P c₀ k₀ c reqB ∧
    (encLHSSimState out.2).length ≤
      (encLHSSimState st).length + lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
  dsimp only [lhsSimStep]
  rcases st with ⟨ht, stbl, seen, _ | _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hdec : lhsHashReqDecoder.decode reqB with
    | none => simp only [Option.elim_none]; exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩
    | some p =>
      simp only [Option.elim_some]
      by_cases hlt : p.2 < tagDim c.secParam
      · simp only [hlt, ↓reduceIte]
        by_cases hEmpty : (lhsLookupSimHash ht p.1 p.2).isEmpty = true
        · simp only [hEmpty, ↓reduceIte]
          exact lhsSimOracle_preserves_hash_miss tagDim idLen P c₀ k₀ hlen c reqB
            ⟨ht, stbl, seen, false⟩ p hinv r1 r2 hdec hlt
        · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
          have hne : lhsLookupSimHash ht p.1 p.2 ≠ [] := by
            simpa [List.isEmpty_eq_false_iff] using hEmpty
          have hmem : (lhsLookupSimHash ht p.1 p.2).headD ⟨[], 0, 0, 0, []⟩ ∈ ht :=
            (List.mem_filter.mp (mem_headD_of_ne_nil hne)).1
          have hb1 : encBound₀Fn P c₀ k₀ c.desc ≤ lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
            dsimp only [lhsSimRes]; nlinarith
          exact ⟨hinv, (hinv _ hmem).trans hb1, Nat.le_add_right _ _⟩
      · simp only [hlt, ↓reduceIte]; exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩
  · simp only [↓reduceIte]; exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩

private theorem lhsSimOracle_preserves_sign_ok (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState)
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (fid : List Bool) (μs : List ℕ) (basis : List (List ℕ))
    (hfid : fid.length = idLen c.secParam) (hμs : μs.length = tagDim c.secParam)
    (hdec : lhsSignReqDecoder.decode reqB = some basis)
    (hval : isValidBasis c.gensEnc.length (tagDim c.secParam) basis = true) :
    let res := lhsSimSignEntries P c fid basis μs
    let st' := { st with
      hashTable := res.1 ++ st.hashTable
      signedTable := ⟨fid, basis, res.2⟩ :: st.signedTable
      seenIds := lhsInsertSeen fid st.seenIds }
    (∀ e ∈ st'.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc) ∧
    (encLHSWordBasisSig ⟨fid, res.2⟩).length ≤ lhsSimRes tagDim idLen P c₀ k₀ c reqB ∧
    (encLHSSimState st').length ≤
      (encLHSSimState st).length + lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
  have hblen : basis.length = μs.length := by
    simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq] at hval; exact hval.1.trans hμs.symm
  obtain ⟨hl1, hspec, hl2, hsigsBnd⟩ :=
    lhsSimSignEntries_spec P c fid basis μs c₀ k₀ (hlen c.desc) hblen
  have hencReq : (encList (encList encNat) basis).length = reqB.length :=
    congrArg List.length ((lhsSignReqDecoder.decode_eq_some_iff reqB basis).mp hdec)
  let B := encBound₀Fn P c₀ k₀ c.desc
  let M := tagDim c.secParam
  let res := lhsSimSignEntries P c fid basis μs
  have hE : ∀ e ∈ res.1, (encLHSHashWordEntry e).length ≤
      2 * idLen c.secParam + 2 * M + 2 * B + 16 := by
    intro e he
    obtain ⟨h1, h2, h3, h4, h5⟩ := hspec e he
    have h0len : (encNat 0).length ≤ 2 := by decide
    rw [length_encLHSHashWordEntry, h1, h3, h4, hfid]; omega
  have hHlen : (encList encLHSHashWordEntry res.1).length ≤
      M * (2 * (2 * idLen c.secParam + 2 * M + 2 * B + 16) + 1) :=
    (length_encList_le_const_sum encLHSHashWordEntry res.1 _ hE).trans
      (Nat.mul_le_mul_right _ (hl1.trans_eq hμs))
  have hSigsLen : (encList encBits res.2).length ≤ M * (2 * B + 1) :=
    (length_encList_le_const_sum encBits res.2 B hsigsBnd).trans
      (Nat.mul_le_mul_right _ (hl2.trans hμs).le)
  have hOut : (encLHSWordBasisSig ⟨fid, res.2⟩).length ≤
      2 * idLen c.secParam + 1 + M * (2 * B + 1) := by
    change (encProd encBits (encList encBits) (fid, res.2)).length ≤ _
    rw [length_encProd_apply, encBits_apply, hfid]; omega
  have hSE : (encLHSSignedWordEntry ⟨fid, basis, res.2⟩).length ≤
      2 * idLen c.secParam + 2 * reqB.length + M * (2 * B + 1) + 2 := by
    rw [length_encLHSSignedWordEntry]; dsimp only; rw [hfid, hencReq]; omega
  have hstLen := length_encLHSSimState_mono (ht₁ := res.1 ++ st.hashTable) (ht₂ := st.hashTable)
    (st₁ := ⟨fid, basis, res.2⟩ :: st.signedTable) (st₂ := st.signedTable)
    (si₁ := lhsInsertSeen fid st.seenIds) (si₂ := st.seenIds)
    (c₁ := st.collided) (c₂ := st.collided)
    (encList encLHSHashWordEntry res.1).length
    (2 * (encLHSSignedWordEntry ⟨fid, basis, res.2⟩).length + 1) (2 * fid.length + 1)
    (by rw [length_encList_append]; omega) (by rw [length_encList_cons]; omega)
    (length_lhsInsertSeen_le _ _)
  have hb1 : 2 * idLen c.secParam + 1 + M * (2 * B + 1) ≤
      lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
    dsimp only [lhsSimRes, M, B]; nlinarith
  have hb2 : 2 * (encList encLHSHashWordEntry res.1).length +
      2 * (2 * (encLHSSignedWordEntry ⟨fid, basis, res.2⟩).length + 1) +
      2 * (2 * fid.length + 1) ≤ lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
    dsimp only [lhsSimRes, M, B]; nlinarith
  have hstEq : (⟨st.hashTable, st.signedTable, st.seenIds, st.collided⟩ : LHSSimState) = st := rfl
  refine ⟨fun e he => ?_, hOut.trans hb1, hstLen.trans (by rw [hstEq]; omega)⟩
  rcases List.mem_append.mp he with hm | hm
  · exact (hspec e hm).2.2.2.2
  · exact hinv e hm

private theorem lhsSimOracle_preserves_sign (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c₀ k₀ : ℕ)
    (hlen : ∀ (d : P.G₀.Desc) (x : P.G₀.Carrier d),
      (P.G₀.encode d x).length ≤ encBound₀Fn P c₀ k₀ d)
    (c : LHSSimCaller P) (reqB : List Bool) (st : LHSSimState)
    (hinv : ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ)
    (hfid : fid.length = idLen c.secParam) (hμs : μs.length = tagDim c.secParam) :
    let out := lhsSimStep tagDim P c (false, reqB) st r1 r2 fid μs
    (∀ e ∈ out.2.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc) ∧
    out.1.length ≤ lhsSimRes tagDim idLen P c₀ k₀ c reqB ∧
    (encLHSSimState out.2).length ≤
      (encLHSSimState st).length + lhsSimRes tagDim idLen P c₀ k₀ c reqB := by
  dsimp only [lhsSimStep]
  rcases st with ⟨ht, stbl, seen, _ | _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hdec : lhsSignReqDecoder.decode reqB with
    | none => simp only [Option.elim_none]; exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩
    | some basis =>
      simp only [Option.elim_some]
      by_cases hval : isValidBasis c.gensEnc.length (tagDim c.secParam) basis = true
      · simp only [hval, ↓reduceIte]
        by_cases hseen : seen.any (· == fid) = true
        · simp only [hseen, ↓reduceIte]
          have hstLen := length_encLHSSimState_mono (ht₁ := ht) (ht₂ := ht)
            (st₁ := stbl) (st₂ := stbl) (si₁ := seen) (si₂ := seen)
            (c₁ := true) (c₂ := false) 0 0 0 le_rfl le_rfl le_rfl
          exact ⟨hinv, Nat.zero_le _, hstLen.trans (Nat.le_add_right _ _)⟩
        · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
          exact lhsSimOracle_preserves_sign_ok tagDim idLen P c₀ k₀ hlen c reqB
            ⟨ht, stbl, seen, false⟩ hinv fid μs basis hfid hμs hdec hval
      · simp only [hval, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩
  · simp only [↓reduceIte]; exact ⟨hinv, Nat.zero_le _, Nat.le_add_right _ _⟩

end SimOraclePPT

/-! ### Extraction postprocessor and uniform strict-PPT `CoCDHAdversary` reduction -/

/-- Resolve the `(coeffV, coeffG, elemWord)` triple for `(fid, j)` using cached entries from
`table` or the supplied candidate exponents `(cs[j], es[j])`. -/
@[expose] def lhsResolveTag (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (table : List LHSHashWordEntry) (fid : List Bool) (j : ℕ) (cs es : List ℕ) :
    ℕ × ℕ × List Bool :=
  let hits := lhsLookupSimHash table fid j
  if hits.isEmpty then
    let cv := modOrder (P.G₀.order c.desc) (cs.getD j 0)
    let cg := modOrder (P.G₀.order c.desc) (es.getD j 0)
    (cv, cg, lhsHashWordOfExps P c.desc c.v₀Word cv cg)
  else
    let e := hits.headD ⟨[], 0, 0, 0, []⟩
    (e.coeffV, e.coeffG, e.elemWord)

/-- Dot product modulo `q` (`0` when `q = 0`) of two natural-number lists. -/
@[expose] def dotMod (q : ℕ) (xs ys : List ℕ) : ℕ :=
  (xs.zip ys).foldl (fun acc p => modOrder q (acc + p.1 * p.2)) 0

/-- Coordinatewise difference `(w_i + q - s_i % q) % q` (or `0` when `q = 0`). -/
@[expose] def vecSubMod (q : ℕ) (ws sub : List ℕ) : List ℕ :=
  (ws.zip sub).map fun p => if q = 0 then 0 else (p.1 + q - p.2 % q) % q

/-- Deterministic verification check inside the simulator extraction postprocessor. -/
@[expose] def lhsVerifySim (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (hWords : List (List Bool)) (forgery : LHSWordForgery) : Bool :=
  let hVec := P.G₀.add (c.desc, wordLinearComb₀ P c.desc forgery.vec.data c.gensEnc,
    wordLinearComb₀ P c.desc forgery.vec.coeff hWords)
  let g₁Word := P.G₁.encode c.desc (P.G₁.generator c.desc)
  c.gensEnc.all (fun w => P.isElem₀ (c.desc, w)) &&
    forgery.vec.isValid c.gensEnc.length hWords.length &&
    P.isElem₀ (c.desc, forgery.signature) &&
    decide (P.pairEncoded (c.desc, forgery.signature, g₁Word) =
      P.pairEncoded (c.desc, hVec, c.u₁Word))

/-- Scalar `coeffG` component of `lhsResolveTag` output. -/
abbrev lhsResolvedB (e : ℕ × ℕ × List Bool) : ℕ := e.2.1
/-- Encoded group-element word component of `lhsResolveTag` output. -/
abbrev lhsResolvedHWord (e : ℕ × ℕ × List Bool) : List Bool := e.2.2

/-- Type-1 (`id*` never signed) co-CDH extraction returning an encoded `P.G₀` word. -/
@[expose] def lhsExtractType1 (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (resolved : List (ℕ × ℕ × List Bool)) (forgery : LHSWordForgery) : List Bool :=
  let q := P.G₀.order c.desc
  let u₀G := elem₀OrZero P c.desc c.u₀Word
  let A := modOrder q (dotMod q forgery.vec.data c.aList +
    dotMod q forgery.vec.coeff (resolved.map (·.1)))
  let B := modOrder q (dotMod q forgery.vec.data c.bList +
    dotMod q forgery.vec.coeff (resolved.map lhsResolvedB))
  if A = 0 then P.G₀.encode c.desc 0
  else
    let invA := BinaryGcd.modInv A q
    let diff := P.G₀.add (c.desc, elem₀OrZero P c.desc forgery.signature,
      lhsNegWord₀ P c.desc (P.G₀.smul (c.desc, B, u₀G)))
    P.G₀.smul (c.desc, invA, diff)

/-- Type-2 (`id*` signed in `se`) co-CDH extraction returning an encoded `P.G₀` word. -/
@[expose] def lhsExtractType2 (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (se : LHSSignedWordEntry) (forgery : LHSWordForgery) : List Bool :=
  let q := P.G₀.order c.desc
  let u₀G := elem₀OrZero P c.desc c.u₀Word
  let combRow := wordVecLinComb q c.gensEnc.length forgery.vec.coeff se.basis
  let Δs := vecSubMod q forgery.vec.data combRow
  let A := dotMod q Δs c.aList
  let B := dotMod q Δs c.bList
  if A = 0 then P.G₀.encode c.desc 0
  else
    let invA := BinaryGcd.modInv A q
    let σComb := wordLinearComb₀ P c.desc forgery.vec.coeff se.sigs
    let σDiff := P.G₀.add (c.desc, elem₀OrZero P c.desc forgery.signature,
      lhsNegWord₀ P c.desc σComb)
    let finalDiff := P.G₀.add (c.desc, σDiff,
      lhsNegWord₀ P c.desc (P.G₀.smul (c.desc, B, u₀G)))
    P.G₀.smul (c.desc, invA, finalDiff)

/-- Combined co-CDH extraction postprocessor mapping `(caller, (forgery, st), cs, es)` to an
encoded `P.G₀.Carrier caller.desc` word. -/
@[expose] def lhsExtractFromSim (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (out : LHSWordForgery × LHSSimState) (cs es : List ℕ) : List Bool :=
  let m := tagDim c.secParam
  let resolved := (List.range m).map fun j =>
    lhsResolveTag P c out.2.hashTable out.1.id j cs es
  let hWords := resolved.map lhsResolvedHWord
  if !(lhsVerifySim P c hWords out.1) || out.2.collided then
    P.G₀.encode c.desc 0
  else
    let signedHits := out.2.signedTable.filter fun e => decide (e.fid = out.1.id)
    let raw :=
      if signedHits.isEmpty then lhsExtractType1 P c resolved out.1
      else lhsExtractType2 P c (signedHits.headD ⟨[], [], []⟩) out.1
    elem₀OrZero P c.desc raw

/-- Uniform strict-PPT `CoCDHAdversary` reducing `LHSSecure` to `PrimeOrderGroupFamily.CoCDH`. -/
@[expose] noncomputable def lhsToCoCDHAdversary (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) :
    P.G₀.CoCDHAdversary P.G₁ :=
  fun n desc u₀ u₁ v₀ => do
    let aList ← OracleComp.replicate (dataDim n) (P.G₀.sampleExp n desc)
    let bList ← OracleComp.replicate (dataDim n) (P.G₀.sampleExp n desc)
    let u₀Word := P.G₀.encode desc u₀
    let u₁Word := P.G₁.encode desc u₁
    let v₀Word := P.G₀.encode desc v₀
    let g₀Word := P.G₀.encode desc (P.G₀.generator desc)
    let gensEnc := (aList.zip bList).map fun ⟨a, b⟩ =>
      P.G₀.add (desc, P.G₀.smul (desc, a, v₀Word), P.G₀.smul (desc, b, g₀Word))
    let caller : LHSSimCaller P :=
      ⟨n, desc, u₀Word, u₁Word, v₀Word, aList, bList, gensEnc⟩
    let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, gensEnc, u₁Word⟩
    let out ← ProbOracleComp.runState (adversary n pkWord) (lhsSimOracle tagDim idLen P caller)
      |>.run ⟨[], [], [], false⟩
    let cs ← OracleComp.replicate (tagDim n) (P.G₀.sampleExp n desc)
    let es ← OracleComp.replicate (tagDim n) (P.G₀.sampleExp n desc)
    return (P.decode₀ desc (lhsExtractFromSim P tagDim caller out cs es)).getD 0

section ReductionPPT

@[fun_prop] private theorem computableInPolyTime_lhsResolveTag (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {ht : α → List LHSHashWordEntry}
    {fid : α → List Bool} {j : α → ℕ} {cs es : α → List ℕ}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hht : ComputableInPolyTime ht enc (encList encLHSHashWordEntry))
    (hfid : ComputableInPolyTime fid enc encBits)
    (hj : ComputableInPolyTime j enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encNat))
    (hes : ComputableInPolyTime es enc (encList encNat)) :
    ComputableInPolyTime
      (fun x => lhsResolveTag P (c x) (ht x) (fid x) (j x) (cs x) (es x)) enc
      (encProd encNat (encProd encNat encBits)) := by
  have hhits := computableInPolyTime_lhsLookupSimHash hht hfid hj
  have hd := (by fun_prop : ComputableInPolyTime LHSHashWordEntry.elemWord encLHSHashWordEntry
    encBits)
  have hhd := ComputableInPolyTime.listHeadDWithInput hhits
    (ComputableInPolyTime.const (⟨[], 0, 0, 0, []⟩ : LHSHashWordEntry))
  have hord := P.G₀.computableInPolyTime_order.comp
    ((by fun_prop : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P)
      P.G₀.encDesc).comp hc)
  have hcv := computableInPolyTime_modOrder hord
    (ComputableInPolyTime.listGetDWithInput hcs hj 0)
  have hcg := computableInPolyTime_modOrder hord
    (ComputableInPolyTime.listGetDWithInput hes hj 0)
  have hw := computableInPolyTime_lhsHashWordOfExps P
    ((by fun_prop : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P)
      P.G₀.encDesc).comp hc)
    ((by fun_prop : ComputableInPolyTime LHSSimCaller.v₀Word (encLHSSimCaller P)
      encBits).comp hc) hcv hcg
  have hmiss := hcv.prod (hcg.prod hw)
  have hhit := ((by fun_prop : ComputableInPolyTime LHSHashWordEntry.coeffV encLHSHashWordEntry
    encNat).comp hhd).prod
    (((by fun_prop : ComputableInPolyTime LHSHashWordEntry.coeffG encLHSHashWordEntry
      encNat).comp hhd).prod (hd.comp hhd))
  exact (polyTime_cond_bool ((ComputableInPolyTime.listIsEmpty (encA := encLHSHashWordEntry)).comp
    hhits) hmiss hhit).of_enc_eq fun _ => rfl

@[fun_prop] private theorem computableInPolyTime_dotMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {xs ys : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hys : ComputableInPolyTime ys enc (encList encNat)) :
    ComputableInPolyTime (fun x => dotMod (q x) (xs x) (ys x)) enc encNat := by
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => modOrder p.1.1 (p.1.2 + p.2.1 * p.2.2))
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat := by
    let E := encProd (encProd encNat encNat) (encProd encNat encNat)
    have hq' : ComputableInPolyTime (fun p : _ => p.1.1) E encNat := by fun_prop
    have ha' : ComputableInPolyTime (fun p : _ => p.1.2) E encNat := by fun_prop
    have hx' : ComputableInPolyTime (fun p : _ => p.2.1) E encNat := by fun_prop
    have hy' : ComputableInPolyTime (fun p : _ => p.2.2) E encNat := by fun_prop
    exact computableInPolyTime_modOrder hq'
      (ComputableInPolyTime.binary_add' ha' (ComputableInPolyTime.binary_mul' hx' hy'))
  let inv (x : α) (acc : ℕ) : Prop := acc ≤ q x
  have hsize : PolyBounded (fun x => (enc x).length) (fun x => (encNat (q x)).length) := by
    have hu := (ComputableInPolyTime.encoding_length encNat).comp hq
    simpa only [encUnary_apply, List.length_replicate, Function.comp_apply] using
      hu.polyBounded_length
  exact (ComputableInPolyTime.foldlWith_inv (step := fun q acc p => modOrder q (acc + p.1 * p.2))
    hq ((ComputableInPolyTime.zip encNat encNat).comp (hxs.prod hys)) (.const 0) hstep inv
    (fun _ => Nat.zero_le _)
    (fun x _ _ _ _ => by
      dsimp only [inv, modOrder]
      split_ifs with hq0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)).le)
    hsize (fun _ _ h => length_encNat_mono h)).of_enc_eq fun _ => rfl

@[fun_prop] private theorem computableInPolyTime_vecSubMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {ws sub : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hws : ComputableInPolyTime ws enc (encList encNat))
    (hsub : ComputableInPolyTime sub enc (encList encNat)) :
    ComputableInPolyTime (fun x => vecSubMod (q x) (ws x) (sub x)) enc (encList encNat) := by
  have hbody : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => if p.1 = 0 then 0 else (p.2.1 + p.1 - p.2.2 % p.1) % p.1)
      (encProd encNat (encProd encNat encNat)) encNat := by
    let E := encProd encNat (encProd encNat encNat)
    have hq' : ComputableInPolyTime (fun p : _ => p.1) E encNat := by fun_prop
    have hw' : ComputableInPolyTime (fun p : _ => p.2.1) E encNat := by fun_prop
    have hs' : ComputableInPolyTime (fun p : _ => p.2.2) E encNat := by fun_prop
    have hdiff := ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hw' hq')
      (ComputableInPolyTime.binary_mod' hs' hq')
    exact (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hq' (.const 0))
      (.const 0) (ComputableInPolyTime.binary_mod' hdiff hq')).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWith hbody hq
    ((ComputableInPolyTime.zip encNat encNat).comp (hws.prod hsub))).of_enc_eq fun _ => rfl

@[fun_prop] private theorem computableInPolyTime_lhsVerifySim (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {hw : α → List (List Bool)} {fg : α → LHSWordForgery}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hhw : ComputableInPolyTime hw enc (encList encBits))
    (hfg : ComputableInPolyTime fg enc encLHSWordForgery) :
    ComputableInPolyTime (fun x => lhsVerifySim P (c x) (hw x) (fg x)) enc encBool := by
  have hd := (by fun_prop : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P)
    P.G₀.encDesc).comp hc
  have hgens := (by fun_prop : ComputableInPolyTime LHSSimCaller.gensEnc (encLHSSimCaller P)
    (encList encBits)).comp hc
  have hu₁ := (by fun_prop : ComputableInPolyTime LHSSimCaller.u₁Word (encLHSSimCaller P)
    encBits).comp hc
  have hdata := (by fun_prop : ComputableInPolyTime (fun f : LHSWordForgery => f.vec.data)
    encLHSWordForgery (encList encNat)).comp hfg
  have hcoeff := (by fun_prop : ComputableInPolyTime (fun f : LHSWordForgery => f.vec.coeff)
    encLHSWordForgery (encList encNat)).comp hfg
  have hsig := (by fun_prop : ComputableInPolyTime LHSWordForgery.signature encLHSWordForgery
    encBits).comp hfg
  have hall : ComputableInPolyTime (fun x => (c x).gensEnc.all fun w => P.isElem₀ ((c x).desc, w))
      enc encBool :=
    ComputableInPolyTime.allWith
      (P.computableInPolyTime_isElem₀_app (ComputableInPolyTime.fst P.G₀.encDesc encBits)
        (ComputableInPolyTime.snd P.G₀.encDesc encBits)) hd hgens
  have hv1 := ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp hdata)
    ((ComputableInPolyTime.length_list encBits).comp hgens)
  have hv2 := ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length_list encNat).comp
    hcoeff) ((ComputableInPolyTime.length_list encBits).comp hhw)
  have hval : ComputableInPolyTime
      (fun x => (fg x).vec.isValid (c x).gensEnc.length (hw x).length) enc encBool :=
    (ComputableInPolyTime.bool_and' hv1 hv2).of_enc_eq fun _ => rfl
  have hisSig := P.computableInPolyTime_isElem₀_app hd hsig
  have hVec := P.G₀.computableInPolyTime_add.comp (hd.prod
    ((computableInPolyTime_wordLinearComb₀ P hd hdata hgens).prod
      (computableInPolyTime_wordLinearComb₀ P hd hcoeff hhw)))
  have hp1 := P.computableInPolyTime_pairEncoded.comp
    (hd.prod (hsig.prod (P.G₁.computableInPolyTime_encode_generator hd)))
  have hp2 := P.computableInPolyTime_pairEncoded.comp (hd.prod (hVec.prod hu₁))
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hall hval) hisSig)
    (ComputableInPolyTime.decide_eq' hp1 hp2)).of_enc_eq fun _ => rfl

@[fun_prop] private theorem computableInPolyTime_lhsExtractType1 (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {res : α → List (ℕ × ℕ × List Bool)} {fg : α → LHSWordForgery}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hres : ComputableInPolyTime res enc (encList (encProd encNat (encProd encNat encBits))))
    (hfg : ComputableInPolyTime fg enc encLHSWordForgery) :
    ComputableInPolyTime (fun x => lhsExtractType1 P (c x) (res x) (fg x)) enc encBits := by
  have hd := (by fun_prop : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P)
    P.G₀.encDesc).comp hc
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hu₀ := computableInPolyTime_elem₀OrZero P hd
    ((by fun_prop : ComputableInPolyTime LHSSimCaller.u₀Word (encLHSSimCaller P) encBits).comp hc)
  have hdata := (by fun_prop : ComputableInPolyTime (fun f : LHSWordForgery => f.vec.data)
    encLHSWordForgery (encList encNat)).comp hfg
  have hcoeff := (by fun_prop : ComputableInPolyTime (fun f : LHSWordForgery => f.vec.coeff)
    encLHSWordForgery (encList encNat)).comp hfg
  have haL := (by fun_prop : ComputableInPolyTime LHSSimCaller.aList (encLHSSimCaller P)
    (encList encNat)).comp hc
  have hbL := (by fun_prop : ComputableInPolyTime LHSSimCaller.bList (encLHSSimCaller P)
    (encList encNat)).comp hc
  have hcs := ComputableInPolyTime.mapWith
    (by fun_prop : ComputableInPolyTime (fun q : Unit × (ℕ × ℕ × List Bool) => q.2.1)
      (encProd encUnit (encProd encNat (encProd encNat encBits))) encNat)
    (.const ()) hres
  have hes := ComputableInPolyTime.mapWith
    (by fun_prop : ComputableInPolyTime (fun q : Unit × (ℕ × ℕ × List Bool) => q.2.2.1)
      (encProd encUnit (encProd encNat (encProd encNat encBits))) encNat)
    (.const ()) hres
  have hA := computableInPolyTime_modOrder hq (ComputableInPolyTime.binary_add'
    (computableInPolyTime_dotMod hq hdata haL) (computableInPolyTime_dotMod hq hcoeff hcs))
  have hB := computableInPolyTime_modOrder hq (ComputableInPolyTime.binary_add'
    (computableInPolyTime_dotMod hq hdata hbL) (computableInPolyTime_dotMod hq hcoeff hes))
  have hzero := P.G₀.computableInPolyTime_encode_zero hd
  have hinvA := ComputableInPolyTime.binary_modInv' hA hq
  have hsigG := computableInPolyTime_elem₀OrZero P hd
    ((by fun_prop : ComputableInPolyTime LHSWordForgery.signature encLHSWordForgery encBits).comp
      hfg)
  have hBu₀ := P.G₀.computableInPolyTime_smul.comp (hd.prod (hB.prod hu₀))
  have hdiff := P.G₀.computableInPolyTime_add.comp
    (hd.prod (hsigG.prod (computableInPolyTime_lhsNegWord₀ P hd hBu₀)))
  have hnonz := P.G₀.computableInPolyTime_smul.comp (hd.prod (hinvA.prod hdiff))
  exact (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hA (.const 0))
    hzero hnonz).of_enc_eq fun _ => rfl

@[fun_prop] private theorem computableInPolyTime_lhsExtractType2 (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {c : α → LHSSimCaller P} {se : α → LHSSignedWordEntry} {fg : α → LHSWordForgery}
    (hc : ComputableInPolyTime c enc (encLHSSimCaller P))
    (hse : ComputableInPolyTime se enc encLHSSignedWordEntry)
    (hfg : ComputableInPolyTime fg enc encLHSWordForgery) :
    ComputableInPolyTime (fun x => lhsExtractType2 P (c x) (se x) (fg x)) enc encBits := by
  have hd := (by fun_prop : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P)
    P.G₀.encDesc).comp hc
  have hq := P.G₀.computableInPolyTime_order.comp hd
  have hu₀ := computableInPolyTime_elem₀OrZero P hd
    ((by fun_prop : ComputableInPolyTime LHSSimCaller.u₀Word (encLHSSimCaller P) encBits).comp hc)
  have hdDim := (ComputableInPolyTime.length_list encBits).comp
    ((by fun_prop : ComputableInPolyTime LHSSimCaller.gensEnc (encLHSSimCaller P)
      (encList encBits)).comp hc)
  have hdata := (by fun_prop : ComputableInPolyTime (fun f : LHSWordForgery => f.vec.data)
    encLHSWordForgery (encList encNat)).comp hfg
  have hcoeff := (by fun_prop : ComputableInPolyTime (fun f : LHSWordForgery => f.vec.coeff)
    encLHSWordForgery (encList encNat)).comp hfg
  have hbas := (by fun_prop : ComputableInPolyTime LHSSignedWordEntry.basis
    encLHSSignedWordEntry (encList (encList encNat))).comp hse
  have hsigs := (by fun_prop : ComputableInPolyTime LHSSignedWordEntry.sigs
    encLHSSignedWordEntry (encList encBits)).comp hse
  have haL := (by fun_prop : ComputableInPolyTime LHSSimCaller.aList (encLHSSimCaller P)
    (encList encNat)).comp hc
  have hbL := (by fun_prop : ComputableInPolyTime LHSSimCaller.bList (encLHSSimCaller P)
    (encList encNat)).comp hc
  have hcomb := computableInPolyTime_wordVecLinComb hq hdDim hcoeff hbas
  have hΔ := computableInPolyTime_vecSubMod hq hdata hcomb
  have hA := computableInPolyTime_dotMod hq hΔ haL
  have hB := computableInPolyTime_dotMod hq hΔ hbL
  have hzero := P.G₀.computableInPolyTime_encode_zero hd
  have hinvA := ComputableInPolyTime.binary_modInv' hA hq
  have hsigG := computableInPolyTime_elem₀OrZero P hd
    ((by fun_prop : ComputableInPolyTime LHSWordForgery.signature encLHSWordForgery encBits).comp
      hfg)
  have hσComb := computableInPolyTime_wordLinearComb₀ P hd hcoeff hsigs
  have hσDiff := P.G₀.computableInPolyTime_add.comp
    (hd.prod (hsigG.prod (computableInPolyTime_lhsNegWord₀ P hd hσComb)))
  have hBu₀ := P.G₀.computableInPolyTime_smul.comp (hd.prod (hB.prod hu₀))
  have hfDiff := P.G₀.computableInPolyTime_add.comp
    (hd.prod (hσDiff.prod (computableInPolyTime_lhsNegWord₀ P hd hBu₀)))
  have hnonz := P.G₀.computableInPolyTime_smul.comp (hd.prod (hinvA.prod hfDiff))
  exact (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hA (.const 0))
    hzero hnonz).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lhsExtractFromSim (tagDim : ℕ → ℕ)
    (hm : ComputableInPolyTime tagDim encUnary encUnary) (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (LHSSimCaller P × (LHSWordForgery × LHSSimState)) × (List ℕ × List ℕ) =>
        lhsExtractFromSim P tagDim p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encLHSSimCaller P) (encProd encLHSWordForgery encLHSSimState))
        (encProd (encList encNat) (encList encNat)))
      encBits := by
  let E := encProd (encProd (encLHSSimCaller P) (encProd encLHSWordForgery encLHSSimState))
    (encProd (encList encNat) (encList encNat))
  have hc : ComputableInPolyTime (fun p : _ => p.1.1) E (encLHSSimCaller P) := by fun_prop
  have hd : ComputableInPolyTime (fun p : _ => p.1.1.desc) E P.G₀.encDesc := by fun_prop
  have hfg : ComputableInPolyTime (fun p : _ => p.1.2.1) E encLHSWordForgery := by fun_prop
  have hst : ComputableInPolyTime (fun p : _ => p.1.2.2) E encLHSSimState := by fun_prop
  have hcs : ComputableInPolyTime (fun p : _ => p.2.1) E (encList encNat) := by fun_prop
  have hes : ComputableInPolyTime (fun p : _ => p.2.2) E (encList encNat) := by fun_prop
  have hrng : ComputableInPolyTime (fun p : _ => List.range (tagDim p.1.1.secParam)) E
      (encList encUnary) :=
    ComputableInPolyTime.range.comp (hm.comp (by fun_prop))
  let PE := encProd (encLHSSimCaller P) (encProd (encList encLHSHashWordEntry)
    (encProd encBits (encProd (encList encNat) (encList encNat))))
  have hpar : ComputableInPolyTime
      (fun p : _ => (p.1.1, p.1.2.2.hashTable, p.1.2.1.id, p.2.1, p.2.2)) E PE :=
    hc.prod ((by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.2.hashTable) E
      (encList encLHSHashWordEntry)).prod
      ((by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.1.id) E encBits).prod
        (hcs.prod hes)))
  have hresBody : ComputableInPolyTime
      (fun q : _ × ℕ => lhsResolveTag P q.1.1 q.1.2.1 q.1.2.2.1 q.2 q.1.2.2.2.1 q.1.2.2.2.2)
      (encProd PE encUnary) (encProd encNat (encProd encNat encBits)) := by fun_prop
  have hres := ComputableInPolyTime.mapWith hresBody hpar hrng
  have hwords := ComputableInPolyTime.mapWith
    (by fun_prop : ComputableInPolyTime (fun q : Unit × (ℕ × ℕ × List Bool) => q.2.2.2)
      (encProd encUnit (encProd encNat (encProd encNat encBits))) encBits)
    (.const ()) hres
  have hfail := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_not.comp (computableInPolyTime_lhsVerifySim P hc hwords hfg))
    (by fun_prop : ComputableInPolyTime (fun p : _ => p.1.2.2.collided) E encBool)
  have hfid1 := (by fun_prop : ComputableInPolyTime LHSSignedWordEntry.fid encLHSSignedWordEntry
    encBits).comp (ComputableInPolyTime.snd E encLHSSignedWordEntry)
  have hfid2 := (by fun_prop : ComputableInPolyTime LHSWordForgery.id encLHSWordForgery
    encBits).comp (hfg.comp (ComputableInPolyTime.fst E encLHSSignedWordEntry))
  have hsHits : ComputableInPolyTime
      (fun p : _ => p.1.2.2.signedTable.filter fun e => decide (e.fid = p.1.2.1.id)) E
      (encList encLHSSignedWordEntry) :=
    ComputableInPolyTime.filterWithInput (by fun_prop)
      (ComputableInPolyTime.decide_eq' hfid1 hfid2)
  have hse := ComputableInPolyTime.listHeadDWithInput hsHits
    (ComputableInPolyTime.const (⟨[], [], []⟩ : LHSSignedWordEntry))
  have hraw := polyTime_cond_bool
    ((ComputableInPolyTime.listIsEmpty (encA := encLHSSignedWordEntry)).comp hsHits)
    (computableInPolyTime_lhsExtractType1 P hc hres hfg)
    (computableInPolyTime_lhsExtractType2 P hc hse hfg)
  exact (polyTime_cond_bool hfail (P.G₀.computableInPolyTime_encode_zero hd)
    (computableInPolyTime_elem₀OrZero P hd hraw)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_coCDHInputFields (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun x : P.G₀.CoCDHInput P.G₁ =>
        (x.secParam, x.groupParameters, P.G₀.encode x.groupParameters x.leftZero,
          P.G₁.encode x.groupParameters x.leftOne, P.G₀.encode x.groupParameters x.rightZero))
      (P.G₀.encCoCDHInput P.G₁)
      (encProd encUnary (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits)))) :=
  (ComputableInPolyTime.id' (encIn := P.G₀.encCoCDHInput P.G₁)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lhsSimCallerPost (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.CoCDHInput P.G₁ × (List ℕ × List ℕ) =>
        let x := p.1; let aList := p.2.1; let bList := p.2.2
        let v₀Word := P.G₀.encode x.groupParameters x.rightZero
        let g₀Word := P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)
        let gensEnc := (aList.zip bList).map fun ⟨a, b⟩ =>
          P.G₀.add (x.groupParameters, P.G₀.smul (x.groupParameters, a, v₀Word),
            P.G₀.smul (x.groupParameters, b, g₀Word))
        (⟨x.secParam, x.groupParameters, P.G₀.encode x.groupParameters x.leftZero,
          P.G₁.encode x.groupParameters x.leftOne, v₀Word, aList, bList, gensEnc⟩ :
          LHSSimCaller P))
      (encProd (P.G₀.encCoCDHInput P.G₁) (encProd (encList encNat) (encList encNat)))
      (encLHSSimCaller P) := by
  let E' := encProd (P.G₀.encCoCDHInput P.G₁) (encProd (encList encNat) (encList encNat))
  let hp := ComputableInPolyTime.id' (encIn := E')
  have hf := (computableInPolyTime_coCDHInputFields P).comp hp.fst'
  have hzip := (ComputableInPolyTime.zip encNat encNat).comp
    (hp.snd'.fst'.prod hp.snd'.snd')
  let Q := encProd (encProd P.G₀.encDesc encBits) (encProd encNat encNat)
  let hq := ComputableInPolyTime.id' (encIn := Q)
  have hm : ComputableInPolyTime
      (fun q : (P.G₀.Desc × List Bool) × (ℕ × ℕ) =>
        P.G₀.add (q.1.1, P.G₀.smul (q.1.1, q.2.1, q.1.2),
          P.G₀.smul (q.1.1, q.2.2, P.G₀.encode q.1.1 (P.G₀.generator q.1.1)))) Q encBits := by
    have h1 := P.G₀.computableInPolyTime_smul.comp
      (hq.fst'.fst'.prod (hq.snd'.fst'.prod hq.fst'.snd'))
    have h2 := P.G₀.computableInPolyTime_smul.comp
      (hq.fst'.fst'.prod (hq.snd'.snd'.prod
        (P.G₀.computableInPolyTime_encode_generator hq.fst'.fst')))
    exact P.G₀.computableInPolyTime_add.comp (hq.fst'.fst'.prod (h1.prod h2))
  exact encLHSSimCaller_mk_polyTime P hf.fst' hf.snd'.fst' hf.snd'.snd'.fst'
    hf.snd'.snd'.snd'.fst' hf.snd'.snd'.snd'.snd' hp.snd'.fst' hp.snd'.snd'
    (ComputableInPolyTime.mapWith hm (hf.snd'.fst'.prod hf.snd'.snd'.snd'.snd') hzip)

private theorem isPPTOn_lhsSimCaller (P : DecodablePairingGroupFamily) (dataDim : ℕ → ℕ)
    (hd : ComputableInPolyTime dataDim encUnary encUnary) :
    IsPPTOn (P.G₀.encCoCDHInput P.G₁) (encLHSSimCaller P)
      (fun x : P.G₀.CoCDHInput P.G₁ => do
        let aList ← OracleComp.replicate (dataDim x.secParam)
          (P.G₀.sampleExp x.secParam x.groupParameters)
        let bList ← OracleComp.replicate (dataDim x.secParam)
          (P.G₀.sampleExp x.secParam x.groupParameters)
        let u₀Word := P.G₀.encode x.groupParameters x.leftZero
        let u₁Word := P.G₁.encode x.groupParameters x.leftOne
        let v₀Word := P.G₀.encode x.groupParameters x.rightZero
        let g₀Word := P.G₀.encode x.groupParameters (P.G₀.generator x.groupParameters)
        let gensEnc := (aList.zip bList).map fun ⟨a, b⟩ =>
          P.G₀.add (x.groupParameters, P.G₀.smul (x.groupParameters, a, v₀Word),
            P.G₀.smul (x.groupParameters, b, g₀Word))
        return ⟨x.secParam, x.groupParameters, u₀Word, u₁Word, v₀Word, aList, bList, gensEnc⟩) := by
  have hf := computableInPolyTime_coCDHInputFields P
  have hr := IsPPTOn.replicate (P.G₀.isPPTOn_sampleExp hf.fst' hf.snd'.fst') (hd.comp hf.fst')
  have hstep := (hr.preprocess (ComputableInPolyTime.fst (P.G₀.encCoCDHInput P.G₁)
    (encList encNat))).pair (ComputableInPolyTime.snd (P.G₀.encCoCDHInput P.G₁) (encList encNat))
  have hpair := hr.keep_input.bind hstep
  refine (hpair.keep_input.map (computableInPolyTime_lhsSimCallerPost P)).congr fun x => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]

private theorem isPPTOn_lhsSimPairCaller (P : DecodablePairingGroupFamily)
    {tagDim : ℕ → ℕ} (hm : ComputableInPolyTime tagDim encUnary encUnary) :
    IsPPTOn (encLHSSimCaller P) (encProd (encList encNat) (encList encNat))
      (fun c => do
        let cs ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
        let es ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
        return (cs, es)) := by
  have hsec : ComputableInPolyTime LHSSimCaller.secParam (encLHSSimCaller P) encUnary := by
    fun_prop
  have hdesc : ComputableInPolyTime LHSSimCaller.desc (encLHSSimCaller P) P.G₀.encDesc := by
    fun_prop
  have hcs0 : IsPPTOn (encLHSSimCaller P) (encList encNat)
      (fun c => OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)) :=
    IsPPTOn.replicate (P.G₀.isPPTOn_sampleExp hsec hdesc) (hm.comp hsec)
  have hstep := (hcs0.preprocess (ComputableInPolyTime.fst (encLHSSimCaller P)
    (encList encNat))).pair (ComputableInPolyTime.snd (encLHSSimCaller P) (encList encNat))
  refine (hcs0.keep_input.bind hstep).congr fun c => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]

private theorem isPPTOn_lhsSimCallerRun (P : DecodablePairingGroupFamily)
    {tagDim idLen : ℕ → ℕ}
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    {adversary : LHSAdversary} (hadv : IsOraclePPT encLHSWordForgery adversary) :
    IsPPTOn (encLHSSimCaller P)
      (encProd (encProd encLHSWordForgery encLHSSimState)
        (encProd (encList encNat) (encList encNat)))
      (fun c : LHSSimCaller P => do
        let pkWord := encLHSWordPublicKey P.G₀ ⟨c.desc, c.gensEnc, c.u₁Word⟩
        let out ← ProbOracleComp.runState (adversary c.secParam pkWord)
          (lhsSimOracle tagDim idLen P c) |>.run ⟨[], [], [], false⟩
        let cs ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
        let es ← OracleComp.replicate (tagDim c.secParam) (P.G₀.sampleExp c.secParam c.desc)
        return (out, cs, es)) := by
  obtain ⟨c₀, k₀, hlen₀⟩ := P.G₀.exists_length_encode_le
  let inv (c : LHSSimCaller P) (st : LHSSimState) : Prop :=
    ∀ e ∈ st.hashTable, e.elemWord.length ≤ encBound₀Fn P c₀ k₀ c.desc
  have hpk : ComputableInPolyTime
      (fun c : LHSSimCaller P => (⟨c.desc, c.gensEnc, c.u₁Word⟩ : LHSWordPublicKey P.G₀))
      (encLHSSimCaller P) (encLHSWordPublicKey P.G₀) := by fun_prop
  have hprep := (by fun_prop : ComputableInPolyTime LHSSimCaller.secParam (encLHSSimCaller P)
    encUnary).prod (ComputableInPolyTime.encoding_comp hpk)
  have hpres : ∀ (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimState),
      inv c st → ∀ result ∈ (lhsSimOracle tagDim idLen P c req st).eval.support,
        inv c result.2 ∧ result.1.length ≤ lhsSimRes tagDim idLen P c₀ k₀ c req.2 ∧
        (encLHSSimState result.2).length ≤
          (encLHSSimState st).length + lhsSimRes tagDim idLen P c₀ k₀ c req.2 := by
    intro c req st hst result hmem
    simp only [lhsSimOracle, ProbComp.eval_map, PMF.support_map, Set.mem_image] at hmem
    rcases hmem with ⟨r, hr, rfl⟩
    obtain ⟨hfid, hμs⟩ := mem_support_lhsSimSample hr
    rcases req with ⟨_ | _, reqB⟩
    · exact lhsSimOracle_preserves_sign tagDim idLen P c₀ k₀ hlen₀ c reqB st hst
        r.1 r.2.1 r.2.2.1 r.2.2.2 hfid hμs
    · exact lhsSimOracle_preserves_hash tagDim idLen P c₀ k₀ hlen₀ c reqB st hst
        r.1 r.2.1 r.2.2.1 r.2.2.2
  have hrun := IsOraclePPT.isPPTOn_runState hadv hprep
    (isPPTOn_lhsSimOracle tagDim idLen hm hidLen P)
    (.const (⟨[], [], [], false⟩ : LHSSimState)) inv (fun _ _ h => by cases h)
    (computableInPolyTime_lhsSimRes tagDim idLen hm hidLen P c₀ k₀) hpres
  have hp2 := ((isPPTOn_lhsSimPairCaller P hm).preprocess (ComputableInPolyTime.fst
    (encLHSSimCaller P) (encProd encLHSWordForgery encLHSSimState))).pair
    (ComputableInPolyTime.snd (encLHSSimCaller P) (encProd encLHSWordForgery encLHSSimState))
  refine (hrun.keep_input.bind hp2).congr fun c => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform strict-PPT certificate for `lhsToCoCDHAdversary`**. -/
theorem isPPT_lhsToCoCDHAdversary (P : DecodablePairingGroupFamily)
    {dataDim tagDim idLen : ℕ → ℕ}
    (hd : ComputableInPolyTime dataDim encUnary encUnary)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    {adversary : LHSAdversary} (hadv : IsOraclePPT encLHSWordForgery adversary) :
    (lhsToCoCDHAdversary P dataDim tagDim idLen adversary).IsPPT := by
  let E := P.G₀.encCoCDHInput P.G₁
  let EC := encLHSSimCaller P
  let EOut := encProd (encProd encLHSWordForgery encLHSSimState)
    (encProd (encList encNat) (encList encNat))
  have hsub := ((isPPTOn_lhsSimCallerRun P hm hidLen hadv).preprocess
    (ComputableInPolyTime.snd E EC)).keep_input
  have hfull := (isPPTOn_lhsSimCaller P dataDim hd).keep_input.bind hsub
  have hx := ComputableInPolyTime.fst (encProd E EC) EOut
  let hout := ComputableInPolyTime.snd (encProd E EC) EOut
  have hextr := (computableInPolyTime_lhsExtractFromSim tagDim hm P).comp
    ((hx.snd'.prod hout.fst').prod hout.snd')
  have hdesc := (computableInPolyTime_coCDHInputFields P).snd'.fst'.comp hx.fst'
  have hpost := computableInPolyTime_elem₀OrZero P hdesc hextr
  refine (hfull.map hpost).congr fun x => ?_
  dsimp only [lhsToCoCDHAdversary]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, elem₀OrZero_eq_encode]

end ReductionPPT

/-! ### Game hops and concrete unforgeability reduction to co-CDH -/

section GameHops

/-- Uniformly parameterized public key `⟨desc, gs, sk • g₁⟩`. -/
private def lhsUniformPK (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    LHSWordPublicKey P.G₀ :=
  ⟨desc, List.ofFn fun i => P.G₀.encode desc (gs i), P.G₁.encode desc (sk • P.G₁.generator desc)⟩

/-- Real adaptive ROM game body at fixed `(desc, sk, ys)` (`gs i = ys i • g₀`). -/
private noncomputable def lhsRealBody (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ)
    (sk : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc)) : Game :=
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let pk := lhsUniformPK P desc d gs sk
  (ProbOracleComp.runWith (lhsRealOracle P desc d m idLen gs sk)
    (adversary n (encLHSWordPublicKey P.G₀ pk)) (lhsRealInit P desc)).bind
    (lhsRealEvalForgery P desc d m pk)

/-- Collision-free non-aborting adaptive ROM game body at fixed `(desc, sk, ys)`. -/
private noncomputable def lhsCleanBody (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ)
    (sk : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc)) : Game :=
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let pk := lhsUniformPK P desc d gs sk
  (ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs sk)
    (adversary n (encLHSWordPublicKey P.G₀ pk)) (lhsRealInit P desc)).bind fun out =>
      if out.2.collided then PMF.pure false else lhsRealEvalForgery P desc d m pk out

private theorem lhsUnforgeabilityGame_desc_eq (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    (ProbComp.eval (lhsWordKeyGen P dataDim n desc)).bind (fun kp =>
      let d := dataDim n
      let m := tagDim n
      let gs := decode₀Fin P desc kp.publicKey.dataGenerators d
      let sk : ZMod (P.G₀.order desc) := (kp.secretKey : ZMod (P.G₀.order desc))
      let pkWord := encLHSWordPublicKey P.G₀ kp.publicKey
      (ProbOracleComp.runWith (lhsRealOracle P desc d m (idLen n) gs sk)
        (adversary n pkWord) (lhsRealInit P desc)).bind
        (lhsRealEvalForgery P desc d m kp.publicKey)) =
    (ProbComp.eval (P.G₀.sampleExp n desc)).bind fun sk0 =>
      (PMF.iid (ProbComp.eval (P.G₀.sampleExp n desc)) (dataDim n)).bind fun rs =>
        lhsRealBody P desc (dataDim n) (tagDim n) (idLen n) adversary n
          (sk0 : ZMod (P.G₀.order desc)) (fun i => (rs i : ZMod (P.G₀.order desc))) := by
  dsimp only [lhsWordKeyGen]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate_iid, PMF.bind_map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun sk0 _ =>
    PMF.bind_congr_on_support _ _ _ fun rs _ => ?_
  have hgs : (List.ofFn rs).map (fun r => P.G₀.smul (desc, r, P.G₀.encode desc
      (P.G₀.generator desc))) = List.ofFn fun i : Fin (dataDim n) =>
      P.G₀.encode desc ((rs i : ZMod (P.G₀.order desc)) • P.G₀.generator desc) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_ofFn, P.G₀.smul_encode]
  have hdec : decode₀Fin P desc (List.ofFn fun i : Fin (dataDim n) =>
      P.G₀.encode desc ((rs i : ZMod (P.G₀.order desc)) • P.G₀.generator desc)) (dataDim n) =
      fun i => (rs i : ZMod (P.G₀.order desc)) • P.G₀.generator desc := by
    ext i
    simp [decode₀Fin, List.getD_eq_getElem?_getD, P.decode₀_encode]
  have hpk1 : P.G₁.smul (desc, sk0, P.G₁.encode desc (P.G₁.generator desc)) =
      P.G₁.encode desc ((sk0 : ZMod (P.G₀.order desc)) • P.G₁.generator desc) := by
    rw [P.G₁.smul_encode]
  simp only [lhsRealBody, lhsUniformPK, hgs, hpk1, hdec]

private theorem advantage_lhsReal_desc_le_uniform (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game.advantage
      ((ProbComp.eval (lhsWordKeyGen P dataDim n desc)).bind fun kp =>
        let d := dataDim n
        let m := tagDim n
        let gs := decode₀Fin P desc kp.publicKey.dataGenerators d
        let sk : ZMod (P.G₀.order desc) := (kp.secretKey : ZMod (P.G₀.order desc))
        let pkWord := encLHSWordPublicKey P.G₀ kp.publicKey
        (ProbOracleComp.runWith (lhsRealOracle P desc d m (idLen n) gs sk)
          (adversary n pkWord) (lhsRealInit P desc)).bind
          (lhsRealEvalForgery P desc d m kp.publicKey))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) (dataDim n)).bind fun ys =>
          lhsRealBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk ys) ≤
      ((1 + dataDim n : ℕ) : ℝ≥0) / 2 ^ n := by
  rw [lhsUnforgeabilityGame_desc_eq]
  let mid : Game := (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
    (PMF.iid (ProbComp.eval (P.G₀.sampleExp n desc)) (dataDim n)).bind fun rs =>
      lhsRealBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk
        fun i => (rs i : ZMod (P.G₀.order desc))
  refine (Game.advantage_triangle _ mid _).trans ?_
  have h1 : Game.advantage _ mid ≤ 1 / 2 ^ n := P.G₀.advantage_bind_sampleExp_le n desc _
  have h2 : Game.advantage mid _ ≤ (dataDim n : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) _ _ fun sk =>
      P.G₀.advantage_bind_iid_sampleExp_le n desc (dataDim n) fun ys =>
        lhsRealBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk ys
  calc _ ≤ (1 : ℝ≥0) / 2 ^ n + (dataDim n : ℝ≥0) / 2 ^ n := add_le_add h1 h2
    _ = ((1 + dataDim n : ℕ) : ℝ≥0) / 2 ^ n := by push_cast; rw [add_div]

private theorem lhsRealHashStep_collided (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fromHash : Bool) (fid : List Bool) (j : ℕ) (st : LHSRealState P desc)
    {h : P.G₀.Carrier desc} {st' : LHSRealState P desc}
    (hmem : (h, st') ∈ (lhsRealHashStep P desc fromHash fid j st).support) :
    st'.collided = st.collided ∧
      (st'.seenIds = st.seenIds ∨
        (st.seenIds.any (· == fid) = false ∧ st'.seenIds = fid :: st.seenIds)) := by
  dsimp only [lhsRealHashStep] at hmem
  cases hlu : lhsLookupRealHash st.hashTable fid j with
  | some e =>
    simp only [hlu, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  | none =>
    simp only [hlu, PMF.support_map, Set.mem_image, Prod.mk.injEq] at hmem
    rcases hmem with ⟨y, _, _, rfl⟩
    dsimp only [lhsInsertSeen]
    split_ifs with hseen
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr ⟨Bool.eq_false_iff.mpr hseen, rfl⟩⟩

private theorem lhsRealFillTags_collided_seenIds (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fromHash : Bool) (fid : List Bool) :
    ∀ (js : List ℕ) (st : LHSRealState P desc) {hs : List (P.G₀.Carrier desc)}
      {st' : LHSRealState P desc},
      (hs, st') ∈ (lhsRealFillTags P desc fromHash fid js st).support →
        st'.collided = st.collided ∧
        (st'.seenIds = st.seenIds ∨
          (st.seenIds.any (· == fid) = false ∧ st'.seenIds = fid :: st.seenIds))
  | [], st, _, _, hmem => by
    simp only [lhsRealFillTags, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩
    exact ⟨rfl, Or.inl rfl⟩
  | j :: js, st, _, _, hmem => by
    simp only [lhsRealFillTags, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
      Set.mem_image, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨h, st1⟩, h1, ⟨hs1, st2⟩, h2, _, rfl⟩
    obtain ⟨hc1, hs1'⟩ := lhsRealHashStep_collided P desc fromHash fid j st h1
    obtain ⟨hc2, hs2'⟩ := lhsRealFillTags_collided_seenIds P desc fromHash fid js st1 h2
    refine ⟨hc2.trans hc1, ?_⟩
    rcases hs1' with hst1 | ⟨hf1, hst1⟩
    · rcases hs2' with hst2 | ⟨hf2, hst2⟩
      · exact Or.inl (hst2.trans hst1)
      · exact Or.inr ⟨hst1 ▸ hf2, hst2.trans (congrArg (fid :: ·) hst1)⟩
    · have hfidIn : (fid :: st.seenIds).any (· == fid) = true := by simp
      rcases hs2' with hst2 | ⟨hf2, _⟩
      · exact Or.inr ⟨hf1, hst2.trans hst1⟩
      · rw [hst1, hfidIn] at hf2; cases hf2

private theorem lhsIdenticalUntilBad_agree (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    ∀ q st, ¬st.collided = true → ∀ a s', ¬s'.collided = true →
      lhsRealOracle P desc d m idLen gs sk q st (a, s') =
        lhsNoCollOracle P desc d m idLen gs sk q st (a, s') := by
  intro q st hgood1 a s' hgood2
  rcases st with ⟨ht, stbl, seen, _ | _⟩
  · dsimp only [lhsRealOracle, lhsNoCollOracle]
    cases q.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases lhsSignReqDecoder.decode q.2 with
      | none => rfl
      | some basis =>
        by_cases hval : isValidBasis d m basis = true
        · simp only [hval, ↓reduceIte]
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun fid => congrArg _ ?_
          by_cases hseen : seen.any (· == fid) = true
          · have hL : ∀ f : List (P.G₀.Carrier desc) × LHSRealState P desc →
                List Bool × LHSRealState P desc,
                (∀ x, (f x).2.collided = x.2.collided) →
                ((lhsRealFillTags P desc false fid (List.range m)
                  { hashTable := ht, signedTable := stbl, seenIds := seen,
                    collided := false || seen.any (· == fid) }).map f) (a, s') = 0 := by
              intro f hf
              rw [PMF.apply_eq_zero_iff, PMF.support_map, Set.mem_image]
              rintro ⟨x, hx, hfx⟩
              have hcol := (lhsRealFillTags_collided_seenIds P desc false fid _ _ hx).1
              have hcol2 : (f x).2.collided = s'.collided := congrArg (fun z => z.2.collided) hfx
              exact absurd (hcol2.symm.trans ((hf x).trans (hcol.trans (by simp [hseen])))) hgood2
            rw [hL _ (fun _ => rfl)]
            simp only [hseen, ↓reduceIte]
            symm
            rw [PMF.apply_eq_zero_iff, PMF.support_pure, Set.mem_singleton_iff]
            rintro ⟨⟩
            exact absurd rfl hgood2
          · have hseenF : seen.any (· == fid) = false := Bool.eq_false_iff.mpr hseen
            simp only [hseenF, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    · rfl
  · exact absurd rfl hgood1

private theorem lhsIdenticalUntilBad_absorb_first (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) :
    ∀ q st, st.collided = true →
      ∀ res ∈ (lhsRealOracle P desc d m idLen gs sk q st).support, res.2.collided = true := by
  intro q st hbad res hmem
  dsimp only [lhsRealOracle] at hmem
  rcases hq : q.1 with _ | _
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hmem
    cases hdec : lhsSignReqDecoder.decode q.2 with
    | none =>
      simp only [hdec, PMF.support_pure, Set.mem_singleton_iff] at hmem
      cases hmem; exact hbad
    | some basis =>
      simp only [hdec] at hmem
      split_ifs at hmem with hval
      · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hmem
        rcases hmem with ⟨fid, _, ⟨_, st1⟩, h1, rfl⟩
        exact (lhsRealFillTags_collided_seenIds P desc false fid _ _ h1).1.trans (by simp [hbad])
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hmem
        cases hmem; exact hbad
  · simp only [hq, ↓reduceIte] at hmem
    cases hdec : lhsHashReqDecoder.decode q.2 with
    | none =>
      simp only [hdec, PMF.support_pure, Set.mem_singleton_iff] at hmem
      cases hmem; exact hbad
    | some p =>
      simp only [hdec] at hmem
      split_ifs at hmem with hlt
      · simp only [PMF.support_map, Set.mem_image] at hmem
        rcases hmem with ⟨⟨_, st1⟩, h1, rfl⟩
        exact (lhsRealHashStep_collided P desc true p.1 p.2 st h1).1.trans hbad
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hmem
        cases hmem; exact hbad

private theorem lhsIdenticalUntilBad (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    ProbOracleComp.IdenticalUntilBad
      (lhsRealOracle P desc d m idLen gs sk)
      (lhsNoCollOracle P desc d m idLen gs sk)
      (fun st => st.collided = true) :=
  OracleComp.IdenticalUntilBad.sumHandler_lift_left ProbComp.unifOracle
    { agree := lhsIdenticalUntilBad_agree P desc d m idLen gs sk
      absorb_first := lhsIdenticalUntilBad_absorb_first P desc d m idLen gs sk
      absorb_second := fun q st hbad res hmem => by
        dsimp only [lhsNoCollOracle] at hmem
        simp only [hbad, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hmem
        cases hmem; exact hbad }

private theorem lhsSampleId_bad_le (idLen : ℕ) (seen : List (List Bool)) :
    (lhsSampleId idLen).toOuterMeasure {fid | seen.any (· == fid) = true} ≤
      (seen.length : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ idLen)⁻¹ := by
  classical
  rw [lhsSampleId, PMF.toOuterMeasure_map_apply,
    Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard : (Finset.univ.filter (· ∈ encBitString idLen ⁻¹'
      {fid | seen.any (· == fid) = true})).card ≤ seen.length := by
    refine (Finset.card_le_card_of_injOn (encBitString idLen) ?_ ?_).trans
      (List.toFinset_card_le seen)
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Set.mem_preimage,
        Set.mem_ofPred_eq, true_and, List.any_eq_true, beq_iff_eq] at hf
      rcases hf with ⟨w, hw, rfl⟩
      exact List.mem_toFinset.mpr hw
    · intro f _ g _ hfg
      exact (encBitString idLen).injective hfg
  have hcard' : (Fintype.card (BitString idLen) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ idLen := by
    simp [BitString]
  rw [hcard']
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

private theorem toOuterMeasure_eq_zero_of_support {α : Type*} (p : PMF α) (s : Set α)
    (hs : ∀ x ∈ p.support, x ∉ s) : p.toOuterMeasure s = 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine (tsum_congr fun x => ?_).trans tsum_zero
  by_cases hxp : x ∈ p.support
  · exact Set.indicator_of_notMem (hs x hxp) _
  · rw [PMF.mem_support_iff, not_not] at hxp
    exact Set.indicator_apply_eq_zero.mpr fun _ => hxp

private theorem lhsRealOracle_bad_sign_le (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc))
    (payload : List Bool) (st : LHSRealState P desc) (hcF : st.collided = false) :
    (lhsRealOracle P desc d m idLen gs sk (false, payload) st).toOuterMeasure
        {x : List Bool × LHSRealState P desc | x.2.collided = true} ≤
      st.seenIds.length * ((2 : ℝ≥0∞) ^ idLen)⁻¹ := by
  dsimp only [lhsRealOracle]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases lhsSignReqDecoder.decode payload with
  | none =>
    simp [hcF]
  | some basis =>
    by_cases hval : isValidBasis d m basis = true
    · simp only [hval, ↓reduceIte, PMF.toOuterMeasure_bind_apply]
      refine (tsum_le_tsum (g := fun fid : List Bool =>
          if st.seenIds.any (· == fid) = true then lhsSampleId idLen fid else 0)
        fun fid => ?_).trans ?_
      · by_cases hs : st.seenIds.any (· == fid) = true
        · simp only [hs, ↓reduceIte]
          exact mul_le_of_le_one_right (by positivity) (Probability.PMF.toOuterMeasure_le_one _ _)
        · have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hs
          have hzero : ∀ f : List (P.G₀.Carrier desc) × LHSRealState P desc →
              List Bool × LHSRealState P desc, (∀ x, (f x).2.collided = x.2.collided) →
              ((lhsRealFillTags P desc false fid (List.range m)
                { st with collided := st.collided || st.seenIds.any (· == fid) }).map
                f).toOuterMeasure {x | x.2.collided = true} = 0 := by
            intro f hf
            refine toOuterMeasure_eq_zero_of_support _ _ fun x hx => ?_
            simp only [PMF.support_map, Set.mem_image] at hx
            rcases hx with ⟨y, hy, rfl⟩
            have hcol := (lhsRealFillTags_collided_seenIds P desc false fid _ _ hy).1
            simp [Set.mem_ofPred_eq, hf y, hcol, hcF, hsf]
          rw [hzero _ (fun _ => rfl), mul_zero]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, le_rfl]
      · have hmeas : (∑' fid : List Bool, if st.seenIds.any (· == fid) = true then
            lhsSampleId idLen fid else 0) =
            (lhsSampleId idLen).toOuterMeasure {fid | st.seenIds.any (· == fid) = true} := by
          rw [PMF.toOuterMeasure_apply]
          refine tsum_congr fun fid => ?_
          by_cases hs : st.seenIds.any (· == fid) = true
          · rw [Set.indicator_of_mem hs]; simp only [hs, ↓reduceIte]
          · rw [Set.indicator_of_notMem hs]
            have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hs
            simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        rw [hmeas]
        exact lhsSampleId_bad_le idLen st.seenIds
    · simp [hval, hcF]

private theorem lhsRealOracle_bad_hash_zero (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc))
    (payload : List Bool) (st : LHSRealState P desc) (hcF : st.collided = false) :
    (lhsRealOracle P desc d m idLen gs sk (true, payload) st).toOuterMeasure
        {x : List Bool × LHSRealState P desc | x.2.collided = true} = 0 := by
  refine toOuterMeasure_eq_zero_of_support _ _ fun x hx => ?_
  dsimp only [lhsRealOracle] at hx
  simp only [↓reduceIte] at hx
  cases hdec : lhsHashReqDecoder.decode payload with
  | none =>
    simp only [hdec, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp [hcF]
  | some p =>
    simp only [hdec] at hx
    split_ifs at hx
    · simp only [PMF.support_map, Set.mem_image] at hx
      rcases hx with ⟨⟨_, st1⟩, h1, rfl⟩
      simp [(lhsRealHashStep_collided P desc true p.1 p.2 st h1).1, hcF]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; simp [hcF]

private theorem lhsRealOracle_bad_step_le (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    ∀ q (st : LHSRealState P desc), ¬st.collided = true →
      (lhsRealOracle P desc d m idLen gs sk q st).toOuterMeasure {x | x.2.collided = true} ≤
        st.seenIds.length * ((2 : ℝ≥0∞) ^ idLen)⁻¹ := by
  intro q st hgood
  have hcF : st.collided = false := Bool.eq_false_iff.mpr hgood
  rcases q with ⟨_ | _, payload⟩
  · exact lhsRealOracle_bad_sign_le P desc d m idLen gs sk payload st hcF
  · rw [lhsRealOracle_bad_hash_zero P desc d m idLen gs sk payload st hcF]
    exact by positivity

private theorem lhsRealOracle_seenIds_grow (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk : ZMod (P.G₀.order desc)) :
    ∀ q (st : LHSRealState P desc), ¬st.collided = true →
      ∀ x ∈ (lhsRealOracle P desc d m idLen gs sk q st).support, ¬x.2.collided = true →
        x.2.seenIds.length ≤ st.seenIds.length + 1 := by
  intro q st _ x hx _
  dsimp only [lhsRealOracle] at hx
  rcases hq : q.1 with _ | _
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hx
    cases hdec : lhsSignReqDecoder.decode q.2 with
    | none =>
      simp only [hdec, PMF.support_pure, Set.mem_singleton_iff] at hx
      rcases hx with rfl; exact Nat.le_add_right _ _
    | some basis =>
      simp only [hdec] at hx
      split_ifs at hx with hval
      · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hx
        rcases hx with ⟨fid, _, ⟨_, st1⟩, h1, rfl⟩
        have hfill := (lhsRealFillTags_collided_seenIds P desc false fid _ _ h1).2
        dsimp only [lhsInsertSeen]
        rcases hfill with hsame | ⟨_, hcons⟩
        · rw [hsame]
          split_ifs <;> simp
        · rw [hcons]
          have hmem : (fid :: st.seenIds).any (· == fid) = true := by simp
          simp [hmem]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        rcases hx with rfl; exact Nat.le_add_right _ _
  · simp only [hq, ↓reduceIte] at hx
    cases hdec : lhsHashReqDecoder.decode q.2 with
    | none =>
      simp only [hdec, PMF.support_pure, Set.mem_singleton_iff] at hx
      rcases hx with rfl; exact Nat.le_add_right _ _
    | some p =>
      simp only [hdec] at hx
      split_ifs at hx with hlt
      · simp only [PMF.support_map, Set.mem_image] at hx
        rcases hx with ⟨⟨_, st1⟩, h1, rfl⟩
        rcases (lhsRealHashStep_collided P desc true p.1 p.2 st h1).2 with h | ⟨_, h⟩
        · rw [h]; exact Nat.le_add_right _ _
        · rw [h]; simp
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        rcases hx with rfl; exact Nat.le_add_right _ _

private theorem succProbability_lhsNoColl_le_clean (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ)
    (sk : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc)) :
    let gs := fun i : Fin d => ys i • P.G₀.generator desc
    let pk := lhsUniformPK P desc d gs sk
    let prog := adversary n (encLHSWordPublicKey P.G₀ pk)
    Game.succProbability ((ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs sk)
        prog (lhsRealInit P desc)).bind (lhsRealEvalForgery P desc d m pk)) ≤
      Game.succProbability (lhsCleanBody P desc d m idLen adversary n sk ys) +
        ((ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs sk) prog
          (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true}).toNNReal := by
  intro gs pk prog
  unfold Game.succProbability lhsCleanBody
  rw [← ENNReal.toNNReal_add (PMF.apply_ne_top _ true)
    (Probability.PMF.toOuterMeasure_ne_top _ _)]
  refine ENNReal.toNNReal_mono (ENNReal.add_ne_top.mpr
    ⟨PMF.apply_ne_top _ true, Probability.PMF.toOuterMeasure_ne_top _ _⟩) ?_
  rw [PMF.bind_apply, PMF.bind_apply, PMF.toOuterMeasure_apply, ← tsum_add]
  refine tsum_le_tsum fun out => ?_
  by_cases hc : out.2.collided = true
  · have hp : (PMF.pure false) true = 0 := by simp [PMF.pure_apply]
    rw [Set.indicator_of_mem hc]
    simp only [hc, ↓reduceIte, hp, mul_zero, zero_add]
    exact mul_le_of_le_one_right (by positivity) (PMF.coe_le_one _ _)
  · rw [Set.indicator_of_notMem hc]
    simp only [hc, Bool.false_eq_true, ↓reduceIte, add_zero, gs, pk, prog]
    exact le_rfl

private theorem succProbability_lhsRealBody_le_clean (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ)
    (sk : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc)) {Q : ℕ}
    (hQ : (adversary n (encLHSWordPublicKey P.G₀
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk))).IsQueryBounded Q) :
    (Game.succProbability (lhsRealBody P desc d m idLen adversary n sk ys) : ℝ) ≤
      (Game.succProbability (lhsCleanBody P desc d m idLen adversary n sk ys) : ℝ) +
        2 * ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen := by
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let pk := lhsUniformPK P desc d gs sk
  let prog := adversary n (encLHSWordPublicKey P.G₀ pk)
  let ub := lhsIdenticalUntilBad P desc d m idLen gs sk
  have hadv := ub.advantage_le prog (lhsRealInit P desc) (lhsRealEvalForgery P desc d m pk)
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (bad := fun st : LHSRealState P desc => st.collided = true)
    (fun st : LHSRealState P desc => st.seenIds.length) (((2 : ℝ≥0∞) ^ idLen)⁻¹)
    (lhsRealOracle_bad_step_le P desc d m idLen gs sk)
    (lhsRealOracle_seenIds_grow P desc d m idLen gs sk) hQ
    (show ¬(lhsRealInit P desc).collided = true from fun h => by simp [lhsRealInit] at h)
  simp only [lhsRealInit, List.length_nil] at hbad
  have hbadReal : ((ProbOracleComp.runWith (lhsRealOracle P desc d m idLen gs sk) prog
      (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true}).toReal ≤
      ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero))) hbad
    simpa only [gs, pk, prog, lhsRealInit, Nat.mul_zero, Nat.zero_add, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      div_eq_mul_inv] using hle
  have hnoCollEq :
      (ProbOracleComp.runWith (lhsRealOracle P desc d m idLen gs sk) prog
          (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true} =
        (ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs sk) prog
          (lhsRealInit P desc)).toOuterMeasure {x | x.2.collided = true} :=
    ub.bad_eq prog (lhsRealInit P desc)
  have hsucc := succProbability_lhsNoColl_le_clean P desc d m idLen adversary n sk ys
  have h1 := NNReal.coe_le_coe.mpr hsucc
  rw [NNReal.coe_add, ← hnoCollEq] at h1
  have hnoCollLe :
      (Game.succProbability ((ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs sk)
          prog (lhsRealInit P desc)).bind (lhsRealEvalForgery P desc d m pk)) : ℝ) ≤
        (Game.succProbability (lhsCleanBody P desc d m idLen adversary n sk ys) : ℝ) +
          ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen :=
    h1.trans (add_le_add le_rfl hbadReal)
  have h2 := (Game.coe_succProbability_le_add_of_advantage_le hadv).trans
    (add_le_add hnoCollLe hbadReal)
  calc (Game.succProbability (lhsRealBody P desc d m idLen adversary n sk ys) : ℝ)
      ≤ _ := h2
    _ = _ := by ring

private theorem closeTo_runWith {Query State α : Type} {spec : Query → Type}
    (o₁ o₂ : (q : Query) → StateT State PMF (spec q)) (ε : ℝ≥0∞)
    (hstep : ∀ q s, CloseTo (o₁ q s) (o₂ q s) ε)
    {prog : ProbOracleComp spec α} {Q : ℕ} (hQ : prog.IsQueryBounded Q) (s : State) :
    CloseTo (ProbOracleComp.runWith o₁ prog s) (ProbOracleComp.runWith o₂ prog s) (Q * ε) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  have h := OracleComp.closeTo_run_interpret_simulation
    (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) o₁)
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) o₂)
    PMF.pure ε (fun q st => by
      cases q with
      | inl m =>
        simpa only [OracleComp.sumHandler_inl, Sum.elim_inl, Nat.cast_zero, zero_mul,
          PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] using CloseTo.refl _
      | inr q =>
        simpa only [OracleComp.sumHandler_inr, Sum.elim_inr, Nat.cast_one, one_mul,
          PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] using hstep q st)
    prog hQ s
  simpa only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure, PMF.pure_bind] using h

private noncomputable def lhsDlog (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (h : P.G₀.Carrier desc) : ZMod (P.G₀.order desc) :=
  (P.G₀.smul_generator_surjective desc h).choose

private theorem lhsDlog_spec (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (h : P.G₀.Carrier desc) : lhsDlog P desc h • P.G₀.generator desc = h :=
  (P.G₀.smul_generator_surjective desc h).choose_spec

private theorem smul_eq_lhsDlog (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {x : ZMod (P.G₀.order desc)} {h : P.G₀.Carrier desc}
    (hx : x • P.G₀.generator desc = h) : x = lhsDlog P desc h :=
  P.G₀.smul_generator_injective desc (hx.trans (lhsDlog_spec P desc h).symm)

private theorem head?_filter_eq_find? {α : Type*} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).head? = l.find? p
  | [] => rfl
  | x :: xs => by
    cases h : p x
    · simp [h, head?_filter_eq_find?]
    · simp [h]

private theorem isEmpty_filter_iff_find?_eq_none {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).isEmpty = true ↔ l.find? p = none := by
  rw [← head?_filter_eq_find?]
  cases l.filter p <;> simp

private theorem headD_eq_head?_getD {α : Type*} (l : List α) (d : α) :
    l.headD d = l.head?.getD d := by
  cases l <;> rfl

private structure LHSSimObsState where
  hashMap : List Bool → ℕ → Option LHSHashWordEntry
  signedTable : List LHSSignedWordEntry
  seenIds : List (List Bool)
  collided : Bool

private def lhsSimToObs (st : LHSSimState) : LHSSimObsState where
  hashMap fid j := (lhsLookupSimHash st.hashTable fid j).head?
  signedTable := st.signedTable
  seenIds := st.seenIds
  collided := st.collided

private theorem pmf_map_congr_support {α β : Type*} (p : PMF α) {f g : α → β}
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  ext y
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx
    simp [hx]

private def lhsSimObsUpdate (m : ℕ) (fid : List Bool)
    (entries : List LHSHashWordEntry) (base : List Bool → ℕ → Option LHSHashWordEntry) :
    List Bool → ℕ → Option LHSHashWordEntry :=
  fun fid' j' => if fid' = fid ∧ j' < m then
    (entries.find? fun e => decide (e.fid = fid') && decide (e.idx = j'))
  else base fid' j'

private def lhsSimObsStep (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimObsState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) : List Bool × LHSSimObsState :=
  let m := tagDim c.secParam
  let q := P.G₀.order c.desc
  if st.collided then ([], st)
  else if req.1 then
    (lhsHashReqDecoder.decode req.2).elim ([], st) fun p =>
      if p.2 < m then
        match st.hashMap p.1 p.2 with
        | none =>
          let cv := modOrder q r1
          let cg := modOrder q r2
          let hWord := lhsHashWordOfExps P c.desc c.v₀Word cv cg
          let e : LHSHashWordEntry := ⟨p.1, p.2, cv, cg, hWord⟩
          let hm' := fun fid' j' => if fid' = p.1 ∧ j' = p.2 then some e else st.hashMap fid' j'
          (hWord, { st with hashMap := hm', seenIds := lhsInsertSeen p.1 st.seenIds })
        | some e => (e.elemWord, st)
      else ([], st)
  else
    (lhsSignReqDecoder.decode req.2).elim ([], st) fun basis =>
      if isValidBasis c.gensEnc.length m basis then
        if st.seenIds.any (· == fid) then ([], { st with collided := true })
        else
          let (hEntries, sigs) := lhsSimSignEntries P c fid basis μs
          let hm' := lhsSimObsUpdate m fid hEntries st.hashMap
          let st' : LHSSimObsState :=
            { hashMap := hm'
              signedTable := ⟨fid, basis, sigs⟩ :: st.signedTable
              seenIds := lhsInsertSeen fid st.seenIds
              collided := st.collided }
          (encLHSWordBasisSig ⟨fid, sigs⟩, st')
      else ([], st)

private def lhsSimHashInv (m : ℕ) (st : LHSSimState) : Prop :=
  (st.hashTable.map fun e => (e.fid, e.idx)).Nodup ∧
    ∀ e ∈ st.hashTable, e.idx < m ∧ e.fid ∈ st.seenIds

private noncomputable def lhsSimExactSample (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) :
    PMF (ℕ × ℕ × List Bool × List ℕ) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r1 =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r2 =>
      (lhsSampleId (idLen c.secParam)).bind fun fid =>
        (PMF.uniformOfFintype (Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc))).map
          fun μs => (r1.val, r2.val, fid, List.ofFn fun j => (μs j).val)

private theorem mem_support_lhsSimExactSample {tagDim idLen : ℕ → ℕ}
    {P : DecodablePairingGroupFamily} {c : LHSSimCaller P}
    {r : ℕ × ℕ × List Bool × List ℕ}
    (hr : r ∈ (lhsSimExactSample tagDim idLen P c).support) :
    r.2.2.2.length = tagDim c.secParam := by
  simp only [lhsSimExactSample, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
    Set.mem_image] at hr
  rcases hr with ⟨_, _, _, _, _, _, μs, _, rfl⟩
  simp

private noncomputable def lhsSimRevStep (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) : List Bool × LHSSimState :=
  let m := tagDim c.secParam
  let q := P.G₀.order c.desc
  if st.collided then ([], st)
  else if req.1 then
    (lhsHashReqDecoder.decode req.2).elim ([], st) fun p =>
      if p.2 < m then
        let hits := lhsLookupSimHash st.hashTable p.1 p.2
        if hits.isEmpty then
          let cv := modOrder q r1
          let cg := modOrder q r2
          let hWord := lhsHashWordOfExps P c.desc c.v₀Word cv cg
          let seen' := lhsInsertSeen p.1 st.seenIds
          let st' := { st with
            hashTable := ⟨p.1, p.2, cv, cg, hWord⟩ :: st.hashTable
            seenIds := seen' }
          (hWord, st')
        else
          let w := (hits.headD ⟨[], 0, 0, 0, []⟩).elemWord
          (w, st)
      else ([], st)
  else
    (lhsSignReqDecoder.decode req.2).elim ([], st) fun basis =>
      if isValidBasis c.gensEnc.length m basis then
        if st.seenIds.any (· == fid) then
          ([], { st with collided := true })
        else
          let (hEntries, sigs) := lhsSimSignEntries P c fid basis μs
          let st' := { st with
            hashTable := hEntries.reverse ++ st.hashTable
            signedTable := ⟨fid, basis, sigs⟩ :: st.signedTable
            seenIds := lhsInsertSeen fid st.seenIds }
          (encLHSWordBasisSig ⟨fid, sigs⟩, st')
      else ([], st)

private def lhsSimGenStep (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (rev : Bool) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) : List Bool × LHSSimState :=
  let m := tagDim c.secParam
  let q := P.G₀.order c.desc
  if st.collided then ([], st)
  else if req.1 then
    (lhsHashReqDecoder.decode req.2).elim ([], st) fun p =>
      if p.2 < m then
        let hits := lhsLookupSimHash st.hashTable p.1 p.2
        if hits.isEmpty then
          let cv := modOrder q r1
          let cg := modOrder q r2
          let hWord := lhsHashWordOfExps P c.desc c.v₀Word cv cg
          let seen' := lhsInsertSeen p.1 st.seenIds
          let st' := { st with
            hashTable := ⟨p.1, p.2, cv, cg, hWord⟩ :: st.hashTable
            seenIds := seen' }
          (hWord, st')
        else ((hits.headD ⟨[], 0, 0, 0, []⟩).elemWord, st)
      else ([], st)
  else
    (lhsSignReqDecoder.decode req.2).elim ([], st) fun basis =>
      if isValidBasis c.gensEnc.length m basis then
        if st.seenIds.any (· == fid) then ([], { st with collided := true })
        else
          let (hEntries, sigs) := lhsSimSignEntries P c fid basis μs
          let st' := { st with
            hashTable := (if rev then hEntries.reverse else hEntries) ++ st.hashTable
            signedTable := ⟨fid, basis, sigs⟩ :: st.signedTable
            seenIds := lhsInsertSeen fid st.seenIds }
          (encLHSWordBasisSig ⟨fid, sigs⟩, st')
      else ([], st)

private theorem lhsSimGenStep_true_eq (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) :
    lhsSimGenStep tagDim P c true = lhsSimRevStep tagDim P c := rfl

private theorem lhsSimGenStep_false_eq (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) :
    lhsSimGenStep tagDim P c false = lhsSimStep tagDim P c := rfl

private noncomputable def lhsSimRevExactOracle (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) :
    Bool × List Bool → StateT LHSSimState PMF (List Bool) :=
  fun req st =>
    (lhsSimExactSample tagDim idLen P c).map fun r =>
      lhsSimRevStep tagDim P c req st r.1 r.2.1 r.2.2.1 r.2.2.2

private noncomputable def lhsSimExactOracle (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) :
    Bool × List Bool → StateT LHSSimState PMF (List Bool) :=
  fun req st =>
    (lhsSimExactSample tagDim idLen P c).map fun r =>
      lhsSimStep tagDim P c req st r.1 r.2.1 r.2.2.1 r.2.2.2

private noncomputable def lhsSimObsOracle (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) :
    Bool × List Bool → StateT LHSSimObsState PMF (List Bool) :=
  fun req st =>
    (lhsSimExactSample tagDim idLen P c).map fun r =>
      lhsSimObsStep tagDim P c req st r.1 r.2.1 r.2.2.1 r.2.2.2

private theorem lhsSimGenStep_hash_preserves_inv (tagDim : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) (rev : Bool) (payload : List Bool)
    (st : LHSSimState) (hc : st.collided = false) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ)
    (hinv : lhsSimHashInv (tagDim c.secParam) st) :
    lhsSimHashInv (tagDim c.secParam)
      (lhsSimGenStep tagDim P c rev (true, payload) st r1 r2 fid μs).2 := by
  dsimp only [lhsSimGenStep]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsHashReqDecoder.decode payload with
  | none => exact hinv
  | some p =>
    dsimp only [Option.elim]
    split_ifs with hlt his
    · refine ⟨List.nodup_cons.mpr ⟨?_, hinv.1⟩, ?_⟩
      · simp only [List.mem_map, Prod.mk.injEq, not_exists, not_and]
        intro e he hfid hidx
        have hnone := (isEmpty_filter_iff_find?_eq_none _ _).mp his
        have := List.find?_eq_none.mp hnone e he
        simp [hfid, hidx] at this
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · refine ⟨hlt, ?_⟩
          dsimp only [lhsInsertSeen]
          split_ifs with hs <;> simp_all [List.any_eq_true]
        · obtain ⟨hi, hs⟩ := hinv.2 e he
          refine ⟨hi, ?_⟩
          dsimp only [lhsInsertSeen]
          split_ifs <;> simp [hs]
    · exact hinv
    · exact hinv

private theorem lhsSimSignEntries_key_spec (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ) (m : ℕ)
    (hbas : basis.length = m) (hμ : μs.length = m) :
    let hEntries := (lhsSimSignEntries P c fid basis μs).1
    (hEntries.map fun e => (e.fid, e.idx)).Nodup ∧
      ∀ e ∈ hEntries, e.fid = fid ∧ e.idx < m := by
  dsimp only [lhsSimSignEntries]
  refine ⟨?_, ?_⟩
  · have hnd2 : (((basis.zip μs).zipIdx).map Prod.snd).Nodup := by
      have hseq : ((basis.zip μs).zipIdx).map Prod.snd = List.range (basis.zip μs).length := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_range]
      rw [hseq]; exact List.nodup_range
    have hfun : (fun e : LHSHashWordEntry => (e.fid, e.idx)) ∘
        (fun p : (List ℕ × ℕ) × ℕ => (⟨fid, p.2, 0, 0, P.G₀.add (c.desc, P.G₀.smul (c.desc,
          p.1.2, P.G₀.encode c.desc (P.G₀.generator c.desc)),
          lhsNegWord₀ P c.desc (wordLinearComb₀ P c.desc p.1.1 c.gensEnc))⟩ :
          LHSHashWordEntry)) = (fun j => (fid, j)) ∘ Prod.snd := rfl
    rw [List.map_map, hfun, ← List.map_map]
    exact hnd2.map fun _ _ h => (Prod.mk.inj h).2
  · intro e he
    simp only [List.mem_map] at he
    rcases he with ⟨⟨⟨_, _⟩, j⟩, hmem, rfl⟩
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, heq⟩
    have hje := congrArg Prod.snd heq
    simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, List.length_zip, hbas, hμ,
      min_self] at hk hje
    dsimp only; exact ⟨rfl, by omega⟩

private theorem lhsSimGenStep_sign_preserves_inv (tagDim : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) (rev : Bool) (payload : List Bool)
    (st : LHSSimState) (hc : st.collided = false) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ)
    (hμ : μs.length = tagDim c.secParam) (hinv : lhsSimHashInv (tagDim c.secParam) st) :
    lhsSimHashInv (tagDim c.secParam)
      (lhsSimGenStep tagDim P c rev (false, payload) st r1 r2 fid μs).2 := by
  dsimp only [lhsSimGenStep]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsSignReqDecoder.decode payload with
  | none => exact hinv
  | some basis =>
    dsimp only [Option.elim]
    by_cases hval : isValidBasis c.gensEnc.length (tagDim c.secParam) basis = true
    · by_cases hseen : st.seenIds.any (· == fid) = true
      · simp only [hval, ↓reduceIte, hseen]; exact hinv
      · simp only [hval, ↓reduceIte, hseen, Bool.false_eq_true]
        have hbas : basis.length = tagDim c.secParam :=
          (by simpa [isValidBasis, Bool.and_eq_true] using hval :
            basis.length = tagDim c.secParam ∧ _).1
        obtain ⟨hkeysND, hkeySpec⟩ :=
          lhsSimSignEntries_key_spec P c fid basis μs (tagDim c.secParam) hbas hμ
        have hfidNot : fid ∉ st.seenIds := by
          simpa [List.any_eq_true, beq_iff_eq] using hseen
        have hpermND :
            (((if rev then (lhsSimSignEntries P c fid basis μs).1.reverse
              else (lhsSimSignEntries P c fid basis μs).1).map
              fun e => (e.fid, e.idx))).Nodup := by
          split_ifs
          · rw [List.map_reverse, List.nodup_reverse]; exact hkeysND
          · exact hkeysND
        refine ⟨?_, ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hpermND, hinv.1, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_map] at hx hy
          rcases hx with ⟨ex, hex, rfl⟩
          rcases hy with ⟨ey, hey, rfl⟩
          have hex' : ex ∈ (lhsSimSignEntries P c fid basis μs).1 := by
            split_ifs at hex <;> simpa using hex
          have hxfid := (hkeySpec ex hex').1
          have hfidEq : ey.fid = fid := ((congrArg Prod.fst hxy).symm).trans hxfid
          exact absurd (hfidEq ▸ (hinv.2 ey hey).2) hfidNot
        · intro e he
          simp only [List.mem_append] at he
          rcases he with he | he
          · have he' : e ∈ (lhsSimSignEntries P c fid basis μs).1 := by
              split_ifs at he <;> simpa using he
            refine ⟨(hkeySpec e he').2, ?_⟩
            dsimp only [lhsInsertSeen]
            by_cases hfidIn : st.seenIds.any (· == fid) = true
            · exact absurd hfidIn (by simpa [List.any_eq_true, beq_iff_eq] using hseen)
            · simp [hfidIn, (hkeySpec e he').1]
          · obtain ⟨hj, hs⟩ := hinv.2 e he
            refine ⟨hj, ?_⟩
            dsimp only [lhsInsertSeen]; split_ifs; simp [hs]
    · simp [hval, hinv]

private theorem lhsSimGenStep_preserves_inv (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (rev : Bool) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) (hμ : μs.length = tagDim c.secParam)
    (hinv : lhsSimHashInv (tagDim c.secParam) st) :
    lhsSimHashInv (tagDim c.secParam)
      (lhsSimGenStep tagDim P c rev req st r1 r2 fid μs).2 := by
  rcases hc : st.collided with _ | _
  · rcases req with ⟨_ | _, payload⟩
    · exact lhsSimGenStep_sign_preserves_inv tagDim P c rev payload st hc r1 r2 fid μs hμ hinv
    · exact lhsSimGenStep_hash_preserves_inv tagDim P c rev payload st hc r1 r2 fid μs hinv
  · simp [lhsSimGenStep, hc, hinv]

private theorem find?_perm_of_nodup {α β : Type*} (key : α → β)
    (p : α → Bool) (hp : ∀ a b, p a = true → p b = true → key a = key b) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → (l₁.map key).Nodup → l₁.find? p = l₂.find? p := by
  intro l₁ l₂ hperm hnd
  rw [← head?_filter_eq_find?, ← head?_filter_eq_find?]
  have hfperm : (l₁.filter p).Perm (l₂.filter p) := hperm.filter p
  have hfnd : ((l₁.filter p).map key).Nodup := hnd.sublist (List.filter_sublist.map key)
  cases h : l₁.filter p with
  | nil => rw [h] at hfperm; simp [hfperm.symm.eq_nil]
  | cons a as =>
    cases as with
    | nil =>
      rw [h] at hfperm
      have heq : l₂.filter p = [a] := hfperm.symm.eq_singleton
      simp [heq]
    | cons b bs =>
      exfalso
      rw [h, List.map_cons, List.map_cons, List.nodup_cons] at hfnd
      have ha : p a = true := (List.mem_filter.mp (by rw [h]; simp)).2
      have hb : p b = true := (List.mem_filter.mp (by rw [h]; simp)).2
      exact hfnd.1 (by simp [hp a b ha hb])

private theorem lhsSimObsUpdate_sign_spec (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (rev : Bool) (st : LHSSimState) (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ)
    (m : ℕ) (hbas : basis.length = m) (hμ : μs.length = m) :
    (fun fid' j' => (lhsLookupSimHash
        ((if rev then (lhsSimSignEntries P c fid basis μs).1.reverse
          else (lhsSimSignEntries P c fid basis μs).1) ++ st.hashTable)
        fid' j').head?) =
      lhsSimObsUpdate m fid (lhsSimSignEntries P c fid basis μs).1
        (lhsSimToObs st).hashMap := by
  funext fid' j'
  dsimp only [lhsSimObsUpdate, lhsSimToObs, lhsLookupSimHash]
  rw [head?_filter_eq_find?, head?_filter_eq_find?, List.find?_append]
  obtain ⟨hkeysND, hkeySpec⟩ := lhsSimSignEntries_key_spec P c fid basis μs m hbas hμ
  by_cases hf : fid' = fid ∧ j' < m
  · simp only [hf]
    rcases hf with ⟨hfeq, hj'⟩
    subst fid'
    have hperm : (if rev then (lhsSimSignEntries P c fid basis μs).1.reverse
        else (lhsSimSignEntries P c fid basis μs).1).Perm
        (lhsSimSignEntries P c fid basis μs).1 := by
      split_ifs <;> [exact List.reverse_perm _; exact List.Perm.refl _]
    have hnd : ((if rev then (lhsSimSignEntries P c fid basis μs).1.reverse
        else (lhsSimSignEntries P c fid basis μs).1).map fun e => (e.fid, e.idx)).Nodup := by
      split_ifs
      · rw [List.map_reverse, List.nodup_reverse]; exact hkeysND
      · exact hkeysND
    have heq := find?_perm_of_nodup (fun e : LHSHashWordEntry => (e.fid, e.idx))
      (fun e => decide (e.fid = fid) && decide (e.idx = j'))
      (fun a b ha hb => by simp_all) hperm hnd
    rw [heq]
    cases hne : ((lhsSimSignEntries P c fid basis μs).1.find?
        fun e => decide (e.fid = fid) && decide (e.idx = j')) with
    | some e => simp
    | none =>
      exfalso
      have hm1 : (basis.zip μs).length = m := by simp [hbas, hμ]
      let rowp := (basis.zip μs)[j']
      have hmem : (rowp, j') ∈ (basis.zip μs).zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨j', by simp [hm1, hj'], by simp [rowp]⟩
      have heIn : (⟨fid, j', 0, 0, P.G₀.add (c.desc, P.G₀.smul (c.desc, rowp.2,
          P.G₀.encode c.desc (P.G₀.generator c.desc)),
          lhsNegWord₀ P c.desc (wordLinearComb₀ P c.desc rowp.1 c.gensEnc))⟩ :
          LHSHashWordEntry) ∈ (lhsSimSignEntries P c fid basis μs).1 :=
        List.mem_map.mpr ⟨(rowp, j'), hmem, rfl⟩
      have := List.find?_eq_none.mp hne _ heIn
      simp at this
  · simp only [hf]
    have hnone1 : ((if rev then (lhsSimSignEntries P c fid basis μs).1.reverse
        else (lhsSimSignEntries P c fid basis μs).1).find?
        fun e => decide (e.fid = fid') && decide (e.idx = j')) = none := by
      rw [List.find?_eq_none]
      intro e he hmatch
      have he' : e ∈ (lhsSimSignEntries P c fid basis μs).1 := by
        split_ifs at he <;> simpa using he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      exact hf ⟨hmatch.1 ▸ (hkeySpec e he').1, hmatch.2 ▸ (hkeySpec e he').2⟩
    simp [hnone1]

private theorem lhsSimGenStep_sign_toObs (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (rev : Bool) (payload : List Bool) (st : LHSSimState)
    (hc : st.collided = false) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ)
    (hμ : μs.length = tagDim c.secParam) :
    let res := lhsSimGenStep tagDim P c rev (false, payload) st r1 r2 fid μs
    (res.1, lhsSimToObs res.2) =
      lhsSimObsStep tagDim P c (false, payload) (lhsSimToObs st) r1 r2 fid μs := by
  dsimp only [lhsSimGenStep, lhsSimObsStep, lhsSimToObs]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsSignReqDecoder.decode payload with
  | none => dsimp only [Option.elim]; simp [hc]
  | some basis =>
    dsimp only [Option.elim]
    by_cases hval : isValidBasis c.gensEnc.length (tagDim c.secParam) basis = true
    · simp only [hval, ↓reduceIte]
      by_cases hseen : st.seenIds.any (· == fid) = true
      · simp [hseen]
      · have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hseen
        have hbas : basis.length = tagDim c.secParam :=
          (by simpa [isValidBasis, Bool.and_eq_true] using hval :
            basis.length = tagDim c.secParam ∧ _).1
        have hmap := lhsSimObsUpdate_sign_spec P c rev st fid basis μs (tagDim c.secParam)
          hbas hμ
        simp only [lhsSimToObs] at hmap
        simp [hsf, hmap]
    · simp [hval, hc]

private theorem lhsSimGenStep_hash_toObs (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (rev : Bool) (payload : List Bool) (st : LHSSimState)
    (hc : st.collided = false) (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) :
    let res := lhsSimGenStep tagDim P c rev (true, payload) st r1 r2 fid μs
    (res.1, lhsSimToObs res.2) =
      lhsSimObsStep tagDim P c (true, payload) (lhsSimToObs st) r1 r2 fid μs := by
  dsimp only [lhsSimGenStep, lhsSimObsStep, lhsSimToObs]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsHashReqDecoder.decode payload with
  | none => dsimp only [Option.elim]; simp [hc]
  | some p =>
    dsimp only [Option.elim]
    by_cases hlt : p.2 < tagDim c.secParam
    · simp only [hlt, ↓reduceIte]
      have hnone : (lhsLookupSimHash st.hashTable p.1 p.2).head? = none ↔
          (lhsLookupSimHash st.hashTable p.1 p.2).isEmpty = true := by
        cases lhsLookupSimHash st.hashTable p.1 p.2 <;> simp
      cases hm : (lhsSimToObs st).hashMap p.1 p.2 with
      | none =>
        have hm' : (lhsLookupSimHash st.hashTable p.1 p.2).head? = none := hm
        have his : (lhsLookupSimHash st.hashTable p.1 p.2).isEmpty = true := hnone.mp hm'
        have hmap : (fun fid' j' => (lhsLookupSimHash
            (⟨p.1, p.2, modOrder (P.G₀.order c.desc) r1, modOrder (P.G₀.order c.desc) r2,
              lhsHashWordOfExps P c.desc c.v₀Word (modOrder (P.G₀.order c.desc) r1)
                (modOrder (P.G₀.order c.desc) r2)⟩ :: st.hashTable) fid' j').head?) =
            fun fid' j' => if fid' = p.1 ∧ j' = p.2 then
              some ⟨p.1, p.2, modOrder (P.G₀.order c.desc) r1, modOrder (P.G₀.order c.desc) r2,
                lhsHashWordOfExps P c.desc c.v₀Word (modOrder (P.G₀.order c.desc) r1)
                  (modOrder (P.G₀.order c.desc) r2)⟩
            else (lhsLookupSimHash st.hashTable fid' j').head? := by
          funext fid' j'
          dsimp only [lhsLookupSimHash]
          rw [head?_filter_eq_find?, List.find?_cons]
          by_cases hp : fid' = p.1 ∧ j' = p.2
          · simp [hp]
          · have hne : (decide (p.1 = fid') && decide (p.2 = j')) = false := by
              rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
              by_cases h1 : fid' = p.1
              · right; exact fun h2 => hp ⟨h1, h2.symm⟩
              · left; exact fun h1' => h1 h1'.symm
            simp [hp, hne]
        simp [his, hm', hmap]
      | some e =>
        have hm' : (lhsLookupSimHash st.hashTable p.1 p.2).head? = some e := hm
        have his : (lhsLookupSimHash st.hashTable p.1 p.2).isEmpty = false := by
          cases hlu : lhsLookupSimHash st.hashTable p.1 p.2 <;> simp_all
        simp [his, hm', hc]
    · simp [hlt, hc]

private theorem lhsSimGenStep_toObs (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (rev : Bool) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) (hμ : μs.length = tagDim c.secParam) :
    let res := lhsSimGenStep tagDim P c rev req st r1 r2 fid μs
    (res.1, lhsSimToObs res.2) =
      lhsSimObsStep tagDim P c req (lhsSimToObs st) r1 r2 fid μs := by
  rcases hc : st.collided with _ | _
  · rcases req with ⟨_ | _, payload⟩
    · exact lhsSimGenStep_sign_toObs tagDim P c rev payload st hc r1 r2 fid μs hμ
    · exact lhsSimGenStep_hash_toObs tagDim P c rev payload st hc r1 r2 fid μs
  · simp [lhsSimGenStep, lhsSimObsStep, hc, lhsSimToObs]

private theorem runWith_lhsSimGenExact_obs (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) (rev : Bool)
    (prog : WordOracleComp Bool LHSWordForgery) :
    (ProbOracleComp.runWith (fun req st => (lhsSimExactSample tagDim idLen P c).map fun r =>
        lhsSimGenStep tagDim P c rev req st r.1 r.2.1 r.2.2.1 r.2.2.2)
        prog ⟨[], [], [], false⟩).map (fun x => (x.1, lhsSimToObs x.2)) =
      ProbOracleComp.runWith (lhsSimObsOracle tagDim idLen P c) prog
        (lhsSimToObs ⟨[], [], [], false⟩) := by
  have h := ProbOracleComp.runWith_simulation_of_invariant
    (fun req st => (lhsSimExactSample tagDim idLen P c).map fun r =>
      lhsSimGenStep tagDim P c rev req st r.1 r.2.1 r.2.2.1 r.2.2.2)
    (lhsSimObsOracle tagDim idLen P c)
    (fun st => PMF.pure (lhsSimToObs st))
    (lhsSimHashInv (tagDim c.secParam))
    (fun q st hinv a st' hx => by
      simp only [PMF.support_map, Set.mem_image] at hx
      rcases hx with ⟨r, hr, ha⟩
      have hμ := mem_support_lhsSimExactSample hr
      have hstep := lhsSimGenStep_preserves_inv tagDim P c rev q st r.1 r.2.1 r.2.2.1 r.2.2.2
        hμ hinv
      have heq : (lhsSimGenStep tagDim P c rev q st r.1 r.2.1 r.2.2.1 r.2.2.2).2 = st' :=
        congrArg Prod.snd ha
      exact heq ▸ hstep)
    (fun q st _ => by
      simp only [PMF.bind_map, PMF.pure_map, PMF.pure_bind, lhsSimObsOracle]
      exact pmf_map_congr_support (lhsSimExactSample tagDim idLen P c) fun r hr =>
        lhsSimGenStep_toObs tagDim P c rev q st r.1 r.2.1 r.2.2.1 r.2.2.2
          (mem_support_lhsSimExactSample hr))
    prog ⟨[], [], [], false⟩ (by simp [lhsSimHashInv])
  simp only [PMF.pure_map, PMF.pure_bind] at h
  exact h

private theorem runWith_lhsSimRevExact_obs_eq (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (prog : WordOracleComp Bool LHSWordForgery) :
    (ProbOracleComp.runWith (lhsSimRevExactOracle tagDim idLen P c) prog ⟨[], [], [], false⟩).map
        (fun x => (x.1, lhsSimToObs x.2)) =
      (ProbOracleComp.runWith (lhsSimExactOracle tagDim idLen P c) prog ⟨[], [], [], false⟩).map
        (fun x => (x.1, lhsSimToObs x.2)) := by
  have hT := runWith_lhsSimGenExact_obs tagDim idLen P c true prog
  have hF := runWith_lhsSimGenExact_obs tagDim idLen P c false prog
  rw [lhsSimGenStep_true_eq] at hT
  rw [lhsSimGenStep_false_eq] at hF
  exact hT.trans hF.symm

private theorem uniform_fin_cons {α : Type*} [Fintype α] [Nonempty α] (k : ℕ) :
    (PMF.uniformOfFintype α).bind (fun x =>
      (PMF.uniformOfFintype (Fin k → α)).map (Fin.cons x)) =
      PMF.uniformOfFintype (Fin (k + 1) → α) := by
  classical
  ext v
  rw [PMF.bind_apply]
  have hterm : ∀ x : α,
      (PMF.uniformOfFintype α x *
        ((PMF.uniformOfFintype (Fin k → α)).map (Fin.cons x)) v) =
      if x = v 0 then (Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card (Fin k → α) : ℝ≥0∞)⁻¹
      else 0 := by
    intro x
    rw [PMF.uniformOfFintype_apply, PMF.map_apply]
    by_cases hx : x = v 0
    · simp only [hx, ↓reduceIte]
      rw [tsum_eq_single (Fin.tail v)]
      · simp [PMF.uniformOfFintype_apply, Fin.cons_self_tail]
      · intro w hw
        have hne : v ≠ Fin.cons (v 0) w := fun h => hw (by
          ext i
          simpa [Fin.tail] using (congrFun h i.succ).symm)
        simp [hne]
    · simp only [hx, ↓reduceIte, mul_eq_zero]
      right
      refine (tsum_congr fun w => ?_).trans tsum_zero
      have hne : v ≠ Fin.cons x w := fun h => hx (congrFun h 0).symm
      simp [hne]
  rw [tsum_congr hterm, tsum_ite_eq, PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
    pow_succ', ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]

private def lhsRealHashInv (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (m : ℕ)
    (st : LHSRealState P desc) : Prop :=
  (st.hashTable.map fun e => (e.fid, e.idx)).Nodup ∧
    ∀ e ∈ st.hashTable, e.idx < m ∧ e.fid ∈ st.seenIds

private def lhsRealInv (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d m : ℕ)
    (st : LHSRealState P desc) : Prop :=
  lhsRealHashInv P desc m st ∧
    (st.signedTable.map Prod.fst).Nodup ∧
    (∀ p ∈ st.signedTable, isValidBasis d m p.2 = true ∧ p.1 ∈ st.seenIds ∧
      ∀ j < m, ∃ e ∈ st.hashTable, e.fid = p.1 ∧ e.idx = j ∧ e.fromHash = false) ∧
    (∀ e ∈ st.hashTable, e.fromHash = false → ∃ p ∈ st.signedTable, p.1 = e.fid)

private theorem lhsLookupRealHash_eq_none_of_not_mem {P : DecodablePairingGroupFamily}
    {desc : P.G₀.Desc} {m : ℕ} {st : LHSRealState P desc}
    (hinv : lhsRealHashInv P desc m st) {fid : List Bool} (hf : fid ∉ st.seenIds) (j : ℕ) :
    lhsLookupRealHash st.hashTable fid j = none := by
  dsimp only [lhsLookupRealHash]
  rw [List.find?_eq_none]
  intro e he hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  exact hf (hmatch.1 ▸ (hinv.2 e he).2)

private theorem lhsRealHashStep_preserves_hashInv (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fromHash : Bool) (fid : List Bool) (j m : ℕ) (hj : j < m)
    (st : LHSRealState P desc) (hinv : lhsRealHashInv P desc m st)
    {h : P.G₀.Carrier desc} {st' : LHSRealState P desc}
    (hmem : (h, st') ∈ (lhsRealHashStep P desc fromHash fid j st).support) :
    lhsRealHashInv P desc m st' ∧ st'.signedTable = st.signedTable ∧
      st'.collided = st.collided ∧
      (∀ id', id' ∈ st.seenIds → id' ∈ st'.seenIds) ∧
      (∀ e ∈ st.hashTable, e ∈ st'.hashTable) ∧
      (∀ e ∈ st'.hashTable, e ∈ st.hashTable ∨
        (e.fid = fid ∧ e.idx = j ∧ e.elem = h ∧ e.fromHash = fromHash)) := by
  dsimp only [lhsRealHashStep] at hmem
  cases hlu : lhsLookupRealHash st.hashTable fid j with
  | some e =>
    simp only [hlu, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨hinv, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => Or.inl h⟩
  | none =>
    simp only [hlu, PMF.support_map, Set.mem_image, Prod.mk.injEq] at hmem
    rcases hmem with ⟨y, _, rfl, rfl⟩
    have hnd : (⟨fid, j, y • P.G₀.generator desc, fromHash⟩ : LHSRealHashEntry P desc) |>
        fun e0 => ((e0 :: st.hashTable).map fun e => (e.fid, e.idx)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, hinv.1⟩
      simp only [List.mem_map, Prod.mk.injEq, not_exists, not_and]
      intro e he hfid hidx
      have hnone := List.find?_eq_none.mp hlu e he
      simp [hfid, hidx] at hnone
    have hseenSub : ∀ id', id' ∈ st.seenIds → id' ∈ lhsInsertSeen fid st.seenIds := by
      intro id' hid'
      dsimp only [lhsInsertSeen]; split_ifs <;> simp [hid']
    refine ⟨⟨hnd, fun e he => ?_⟩, rfl, rfl, hseenSub, fun e he => List.mem_cons_of_mem _ he,
        fun e he => ?_⟩
    · simp only [List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨hj, ?_⟩
        dsimp only [lhsInsertSeen]
        by_cases hs : st.seenIds.any (· == fid) = true
        · simp_all [List.any_eq_true]
        · simp [hs]
      · exact ⟨(hinv.2 e he).1, hseenSub _ (hinv.2 e he).2⟩
    · simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl he

private theorem lhsRealFillTags_preserves_hashInv (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fromHash : Bool) (fid : List Bool) (m : ℕ) :
    ∀ (js : List ℕ) (st : LHSRealState P desc), lhsRealHashInv P desc m st →
      (∀ j ∈ js, j < m) →
      ∀ {hs : List (P.G₀.Carrier desc)} {st' : LHSRealState P desc},
        (hs, st') ∈ (lhsRealFillTags P desc fromHash fid js st).support →
          lhsRealHashInv P desc m st' ∧ st'.signedTable = st.signedTable ∧
          st'.collided = st.collided ∧
          (∀ id', id' ∈ st.seenIds → id' ∈ st'.seenIds) ∧
          (∀ e ∈ st.hashTable, e ∈ st'.hashTable) ∧
          (∀ e ∈ st'.hashTable, e ∈ st.hashTable ∨
            (e.fid = fid ∧ e.idx ∈ js ∧ e.fromHash = fromHash)) := by
  intro js st hinv hbnd hs st' hmem
  induction js generalizing st hs st' with
  | nil =>
    simp only [lhsRealFillTags, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨hinv, rfl, rfl, fun _ h => h, fun _ h => h, fun _ h => Or.inl h⟩
  | cons j js ih =>
    simp only [lhsRealFillTags, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
      Set.mem_image, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨h, st1⟩, h1, ⟨hs1, st2⟩, h2, rfl, rfl⟩
    obtain ⟨hinv1, hsig1, hcol1, hsub1, hhtSub1, hnew1⟩ :=
      lhsRealHashStep_preserves_hashInv P desc fromHash fid j m
        (hbnd j (List.mem_cons_self)) st hinv h1
    obtain ⟨hinv2, hsig2, hcol2, hsub2, hhtSub2, hnew2⟩ :=
      ih st1 hinv1 (fun k hk => hbnd k (List.mem_cons_of_mem _ hk)) h2
    refine ⟨hinv2, hsig2.trans hsig1, hcol2.trans hcol1,
      fun id' hid' => hsub2 _ (hsub1 _ hid'),
      fun e he => hhtSub2 _ (hhtSub1 _ he), fun e he => ?_⟩
    rcases hnew2 e he with he1 | ⟨hf, hjIn, hfh⟩
    · rcases hnew1 e he1 with he0 | ⟨hf, hjEq, _, hfh⟩
      · exact Or.inl he0
      · exact Or.inr ⟨hf, hjEq ▸ List.mem_cons_self, hfh⟩
    · exact Or.inr ⟨hf, List.mem_cons_of_mem _ hjIn, hfh⟩

private theorem lhsRealFillTags_fresh_cons_step (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fromHash : Bool) (fid : List Bool) (j : ℕ) (js : List ℕ)
    (st : LHSRealState P desc) (hnd : j ∉ js)
    (hfresh : ∀ j' ∈ j :: js, lhsLookupRealHash st.hashTable fid j' = none)
    (ih : ∀ st1 : LHSRealState P desc,
      (∀ j' ∈ js, lhsLookupRealHash st1.hashTable fid j' = none) →
      lhsRealFillTags P desc fromHash fid js st1 =
        (PMF.uniformOfFintype (Fin js.length → ZMod (P.G₀.order desc))).map fun yVec =>
          (List.ofFn fun k : Fin js.length => yVec k • P.G₀.generator desc,
            { st1 with
              hashTable := (List.ofFn fun k : Fin js.length =>
                (⟨fid, js[k], yVec k • P.G₀.generator desc, fromHash⟩ :
                  LHSRealHashEntry P desc)).reverse ++ st1.hashTable
              seenIds := if js.isEmpty then st1.seenIds
                else lhsInsertSeen fid st1.seenIds }))
    (y : ZMod (P.G₀.order desc)) :
    let st1 : LHSRealState P desc := { st with
      hashTable := ⟨fid, j, y • P.G₀.generator desc, fromHash⟩ :: st.hashTable
      seenIds := lhsInsertSeen fid st.seenIds }
    (lhsRealFillTags P desc fromHash fid js st1).map (fun x =>
      (y • P.G₀.generator desc :: x.1, x.2)) =
    (PMF.uniformOfFintype (Fin js.length → ZMod (P.G₀.order desc))).map fun yVec =>
      let ys := Fin.cons (α := fun _ => ZMod (P.G₀.order desc)) y yVec
      (List.ofFn fun k : Fin (j :: js).length => ys k • P.G₀.generator desc,
        { st with
          hashTable := (List.ofFn fun k : Fin (j :: js).length =>
            (⟨fid, (j :: js)[k], ys k • P.G₀.generator desc, fromHash⟩ :
              LHSRealHashEntry P desc)).reverse ++ st.hashTable
          seenIds := lhsInsertSeen fid st.seenIds }) := by
  intro st1
  have hfresh' : ∀ j' ∈ js, lhsLookupRealHash st1.hashTable fid j' = none := by
    intro j' hj'
    have hne : j ≠ j' := fun h => hnd (h ▸ hj')
    dsimp only [lhsLookupRealHash, st1]
    rw [List.find?_cons, show (fid == fid && j == j') = false by simp [hne]]
    exact hfresh j' (List.mem_cons_of_mem _ hj')
  rw [ih st1 hfresh', PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun yVec => ?_)
  have hseen : (if js.isEmpty then lhsInsertSeen fid st.seenIds
      else lhsInsertSeen fid (lhsInsertSeen fid st.seenIds)) =
      lhsInsertSeen fid st.seenIds := by
    cases js <;> dsimp only [lhsInsertSeen] <;> split_ifs <;> simp_all
  dsimp only [st1]
  simp only [Function.comp_def, hseen, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.reverse_cons, List.append_assoc, List.singleton_append]
  rfl

private theorem lhsRealFillTags_fresh_eq (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fromHash : Bool) (fid : List Bool) :
    ∀ (js : List ℕ) (st : LHSRealState P desc), js.Nodup →
      (∀ j ∈ js, lhsLookupRealHash st.hashTable fid j = none) →
      lhsRealFillTags P desc fromHash fid js st =
        (PMF.uniformOfFintype (Fin js.length → ZMod (P.G₀.order desc))).map fun yVec =>
          let hs := List.ofFn fun k : Fin js.length => yVec k • P.G₀.generator desc
          let entries := List.ofFn fun k : Fin js.length =>
            (⟨fid, js[k], yVec k • P.G₀.generator desc, fromHash⟩ : LHSRealHashEntry P desc)
          (hs, { st with
            hashTable := entries.reverse ++ st.hashTable
            seenIds := if js.isEmpty then st.seenIds else lhsInsertSeen fid st.seenIds }) := by
  intro js st hnd hfresh
  induction js generalizing st with
  | nil =>
    simp only [lhsRealFillTags, List.length_nil, List.ofFn_zero, List.reverse_nil,
      List.nil_append, List.isEmpty_nil, ↓reduceIte]
    ext x; rw [PMF.map_apply]
    by_cases hx : x = ([], st) <;> simp [PMF.pure_apply, hx]
  | cons j js ih =>
    have hnd' : j ∉ js ∧ js.Nodup := List.nodup_cons.mp hnd
    have hjfresh : lhsLookupRealHash st.hashTable fid j = none :=
      hfresh j List.mem_cons_self
    dsimp only [lhsRealFillTags, lhsRealHashStep]
    rw [hjfresh, PMF.bind_map]
    have hstep := fun y => lhsRealFillTags_fresh_cons_step P desc fromHash fid j js st hnd'.1
      hfresh (fun st1 => ih st1 hnd'.2) y
    have hfun := congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order desc)))) (funext hstep)
    change (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind (fun y =>
        (lhsRealFillTags P desc fromHash fid js _).map (fun x =>
          (y • P.G₀.generator desc :: x.1, x.2))) = _
    rw [hfun]
    have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
    have hunif := uniform_fin_cons (α := ZMod (P.G₀.order desc)) js.length
    change _ = (PMF.uniformOfFintype (Fin (js.length + 1) → ZMod (P.G₀.order desc))).map
      fun yVec =>
        (List.ofFn fun k : Fin (j :: js).length => yVec k • P.G₀.generator desc,
          { st with
            hashTable := (List.ofFn fun k : Fin (j :: js).length =>
              (⟨fid, (j :: js)[k], yVec k • P.G₀.generator desc, fromHash⟩ :
                LHSRealHashEntry P desc)).reverse ++ st.hashTable
            seenIds := lhsInsertSeen fid st.seenIds })
    rw [← hunif, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]

private theorem lhsNoCollOracle_sign_preserves_inv (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (fid : List Bool) (basis : List (List ℕ))
    (st : LHSRealState P desc) (hinv : lhsRealInv P desc d m st)
    (hval : isValidBasis d m basis = true) (hseen : st.seenIds.any (· == fid) = false)
    {hs : List (P.G₀.Carrier desc)} {st1 : LHSRealState P desc}
    (h1 : (hs, st1) ∈ (lhsRealFillTags P desc false fid (List.range m) st).support) :
    lhsRealInv P desc d m { st1 with
      signedTable := (fid, basis) :: st1.signedTable
      seenIds := lhsInsertSeen fid st1.seenIds } := by
  obtain ⟨hhi1, hsig1, _, hseenSub, hhtSub, hnew⟩ :=
    lhsRealFillTags_preserves_hashInv P desc false fid m (List.range m) st hinv.1
      (fun j hj => by simpa using hj) h1
  have hfidNot : fid ∉ st.seenIds := fun hf => by
    have : st.seenIds.any (· == fid) = true := List.any_eq_true.mpr ⟨fid, hf, beq_self_eq_true _⟩
    simp [this] at hseen
  have hfresh : ∀ j ∈ List.range m, lhsLookupRealHash st.hashTable fid j = none :=
    fun j _ => lhsLookupRealHash_eq_none_of_not_mem hinv.1 hfidNot j
  have h1' := h1
  rw [lhsRealFillTags_fresh_eq P desc false fid (List.range m) st List.nodup_range hfresh,
    PMF.support_map, Set.mem_image] at h1'
  rcases h1' with ⟨yVec, _, hxy⟩
  have hst1 : st1 = { st with
      hashTable := (List.ofFn fun k : Fin (List.range m).length =>
        (⟨fid, (List.range m)[k], yVec k • P.G₀.generator desc, false⟩ :
          LHSRealHashEntry P desc)).reverse ++ st.hashTable
      seenIds := if (List.range m).isEmpty then st.seenIds
        else lhsInsertSeen fid st.seenIds } :=
    (congrArg Prod.snd hxy).symm
  have hhi2 : lhsRealHashInv P desc m { st1 with
      signedTable := (fid, basis) :: st1.signedTable
      seenIds := lhsInsertSeen fid st1.seenIds } := by
    refine ⟨hhi1.1, fun e he => ⟨(hhi1.2 e he).1, ?_⟩⟩
    dsimp only [lhsInsertSeen]; split_ifs with h <;> [exact (hhi1.2 e he).2;
      exact List.mem_cons_of_mem _ (hhi1.2 e he).2]
  refine ⟨hhi2, List.nodup_cons.mpr ⟨?_, hsig1.symm ▸ hinv.2.1⟩, ?_, ?_⟩
  · intro hp
    simp only [List.mem_map] at hp
    rcases hp with ⟨p, hp, rfl⟩
    exact absurd (hinv.2.2.1 p (hsig1 ▸ hp)).2.1 hfidNot
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨hval, ?_, fun j hj => ?_⟩
      · dsimp only [lhsInsertSeen]
        by_cases hsf : st1.seenIds.any (· == fid) = true
        · simp only [hsf, ↓reduceIte]
          simpa [List.any_eq_true, beq_iff_eq] using hsf
        · simp [hsf]
      · rw [hst1]
        let k : Fin (List.range m).length := ⟨j, by simpa using hj⟩
        refine ⟨⟨fid, (List.range m)[k], yVec k • P.G₀.generator desc, false⟩,
          ?_, rfl, by simp [k], rfl⟩
        simp only [List.mem_append, List.mem_reverse, List.mem_ofFn]
        left; exact ⟨k, rfl⟩
    · obtain ⟨hv, hps, hex⟩ := hinv.2.2.1 p (hsig1 ▸ hp)
      refine ⟨hv, ?_, fun j hj => ?_⟩
      · have hps1 := hseenSub p.1 hps
        dsimp only [lhsInsertSeen]; split_ifs <;> simp [hps1]
      · obtain ⟨e, he, hf, hi, hfh⟩ := hex j hj
        exact ⟨e, hhtSub e he, hf, hi, hfh⟩
  · intro e he hfh
    rcases hnew e he with he0 | ⟨hf, _, _⟩
    · obtain ⟨p, hp, hpf⟩ := hinv.2.2.2 e he0 hfh
      exact ⟨p, List.mem_cons_of_mem _ (hsig1.symm ▸ hp), hpf⟩
    · exact ⟨(fid, basis), List.mem_cons_self, hf.symm⟩

private theorem lhsNoCollOracle_hash_preserves_inv (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (fid : List Bool) (j : ℕ) (hj : j < m)
    (st : LHSRealState P desc) (hinv : lhsRealInv P desc d m st)
    {h : P.G₀.Carrier desc} {st1 : LHSRealState P desc}
    (h1 : (h, st1) ∈ (lhsRealHashStep P desc true fid j st).support) :
    lhsRealInv P desc d m st1 := by
  obtain ⟨hhi1, hsig1, _, hsub1, hhtSub1, hnew1⟩ :=
    lhsRealHashStep_preserves_hashInv P desc true fid j m hj st hinv.1 h1
  refine ⟨hhi1, hsig1 ▸ hinv.2.1, fun sp hsp => ?_, fun e he hfh => ?_⟩
  · obtain ⟨hv, hsps, hex⟩ := hinv.2.2.1 sp (hsig1 ▸ hsp)
    exact ⟨hv, hsub1 _ hsps, fun k hk => by
      obtain ⟨e, he, hf, hi, hfh⟩ := hex k hk
      exact ⟨e, hhtSub1 e he, hf, hi, hfh⟩⟩
  · rcases hnew1 e he with he0 | ⟨_, _, _, htrue⟩
    · obtain ⟨sp, hsp, hf⟩ := hinv.2.2.2 e he0 hfh
      exact ⟨sp, hsig1 ▸ hsp, hf⟩
    · simp [htrue] at hfh

private theorem lhsNoCollOracle_preserves_inv (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m idLen : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) :
    ∀ q st, lhsRealInv P desc d m st →
      ∀ a st', (a, st') ∈ (lhsNoCollOracle P desc d m idLen gs sk q st).support →
        lhsRealInv P desc d m st' := by
  intro q st hinv a st' hmem
  dsimp only [lhsNoCollOracle] at hmem
  rcases hc : st.collided with _ | _
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases hq : q.1 with _ | _
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at hmem
      cases hdec : lhsSignReqDecoder.decode q.2 with
      | none =>
        simp only [hdec, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact hmem.2 ▸ hinv
      | some basis =>
        simp only [hdec] at hmem
        by_cases hval : isValidBasis d m basis = true
        · simp only [hval, ↓reduceIte, PMF.support_bind, Set.mem_iUnion, exists_prop] at hmem
          rcases hmem with ⟨fid, _, hmemf⟩
          by_cases hseen : st.seenIds.any (· == fid) = true
          · simp only [hseen, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq] at hmemf
            exact hmemf.2 ▸ hinv
          · have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hseen
            simp only [hsf, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
              Set.mem_image, Prod.mk.injEq] at hmemf
            rcases hmemf with ⟨⟨hs, st1⟩, h1, _, rfl⟩
            exact lhsNoCollOracle_sign_preserves_inv P desc d m fid basis st hinv hval hsf h1
        · simp only [hval, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hinv
    · simp only [hq, ↓reduceIte] at hmem
      cases hdec : lhsHashReqDecoder.decode q.2 with
      | none =>
        simp only [hdec, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact hmem.2 ▸ hinv
      | some p =>
        simp only [hdec] at hmem
        split_ifs at hmem with hlt
        · simp only [PMF.support_map, Set.mem_image, Prod.mk.injEq] at hmem
          rcases hmem with ⟨⟨h, st1⟩, h1, _, rfl⟩
          exact lhsNoCollOracle_hash_preserves_inv P desc d m p.1 p.2 hlt st hinv h1
        · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          exact hmem.2 ▸ hinv
  · simp only [hc, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact hmem.2 ▸ hinv

private theorem pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ => q) = q := by
  ext y
  rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem pmf_map_const {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ => b) = PMF.pure b :=
  pmf_bind_const p (PMF.pure b)

private theorem pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext y
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx
    simp [hx]

private theorem pmf_bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    p.bind (fun a => q.map (f a)) = q.bind (fun b => p.map (fun a => f a b)) :=
  PMF.bind_comm p q (fun a b => PMF.pure (f a b))

private theorem pmf_map_equiv_uniform {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [PMF.uniformOfFintype_apply]
  · intro x hx
    have hne : y ≠ e x := fun h => hx (e.injective (by simpa using h.symm))
    simp [hne]

private theorem pmf_map_fin_cast {α : Type*} [Fintype α] [Nonempty α] {n₁ n₂ : ℕ}
    (h : n₁ = n₂) :
    (PMF.uniformOfFintype (Fin n₁ → α)).map (fun f (i : Fin n₂) => f (i.cast h.symm)) =
      PMF.uniformOfFintype (Fin n₂ → α) := by
  subst h
  simp only [Fin.cast_refl, id_eq]
  ext v
  rw [PMF.map_apply, tsum_eq_single v]
  · simp [PMF.uniformOfFintype_apply]
  · intro x hx
    simp [hx.symm]

private theorem lhsSimRevExactOracle_hash (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) (payload : List Bool)
    (st : LHSSimState) :
    lhsSimRevExactOracle tagDim idLen P c (true, payload) st =
      (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r1 =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r2 =>
          lhsSimRevStep tagDim P c (true, payload) st r1.val r2.val [] [] := by
  dsimp only [lhsSimRevExactOracle, lhsSimExactSample]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r1 => congrArg (PMF.bind _) (funext fun r2 => ?_))
  have hind : ∀ (fid : List Bool) (μs : Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc)),
      lhsSimRevStep tagDim P c (true, payload) st r1.val r2.val fid
        (List.ofFn fun j => (μs j).val) =
      lhsSimRevStep tagDim P c (true, payload) st r1.val r2.val [] [] := by
    intro fid μs
    cases hc : st.collided <;> simp [lhsSimRevStep, hc]
  simp_rw [hind, pmf_map_const, pmf_bind_const]
  rfl

private theorem lhsSimRevExactOracle_sign (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) (payload : List Bool)
    (st : LHSSimState) :
    lhsSimRevExactOracle tagDim idLen P c (false, payload) st =
      (lhsSampleId (idLen c.secParam)).bind fun fid =>
        (PMF.uniformOfFintype (Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc))).map
          fun μs => lhsSimRevStep tagDim P c (false, payload) st 0 0 fid
            (List.ofFn fun j => (μs j).val) := by
  dsimp only [lhsSimRevExactOracle, lhsSimExactSample]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hind : ∀ r1 r2 fid μs, lhsSimRevStep tagDim P c (false, payload) st r1 r2 fid μs =
      lhsSimRevStep tagDim P c (false, payload) st 0 0 fid μs := by
    intro r1 r2 fid μs
    cases hc : st.collided <;> simp [lhsSimRevStep, hc]
  simp_rw [hind, pmf_bind_const]

private noncomputable def lhsRealHTToSim (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) :
    List (LHSRealHashEntry P desc) → PMF (List LHSHashWordEntry)
  | [] => PMF.pure []
  | e :: es =>
    if e.fromHash then
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun cv =>
        (lhsRealHTToSim P desc β es).map fun rest =>
          let cg := lhsDlog P desc e.elem - cv * β
          ⟨e.fid, e.idx, cv.val, cg.val, P.G₀.encode desc e.elem⟩ :: rest
    else
      (lhsRealHTToSim P desc β es).map fun rest =>
        ⟨e.fid, e.idx, 0, 0, P.G₀.encode desc e.elem⟩ :: rest

private noncomputable def lhsRealSignedEntryOf (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) (ht : List (LHSRealHashEntry P desc))
    (p : List Bool × List (List ℕ)) : LHSSignedWordEntry :=
  let B := toBasis (q := P.G₀.order desc) d m p.2
  let sigs := List.ofFn fun j : Fin m =>
    let h := match lhsLookupRealHash ht p.1 j.val with
      | some e => e.elem
      | none => 0
    P.G₀.encode desc (sk • (∑ i : Fin d, B j i • gs i + h))
  ⟨p.1, p.2, sigs⟩

private noncomputable def lhsRealRelate (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc) (sk β : ZMod (P.G₀.order desc))
    (st : LHSRealState P desc) : PMF LHSSimState :=
  (lhsRealHTToSim P desc β st.hashTable).map fun simHT =>
    { hashTable := simHT
      signedTable := st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk st.hashTable)
      seenIds := st.seenIds
      collided := st.collided }

private structure LHSCallerSpec (P : DecodablePairingGroupFamily) (d m : ℕ)
    (tagDim : ℕ → ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) : Prop where
  hm : tagDim c.secParam = m
  hu₀ : c.u₀Word = P.G₀.encode c.desc (α • P.G₀.generator c.desc)
  hu₁ : c.u₁Word = P.G₁.encode c.desc (α • P.G₁.generator c.desc)
  hv₀ : c.v₀Word = P.G₀.encode c.desc (β • P.G₀.generator c.desc)
  haLen : c.aList.length = d
  hbLen : c.bList.length = d
  hgensLen : c.gensEnc.length = d
  hgens : ∀ i : Fin d, c.gensEnc.getD i.val [] = P.G₀.encode c.desc (gs i)
  hgs : ∀ i : Fin d, gs i =
    (c.aList.getD i.val 0 : ZMod (P.G₀.order c.desc)) • (β • P.G₀.generator c.desc) +
      (c.bList.getD i.val 0 : ZMod (P.G₀.order c.desc)) • P.G₀.generator c.desc

private theorem lhsRealHTToSim_spec (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) :
    ∀ (ht : List (LHSRealHashEntry P desc)) {simHT : List LHSHashWordEntry},
      simHT ∈ (lhsRealHTToSim P desc β ht).support →
      (simHT.map fun w => (w.fid, w.idx, w.elemWord)) =
        ht.map fun e => (e.fid, e.idx, P.G₀.encode desc e.elem)
  | [], _, h => by
    simp only [lhsRealHTToSim, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; rfl
  | e :: es, simHT, h => by
    dsimp only [lhsRealHTToSim] at h
    split_ifs at h
    · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
        exists_prop] at h
      rcases h with ⟨_, _, rest, hr, rfl⟩
      simp only [List.map_cons, lhsRealHTToSim_spec P desc β es hr]
    · simp only [PMF.support_map, Set.mem_image] at h
      rcases h with ⟨rest, hr, rfl⟩
      simp only [List.map_cons, lhsRealHTToSim_spec P desc β es hr]

private theorem lhsRealHTToSim_append_noHash (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (β : ZMod (P.G₀.order desc)) (xs ht : List (LHSRealHashEntry P desc)) :
    (∀ e ∈ xs, e.fromHash = false) →
    lhsRealHTToSim P desc β (xs ++ ht) =
      (lhsRealHTToSim P desc β ht).map fun rest =>
        (xs.map fun e =>
          (⟨e.fid, e.idx, 0, 0, P.G₀.encode desc e.elem⟩ : LHSHashWordEntry)) ++ rest := by
  induction xs with
  | nil =>
    intro _
    change lhsRealHTToSim P desc β ht =
      (lhsRealHTToSim P desc β ht).map fun rest => rest
    exact (PMF.bind_pure (lhsRealHTToSim P desc β ht)).symm
  | cons x xs ih =>
    intro hxs
    have hx : x.fromHash = false := hxs x List.mem_cons_self
    dsimp only [List.cons_append, lhsRealHTToSim]
    simp only [hx, Bool.false_eq_true, ↓reduceIte,
      ih fun e he => hxs e (List.mem_cons_of_mem _ he), PMF.map_comp]
    rfl

private theorem lhsLookupSimHash_htToSim (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fid : List Bool) (j : ℕ) :
    ∀ {ht : List (LHSRealHashEntry P desc)} {simHT : List LHSHashWordEntry},
      (simHT.map fun w => (w.fid, w.idx, w.elemWord)) =
        ht.map (fun e => (e.fid, e.idx, P.G₀.encode desc e.elem)) →
      (lhsLookupSimHash simHT fid j).isEmpty = (lhsLookupRealHash ht fid j).isNone ∧
        ∀ e, lhsLookupRealHash ht fid j = some e →
          ((lhsLookupSimHash simHT fid j).headD ⟨[], 0, 0, 0, []⟩).elemWord =
            P.G₀.encode desc e.elem
  | [], [], _ => ⟨rfl, fun _ h => by simp [lhsLookupRealHash] at h⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | e :: es, w :: ws, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨hf, hi, hew⟩, htl⟩
    have ih := lhsLookupSimHash_htToSim P desc fid j htl
    by_cases hm : e.fid = fid ∧ e.idx = j
    · have hw : (decide (w.fid = fid) && decide (w.idx = j)) = true := by
        simp [hf, hi, hm]
      have he : (e.fid == fid && e.idx == j) = true := by simp [hm]
      refine ⟨?_, fun e' he' => ?_⟩
      · simp [lhsLookupSimHash, lhsLookupRealHash, hw, he]
      · simp only [lhsLookupRealHash, List.find?_cons, he, Option.some.injEq] at he'
        subst he'
        simp [lhsLookupSimHash, hw, hew]
    · have hw : (decide (w.fid = fid) && decide (w.idx = j)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : e.fid = fid
        · right; exact fun h2 => hm ⟨h1, hi.symm.trans h2⟩
        · left; exact fun h1' => h1 (hf.symm.trans h1')
      have he : (e.fid == fid && e.idx == j) = false := by
        by_cases h1 : e.fid = fid
        · simp [h1, show e.idx ≠ j from fun h2 => hm ⟨h1, h2⟩]
        · simp [h1]
      refine ⟨?_, fun e' he' => ?_⟩
      · simpa [lhsLookupSimHash, lhsLookupRealHash, hw, he] using ih.1
      · simp only [lhsLookupRealHash, List.find?_cons, he] at he'
        simpa [lhsLookupSimHash, hw] using ih.2 e' he'

private theorem lhsRealSignedEntryOf_cons_miss (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) (st : LHSRealState P desc) (hinv : lhsRealInv P desc d m st)
    (fid : List Bool) (j : ℕ) (y : P.G₀.Carrier desc) (fromHash : Bool)
    (hlu : lhsLookupRealHash st.hashTable fid j = none) :
    st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk
        (⟨fid, j, y, fromHash⟩ :: st.hashTable)) =
      st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk st.hashTable) := by
  refine List.map_congr_left fun p hp => ?_
  dsimp only [lhsRealSignedEntryOf]
  refine congrArg (LHSSignedWordEntry.mk p.1 p.2) (congrArg List.ofFn (funext fun k => ?_))
  have hne : (fid == p.1 && j == k.val) = false := by
    by_cases hfp : fid = p.1 ∧ j = k.val
    · obtain ⟨e, he, hf, hi, _⟩ := (hinv.2.2.1 p hp).2.2 k.val k.isLt
      have hb := List.find?_eq_none.mp hlu e he
      exact absurd (by simp [hfp, hf, hi]) hb
    · by_cases h1 : fid = p.1
      · simp [h1, show j ≠ k.val from fun h2 => hfp ⟨h1, h2⟩]
      · simp [h1]
  have hluEq : lhsLookupRealHash (⟨fid, j, y, fromHash⟩ :: st.hashTable) p.1 k.val =
      lhsLookupRealHash st.hashTable p.1 k.val := by
    dsimp only [lhsLookupRealHash]
    rw [List.find?_cons, hne]
  rw [hluEq]

private theorem lhsRealSignedEntryOf_append_not_mem (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (sk : ZMod (P.G₀.order desc)) (st : LHSRealState P desc) (hinv : lhsRealInv P desc d m st)
    (fid : List Bool) (hfid : fid ∉ st.seenIds) (entries : List (LHSRealHashEntry P desc))
    (hent : ∀ e ∈ entries, e.fid = fid) :
    st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk (entries ++ st.hashTable)) =
      st.signedTable.map (lhsRealSignedEntryOf P desc d m gs sk st.hashTable) := by
  refine List.map_congr_left fun p hp => ?_
  dsimp only [lhsRealSignedEntryOf]
  refine congrArg (LHSSignedWordEntry.mk p.1 p.2) (congrArg List.ofFn (funext fun k => ?_))
  have hnone : entries.find? (fun e => e.fid == p.1 && e.idx == k.val) = none := by
    rw [List.find?_eq_none]
    intro e he hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hpf := (hinv.2.2.1 p hp).2.1
    exact hfid ((hent e he).symm ▸ hmatch.1 ▸ hpf)
  have hluEq : lhsLookupRealHash (entries ++ st.hashTable) p.1 k.val =
      lhsLookupRealHash st.hashTable p.1 k.val := by
    dsimp only [lhsLookupRealHash]
    rw [List.find?_append, hnone]
    rfl
  rw [hluEq]

private theorem lhsLookupRealHash_entries_reverse (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fid : List Bool) (m : ℕ)
    (yVec : Fin (List.range m).length → ZMod (P.G₀.order desc))
    (fromHash : Bool) (ht : List (LHSRealHashEntry P desc)) (j : Fin m) :
    let entries := List.ofFn fun k : Fin (List.range m).length =>
      (⟨fid, (List.range m)[k], yVec k • P.G₀.generator desc, fromHash⟩ : LHSRealHashEntry P desc)
    lhsLookupRealHash (entries.reverse ++ ht) fid j.val =
      some ⟨fid, j.val, yVec (j.cast List.length_range.symm) • P.G₀.generator desc, fromHash⟩ := by
  intro entries
  dsimp only [lhsLookupRealHash]
  let k0 : Fin (List.range m).length := j.cast List.length_range.symm
  let e0 : LHSRealHashEntry P desc :=
    ⟨fid, j.val, yVec k0 • P.G₀.generator desc, fromHash⟩
  have he0 : e0 ∈ entries.reverse := by
    rw [List.mem_reverse, List.mem_ofFn]
    refine ⟨k0, ?_⟩
    simp [e0, k0]
  rw [List.find?_append]
  cases hfind : entries.reverse.find? (fun e => e.fid == fid && e.idx == j.val) with
  | none =>
    have hbad := List.find?_eq_none.mp hfind e0 he0
    simp [e0] at hbad
  | some e =>
    have heMem := List.mem_reverse.mp (List.mem_of_find?_eq_some hfind)
    rw [List.mem_ofFn] at heMem
    rcases heMem with ⟨k, rfl⟩
    have heCond := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at heCond
    have hkj : k = k0 := Fin.ext (by simpa [k0] using heCond.2)
    simp [hkj, k0]

private theorem lhsHashWordOfExps_caller (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {v₀Word : List Bool} {β : ZMod (P.G₀.order desc)}
    (hv₀ : v₀Word = P.G₀.encode desc (β • P.G₀.generator desc))
    (cv cg : ZMod (P.G₀.order desc)) :
    lhsHashWordOfExps P desc v₀Word cv.val cg.val =
      P.G₀.encode desc ((cv * β + cg) • P.G₀.generator desc) := by
  dsimp only [lhsHashWordOfExps]
  rw [hv₀, elem₀OrZero_encode, P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.add_encode]
  simp only [ZMod.natCast_zmod_val, smul_smul, add_smul]

private theorem wordLinearComb₀_row_eq (P : DecodablePairingGroupFamily) (d : ℕ)
    (c : LHSSimCaller P) (gs : Fin d → P.G₀.Carrier c.desc)
    (hglen : c.gensEnc.length = d)
    (hgens : ∀ i : Fin d, c.gensEnc.getD i.val [] = P.G₀.encode c.desc (gs i))
    {row : List ℕ} (hrow : row.length = d) :
    wordLinearComb₀ P c.desc row c.gensEnc =
      P.G₀.encode c.desc (∑ i : Fin d, (row.getD i.val 0 : ZMod (P.G₀.order c.desc)) • gs i) := by
  rw [wordLinearComb₀_eq P c.desc row c.gensEnc hrow hglen]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgens i]
  congr 1
  exact P.G₀.encode_injective c.desc (by rw [← elem₀OrZero_eq_encode, elem₀OrZero_encode])

private theorem lhsSimSignEntries_eq_real (P : DecodablePairingGroupFamily) (d m : ℕ)
    (tagDim : ℕ → ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (fid : List Bool) (basis : List (List ℕ)) (hval : isValidBasis d m basis = true)
    (yVec : Fin m → ZMod (P.G₀.order c.desc)) :
    let B := toBasis (q := P.G₀.order c.desc) d m basis
    let rowSums : Fin m → ZMod (P.G₀.order c.desc) := fun j =>
      lhsDlog P c.desc (∑ i : Fin d, B j i • gs i)
    let μs := List.ofFn fun j : Fin m => (rowSums j + yVec j).val
    lhsSimSignEntries P c fid basis μs =
      (List.ofFn fun j : Fin m =>
        (⟨fid, j.val, 0, 0, P.G₀.encode c.desc (yVec j • P.G₀.generator c.desc)⟩ :
          LHSHashWordEntry),
       List.ofFn fun j : Fin m =>
        P.G₀.encode c.desc (α • (∑ i : Fin d, B j i • gs i + yVec j • P.G₀.generator c.desc))) := by
  intro B rowSums μs
  simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hval
  rcases hval with ⟨hbm, hrows⟩
  have hμLen : μs.length = m := by simp [μs]
  have hzl : (basis.zip μs).zipIdx.length = m := by simp [hbm, hμLen]
  dsimp only [lhsSimSignEntries]
  ext1
  · apply List.ext_getElem (by simp [hzl])
    intro k hk _
    have hkB : k < basis.length := hbm ▸ (by simpa [hzl] using hk)
    have hrowLen : basis[k].length = d := hrows _ (List.getElem_mem hkB)
    let j : Fin m := ⟨k, by simpa [hzl] using hk⟩
    have hjrow : wordLinearComb₀ P c.desc basis[k] c.gensEnc =
        P.G₀.encode c.desc (rowSums j • P.G₀.generator c.desc) := by
      rw [wordLinearComb₀_row_eq P d c gs hcSpec.hgensLen hcSpec.hgens hrowLen]
      congr 1
      have hB : ∑ i : Fin d, (basis[k].getD i.val 0 : ZMod (P.G₀.order c.desc)) • gs i =
          ∑ i : Fin d, B j i • gs i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [B, toBasis, j, List.getD_eq_getElem?_getD, hkB]
      rw [hB, lhsDlog_spec]
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add,
      List.getElem_ofFn]
    have hμk : μs[k]'(hμLen ▸ j.isLt) = (rowSums j + yVec j).val := by simp [μs, j]
    rw [hμk, hjrow, lhsNegWord₀_encode, P.G₀.smul_encode, P.G₀.add_encode]
    congr 2
    simp only [ZMod.natCast_zmod_val, add_smul]
    abel
  · apply List.ext_getElem (by simp [hμLen])
    intro k hk _
    let j : Fin m := ⟨k, by simpa [hμLen] using hk⟩
    have hrowSum : ∀ j' : Fin m,
        rowSums j' • P.G₀.generator c.desc = ∑ i : Fin d, B j' i • gs i :=
      fun j' => lhsDlog_spec P c.desc _
    have hsmul : ∀ (μ : ZMod (P.G₀.order c.desc)),
        P.G₀.smul (c.desc, μ.val, elem₀OrZero P c.desc c.u₀Word) =
          P.G₀.encode c.desc ((α * μ) • P.G₀.generator c.desc) := by
      intro μ
      rw [hcSpec.hu₀, elem₀OrZero_encode, P.G₀.smul_encode, ZMod.natCast_zmod_val, smul_smul,
        mul_comm]
    simp only [List.getElem_map, List.getElem_ofFn, μs]
    refine (hsmul _).trans ?_
    congr 1
    rw [mul_add, add_smul, ← smul_smul α (rowSums _), ← hrowSum, ← smul_smul α (yVec _),
      ← smul_add]

private theorem lhsHashStep_relate_miss_swap (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc)
    (hv₀ : c.v₀Word = P.G₀.encode c.desc (β • P.G₀.generator c.desc))
    (st : LHSRealState P c.desc) (fid : List Bool) (j : ℕ) (r1 : ZMod (P.G₀.order c.desc)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind (fun y =>
      (lhsRealHTToSim P c.desc β st.hashTable).map fun rest =>
        (P.G₀.encode c.desc (y • P.G₀.generator c.desc),
          { hashTable := ⟨fid, j, r1.val, (y - r1 * β).val,
              P.G₀.encode c.desc (y • P.G₀.generator c.desc)⟩ :: rest
            signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
            seenIds := lhsInsertSeen fid st.seenIds
            collided := st.collided })) =
    (lhsRealHTToSim P c.desc β st.hashTable).bind fun rest =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r2 =>
        let hWord := lhsHashWordOfExps P c.desc c.v₀Word (modOrder (P.G₀.order c.desc) r1.val)
          (modOrder (P.G₀.order c.desc) r2.val)
        (hWord, ({
          hashTable := ⟨fid, j, modOrder (P.G₀.order c.desc) r1.val,
            modOrder (P.G₀.order c.desc) r2.val, hWord⟩ :: rest
          signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
          seenIds := lhsInsertSeen fid st.seenIds
          collided := st.collided } : LHSSimState)) := by
  have : Fact (P.G₀.order c.desc).Prime := ⟨P.G₀.prime_order c.desc⟩
  have hq : 0 < P.G₀.order c.desc := (P.G₀.prime_order c.desc).pos
  conv_lhs => rw [← pmf_map_equiv_uniform (Equiv.addLeft (r1 * β)), PMF.bind_map]
  refine (congrArg (PMF.bind _) (funext fun r2 => congrArg (fun f => PMF.map f _)
    (funext fun rest => ?_))).trans (pmf_bind_map_comm _ _ _)
  have hr1 : modOrder (P.G₀.order c.desc) r1.val = r1.val := by
    simp [modOrder, hq.ne', Nat.mod_eq_of_lt (ZMod.val_lt r1)]
  have hr2 : modOrder (P.G₀.order c.desc) r2.val = r2.val := by
    simp [modOrder, hq.ne', Nat.mod_eq_of_lt (ZMod.val_lt r2)]
  have hadd : ∀ a b : ZMod (P.G₀.order c.desc), Equiv.addLeft a b = a + b := fun _ _ => rfl
  simp only [hadd, add_sub_cancel_left, hr1, hr2, lhsHashWordOfExps_caller P c.desc hv₀ r1 r2]

private theorem lhsHashStep_relate_miss (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (st : LHSRealState P c.desc) (hinv : lhsRealInv P c.desc d m st)
    (hc : st.collided = false) (payload : List Bool) (fid : List Bool) (j : ℕ)
    (hdec : lhsHashReqDecoder.decode payload = some (fid, j)) (hj : j < m)
    (hlu : lhsLookupRealHash st.hashTable fid j = none) :
    ((lhsRealHashStep P c.desc true fid j st).bind fun (h, st') =>
        (lhsRealRelate P c.desc d m gs α β st').map (P.G₀.encode c.desc h, ·)) =
      (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r1 =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r2 =>
            lhsSimRevStep tagDim P c (true, payload) simSt r1.val r2.val [] [] := by
  have : Fact (P.G₀.order c.desc).Prime := ⟨P.G₀.prime_order c.desc⟩
  dsimp only [lhsRealHashStep, lhsRealRelate]
  rw [hlu, PMF.bind_map]
  simp only [lhsRealHTToSim, ↓reduceIte, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def]
  have hcons := lhsRealSignedEntryOf_cons_miss P c.desc d m gs α st hinv fid j
  have hLHS : ∀ y cv : ZMod (P.G₀.order c.desc),
      ((lhsRealHTToSim P c.desc β st.hashTable).map fun rest =>
        (P.G₀.encode c.desc (y • P.G₀.generator c.desc),
          ({ hashTable :=
               ⟨fid, j, cv.val, (lhsDlog P c.desc (y • P.G₀.generator c.desc) - cv * β).val,
                 P.G₀.encode c.desc (y • P.G₀.generator c.desc)⟩ :: rest
             signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α
               (⟨fid, j, y • P.G₀.generator c.desc, true⟩ :: st.hashTable))
             seenIds := lhsInsertSeen fid st.seenIds
             collided := st.collided } : LHSSimState))) =
      (lhsRealHTToSim P c.desc β st.hashTable).map fun rest =>
        (P.G₀.encode c.desc (y • P.G₀.generator c.desc),
          ({ hashTable := ⟨fid, j, cv.val, (y - cv * β).val,
               P.G₀.encode c.desc (y • P.G₀.generator c.desc)⟩ :: rest
             signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α
               st.hashTable)
             seenIds := lhsInsertSeen fid st.seenIds
             collided := st.collided } : LHSSimState)) := by
    intro y cv
    refine congrArg (fun f => PMF.map f _) (funext fun rest => ?_)
    rw [← smul_eq_lhsDlog P c.desc rfl, hcons (y • P.G₀.generator c.desc) true hlu]
  simp_rw [hLHS]
  rw [PMF.bind_comm]
  simp_rw [lhsHashStep_relate_miss_swap P d m c α β gs hcSpec.hv₀ st fid j]
  rw [PMF.bind_comm]
  refine pmf_bind_congr_support (lhsRealHTToSim P c.desc β st.hashTable) fun rest hrest => ?_
  have hspec := lhsRealHTToSim_spec P c.desc β st.hashTable hrest
  have his : (lhsLookupSimHash rest fid j).isEmpty = true := by
    rw [(lhsLookupSimHash_htToSim P c.desc fid j hspec).1, hlu]; rfl
  refine congrArg (PMF.bind _) (funext fun r1 => congrArg (fun f => PMF.map f _)
    (funext fun r2 => ?_))
  dsimp only [lhsSimRevStep]
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hdec, Option.elim, hcSpec.hm, hj, his]

private theorem lhsNoColl_simRev_hash_noop (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (st : LHSRealState P c.desc)
    (payload : List Bool) (hc : st.collided = false)
    (hconst : ∀ rest (r1 r2 : ZMod (P.G₀.order c.desc)),
      lhsSimRevStep tagDim P c (true, payload)
        { hashTable := rest
          signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
          seenIds := st.seenIds
          collided := false } r1.val r2.val [] [] =
      ([], ({
        hashTable := rest
        signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
        seenIds := st.seenIds
        collided := false } : LHSSimState))) :
    (lhsRealRelate P c.desc d m gs α β st).map ([], ·) =
      (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).bind fun r1 =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))).map fun r2 =>
            lhsSimRevStep tagDim P c (true, payload) simSt r1.val r2.val [] [] := by
  simp only [hc, lhsRealRelate, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind (lhsRealHTToSim P c.desc β st.hashTable)) (funext fun rest => ?_)
  simp_rw [hconst rest, pmf_map_const, pmf_bind_const]; rfl

private theorem lhsNoColl_simRev_hash (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (st : LHSRealState P c.desc) (hinv : lhsRealInv P c.desc d m st)
    (hc : st.collided = false) (payload : List Bool) :
    ((lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α (true, payload) st).bind fun (a, st') =>
        (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
      (lhsRealRelate P c.desc d m gs α β st).bind
        (lhsSimRevExactOracle tagDim idLen P c (true, payload)) := by
  change _ = (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
    lhsSimRevExactOracle tagDim idLen P c (true, payload) simSt
  simp_rw [lhsSimRevExactOracle_hash]
  dsimp only [lhsNoCollOracle]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsHashReqDecoder.decode payload with
  | none =>
    simp only [PMF.pure_bind]
    exact lhsNoColl_simRev_hash_noop tagDim P d m c α β gs st payload hc fun rest _ _ => by
      simp [lhsSimRevStep, hdec]
  | some p =>
    dsimp only
    by_cases hj : p.2 < m
    · simp only [hj, ↓reduceIte, PMF.bind_map]
      cases hlu : lhsLookupRealHash st.hashTable p.1 p.2 with
      | none =>
        exact lhsHashStep_relate_miss tagDim P d m c α β gs hcSpec st hinv hc payload p.1 p.2
          hdec hj hlu
      | some e =>
        dsimp only [lhsRealHashStep]
        rw [hlu]
        simp only [hc, PMF.pure_bind, lhsRealRelate, PMF.bind_map, PMF.map_comp, Function.comp_def]
        refine pmf_bind_congr_support (lhsRealHTToSim P c.desc β st.hashTable)
          fun rest hrest => ?_
        have hlu' := lhsLookupSimHash_htToSim P c.desc p.1 p.2
          (lhsRealHTToSim_spec P c.desc β st.hashTable hrest)
        have his : (lhsLookupSimHash rest p.1 p.2).isEmpty = false := by
          rw [hlu'.1, hlu]; rfl
        have hhd := hlu'.2 e hlu
        have hconst : ∀ r1 r2 : ZMod (P.G₀.order c.desc),
            lhsSimRevStep tagDim P c (true, payload)
              { hashTable := rest
                signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α
                  st.hashTable)
                seenIds := st.seenIds
                collided := false } r1.val r2.val [] [] =
            (P.G₀.encode c.desc e.elem,
              { hashTable := rest
                signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α
                  st.hashTable)
                seenIds := st.seenIds
                collided := false }) := by
          intro r1 r2; dsimp only [lhsSimRevStep]
          simp only [Bool.false_eq_true, ↓reduceIte, hdec, Option.elim, hcSpec.hm, hj, his, hhd]
        simp_rw [hconst, pmf_map_const, pmf_bind_const]; rfl
    · simp only [hj, ↓reduceIte, PMF.pure_bind]
      exact lhsNoColl_simRev_hash_noop tagDim P d m c α β gs st payload hc fun rest _ _ => by
        simp [lhsSimRevStep, hdec, hcSpec.hm, hj]

private theorem pmf_map_fin_uniform_shift {α β : Type*} [Fintype α] [Nonempty α] [AddCommGroup α]
    {n m : ℕ} (h : n = m) (shift : Fin m → α) (g : (Fin n → α) → β) (g' : (Fin m → α) → β)
    (hg : ∀ yVec : Fin m → α, g (fun i => shift (i.cast h) + yVec (i.cast h)) = g' yVec) :
    (PMF.uniformOfFintype (Fin n → α)).map g = (PMF.uniformOfFintype (Fin m → α)).map g' := by
  subst h
  conv_lhs => rw [← pmf_map_equiv_uniform (Equiv.addLeft shift), PMF.map_comp]
  exact congrArg (fun f => PMF.map f _) (funext hg)

private theorem lhsSign_relate_lhs (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (st : LHSRealState P c.desc)
    (hinv : lhsRealInv P c.desc d m st) (hc : st.collided = false)
    (basis : List (List ℕ)) (fid : List Bool) (hfidNot : fid ∉ st.seenIds)
    (yVec' : Fin (List.range m).length → ZMod (P.G₀.order c.desc)) :
    let yVec : Fin m → ZMod (P.G₀.order c.desc) := fun j => yVec' (j.cast List.length_range.symm)
    let B := toBasis (q := P.G₀.order c.desc) d m basis
    let hs := List.ofFn fun k => yVec' k • P.G₀.generator c.desc
    let entries := List.ofFn fun k : Fin (List.range m).length =>
      (⟨fid, (List.range m)[k], yVec' k • P.G₀.generator c.desc, false⟩ :
        LHSRealHashEntry P c.desc)
    let st2 : LHSRealState P c.desc :=
      { hashTable := entries.reverse ++ st.hashTable
        signedTable := (fid, basis) :: st.signedTable
        seenIds := lhsInsertSeen fid
          (if (List.range m).isEmpty then st.seenIds else lhsInsertSeen fid st.seenIds)
        collided := st.collided }
    ((lhsRealHTToSim P c.desc β st2.hashTable).map fun simHT =>
      (encLHSWordBasisSig ⟨fid, List.ofFn fun j : Fin m =>
          P.G₀.encode c.desc (α • (∑ i : Fin d, B j i • gs i + hs.getD j.val 0))⟩,
        ({ hashTable := simHT
           signedTable := st2.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α
             st2.hashTable)
           seenIds := st2.seenIds
           collided := st2.collided } : LHSSimState))) =
    (lhsRealHTToSim P c.desc β st.hashTable).map fun rest =>
      let hEntries := List.ofFn fun j : Fin m =>
        (⟨fid, j.val, 0, 0, P.G₀.encode c.desc (yVec j • P.G₀.generator c.desc)⟩ :
          LHSHashWordEntry)
      let sigs := List.ofFn fun j : Fin m =>
        P.G₀.encode c.desc (α • (∑ i : Fin d, B j i • gs i + yVec j • P.G₀.generator c.desc))
      (encLHSWordBasisSig ⟨fid, sigs⟩,
        ({ hashTable := hEntries.reverse ++ rest
           signedTable := ⟨fid, basis, sigs⟩ ::
             st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
           seenIds := lhsInsertSeen fid st.seenIds
           collided := false } : LHSSimState)) := by
  let yVec : Fin m → ZMod (P.G₀.order c.desc) := fun j => yVec' (j.cast List.length_range.symm)
  let entries := List.ofFn fun k : Fin (List.range m).length =>
    (⟨fid, (List.range m)[k], yVec' k • P.G₀.generator c.desc, false⟩ :
      LHSRealHashEntry P c.desc)
  have hnoHash : ∀ e ∈ entries.reverse, e.fromHash = false := by
    intro e he
    rw [List.mem_reverse, List.mem_ofFn] at he
    rcases he with ⟨k, rfl⟩; rfl
  have hseenIdem : lhsInsertSeen fid (if (List.range m).isEmpty then st.seenIds
      else lhsInsertSeen fid st.seenIds) = lhsInsertSeen fid st.seenIds := by
    by_cases hm0 : m = 0
    · subst hm0; rfl
    · have hne : (List.range m).isEmpty = false := by
        cases m with
        | zero => exact absurd rfl hm0
        | succ k => simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte, lhsInsertSeen]
      by_cases h1 : st.seenIds.any (· == fid) = true
      · simp [h1]
      · simp [h1]
  have hOld := lhsRealSignedEntryOf_append_not_mem P c.desc d m gs α st hinv fid hfidNot
    entries.reverse (fun e he => by
      rw [List.mem_reverse, List.mem_ofFn] at he
      rcases he with ⟨k, rfl⟩; rfl)
  have hNew : lhsRealSignedEntryOf P c.desc d m gs α (entries.reverse ++ st.hashTable)
      (fid, basis) =
      ⟨fid, basis, List.ofFn fun j : Fin m =>
        P.G₀.encode c.desc (α • (∑ i : Fin d, toBasis (q := P.G₀.order c.desc) d m basis j i •
          gs i + yVec j • P.G₀.generator c.desc))⟩ := by
    dsimp only [lhsRealSignedEntryOf]
    congr 2
    ext j
    rw [lhsLookupRealHash_entries_reverse]
  have hHS : ∀ j : Fin m, (List.ofFn fun k => yVec' k • P.G₀.generator c.desc).getD j.val 0 =
      yVec j • P.G₀.generator c.desc := by
    intro j
    simp [yVec, List.getD_eq_getElem?_getD, j.isLt]
  have hEntEq : entries.reverse.map (fun e =>
      (⟨e.fid, e.idx, 0, 0, P.G₀.encode c.desc e.elem⟩ : LHSHashWordEntry)) =
      (List.ofFn fun j : Fin m =>
        (⟨fid, j.val, 0, 0, P.G₀.encode c.desc (yVec j • P.G₀.generator c.desc)⟩ :
          LHSHashWordEntry)).reverse := by
    rw [List.map_reverse]
    congr 1
    apply List.ext_getElem (by simp [entries])
    intro k hk _
    simp [entries, yVec]
  dsimp only
  rw [lhsRealHTToSim_append_noHash P c.desc β entries.reverse st.hashTable hnoHash, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun rest => ?_)
  dsimp only [Function.comp_def]
  rw [List.map_cons, hOld, hNew, hseenIdem, hc]
  simp only [hHS, hEntEq]
  rfl

private theorem lhsSign_relate_ok (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (st : LHSRealState P c.desc) (hinv : lhsRealInv P c.desc d m st)
    (hc : st.collided = false) (payload : List Bool) (basis : List (List ℕ))
    (hdec : lhsSignReqDecoder.decode payload = some basis)
    (hval : isValidBasis d m basis = true) (fid : List Bool)
    (hseen : st.seenIds.any (· == fid) = false) :
    (((lhsRealFillTags P c.desc false fid (List.range m) st).map fun (hs, st1) =>
        let B := toBasis (q := P.G₀.order c.desc) d m basis
        let sigs := List.ofFn fun j : Fin m =>
          P.G₀.encode c.desc (α • (∑ i : Fin d, B j i • gs i + hs.getD j.val 0))
        let st2 := { st1 with
          signedTable := (fid, basis) :: st1.signedTable
          seenIds := lhsInsertSeen fid st1.seenIds }
        (encLHSWordBasisSig ⟨fid, sigs⟩, st2)).bind fun (a, st') =>
        (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
      (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
        (PMF.uniformOfFintype (Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc))).map fun μs =>
          lhsSimRevStep tagDim P c (false, payload) simSt 0 0 fid
            (List.ofFn fun j => (μs j).val) := by
  have : Fact (P.G₀.order c.desc).Prime := ⟨P.G₀.prime_order c.desc⟩
  have hfidNot : fid ∉ st.seenIds := fun hf => by
    have : st.seenIds.any (· == fid) = true := List.any_eq_true.mpr ⟨fid, hf, beq_self_eq_true _⟩
    simp [this] at hseen
  have hfresh : ∀ j ∈ List.range m, lhsLookupRealHash st.hashTable fid j = none :=
    fun j _ => lhsLookupRealHash_eq_none_of_not_mem hinv.1 hfidNot j
  rw [lhsRealFillTags_fresh_eq P c.desc false fid (List.range m) st List.nodup_range hfresh]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, lhsRealRelate]
  have hLHS := lhsSign_relate_lhs P d m c α β gs st hinv hc basis fid hfidNot
  simp_rw [hLHS]
  rw [← pmf_map_fin_cast (α := ZMod (P.G₀.order c.desc)) List.length_range.symm, PMF.bind_map]
  let rowSums : Fin m → ZMod (P.G₀.order c.desc) := fun j =>
    lhsDlog P c.desc (∑ i : Fin d, toBasis (q := P.G₀.order c.desc) d m basis j i • gs i)
  have hcastBack : ∀ {a b : ℕ} (h1 : a = b) (h2 : b = a) (i : Fin a),
      (i.cast h1).cast h2 = i := fun _ _ _ => rfl
  simp only [Function.comp_def, hcastBack]
  rw [pmf_bind_map_comm]
  refine congrArg (PMF.bind (lhsRealHTToSim P c.desc β st.hashTable)) (funext fun rest => ?_)
  refine (pmf_map_fin_uniform_shift hcSpec.hm rowSums _ _ fun yVec => ?_).symm
  have hSim := lhsSimSignEntries_eq_real P d m tagDim c α β gs hcSpec fid basis hval yVec
  dsimp only at hSim
  have hμCast : (List.ofFn fun j : Fin (tagDim c.secParam) =>
      (rowSums (j.cast hcSpec.hm) + yVec (j.cast hcSpec.hm)).val) =
      List.ofFn fun j : Fin m => (rowSums j + yVec j).val := by
    apply List.ext_getElem (by simp [hcSpec.hm])
    intro k hk _
    simp
  rw [hμCast]
  simp only [lhsSimRevStep, hc, Bool.false_eq_true, ↓reduceIte, hdec, Option.elim,
    hcSpec.hgensLen, hcSpec.hm, hval, hseen]
  dsimp only [rowSums]
  rw [hSim]

private theorem lhsNoColl_simRev_sign_noop (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (d m : ℕ) (c : LHSSimCaller P)
    (α β : ZMod (P.G₀.order c.desc)) (gs : Fin d → P.G₀.Carrier c.desc)
    (st : LHSRealState P c.desc) (payload : List Bool) (hc : st.collided = false)
    (hconst : ∀ rest (fid : List Bool)
        (μs : Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc)),
      lhsSimRevStep tagDim P c (false, payload)
        { hashTable := rest
          signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
          seenIds := st.seenIds
          collided := false } 0 0 fid (List.ofFn fun j => (μs j).val) =
      ([], ({
        hashTable := rest
        signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
        seenIds := st.seenIds
        collided := false } : LHSSimState))) :
    (lhsRealRelate P c.desc d m gs α β st).map ([], ·) =
      (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
        (lhsSampleId (idLen c.secParam)).bind fun fid =>
          (PMF.uniformOfFintype (Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc))).map
            fun μs => lhsSimRevStep tagDim P c (false, payload) simSt 0 0 fid
              (List.ofFn fun j => (μs j).val) := by
  simp only [hc, lhsRealRelate, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind (lhsRealHTToSim P c.desc β st.hashTable)) (funext fun rest => ?_)
  simp_rw [hconst rest, pmf_map_const, pmf_bind_const]; rfl

private theorem lhsNoColl_simRev_sign (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs)
    (st : LHSRealState P c.desc) (hinv : lhsRealInv P c.desc d m st)
    (hc : st.collided = false) (payload : List Bool) :
    ((lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α (false, payload) st).bind
        fun (a, st') => (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
      (lhsRealRelate P c.desc d m gs α β st).bind
        (lhsSimRevExactOracle tagDim idLen P c (false, payload)) := by
  change _ = (lhsRealRelate P c.desc d m gs α β st).bind fun simSt =>
    lhsSimRevExactOracle tagDim idLen P c (false, payload) simSt
  simp_rw [lhsSimRevExactOracle_sign]
  dsimp only [lhsNoCollOracle]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  cases hdec : lhsSignReqDecoder.decode payload with
  | none =>
    simp only [PMF.pure_bind]
    exact lhsNoColl_simRev_sign_noop tagDim idLen P d m c α β gs st payload hc
      fun rest _ _ => by simp [lhsSimRevStep, hdec]
  | some basis =>
    dsimp only
    by_cases hval : isValidBasis d m basis = true
    · simp only [hval, ↓reduceIte, PMF.bind_bind]
      rw [PMF.bind_comm (lhsRealRelate P c.desc d m gs α β st) (lhsSampleId (idLen c.secParam))]
      refine congrArg (PMF.bind (lhsSampleId (idLen c.secParam))) (funext fun fid => ?_)
      by_cases hseen : st.seenIds.any (· == fid) = true
      · simp only [hc, hseen, ↓reduceIte, PMF.pure_bind, lhsRealRelate, PMF.bind_map, PMF.map_comp,
          Function.comp_def]
        refine congrArg (PMF.bind (lhsRealHTToSim P c.desc β st.hashTable)) (funext fun rest => ?_)
        have hconst : ∀ (μs : Fin (tagDim c.secParam) → ZMod (P.G₀.order c.desc)),
            lhsSimRevStep tagDim P c (false, payload)
              { hashTable := rest
                signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α
                  st.hashTable)
                seenIds := st.seenIds
                collided := false } 0 0 fid (List.ofFn fun j => (μs j).val) =
            ([], ({
              hashTable := rest
              signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α
                st.hashTable)
              seenIds := st.seenIds
              collided := true } : LHSSimState)) := by
          intro μs; simp [lhsSimRevStep, hdec, hcSpec.hgensLen, hcSpec.hm, hval, hseen]
        simp_rw [hconst, pmf_map_const]; rfl
      · have hsf : st.seenIds.any (· == fid) = false := Bool.eq_false_iff.mpr hseen
        simp only [hsf, Bool.false_eq_true, ↓reduceIte]
        exact lhsSign_relate_ok tagDim P d m c α β gs hcSpec st hinv hc payload basis hdec hval
          fid hsf
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
      exact lhsNoColl_simRev_sign_noop tagDim idLen P d m c α β gs st payload hc
        fun rest _ _ => by simp [lhsSimRevStep, hdec, hcSpec.hgensLen, hcSpec.hm, hval]

private theorem lhsNoColl_simRev_step (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (d m : ℕ) (c : LHSSimCaller P) (α β : ZMod (P.G₀.order c.desc))
    (gs : Fin d → P.G₀.Carrier c.desc) (hcSpec : LHSCallerSpec P d m tagDim c α β gs) :
    ∀ req st, lhsRealInv P c.desc d m st →
      ((lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α req st).bind fun (a, st') =>
          (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
        (lhsRealRelate P c.desc d m gs α β st).bind
          (lhsSimRevExactOracle tagDim idLen P c req) := by
  intro req st hinv
  rcases hc : st.collided with _ | _
  · rcases req with ⟨_ | _, payload⟩
    · exact lhsNoColl_simRev_sign tagDim idLen P d m c α β gs hcSpec st hinv hc payload
    · exact lhsNoColl_simRev_hash tagDim idLen P d m c α β gs hcSpec st hinv hc payload
  · simp only [lhsNoCollOracle, hc, ↓reduceIte, PMF.pure_bind, lhsRealRelate, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (lhsRealHTToSim P c.desc β st.hashTable)) (funext fun rest => ?_)
    have hconst : ∀ r : ℕ × ℕ × List Bool × List ℕ, lhsSimRevStep tagDim P c req
        ({ hashTable := rest
           signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α
             st.hashTable)
           seenIds := st.seenIds
           collided := true } : LHSSimState) r.1 r.2.1 r.2.2.1 r.2.2.2 =
        ([], ({
          hashTable := rest
          signedTable := st.signedTable.map (lhsRealSignedEntryOf P c.desc d m gs α st.hashTable)
          seenIds := st.seenIds
          collided := true } : LHSSimState)) := by
      intro r; simp [lhsSimRevStep]
    dsimp only [lhsSimRevExactOracle]
    simp_rw [hconst, pmf_map_const]
    rfl

private theorem runWith_lhsNoColl_simRev (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (d m : ℕ) (c : LHSSimCaller P)
    (α β : ZMod (P.G₀.order c.desc)) (gs : Fin d → P.G₀.Carrier c.desc)
    (hcSpec : LHSCallerSpec P d m tagDim c α β gs) (prog : WordOracleComp Bool LHSWordForgery) :
    (ProbOracleComp.runWith (lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α)
        prog (lhsRealInit P c.desc)).bind (fun (a, st') =>
          (lhsRealRelate P c.desc d m gs α β st').map (a, ·)) =
      ProbOracleComp.runWith (lhsSimRevExactOracle tagDim idLen P c) prog ⟨[], [], [], false⟩ := by
  have h := ProbOracleComp.runWith_simulation_of_invariant
    (lhsNoCollOracle P c.desc d m (idLen c.secParam) gs α)
    (lhsSimRevExactOracle tagDim idLen P c)
    (lhsRealRelate P c.desc d m gs α β)
    (lhsRealInv P c.desc d m)
    (lhsNoCollOracle_preserves_inv P c.desc d m (idLen c.secParam) gs α)
    (lhsNoColl_simRev_step tagDim idLen P d m c α β gs hcSpec)
    prog (lhsRealInit P c.desc)
    ⟨⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  have hinit : lhsRealRelate P c.desc d m gs α β (lhsRealInit P c.desc) =
      PMF.pure (⟨[], [], [], false⟩ : LHSSimState) := by
    simp [lhsRealRelate, lhsRealInit, lhsRealHTToSim, PMF.pure_map]
  rw [hinit, PMF.pure_bind] at h
  exact h

/-! ### Hop 3 extraction and co-CDH reduction bound -/

private theorem dotMod_foldl_cast {q : ℕ} (hq : q ≠ 0) (pairs : List (ℕ × ℕ)) (acc : ℕ) :
    ((pairs.foldl (fun a p => modOrder q (a + p.1 * p.2)) acc : ℕ) : ZMod q) =
      (acc : ZMod q) + (pairs.map fun p => (p.1 : ZMod q) * (p.2 : ZMod q)).sum := by
  induction pairs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    simp only [modOrder, hq, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    ring

private theorem dotMod_cast_eq_sum {q k : ℕ} (hq : q ≠ 0) (xs ys : List ℕ)
    (hx : xs.length = k) (hy : ys.length = k) :
    ((dotMod q xs ys : ℕ) : ZMod q) =
      ∑ i : Fin k, (xs.getD i.val 0 : ZMod q) * (ys.getD i.val 0 : ZMod q) := by
  rw [dotMod, dotMod_foldl_cast hq, Nat.cast_zero, zero_add]
  have hlen : (xs.zip ys).length = k := by simp [hx, hy]
  have hlist : (xs.zip ys).map (fun p => (p.1 : ZMod q) * (p.2 : ZMod q)) =
      List.ofFn fun i : Fin k => (xs.getD i.val 0 : ZMod q) * (ys.getD i.val 0 : ZMod q) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi1 : i < xs.length := hx ▸ (by simpa [hlen] using hi)
    have hi2 : i < ys.length := hy ▸ (by simpa [hlen] using hi)
    simp [List.getD_eq_getElem?_getD, hi1, hi2]
  rw [hlist, List.sum_ofFn]

private theorem length_wordVecLinComb_of_dims (q d : ℕ) (coeffs : List ℕ)
    (vecs : List (List ℕ)) (hvecs : ∀ v ∈ vecs, v.length = d) :
    (wordVecLinComb q d coeffs vecs).length = d := by
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ p ∈ pairs, p.2.length = d) → acc.length = d →
      (pairs.foldl (wordVecStep q) acc).length = d := by
    intro pairs
    induction pairs with
    | nil => intro acc _ h; exact h
    | cons hd tl ih =>
      intro acc hp ha
      refine ih _ (fun p mp => hp p (List.mem_cons_of_mem _ mp)) ?_
      simp [wordVecStep, ha, hp hd List.mem_cons_self]
  exact hgen (coeffs.zip vecs) (List.replicate d 0)
    (fun p hp => hvecs p.2 (List.of_mem_zip hp).2) (by simp)

private theorem vecSubMod_getD_cast {q i : ℕ} (hq : q ≠ 0) {ws sub : List ℕ}
    (hw : i < ws.length) (hs : i < sub.length) :
    ((vecSubMod q ws sub).getD i 0 : ZMod q) =
      (ws.getD i 0 : ZMod q) - (sub.getD i 0 : ZMod q) := by
  have hlen : i < (vecSubMod q ws sub).length := by simp [vecSubMod, hw, hs]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hs]
  simp only [Option.getD_some, vecSubMod, List.getElem_map, List.getElem_zip, hq, ↓reduceIte,
    ZMod.natCast_mod]
  have hle : sub[i] % q ≤ ws[i] + q :=
    (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le.trans (Nat.le_add_left q _)
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]

private theorem modInv_smul_cancel {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] {A : ℕ} (hA : (A : ZMod q) ≠ 0) (x : G) :
    (BinaryGcd.modInv A q : ZMod q) • ((A : ZMod q) • x) = x := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hndvd : ¬ q ∣ A := fun hd => hA ((ZMod.natCast_eq_zero_iff A q).mpr hd)
  have hcop : Nat.Coprime A q := ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hndvd).symm
  rw [BinaryGcd.modInv_eq_zmod_inv_val hq hcop, ZMod.natCast_zmod_val, smul_smul,
    inv_mul_cancel₀ hA, one_smul]

private def lhsResolveTagObs (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (hm : List Bool → ℕ → Option LHSHashWordEntry) (fid : List Bool) (j : ℕ)
    (cs es : List ℕ) : ℕ × ℕ × List Bool :=
  match hm fid j with
  | none =>
    let cv := modOrder (P.G₀.order c.desc) (cs.getD j 0)
    let cg := modOrder (P.G₀.order c.desc) (es.getD j 0)
    (cv, cg, lhsHashWordOfExps P c.desc c.v₀Word cv cg)
  | some e => (e.coeffV, e.coeffG, e.elemWord)

private def lhsExtractFromObs (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (forgery : LHSWordForgery) (obs : LHSSimObsState)
    (cs es : List ℕ) : List Bool :=
  let m := tagDim c.secParam
  let resolved := (List.range m).map fun j =>
    lhsResolveTagObs P c obs.hashMap forgery.id j cs es
  let hWords := resolved.map (·.2.2)
  if !(lhsVerifySim P c hWords forgery) || obs.collided then
    P.G₀.encode c.desc 0
  else
    let signedHits := obs.signedTable.filter fun e => decide (e.fid = forgery.id)
    let raw :=
      if signedHits.isEmpty then lhsExtractType1 P c resolved forgery
      else lhsExtractType2 P c (signedHits.headD ⟨[], [], []⟩) forgery
    elem₀OrZero P c.desc raw

private theorem lhsResolveTag_eq_obs (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (ht : List LHSHashWordEntry) (fid : List Bool) (j : ℕ) (cs es : List ℕ) :
    lhsResolveTag P c ht fid j cs es =
      lhsResolveTagObs P c (fun f k => (lhsLookupSimHash ht f k).head?) fid j cs es := by
  dsimp only [lhsResolveTag, lhsResolveTagObs]
  cases lhsLookupSimHash ht fid j <;> rfl

private theorem lhsExtractFromSim_eq_obs (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (c : LHSSimCaller P) (out : LHSWordForgery × LHSSimState) (cs es : List ℕ) :
    lhsExtractFromSim P tagDim c out cs es =
      lhsExtractFromObs P tagDim c out.1 (lhsSimToObs out.2) cs es := by
  dsimp only [lhsExtractFromSim, lhsExtractFromObs, lhsSimToObs]
  have hres : ((List.range (tagDim c.secParam)).map fun j =>
      lhsResolveTag P c out.2.hashTable out.1.id j cs es) =
      (List.range (tagDim c.secParam)).map fun j =>
        lhsResolveTagObs P c (fun f k => (lhsLookupSimHash out.2.hashTable f k).head?)
          out.1.id j cs es :=
    List.map_congr_left fun j _ => lhsResolveTag_eq_obs P c out.2.hashTable out.1.id j cs es
  rw [hres]

private noncomputable def lhsExactCaller (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d : ℕ)
    (α β : ZMod (P.G₀.order desc)) (aVec bVec : Fin d → ZMod (P.G₀.order desc)) :
    LHSSimCaller P :=
  let aList := List.ofFn fun i : Fin d => (aVec i).val
  let bList := List.ofFn fun i : Fin d => (bVec i).val
  let v₀ := β • P.G₀.generator desc
  let gensEnc := List.ofFn fun i : Fin d =>
    P.G₀.encode desc (aVec i • v₀ + bVec i • P.G₀.generator desc)
  ⟨n, desc, P.G₀.encode desc (α • P.G₀.generator desc),
    P.G₁.encode desc (α • P.G₁.generator desc),
    P.G₀.encode desc v₀, aList, bList, gensEnc⟩

private theorem lhsExactCaller_gensEnc_sub (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d : ℕ) (α β : ZMod (P.G₀.order desc))
    (aVec ys : Fin d → ZMod (P.G₀.order desc)) :
    (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).gensEnc =
      List.ofFn fun i : Fin d => P.G₀.encode desc (ys i • P.G₀.generator desc) := by
  dsimp only [lhsExactCaller]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_ofFn, smul_smul, ← add_smul, add_sub_cancel]

private theorem lhsExactCaller_spec (P : DecodablePairingGroupFamily) (n : ℕ)
    (desc : P.G₀.Desc) (d m : ℕ) (tagDim : ℕ → ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (aVec ys : Fin d → ZMod (P.G₀.order desc)) :
    LHSCallerSpec P d m tagDim
      (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β)
      α β (fun i => ys i • P.G₀.generator desc) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hge := lhsExactCaller_gensEnc_sub P n desc d α β aVec ys
  refine ⟨hm, rfl, rfl, rfl, by simp [lhsExactCaller], by simp [lhsExactCaller], ?_, ?_, ?_⟩
  · simp [hge]
  · intro i
    rw [hge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_ofFn]; rfl
  · intro i
    have ha : (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).aList.getD i.val 0 =
        (aVec i).val := by simp [lhsExactCaller, List.getD_eq_getElem?_getD]
    have hb : (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).bList.getD i.val 0 =
        (ys i - aVec i * β).val := by simp [lhsExactCaller, List.getD_eq_getElem?_getD]
    change ys i • P.G₀.generator desc =
      ((lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).aList.getD i.val 0 :
          ZMod (P.G₀.order desc)) • (β • P.G₀.generator desc) +
        ((lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).bList.getD i.val 0 :
          ZMod (P.G₀.order desc)) • P.G₀.generator desc
    rw [ha, hb, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, smul_smul, ← add_smul,
      add_sub_cancel]

private theorem lhsSimRevExactOracle_caller_indep (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (n : ℕ) (desc : P.G₀.Desc) (d : ℕ)
    (α β : ZMod (P.G₀.order desc)) (aVec ys : Fin d → ZMod (P.G₀.order desc)) :
    lhsSimRevExactOracle tagDim idLen P
        (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β) =
      lhsSimRevExactOracle tagDim idLen P (lhsExactCaller P n desc d α β 0 ys) := by
  have hge1 := lhsExactCaller_gensEnc_sub P n desc d α β aVec ys
  have hge2 : (lhsExactCaller P n desc d α β 0 ys).gensEnc =
      List.ofFn fun i : Fin d => P.G₀.encode desc (ys i • P.G₀.generator desc) := by
    dsimp only [lhsExactCaller]
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  have hgens : (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).gensEnc =
      (lhsExactCaller P n desc d α β 0 ys).gensEnc := hge1.trans hge2.symm
  have hgen : ∀ (a1 b1 a2 b2 : List ℕ) (g1 g2 : List (List Bool)), g1 = g2 →
      lhsSimRevExactOracle tagDim idLen P
        ⟨n, desc, P.G₀.encode desc (α • P.G₀.generator desc),
          P.G₁.encode desc (α • P.G₁.generator desc),
          P.G₀.encode desc (β • P.G₀.generator desc), a1, b1, g1⟩ =
      lhsSimRevExactOracle tagDim idLen P
        ⟨n, desc, P.G₀.encode desc (α • P.G₀.generator desc),
          P.G₁.encode desc (α • P.G₁.generator desc),
          P.G₀.encode desc (β • P.G₀.generator desc), a2, b2, g2⟩ := by
    rintro a1 b1 a2 b2 g _ rfl
    funext req st
    rfl
  exact hgen _ _ _ _ _ _ hgens

private noncomputable def lhsCoCDHExactDesc (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game :=
  let d := dataDim n
  let m := tagDim n
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
      (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
        (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun bVec =>
          let c := lhsExactCaller P n desc d α β aVec bVec
          let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
          (ProbOracleComp.runWith (lhsSimExactOracle tagDim idLen P c)
            (adversary n pkWord) ⟨[], [], [], false⟩).bind fun out =>
              (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun cs =>
                (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun es =>
                  decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
                    (List.ofFn fun j => (cs j).val)
                    (List.ofFn fun j => (es j).val))).getD 0 =
                    (α * β) • P.G₀.generator desc)

private noncomputable def lhsCoCDHReindexed (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game :=
  let d := dataDim n
  let m := tagDim n
  let g₀ := P.G₀.generator desc
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
      (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun ys =>
        let gs := fun i => ys i • g₀
        let pk := lhsUniformPK P desc d gs α
        (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n) gs α)
          (adversary n (encLHSWordPublicKey P.G₀ pk)) (lhsRealInit P desc)).bind
          fun (fg, stR) =>
            (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
              (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
                (lhsRealRelate P desc d m gs α β stR).bind fun simSt =>
                  (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun cs =>
                    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
                    let es := fun j => yMiss j - cs j * β
                    decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c (fg, simSt)
                      (List.ofFn fun j => (cs j).val)
                      (List.ofFn fun j => (es j).val))).getD 0 = (α * β) • g₀)

private theorem lhsCoCDHExactDesc_eq_rev (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc =
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
          (PMF.uniformOfFintype (Fin (dataDim n) → ZMod (P.G₀.order desc))).bind fun aVec =>
            (PMF.uniformOfFintype (Fin (dataDim n) → ZMod (P.G₀.order desc))).bind fun bVec =>
              let c := lhsExactCaller P n desc (dataDim n) α β aVec bVec
              let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
              (ProbOracleComp.runWith (lhsSimRevExactOracle tagDim idLen P c)
                (adversary n pkWord) ⟨[], [], [], false⟩).bind fun out =>
                  (PMF.uniformOfFintype (Fin (tagDim n) → ZMod (P.G₀.order desc))).bind fun cs =>
                    (PMF.uniformOfFintype (Fin (tagDim n) → ZMod (P.G₀.order desc))).map fun es =>
                      decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
                        (List.ofFn fun j => (cs j).val)
                        (List.ofFn fun j => (es j).val))).getD 0 =
                        (α * β) • P.G₀.generator desc) := by
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β =>
    congrArg (PMF.bind _) (funext fun aVec => congrArg (PMF.bind _) (funext fun bVec => ?_))))
  dsimp only
  let c := lhsExactCaller P n desc (dataDim n) α β aVec bVec
  let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
  let g : LHSWordForgery × LHSSimObsState → Game := fun x =>
    (PMF.uniformOfFintype (Fin (tagDim n) → ZMod (P.G₀.order desc))).bind fun cs =>
      (PMF.uniformOfFintype (Fin (tagDim n) → ZMod (P.G₀.order desc))).map fun es =>
        decide ((P.decode₀ desc (lhsExtractFromObs P tagDim c x.1 x.2
          (List.ofFn fun j => (cs j).val) (List.ofFn fun j => (es j).val))).getD 0 =
          (α * β) • P.G₀.generator desc)
  have hmid := congrArg (fun ν => PMF.bind ν g)
    (runWith_lhsSimRevExact_obs_eq tagDim idLen P c (adversary n pkWord)).symm
  simpa only [PMF.bind_map, Function.comp_def, g, lhsExtractFromSim_eq_obs] using hmid

private noncomputable def lhsCoCDHExtractLeaf (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n d m : ℕ) (desc : P.G₀.Desc) (α β : ZMod (P.G₀.order desc))
    (ys aVec : Fin d → ZMod (P.G₀.order desc)) (out : LHSWordForgery × LHSSimState)
    (yMiss : Fin m → ZMod (P.G₀.order desc)) : Game :=
  (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun cs =>
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let es := fun j => yMiss j - cs j * β
    decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
      (List.ofFn fun j => (cs j).val) (List.ofFn fun j => (es j).val))).getD 0 =
      (α * β) • P.G₀.generator desc)

private theorem lhsCoCDHReindexed_eq_leaf (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    lhsCoCDHReindexed P dataDim tagDim idLen adversary n desc =
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
          (PMF.uniformOfFintype (Fin (dataDim n) → ZMod (P.G₀.order desc))).bind fun ys =>
            let d := dataDim n
            let m := tagDim n
            let gs := fun i => ys i • P.G₀.generator desc
            (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n) gs α)
              (adversary n (encLHSWordPublicKey P.G₀ (lhsUniformPK P desc d gs α)))
              (lhsRealInit P desc)).bind fun (fg, stR) =>
                (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
                  (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
                    (lhsRealRelate P desc d m gs α β stR).bind fun simSt =>
                      lhsCoCDHExtractLeaf P tagDim n d m desc α β ys aVec (fg, simSt) yMiss := by
  rfl

private theorem lhsCoCDHExactDesc_inner_reindexed (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n d m : ℕ)
    (desc : P.G₀.Desc) (α β : ZMod (P.G₀.order desc))
    (aVec : Fin d → ZMod (P.G₀.order desc)) :
    ((PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun bVec =>
      let c := lhsExactCaller P n desc d α β aVec bVec
      let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
      (ProbOracleComp.runWith (lhsSimRevExactOracle tagDim idLen P c)
        (adversary n pkWord) ⟨[], [], [], false⟩).bind fun out =>
          (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun cs =>
            (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun es =>
              decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
                (List.ofFn fun j => (cs j).val) (List.ofFn fun j => (es j).val))).getD 0 =
                (α * β) • P.G₀.generator desc)) =
    (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun ys =>
      (ProbOracleComp.runWith (lhsSimRevExactOracle tagDim idLen P
          (lhsExactCaller P n desc d α β 0 ys))
        (adversary n (encLHSWordPublicKey P.G₀
          (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
        ⟨[], [], [], false⟩).bind fun out =>
          (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
            lhsCoCDHExtractLeaf P tagDim n d m desc α β ys aVec out yMiss := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  conv_lhs =>
    rw [(pmf_map_equiv_uniform (Equiv.addLeft (fun i => -(aVec i * β)))).symm, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ys => ?_)
  have hsub : Equiv.addLeft (fun i => -(aVec i * β)) ys = fun i => ys i - aVec i * β := by
    ext i; change -(aVec i * β) + ys i = ys i - aVec i * β; ring
  dsimp only [Function.comp_def]
  rw [hsub]
  have hge := lhsExactCaller_gensEnc_sub P n desc d α β aVec ys
  have hpk : (⟨desc, (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).gensEnc,
      (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).u₁Word⟩ :
        LHSWordPublicKey P.G₀) =
      lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α := by
    dsimp only [lhsUniformPK, lhsExactCaller]
    rw [← hge]
    rfl
  rw [hpk, lhsSimRevExactOracle_caller_indep]
  refine congrArg (PMF.bind _) (funext fun out => ?_)
  conv_lhs =>
    arg 2; ext cs
    rw [(pmf_map_equiv_uniform (Equiv.addLeft (fun j => -(cs j * β)))).symm, PMF.map_comp,
      ← PMF.bind_pure_comp]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun yMiss => ?_)
  dsimp only [lhsCoCDHExtractLeaf]
  rw [← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun cs => congrArg PMF.pure ?_)
  have hsub2 : Equiv.addLeft (fun j => -(cs j * β)) yMiss = fun j => yMiss j - cs j * β := by
    ext j; change -(cs j * β) + yMiss j = yMiss j - cs j * β; ring
  dsimp only [Function.comp_def]
  rw [hsub2]

private theorem lhsCoCDHExactDesc_step_rel (P : DecodablePairingGroupFamily)
    (tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n d m : ℕ) (hm : tagDim n = m)
    (desc : P.G₀.Desc) (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (f : (Fin d → ZMod (P.G₀.order desc)) →
      LHSWordForgery × LHSSimState → (Fin m → ZMod (P.G₀.order desc)) → Game) :
    ((PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
      (ProbOracleComp.runWith (lhsSimRevExactOracle tagDim idLen P
          (lhsExactCaller P n desc d α β 0 ys))
        (adversary n (encLHSWordPublicKey P.G₀
          (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
        ⟨[], [], [], false⟩).bind fun out =>
          (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
            f aVec out yMiss) =
    (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n)
        (fun i => ys i • P.G₀.generator desc) α)
      (adversary n (encLHSWordPublicKey P.G₀
        (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
      (lhsRealInit P desc)).bind fun (fg, stR) =>
        (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).bind fun yMiss =>
          (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
            (lhsRealRelate P desc d m (fun i => ys i • P.G₀.generator desc) α β stR).bind
              fun simSt => f aVec (fg, simSt) yMiss := by
  have hsimp : (fun i : Fin d => ys i - (0 : Fin d → ZMod (P.G₀.order desc)) i * β) = ys := by
    ext i; simp
  have hspec : LHSCallerSpec P d m tagDim (lhsExactCaller P n desc d α β 0 ys) α β
      (fun i => ys i • P.G₀.generator desc) :=
    (congrArg (fun g => LHSCallerSpec P d m tagDim (lhsExactCaller P n desc d α β 0 g) α β
        (fun i => ys i • P.G₀.generator desc)) hsimp).mp
      (lhsExactCaller_spec P n desc d m tagDim hm α β 0 ys)
  have hrel0 := runWith_lhsNoColl_simRev tagDim idLen P d m
    (lhsExactCaller P n desc d α β 0 ys) α β (fun i => ys i • P.G₀.generator desc) hspec
    (adversary n (encLHSWordPublicKey P.G₀
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
  have hrel :
      (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n)
          (fun i => ys i • P.G₀.generator desc) α)
        (adversary n (encLHSWordPublicKey P.G₀
          (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
        (lhsRealInit P desc)).bind (fun x => (lhsRealRelate P desc d m
          (fun i => ys i • P.G₀.generator desc) α β x.2).map fun s => (x.1, s)) =
      ProbOracleComp.runWith (lhsSimRevExactOracle tagDim idLen P
          (lhsExactCaller P n desc d α β 0 ys))
        (adversary n (encLHSWordPublicKey P.G₀
          (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
        ⟨[], [], [], false⟩ :=
    hrel0
  rw [PMF.bind_comm, ← hrel, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨fg, stR⟩ => ?_)
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [PMF.bind_comm]
  conv_lhs => arg 2; ext aVec; rw [PMF.bind_comm]
  rw [PMF.bind_comm]

private theorem lhsCoCDHExactDesc_eq_reindexed (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc =
      lhsCoCDHReindexed P dataDim tagDim idLen adversary n desc := by
  rw [lhsCoCDHExactDesc_eq_rev, lhsCoCDHReindexed_eq_leaf]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β => ?_))
  have h1 := congrArg (PMF.bind
      (PMF.uniformOfFintype (Fin (dataDim n) → ZMod (P.G₀.order desc))))
    (funext fun aVec =>
      lhsCoCDHExactDesc_inner_reindexed P tagDim idLen adversary n (dataDim n) (tagDim n)
        desc α β aVec)
  rw [h1, PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun ys => ?_)
  exact lhsCoCDHExactDesc_step_rel P tagDim idLen adversary n (dataDim n) (tagDim n) rfl desc α β
    ys fun aVec out yMiss =>
      lhsCoCDHExtractLeaf P tagDim n (dataDim n) (tagDim n) desc α β ys aVec out yMiss

private noncomputable def lhsFillTagsMap (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (m : ℕ) (ht : List (LHSRealHashEntry P desc)) (fid : List Bool) (js : List ℕ)
    (yVec : Fin m → ZMod (P.G₀.order desc)) : List Bool → Fin m → P.G₀.Carrier desc :=
  fun fid' j' =>
    match lhsLookupRealHash ht fid' j'.val with
    | some e => e.elem
    | none => if fid' = fid ∧ j'.val ∈ js then yVec j' • P.G₀.generator desc else 0

private theorem lhsFillTagsMap_cons_update (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (fid : List Bool) (m j : ℕ) (hj : j < m) (js : List ℕ)
    (st : LHSRealState P desc) (hlu : lhsLookupRealHash st.hashTable fid j = none)
    (y : ZMod (P.G₀.order desc)) (yVec : Fin m → ZMod (P.G₀.order desc)) :
    lhsFillTagsMap P desc m
        (⟨fid, j, y • P.G₀.generator desc, true⟩ :: st.hashTable) fid js yVec =
      lhsFillTagsMap P desc m st.hashTable fid (j :: js) (Function.update yVec ⟨j, hj⟩ y) := by
  ext fid' j'
  dsimp only [lhsFillTagsMap, lhsLookupRealHash] at hlu ⊢
  rw [List.find?_cons]
  by_cases hp : fid' = fid ∧ j'.val = j
  · rcases hp with ⟨rfl, hj'⟩
    have hjeq : j' = ⟨j, hj⟩ := Fin.ext hj'
    subst hjeq
    simp [hlu]
  · have hb : (fid == fid' && j == j'.val) = false := by
      rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      by_cases h1 : fid' = fid
      · right; exact fun h2 => hp ⟨h1, h2.symm⟩
      · left; exact fun h1' => h1 h1'.symm
    simp only [hb]
    cases hlu' : st.hashTable.find? fun e => e.fid == fid' && e.idx == j'.val with
    | some e => rfl
    | none =>
      by_cases hf : fid' = fid
      · simp only [hf, List.mem_cons, true_and]
        have hne' : j'.val ≠ j := fun hje => hp ⟨hf, hje⟩
        simp [hne', Function.update_of_ne (fun h : j' = ⟨j, hj⟩ => hne' (congrArg Fin.val h))]
      · simp [hf]

private theorem lhsRealFillTags_map_tagMap (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (fid : List Bool) (m : ℕ) :
    ∀ (js : List ℕ) (st : LHSRealState P desc),
      js.Nodup → (∀ j ∈ js, j < m) → lhsRealHashInv P desc m st →
      (lhsRealFillTags P desc true fid js st).map
          (fun p => lhsRealTagMap m p.2.hashTable) =
        (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map
          (lhsFillTagsMap P desc m st.hashTable fid js)
  | [], st, _, _, _ => by
    simp only [lhsRealFillTags, PMF.pure_map]
    have hconst : lhsFillTagsMap P desc m st.hashTable fid [] =
        fun _ => lhsRealTagMap m st.hashTable := by
      ext yVec fid' j'; simp [lhsFillTagsMap, lhsRealTagMap]
    rw [hconst, pmf_map_const]
  | j :: js, st, hnd, hbnd, hinv => by
    have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
    have hj : j < m := hbnd j List.mem_cons_self
    have hnd' : j ∉ js ∧ js.Nodup := List.nodup_cons.mp hnd
    have hbnd' : ∀ j' ∈ js, j' < m := fun j' hj' => hbnd j' (List.mem_cons_of_mem _ hj')
    dsimp only [lhsRealFillTags, lhsRealHashStep]
    cases hlu : lhsLookupRealHash st.hashTable fid j with
    | some e =>
      simp only [PMF.pure_bind, PMF.map_comp, Function.comp_def]
      rw [lhsRealFillTags_map_tagMap P desc fid m js st hnd'.2 hbnd' hinv]
      refine congrArg (fun f => PMF.map f _) (funext fun yVec => ?_)
      ext fid' j'
      dsimp only [lhsFillTagsMap]
      cases hlu' : lhsLookupRealHash st.hashTable fid' j'.val with
      | some e' => rfl
      | none =>
        have hne : ¬(fid' = fid ∧ j'.val = j) := by
          rintro ⟨rfl, hje⟩
          rw [hje, hlu] at hlu'; cases hlu'
        have hiff : (fid' = fid ∧ j'.val ∈ js) ↔ (fid' = fid ∧ j'.val ∈ j :: js) := by
          simp only [List.mem_cons]; exact ⟨fun h => ⟨h.1, Or.inr h.2⟩,
            fun h => ⟨h.1, h.2.resolve_left fun hje => hne ⟨h.1, hje⟩⟩⟩
        simp only [hiff]
    | none =>
      rw [PMF.bind_map]
      have hstep : ∀ y : ZMod (P.G₀.order desc),
          let st1 : LHSRealState P desc := { st with
            hashTable := ⟨fid, j, y • P.G₀.generator desc, true⟩ :: st.hashTable
            seenIds := lhsInsertSeen fid st.seenIds }
          ((lhsRealFillTags P desc true fid js st1).map fun x =>
            lhsRealTagMap m x.2.hashTable) =
          (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun yVec =>
            lhsFillTagsMap P desc m st.hashTable fid (j :: js)
              (Function.update yVec ⟨j, hj⟩ y) := by
        intro y st1
        obtain ⟨hinv1, _⟩ := lhsRealHashStep_preserves_hashInv P desc true fid j m hj st hinv
          (show (y • P.G₀.generator desc, st1) ∈ (lhsRealHashStep P desc true fid j st).support by
            dsimp only [lhsRealHashStep]; rw [hlu]; simp [st1])
        rw [lhsRealFillTags_map_tagMap P desc fid m js st1 hnd'.2 hbnd' hinv1]
        exact congrArg (fun f => PMF.map f _) (funext fun yVec =>
          lhsFillTagsMap_cons_update P desc fid m j hj js st hlu y yVec)
      have hbind := congrArg (PMF.bind (PMF.uniformOfFintype (ZMod (P.G₀.order desc))))
        (funext hstep)
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hbind ⊢
      rw [hbind]; simp only [← PMF.bind_pure_comp, Function.comp_def]; rw [PMF.bind_comm]
      have hupd := PMF.iid_bind_update (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) ⟨j, hj⟩
      rw [PMF.iid_uniformOfFintype] at hupd
      simpa only [PMF.bind_bind, PMF.pure_bind] using congrArg (fun ν => ν.bind fun v =>
        PMF.pure (lhsFillTagsMap P desc m st.hashTable fid (j :: js) v)) hupd

private theorem lhsCleanBody_eq_fillTags (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m idLen : ℕ) (adversary : LHSAdversary) (n : ℕ) (α : ZMod (P.G₀.order desc))
    (ys : Fin d → ZMod (P.G₀.order desc)) :
    lhsCleanBody P desc d m idLen adversary n α ys =
      let gs := fun i => ys i • P.G₀.generator desc
      let pk := lhsUniformPK P desc d gs α
      (ProbOracleComp.runWith (lhsNoCollOracle P desc d m idLen gs α)
        (adversary n (encLHSWordPublicKey P.G₀ pk)) (lhsRealInit P desc)).bind
        fun (fg, stR) =>
          (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun yMiss =>
            !stR.collided &&
              lhsIsForgery P desc d m pk
                (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss)
                stR.signedTable fg := by
  refine pmf_bind_congr_support _ fun (fg, stR) hsupp => ?_
  have hinit : lhsRealInv P desc d m (lhsRealInit P desc) :=
    ⟨⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  have hinv := ProbOracleComp.runWith_invariant (lhsNoCollOracle P desc d m idLen _ α)
    (lhsRealInv P desc d m) (lhsNoCollOracle_preserves_inv P desc d m idLen _ α)
    (adversary n _) (lhsRealInit P desc) hinit fg stR hsupp
  rcases hc : stR.collided with _ | _
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      lhsRealEvalForgery]
    let pk := lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α
    have hsig : ∀ p ∈ (lhsRealFillTags P desc true fg.id (List.range m) stR).support,
        p.2.signedTable = stR.signedTable := fun p hp =>
      (lhsRealFillTags_preserves_hashInv P desc true fg.id m (List.range m) stR hinv.1
        (fun j hj => by simpa using hj) hp).2.1
    rw [pmf_map_congr_support _ fun p hp => by rw [hsig p hp]]
    have htm := lhsRealFillTags_map_tagMap P desc fg.id m (List.range m) stR List.nodup_range
      (fun j hj => by simpa using hj) hinv.1
    calc (lhsRealFillTags P desc true fg.id (List.range m) stR).map
          (fun p => lhsIsForgery P desc d m pk (lhsRealTagMap m p.2.hashTable) stR.signedTable fg)
        = ((lhsRealFillTags P desc true fg.id (List.range m) stR).map
            (fun p => lhsRealTagMap m p.2.hashTable)).map
            (fun H => lhsIsForgery P desc d m pk H stR.signedTable fg) := by
          rw [PMF.map_comp]; rfl
      _ = _ := by rw [htm, PMF.map_comp]; rfl
  · simp [hc, pmf_map_const]

private theorem lhsRealHTToSim_isolate_head (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) (fid : List Bool) (j : ℕ) (hd : LHSRealHashEntry P desc)
    (tl : List (LHSRealHashEntry P desc)) (_hfid : hd.fid = fid) (_hidx : hd.idx = j)
    (hnot : (fid, j) ∉ tl.map fun x => (x.fid, x.idx))
    {rest : List LHSHashWordEntry} (hrest : rest ∈ (lhsRealHTToSim P desc β tl).support)
    (cv : ZMod (P.G₀.order desc)) :
    lhsLookupSimHash (⟨fid, j, cv.val, (lhsDlog P desc hd.elem - cv * β).val,
        P.G₀.encode desc hd.elem⟩ :: rest) fid j =
      [⟨fid, j, cv.val, (lhsDlog P desc hd.elem - cv * β).val, P.G₀.encode desc hd.elem⟩] ∧
    ∀ fid' j', ¬(fid' = fid ∧ j' = j) →
      lhsLookupSimHash (⟨fid, j, cv.val, (lhsDlog P desc hd.elem - cv * β).val,
          P.G₀.encode desc hd.elem⟩ :: rest) fid' j' =
        lhsLookupSimHash (⟨fid, j, (0 : ℕ), (lhsDlog P desc hd.elem - 0 * β).val,
          P.G₀.encode desc hd.elem⟩ :: rest) fid' j' := by
  have htlNone : lhsLookupSimHash rest fid j = [] := by
    have hspec := lhsRealHTToSim_spec P desc β tl hrest
    rw [lhsLookupSimHash, List.filter_eq_nil_iff]
    intro w hw hmatch
    have hw' : (w.fid, w.idx, w.elemWord) ∈
        tl.map (fun x => (x.fid, x.idx, P.G₀.encode desc x.elem)) :=
      hspec ▸ List.mem_map_of_mem hw
    rcases List.mem_map.mp hw' with ⟨x, hx, heqx⟩
    simp only [Prod.mk.injEq] at heqx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    exact hnot (List.mem_map.mpr ⟨x, hx, by simp [heqx.1, heqx.2.1, hmatch.1, hmatch.2]⟩)
  refine ⟨by
    dsimp only [lhsLookupSimHash] at htlNone ⊢
    rw [List.filter_cons]
    simp [htlNone], ?_⟩
  intro fid' j' hne
  dsimp only [lhsLookupSimHash]
  rw [List.filter_cons, List.filter_cons]
  have hb : (decide (fid = fid') && decide (j = j')) = false := by
    rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
    by_cases h1 : fid' = fid
    · right; exact fun h2 => hne ⟨h1, h2.symm⟩
    · left; exact fun h1' => h1 h1'.symm
  simp [hb]

private theorem lhsRealHTToSim_isolate (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) (fid : List Bool) (j : ℕ) :
    ∀ (ht : List (LHSRealHashEntry P desc)) (e : LHSRealHashEntry P desc),
      e ∈ ht → e.fid = fid → e.idx = j → e.fromHash = true →
      (ht.map fun x => (x.fid, x.idx)).Nodup →
      ∃ restPMF : PMF (ZMod (P.G₀.order desc) → List LHSHashWordEntry),
        (lhsRealHTToSim P desc β ht =
          restPMF.bind fun mk => (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map mk)
        ∧ ∀ mk ∈ restPMF.support, ∀ cv : ZMod (P.G₀.order desc),
            lhsLookupSimHash (mk cv) fid j =
              [⟨fid, j, cv.val, (lhsDlog P desc e.elem - cv * β).val,
                P.G₀.encode desc e.elem⟩]
            ∧ ∀ fid' j', ¬(fid' = fid ∧ j' = j) →
                lhsLookupSimHash (mk cv) fid' j' = lhsLookupSimHash (mk 0) fid' j'
  | [], e, he, _, _, _, _ => absurd he List.not_mem_nil
  | hd :: tl, e, he, hfid, hidx, hfh, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · refine ⟨(lhsRealHTToSim P desc β tl).map (fun rest cv =>
          ⟨fid, j, cv.val, (lhsDlog P desc e.elem - cv * β).val,
            P.G₀.encode desc e.elem⟩ :: rest), ?_, ?_⟩
      · simp only [lhsRealHTToSim, hfh, ↓reduceIte, hfid, hidx, Function.comp_def,
          ← PMF.bind_pure_comp]
        rw [PMF.bind_comm]
        simp only [PMF.bind_bind, PMF.pure_bind]
      · intro mk hmk cv
        simp only [PMF.support_map, Set.mem_image] at hmk
        rcases hmk with ⟨rest, hrest, rfl⟩
        dsimp only
        simpa only [ZMod.val_zero] using lhsRealHTToSim_isolate_head P desc β fid j e tl hfid hidx
          (hfid ▸ hidx ▸ hnd'.1) hrest cv
    · obtain ⟨restPMF, hpmf, hspec⟩ :=
        lhsRealHTToSim_isolate P desc β fid j tl e hmem hfid hidx hfh hnd'.2
      have hhdNe : ¬(hd.fid = fid ∧ hd.idx = j) := fun ⟨h1, h2⟩ =>
        hnd'.1 (List.mem_map.mpr ⟨e, hmem, by simp [h1, h2, hfid, hidx]⟩)
      have hbNe : (decide (hd.fid = fid) && decide (hd.idx = j)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases h1 : hd.fid = fid
        · right; exact fun h2 => hhdNe ⟨h1, h2⟩
        · left; exact h1
      by_cases hhdFH : hd.fromHash = true
      · refine ⟨(PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun cvHd =>
            restPMF.map fun mk cv =>
              ⟨hd.fid, hd.idx, cvHd.val, (lhsDlog P desc hd.elem - cvHd * β).val,
                P.G₀.encode desc hd.elem⟩ :: mk cv, ?_, ?_⟩
        · simp only [lhsRealHTToSim, hhdFH, ↓reduceIte, hpmf, PMF.bind_bind, PMF.map_bind,
            PMF.bind_map, Function.comp_def, PMF.map_comp]
        · intro mk hmk cv
          simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hmk
          rcases hmk with ⟨cvHd, _, mk0, hmk0, rfl⟩
          obtain ⟨h1, h2⟩ := hspec mk0 hmk0 cv
          refine ⟨by dsimp only [lhsLookupSimHash]; rw [List.filter_cons, hbNe]; exact h1,
            fun fid' j' hne => ?_⟩
          dsimp only [lhsLookupSimHash] at h2 ⊢
          rw [List.filter_cons, List.filter_cons, h2 fid' j' hne]
      · refine ⟨restPMF.map fun mk cv =>
            ⟨hd.fid, hd.idx, 0, 0, P.G₀.encode desc hd.elem⟩ :: mk cv, ?_, ?_⟩
        · simp only [lhsRealHTToSim, hhdFH, Bool.false_eq_true, ↓reduceIte, hpmf, PMF.map_bind,
            PMF.bind_map, PMF.map_comp, Function.comp_def]
        · intro mk hmk cv
          simp only [PMF.support_map, Set.mem_image] at hmk
          rcases hmk with ⟨mk0, hmk0, rfl⟩
          obtain ⟨h1, h2⟩ := hspec mk0 hmk0 cv
          refine ⟨by dsimp only [lhsLookupSimHash]; rw [List.filter_cons, hbNe]; exact h1,
            fun fid' j' hne => ?_⟩
          dsimp only [lhsLookupSimHash] at h2 ⊢
          rw [List.filter_cons, List.filter_cons, h2 fid' j' hne]

private theorem lhsRealSignedEntryOf_sigs (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (α : ZMod (P.G₀.order desc)) (ht : List (LHSRealHashEntry P desc))
    (p : List Bool × List (List ℕ)) (hp : ∀ j < m, ∃ e ∈ ht, e.fid = p.1 ∧ e.idx = j)
    (H : List Bool → Fin m → P.G₀.Carrier desc)
    (hH : ∀ j : Fin m, ∀ e, lhsLookupRealHash ht p.1 j.val = some e → e.elem = H p.1 j)
    (j : Fin m) :
    ((lhsRealSignedEntryOf P desc d m gs α ht p).sigs.getD j.val []) =
      P.G₀.encode desc
        (α • (∑ i : Fin d, toBasis (q := P.G₀.order desc) d m p.2 j i • gs i + H p.1 j)) := by
  dsimp only [lhsRealSignedEntryOf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_ofFn]
  cases hlu : lhsLookupRealHash ht p.1 j.val with
  | some e => dsimp only; rw [hH j e hlu]
  | none =>
    exfalso
    obtain ⟨e, he, h1, h2⟩ := hp j.val j.isLt
    have hf := List.find?_eq_none.mp hlu e he
    simp [h1, h2] at hf

private theorem lhsRealHTToSim_entry_spec (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) :
    ∀ (ht : List (LHSRealHashEntry P desc)) {simHT : List LHSHashWordEntry},
      simHT ∈ (lhsRealHTToSim P desc β ht).support →
      ∀ eS ∈ simHT, eS.coeffV < P.G₀.order desc ∧ eS.coeffG < P.G₀.order desc ∧
        ∃ eR ∈ ht, eR.fid = eS.fid ∧ eR.idx = eS.idx ∧
          eS.elemWord = P.G₀.encode desc eR.elem ∧
          (eR.fromHash = true →
            ((eS.coeffV : ZMod (P.G₀.order desc)) * β +
              (eS.coeffG : ZMod (P.G₀.order desc))) • P.G₀.generator desc = eR.elem)
  | [], _, h => by
    simp only [lhsRealHTToSim, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h; intro _ he; exact absurd he List.not_mem_nil
  | hd :: tl, simHT, h => by
    have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
    dsimp only [lhsRealHTToSim] at h
    split_ifs at h with hfh
    · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
      rcases h with ⟨cv, _, rest, hr, rfl⟩
      intro eS heS
      rcases List.mem_cons.mp heS with rfl | heS'
      · refine ⟨ZMod.val_lt _, ZMod.val_lt _, hd, List.mem_cons_self, rfl, rfl, rfl, fun _ => ?_⟩
        simp only [ZMod.natCast_zmod_val]
        rw [add_sub_cancel, lhsDlog_spec]
      · obtain ⟨hc1, hc2, eR, hm, hf, hi, hw, hsm⟩ :=
          lhsRealHTToSim_entry_spec P desc β tl hr eS heS'
        exact ⟨hc1, hc2, eR, List.mem_cons_of_mem _ hm, hf, hi, hw, hsm⟩
    · simp only [PMF.support_map, Set.mem_image] at h
      rcases h with ⟨rest, hr, rfl⟩
      intro eS heS
      rcases List.mem_cons.mp heS with rfl | heS'
      · refine ⟨hq, hq, hd, List.mem_cons_self, rfl, rfl, rfl, fun ht => by simp [ht] at hfh⟩
      · obtain ⟨hc1, hc2, eR, hm, hf, hi, hw, hsm⟩ :=
          lhsRealHTToSim_entry_spec P desc β tl hr eS heS'
        exact ⟨hc1, hc2, eR, List.mem_cons_of_mem _ hm, hf, hi, hw, hsm⟩

private theorem lhsExtract_resolved_hWords (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (fid : List Bool) (cs yMiss : Fin m → ZMod (P.G₀.order desc)) (j : Fin m) :
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let H := lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss
    let resolved := (List.range m).map fun j =>
      lhsResolveTag P c simHT fid j
        (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)
    (resolved.getD j.val (0, 0, [])).2.2 = P.G₀.encode desc (H fid j) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  have hspec := lhsRealHTToSim_spec P desc β stR.hashTable hsim
  intro c H resolved
  have hjm : j.val < resolved.length := by simp [resolved]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some]
  simp only [resolved, List.getElem_map, List.getElem_range, lhsResolveTag]
  obtain ⟨h1, h2⟩ := lhsLookupSimHash_htToSim P desc fid j.val hspec
  cases hluR : lhsLookupRealHash stR.hashTable fid j.val with
  | none =>
    have his : (lhsLookupSimHash simHT fid j.val).isEmpty = true := by rw [h1, hluR]; rfl
    simp only [his, ↓reduceIte, modOrder, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : j.val < (List.ofFn fun k : Fin m => (cs k).val).length),
      List.getElem?_eq_getElem (by simp :
        j.val < (List.ofFn fun k : Fin m => (yMiss k - cs k * β).val).length),
      Option.getD_some, List.getElem_ofFn, show c.desc = desc from rfl, hq.ne',
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
    rw [lhsHashWordOfExps_caller P desc
      (show c.v₀Word = P.G₀.encode desc (β • P.G₀.generator desc) from rfl)]
    simp [H, lhsFillTagsMap, hluR]
  | some eR =>
    have hne : (lhsLookupSimHash simHT fid j.val).isEmpty = false := by rw [h1, hluR]; rfl
    have heqW := h2 eR hluR
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, ← heqW, H, lhsFillTagsMap, hluR]

private theorem lhsExtract_resolved_exps (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (fid : List Bool) (cs yMiss : Fin m → ZMod (P.G₀.order desc))
    (hFH : ∀ e ∈ stR.hashTable, e.fid = fid → e.fromHash = true) (j : Fin m) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let H := lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss
    let resolved := (List.range m).map fun j =>
      lhsResolveTag P c simHT fid j
        (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)
    let r := resolved.getD j.val (0, 0, [])
    ((r.1 : ZMod q) * β + (r.2.1 : ZMod q)) • P.G₀.generator desc = H fid j ∧ r.1 < q := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  have hspec := lhsRealHTToSim_spec P desc β stR.hashTable hsim
  intro q c H resolved r
  have hjm : j.val < resolved.length := by simp [resolved]
  dsimp only [r]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some]
  simp only [resolved, List.getElem_map, List.getElem_range, lhsResolveTag]
  obtain ⟨h1, h2⟩ := lhsLookupSimHash_htToSim P desc fid j.val hspec
  cases hluR : lhsLookupRealHash stR.hashTable fid j.val with
  | none =>
    have his : (lhsLookupSimHash simHT fid j.val).isEmpty = true := by rw [h1, hluR]; rfl
    simp only [his, ↓reduceIte, modOrder, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp : j.val < (List.ofFn fun k : Fin m => (cs k).val).length),
      List.getElem?_eq_getElem (by simp :
        j.val < (List.ofFn fun k : Fin m => (yMiss k - cs k * β).val).length),
      Option.getD_some, List.getElem_ofFn, show c.desc = desc from rfl, hq.ne',
      Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val, add_sub_cancel]
    exact ⟨by simp [H, lhsFillTagsMap, hluR], ZMod.val_lt _⟩
  | some eR =>
    have hne : (lhsLookupSimHash simHT fid j.val).isEmpty = false := by rw [h1, hluR]; rfl
    have heqW := h2 eR hluR
    let eS := (lhsLookupSimHash simHT fid j.val).headD ⟨[], 0, 0, 0, []⟩
    have heS_in : eS ∈ lhsLookupSimHash simHT fid j.val := by
      cases hlt : lhsLookupSimHash simHT fid j.val with
      | nil => rw [hlt] at hne; cases hne
      | cons hd tl => simp [eS, hlt]
    obtain ⟨hcv, _, eR₀, heR₀, hfid₀, _, hw₀, hsm⟩ :=
      lhsRealHTToSim_entry_spec P desc β stR.hashTable hsim eS (List.mem_filter.mp heS_in).1
    have hsfid : eS.fid = fid := by
      have h1' := (List.mem_filter.mp heS_in).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'; exact h1'.1
    have helem : eR₀.elem = eR.elem := P.G₀.encode_injective desc (hw₀.symm.trans heqW)
    have hsm' := hsm (hFH eR₀ heR₀ (hfid₀.trans hsfid))
    simp only [hne, Bool.false_eq_true, ↓reduceIte, H, lhsFillTagsMap, hluR]
    exact ⟨helem ▸ hsm', hcv⟩

private theorem lhsExtract_resolved_spec (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (fid : List Bool) (cs yMiss : Fin m → ZMod (P.G₀.order desc)) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let H := lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss
    let resolved := (List.range m).map fun j =>
      lhsResolveTag P c simHT fid j
        (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)
    resolved.length = m ∧
      (∀ j : Fin m, (resolved.getD j.val (0, 0, [])).2.2 = P.G₀.encode desc (H fid j)) ∧
      ((∀ e ∈ stR.hashTable, e.fid = fid → e.fromHash = true) →
        ∀ j : Fin m,
          let r := resolved.getD j.val (0, 0, [])
          ((r.1 : ZMod q) * β + (r.2.1 : ZMod q)) • P.G₀.generator desc = H fid j ∧
          r.1 < q) :=
  ⟨by simp, lhsExtract_resolved_hWords P n desc d m α β ys aVec stR hsim fid cs yMiss,
    lhsExtract_resolved_exps P n desc d m α β ys aVec stR hsim fid cs yMiss⟩

private theorem lhsVerifySim_of_lhsVerifyPred (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (α β : ZMod (P.G₀.order desc))
    (ys aVec : Fin d → ZMod (P.G₀.order desc)) (H : List Bool → Fin m → P.G₀.Carrier desc)
    (fid : List Bool) (hWords : List (List Bool)) (hhLen : hWords.length = m)
    (hh : ∀ j : Fin m, hWords.getD j.val [] = P.G₀.encode desc (H fid j))
    (fg : LHSWordForgery) (hfid : fg.id = fid) :
    lhsVerifySim P (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β) hWords fg =
      lhsVerifyPred P desc d m
        (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α) H fg := by
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
  have hge := lhsExactCaller_gensEnc_sub P n desc d α β aVec ys
  have hglen : c.gensEnc.length = d := by rw [hge]; simp
  have hdecG : decode₀Fin P desc c.gensEnc d = gs := by
    ext i; dsimp only [decode₀Fin, c]
    rw [hge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_ofFn, P.decode₀_encode, Option.getD_some]
  have hcDesc : (lhsExactCaller P n desc d α β aVec
      fun i => ys i - aVec i * β).desc = desc := rfl
  dsimp only [lhsVerifySim, lhsVerifyPred, lhsUniformPK]
  rw [← hge, hglen, beq_self_eq_true, Bool.true_and, hhLen]
  by_cases hval : (c.gensEnc.all fun w => P.isElem₀ (desc, w)) &&
      fg.vec.isValid d m && P.isElem₀ (desc, fg.signature) = true
  · have hval' := hval
    simp only [Bool.and_eq_true, LHSTaggedWord.isValid, beq_iff_eq] at hval'
    have hD := wordLinearComb₀_row_eq P d c gs hglen (fun i => by
      dsimp only [c]; rw [hge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
        Option.getD_some, List.getElem_ofFn]; rfl) hval'.1.2.1
    have hD' : wordLinearComb₀ P desc fg.vec.data c.gensEnc =
        P.G₀.encode desc
          (∑ i : Fin d, (fg.vec.data.getD i.val 0 : ZMod (P.G₀.order desc)) • gs i) :=
      hD
    have hC : wordLinearComb₀ P desc fg.vec.coeff hWords =
        P.G₀.encode desc (∑ j : Fin m, (fg.vec.coeff.getD j.val 0 : ZMod (P.G₀.order desc)) •
          H fg.id j) := by
      rw [wordLinearComb₀_eq P desc fg.vec.coeff hWords hval'.1.2.2 hhLen]
      exact congrArg (P.G₀.encode desc) (Finset.sum_congr rfl fun j _ => by
        rw [hh j, hfid, P.decode₀_encode, Option.getD_some])
    have hH : P.G₀.add (desc, wordLinearComb₀ P desc fg.vec.data c.gensEnc,
        wordLinearComb₀ P desc fg.vec.coeff hWords) =
        P.G₀.encode desc (hashVec (lhsParams P desc gs H) fg.id
          (fg.vec.toTaggedVec (P.G₀.order desc) d m)) := by rw [hD', hC, P.G₀.add_encode]; rfl
    have hcu : c.u₁Word = P.G₁.encode desc (α • P.G₁.generator desc) := rfl
    have hgen1 : P.G₁.encode
        (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).desc
        (P.G₁.generator
          (lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β).desc) =
        P.G₁.encode desc (P.G₁.generator desc) := rfl
    simp only [hcDesc] at hval ⊢
    rw [show (((c.gensEnc.all fun w => P.isElem₀ (desc, w)) && fg.vec.isValid d m) &&
        P.isElem₀ (desc, fg.signature)) = true from hval]
    simp only [Bool.true_and]
    rw [hH, hdecG, hcu, hgen1]
  · have hf : ((c.gensEnc.all fun w => P.isElem₀ (desc, w)) &&
        fg.vec.isValid d m && P.isElem₀ (desc, fg.signature)) = false := Bool.eq_false_iff.mpr hval
    simp only [hcDesc]
    rw [show (((c.gensEnc.all fun w => P.isElem₀ (desc, w)) && fg.vec.isValid d m) &&
        P.isElem₀ (desc, fg.signature)) = false from hf, Bool.false_and, Bool.false_and]

private theorem lhsExtractType1_dot_cast (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (hval : fg.vec.isValid d m = true)
    (resolved : List (ℕ × ℕ × List Bool)) (hrLen : resolved.length = m) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let tv := fg.vec.toTaggedVec q d m
    ((modOrder q (dotMod q fg.vec.data c.aList +
        dotMod q fg.vec.coeff (resolved.map (·.1))) : ℕ) : ZMod q) =
      ∑ i : Fin d, tv.data i * aVec i +
        ∑ j : Fin m, tv.coeff j * ((resolved.getD j.val (0, 0, [])).1 : ZMod q) ∧
    ((modOrder q (dotMod q fg.vec.data c.bList +
        dotMod q fg.vec.coeff (resolved.map (·.2.1))) : ℕ) : ZMod q) =
      ∑ i : Fin d, tv.data i * (ys i - aVec i * β) +
        ∑ j : Fin m, tv.coeff j * ((resolved.getD j.val (0, 0, [])).2.1 : ZMod q) := by
  have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  let q := P.G₀.order desc
  have hval' : fg.vec.data.length = d ∧ fg.vec.coeff.length = m := by
    simpa [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq] using hval
  let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
  have haL : c.aList.length = d := by simp [c, lhsExactCaller]
  have hbL : c.bList.length = d := by simp [c, lhsExactCaller]
  have hrGet : ∀ j : Fin m,
      ((resolved.map (·.1)).getD j.val 0 = (resolved.getD j.val (0, 0, [])).1) ∧
      ((resolved.map (·.2.1)).getD j.val 0 = (resolved.getD j.val (0, 0, [])).2.1) := by
    intro j
    have hjm : j.val < resolved.length := hrLen.symm ▸ j.isLt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hjm), List.getElem?_eq_getElem hjm,
      List.getElem?_eq_getElem (by simpa using hjm)]
    simp [List.getElem_map]
  have hcA : ((dotMod q fg.vec.data c.aList : ℕ) : ZMod q) =
      ∑ i : Fin d, (fg.vec.toTaggedVec q d m).data i * aVec i := by
    rw [dotMod_cast_eq_sum (k := d) hq.ne' _ _ hval'.1 haL]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [LHSTaggedWord.toTaggedVec, c, lhsExactCaller, List.getD_eq_getElem?_getD, i.isLt]
  have hcB : ((dotMod q fg.vec.data c.bList : ℕ) : ZMod q) =
      ∑ i : Fin d, (fg.vec.toTaggedVec q d m).data i * (ys i - aVec i * β) := by
    rw [dotMod_cast_eq_sum (k := d) hq.ne' _ _ hval'.1 hbL]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [LHSTaggedWord.toTaggedVec, c, lhsExactCaller, List.getD_eq_getElem?_getD, i.isLt]
  have hrV : ((dotMod q fg.vec.coeff (resolved.map (·.1)) : ℕ) : ZMod q) =
      ∑ j : Fin m, (fg.vec.toTaggedVec q d m).coeff j *
        ((resolved.getD j.val (0, 0, [])).1 : ZMod q) := by
    rw [dotMod_cast_eq_sum (k := m) hq.ne' _ _ hval'.2 (by simp [hrLen])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (hrGet j).1]; rfl
  have hrG : ((dotMod q fg.vec.coeff (resolved.map (·.2.1)) : ℕ) : ZMod q) =
      ∑ j : Fin m, (fg.vec.toTaggedVec q d m).coeff j *
        ((resolved.getD j.val (0, 0, [])).2.1 : ZMod q) := by
    rw [dotMod_cast_eq_sum (k := m) hq.ne' _ _ hval'.2 (by simp [hrLen])]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (hrGet j).2]; rfl
  refine ⟨?_, ?_⟩
  · dsimp only [modOrder]; rw [ite_eq_right hq.ne', ZMod.natCast_mod, Nat.cast_add, hcA, hrV]
  · dsimp only [modOrder]; rw [ite_eq_right hq.ne', ZMod.natCast_mod, Nat.cast_add, hcB, hrG]

private theorem lhsExtract_sim_verify (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (yMiss cs : Fin m → ZMod (P.G₀.order desc))
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true) :
    let gs := fun i : Fin d => ys i • P.G₀.generator desc
    let H := lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let resolved := (List.range m).map fun j =>
      lhsResolveTag P c simHT fg.id j
        (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)
    lhsVerifySim P c (resolved.map lhsResolvedHWord) fg = true ∧
      ∃ σ, fg.vec.isValid d m = true ∧ P.decode₀ desc fg.signature = some σ ∧
        Verify (lhsParams P desc gs H) (α • P.G₁.generator desc) fg.id
          (fg.vec.toTaggedVec (P.G₀.order desc) d m) σ := by
  intro gs H c resolved
  obtain ⟨hrLen, hWords, _⟩ :=
    lhsExtract_resolved_spec P n desc d m α β ys aVec stR hsim fg.id cs yMiss
  have hWords' : ∀ j : Fin m,
      ((resolved.map lhsResolvedHWord).getD j.val []) = P.G₀.encode desc (H fg.id j) := fun j => by
    have hjm : j.val < resolved.length := hrLen.symm ▸ j.isLt
    have hw := hWords j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some] at hw
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hjm),
      Option.getD_some, List.getElem_map]
    exact hw
  have hvpTrue : lhsVerifyPred P desc d m (lhsUniformPK P desc d gs α) H fg = true := by
    have hforg' := hforg; simp only [lhsIsForgery, Bool.and_eq_true] at hforg'; exact hforg'.1.1
  have hvis : lhsVerifySim P c (resolved.map lhsResolvedHWord) fg = true :=
    (lhsVerifySim_of_lhsVerifyPred P n desc d m α β ys aVec H fg.id
      (resolved.map lhsResolvedHWord) (by rw [List.length_map, hrLen]) hWords' fg rfl).trans hvpTrue
  obtain ⟨hval, σ, hdecσ, hVer⟩ :=
    (lhsVerifyPred_eq_true_iff P desc d m gs (α • P.G₁.generator desc) H fg).mp hvpTrue
  exact ⟨hvis, σ, hval, hdecσ, hVer⟩

private theorem lhsExtractType1_hashVec_eq (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (fid : List Bool) (yMiss cs : Fin m → ZMod (P.G₀.order desc))
    (hExps : ∀ j : Fin m,
      let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
      let resolved := (List.range m).map fun k =>
        lhsResolveTag P c simHT fid k
          (List.ofFn fun r => (cs r).val) (List.ofFn fun r => (yMiss r - cs r * β).val)
      let r := resolved.getD j.val (0, 0, [])
      ((r.1 : ZMod (P.G₀.order desc)) * β + (r.2.1 : ZMod (P.G₀.order desc))) •
          P.G₀.generator desc =
        lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss fid j) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let resolved := (List.range m).map fun k =>
      lhsResolveTag P c simHT fid k
        (List.ofFn fun r => (cs r).val) (List.ofFn fun r => (yMiss r - cs r * β).val)
    let tv := fg.vec.toTaggedVec q d m
    let A₁ : ZMod q := ∑ i : Fin d, tv.data i * aVec i +
      ∑ j : Fin m, tv.coeff j * ((resolved.getD j.val (0, 0, [])).1 : ZMod q)
    let B₁ : ZMod q := ∑ i : Fin d, tv.data i * (ys i - aVec i * β) +
      ∑ j : Fin m, tv.coeff j * ((resolved.getD j.val (0, 0, [])).2.1 : ZMod q)
    hashVec (lhsParams P desc (fun i => ys i • P.G₀.generator desc)
      (lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss)) fid tv =
      (A₁ * β + B₁) • P.G₀.generator desc := by
  intro q c resolved tv A₁ B₁
  have h1 : ∀ i : Fin d, tv.data i • (ys i • P.G₀.generator desc) =
      (β * (tv.data i * aVec i) + tv.data i * (ys i - aVec i * β)) • P.G₀.generator desc :=
    fun i => by simp only [smul_smul]; congr 1; ring
  have h2 : ∀ j : Fin m,
      tv.coeff j • lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss fid j =
      (β * (tv.coeff j * ((resolved.getD j.val (0, 0, [])).1 : ZMod q)) +
        tv.coeff j * ((resolved.getD j.val (0, 0, [])).2.1 : ZMod q)) •
        P.G₀.generator desc := fun j => by
    rw [← hExps j, smul_smul]; congr 1; ring
  simp only [lhsParams, hashVec]
  simp_rw [h1, h2, ← Finset.sum_smul, ← add_smul]
  congr 1; rw [mul_comm A₁ β]
  simp only [A₁, B₁, mul_add, Finset.mul_sum, Finset.sum_add_distrib]; ring

private theorem lhsExtractType1_ok (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (hc : stR.collided = false) (hinv : lhsRealInv P desc d m stR)
    (yMiss cs : Fin m → ZMod (P.G₀.order desc))
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let resolved := (List.range m).map fun j =>
      lhsResolveTag P c simHT fg.id j
        (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)
    let tv := fg.vec.toTaggedVec q d m
    let A₁ : ZMod q := ∑ i : Fin d, tv.data i * aVec i +
      ∑ j : Fin m, tv.coeff j * ((resolved.getD j.val (0, 0, [])).1 : ZMod q)
    A₁ ≠ 0 →
      (P.decode₀ desc (lhsExtractFromSim P tagDim c
        (fg, { hashTable := simHT
               signedTable := stR.signedTable.map
                 (lhsRealSignedEntryOf P desc d m (fun i => ys i • P.G₀.generator desc) α
                   stR.hashTable)
               seenIds := stR.seenIds
               collided := stR.collided })
        (List.ofFn fun k => (cs k).val)
        (List.ofFn fun k => (yMiss k - cs k * β).val))).getD 0 =
        (α * β) • P.G₀.generator desc := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  intro q c resolved tv A₁ hA₁
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let H := lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss
  have hFH : ∀ e ∈ stR.hashTable, e.fid = fg.id → e.fromHash = true := by
    intro e he hfid
    cases hfrom : e.fromHash with
    | true => rfl
    | false =>
      obtain ⟨p, hp, hpe⟩ := hinv.2.2.2 e he hfrom
      have hmem : p ∈ stR.signedTable.filter (fun p => decide (p.1 = fg.id)) :=
        List.mem_filter.mpr ⟨hp, decide_eq_true (hpe.trans hfid)⟩
      rw [List.isEmpty_iff.mp hnone] at hmem; cases hmem
  obtain ⟨hrLen, _, hExps⟩ :=
    lhsExtract_resolved_spec P n desc d m α β ys aVec stR hsim fg.id cs yMiss
  obtain ⟨hvis, σ, hval, hdecσ, hVer⟩ :=
    lhsExtract_sim_verify P n desc d m α β ys aVec fg stR hsim yMiss cs hforg
  have hσEq : σ = α • hashVec (lhsParams P desc gs H) fg.id tv :=
    (eq_sign_of_verify (leftNondegenerate_lhsParams P desc)).mp hVer
  obtain ⟨hACast, hBCast⟩ := lhsExtractType1_dot_cast P n desc d m α β ys aVec fg hval
    resolved hrLen
  let A := modOrder q (dotMod q fg.vec.data c.aList + dotMod q fg.vec.coeff (resolved.map (·.1)))
  let B := modOrder q (dotMod q fg.vec.data c.bList +
    dotMod q fg.vec.coeff (resolved.map lhsResolvedB))
  have hAne : A ≠ 0 := fun h0 =>
    hA₁ (by dsimp only [A] at h0; dsimp only [A₁]; rw [← hACast, h0, Nat.cast_zero])
  have hhv := lhsExtractType1_hashVec_eq P n desc d m α β ys aVec fg stR fg.id yMiss cs
    (fun j => (hExps hFH j).1)
  have hshEmpty : ((stR.signedTable.map (lhsRealSignedEntryOf P desc d m gs α
      stR.hashTable)).filter fun e => decide (e.fid = fg.id)).isEmpty = true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro e he hd; rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
    have hmem : p ∈ stR.signedTable.filter (fun p => decide (p.1 = fg.id)) :=
      List.mem_filter.mpr ⟨hp, hd⟩
    rw [List.isEmpty_iff.mp hnone] at hmem; cases hmem
  have hencσ : P.G₀.encode desc σ = fg.signature := (P.encode_eq_of_decode₀_eq_some hdecσ).symm
  dsimp only [lhsExtractFromSim, lhsExtractType1]
  simp only [show c.secParam = n from rfl, hm, hc, show c.desc = desc from rfl, Bool.or_false]
  rw [show lhsVerifySim P c (((List.range m).map fun j => lhsResolveTag P c simHT fg.id j
      (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)).map
      lhsResolvedHWord) fg = true from hvis]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show ((stR.signedTable.map (lhsRealSignedEntryOf P desc d m gs α stR.hashTable)).filter
      fun e => decide (e.fid = fg.id)).isEmpty = true from hshEmpty]
  simp only [↓reduceIte]
  rw [ite_eq_right (show modOrder q (dotMod q fg.vec.data c.aList +
      dotMod q fg.vec.coeff (resolved.map (·.1))) ≠ 0 from hAne)]
  rw [← hencσ, elem₀OrZero_encode, show c.u₀Word = P.G₀.encode desc (α • P.G₀.generator desc)
    from rfl, elem₀OrZero_encode, P.G₀.smul_encode, lhsNegWord₀_encode, P.G₀.add_encode,
    P.G₀.smul_encode, elem₀OrZero_encode, P.decode₀_encode, Option.getD_some]
  have hdiff : σ + -((B : ZMod q) • (α • P.G₀.generator desc)) =
      (A : ZMod q) • ((α * β) • P.G₀.generator desc) := by
    rw [hσEq, hhv, smul_smul, hACast, hBCast, smul_smul, ← neg_smul, ← add_smul, smul_smul]
    congr 1; ring
  rw [hdiff]
  exact modInv_smul_cancel (by rw [hACast]; exact hA₁) _

private theorem lhsExtractType2_sigs_diff (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (α : ZMod (P.G₀.order desc))
    (gs : Fin d → P.G₀.Carrier desc) (H : List Bool → Fin m → P.G₀.Carrier desc)
    (stR : LHSRealState P desc) (fg : LHSWordForgery) (hval : fg.vec.isValid d m = true)
    {σ : P.G₀.Carrier desc}
    (hVer : Verify (lhsParams P desc gs H) (α • P.G₁.generator desc) fg.id
      (fg.vec.toTaggedVec (P.G₀.order desc) d m) σ)
    (p : List Bool × List (List ℕ)) (hpinv : isValidBasis d m p.2 = true ∧ p.1 ∈ stR.seenIds ∧
      ∀ j < m, ∃ e ∈ stR.hashTable, e.fid = p.1 ∧ e.idx = j ∧ e.fromHash = false)
    (hpfid : p.1 = fg.id)
    (hH : ∀ j : Fin m, ∀ e, lhsLookupRealHash stR.hashTable p.1 j.val = some e → e.elem = H p.1 j) :
    let q := P.G₀.order desc
    let tv := fg.vec.toTaggedVec q d m
    let se := lhsRealSignedEntryOf P desc d m gs α stR.hashTable p
    let σComb := (P.decode₀ desc (wordLinearComb₀ P desc fg.vec.coeff se.sigs)).getD 0
    wordLinearComb₀ P desc fg.vec.coeff se.sigs = P.G₀.encode desc σComb ∧
    σ - σComb = α • ∑ i : Fin d,
      (tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) • gs i := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hval' : fg.vec.data.length = d ∧ fg.vec.coeff.length = m := by
    simpa [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq] using hval
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  let se := lhsRealSignedEntryOf P desc d m gs α stR.hashTable p
  let σComb := (P.decode₀ desc (wordLinearComb₀ P desc fg.vec.coeff se.sigs)).getD 0
  have hseLen : se.sigs.length = m := by simp [se, lhsRealSignedEntryOf]
  have hencσC : wordLinearComb₀ P desc fg.vec.coeff se.sigs = P.G₀.encode desc σComb := by
    rw [wordLinearComb₀_eq P desc fg.vec.coeff se.sigs hval'.2 hseLen]
    congr 1
    simp [σComb, wordLinearComb₀_eq P desc fg.vec.coeff se.sigs hval'.2 hseLen, P.decode₀_encode]
  have hsigs : ∀ j : Fin m,
      Verify (lhsParams P desc gs H) (α • P.G₁.generator desc) fg.id
        ⟨toBasis (q := q) d m p.2 j, Pi.single j 1⟩
        (α • (∑ i : Fin d, toBasis (q := q) d m p.2 j i • gs i + H fg.id j)) := by
    intro j
    have hsigEq : α • (∑ i : Fin d, toBasis (q := q) d m p.2 j i • gs i + H fg.id j) =
        sign (lhsParams P desc gs H) α fg.id ⟨toBasis (q := q) d m p.2 j, Pi.single j 1⟩ := by
      simp only [sign, lhsParams, hashVec]
      congr 2
      rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [hj'])
        (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    rw [hsigEq]
    exact verify_sign (lhsParams P desc gs H) α fg.id _
  have hpMem : ∀ j < m, ∃ e ∈ stR.hashTable, e.fid = p.1 ∧ e.idx = j := fun j hj =>
    let ⟨e, he, h1, h2, _⟩ := hpinv.2.2 j hj
    ⟨e, he, h1, h2⟩
  have hsigWord : ∀ j : Fin m, (P.decode₀ desc (se.sigs.getD j.val [])).getD 0 =
      α • (∑ i : Fin d, toBasis (q := q) d m p.2 j i • gs i + H fg.id j) := fun j => by
    rw [lhsRealSignedEntryOf_sigs P desc d m gs α stR.hashTable p hpMem H hH j,
      hpfid, P.decode₀_encode, Option.getD_some]
  have hσComb : σComb = combine tv.coeff
      (fun j => α • (∑ i : Fin d, toBasis (q := q) d m p.2 j i • gs i + H fg.id j)) := by
    simp only [σComb]
    rw [wordLinearComb₀_eq P desc fg.vec.coeff se.sigs hval'.2 hseLen, P.decode₀_encode,
      Option.getD_some]
    dsimp only [combine]
    exact Finset.sum_congr rfl fun j _ => by rw [hsigWord j]; rfl
  refine ⟨hencσC, ?_⟩
  change σ - σComb = _
  rw [hσComb]
  exact extract_tag_diff_of_forgery (leftNondegenerate_lhsParams P desc) hVer hsigs

private theorem lhsExtractType2_hits_head (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (α : ZMod (P.G₀.order desc))
    (gs : Fin d → P.G₀.Carrier desc) (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (hnd : (stR.signedTable.map Prod.fst).Nodup)
    (p : List Bool × List (List ℕ)) (hp : p ∈ stR.signedTable) (hpfid : p.1 = fg.id) :
    let simST := stR.signedTable.map (lhsRealSignedEntryOf P desc d m gs α stR.hashTable)
    let hits := simST.filter fun e => decide (e.fid = fg.id)
    hits.isEmpty = false ∧
      hits.headD ⟨[], [], []⟩ = lhsRealSignedEntryOf P desc d m gs α stR.hashTable p := by
  intro simST hits
  have hseMem : lhsRealSignedEntryOf P desc d m gs α stR.hashTable p ∈ hits :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [lhsRealSignedEntryOf, hpfid]⟩
  have hne : hits.isEmpty = false := by
    cases hh : hits with | nil => rw [hh] at hseMem; cases hseMem | cons => rfl
  refine ⟨hne, ?_⟩
  have hhd : hits.headD ⟨[], [], []⟩ ∈ hits :=
    headD_eq_head?_getD hits ⟨[], [], []⟩ ▸ by
      cases hh : hits with | nil => rw [hh] at hne; simp at hne | cons => simp
  rcases List.mem_filter.mp hhd with ⟨hm1, hf1⟩
  rcases List.mem_map.mp hm1 with ⟨p', hp', heq⟩
  have hpf1 : p'.1 = p.1 :=
    (show p'.1 = (hits.headD ⟨[], [], []⟩).fid from by rw [← heq]; rfl).trans
      ((decide_eq_true_eq.mp hf1).trans hpfid.symm)
  rw [List.nodup_iff_injective_getElem] at hnd
  rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
  rcases List.mem_iff_getElem.mp hp' with ⟨k', hk', rfl⟩
  have hkval : k' = k := congrArg Fin.val
    (hnd (a₁ := ⟨k', by simpa using hk'⟩) (a₂ := ⟨k, by simpa using hk⟩) (by simp [hpf1]))
  subst hkval; exact heq.symm

private theorem lhsExtractType2_dot_cast (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (hval : fg.vec.isValid d m = true)
    (p : List Bool × List (List ℕ)) (hbas : isValidBasis d m p.2 = true) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let tv := fg.vec.toTaggedVec q d m
    let Δs := vecSubMod q fg.vec.data (wordVecLinComb q d fg.vec.coeff p.2)
    ((dotMod q Δs c.aList : ℕ) : ZMod q) = ∑ i : Fin d,
      (tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) * aVec i ∧
    ((dotMod q Δs c.bList : ℕ) : ZMod q) = ∑ i : Fin d,
      (tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) *
        (ys i - aVec i * β) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  have hval' : fg.vec.data.length = d ∧ fg.vec.coeff.length = m := by
    simpa [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq] using hval
  have hbasValid : p.2.length = m ∧ ∀ row ∈ p.2, row.length = d := by
    simpa [isValidBasis, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using hbas
  intro q c tv Δs
  have hcombLen : (wordVecLinComb q d fg.vec.coeff p.2).length = d :=
    length_wordVecLinComb_of_dims q d fg.vec.coeff p.2 hbasValid.2
  have hΔCast : ∀ i : Fin d, ((Δs.getD i.val 0 : ℕ) : ZMod q) =
      tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i := fun i => by
    rw [vecSubMod_getD_cast hq.ne' (hval'.1.symm ▸ i.isLt) (hcombLen.symm ▸ i.isLt),
      wordVecLinComb_getD_cast hq.ne' fg.vec.coeff p.2 hval'.2 hbasValid.1 hbasValid.2 i.isLt]
    rfl
  constructor
  · rw [dotMod_cast_eq_sum (k := d) hq.ne' Δs c.aList (by simp [Δs, vecSubMod, hval'.1, hcombLen])
      (by simp [c, lhsExactCaller])]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hΔCast i]; simp [c, lhsExactCaller, List.getD_eq_getElem?_getD, i.isLt]
  · rw [dotMod_cast_eq_sum (k := d) hq.ne' Δs c.bList (by simp [Δs, vecSubMod, hval'.1, hcombLen])
      (by simp [c, lhsExactCaller])]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hΔCast i]; simp [c, lhsExactCaller, List.getD_eq_getElem?_getD, i.isLt]

private theorem lhsExtractType2_ok (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (hc : stR.collided = false) (hinv : lhsRealInv P desc d m stR)
    (yMiss cs : Fin m → ZMod (P.G₀.order desc))
    (p : List Bool × List (List ℕ)) (hp : p ∈ stR.signedTable) (hpfid : p.1 = fg.id)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let tv := fg.vec.toTaggedVec q d m
    let A₂ : ZMod q := ∑ i : Fin d,
      (tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) * aVec i
    A₂ ≠ 0 →
      (P.decode₀ desc (lhsExtractFromSim P tagDim c
        (fg, { hashTable := simHT
               signedTable := stR.signedTable.map
                 (lhsRealSignedEntryOf P desc d m (fun i => ys i • P.G₀.generator desc) α
                   stR.hashTable)
               seenIds := stR.seenIds
               collided := stR.collided })
        (List.ofFn fun k => (cs k).val)
        (List.ofFn fun k => (yMiss k - cs k * β).val))).getD 0 =
        (α * β) • P.G₀.generator desc := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  intro q c tv A₂ hA₂
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let H := lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss
  obtain ⟨hvis, σ, hval, hdecσ, hVer⟩ :=
    lhsExtract_sim_verify P n desc d m α β ys aVec fg stR hsim yMiss cs hforg
  have hglen : c.gensEnc.length = d := by rw [lhsExactCaller_gensEnc_sub]; simp
  obtain ⟨hne, huniq⟩ := lhsExtractType2_hits_head P desc d m α gs fg stR hinv.2.1 p hp hpfid
  have hseInv := hinv.2.2.1 p hp
  let Δs := vecSubMod q fg.vec.data (wordVecLinComb q d fg.vec.coeff p.2)
  obtain ⟨hencσC, hdiff⟩ := lhsExtractType2_sigs_diff P desc d m α gs H stR fg hval hVer p hseInv
    hpfid (fun j e hlu => by simp only [H, lhsFillTagsMap]; rw [← hpfid, hlu])
  obtain ⟨hACast, hBCast⟩ := lhsExtractType2_dot_cast P n desc d m α β ys aVec fg hval p hseInv.1
  have hAne : dotMod q Δs c.aList ≠ 0 := fun h0 =>
    hA₂ (by dsimp only [A₂]; rw [← hACast, h0, Nat.cast_zero])
  have hencσ : P.G₀.encode desc σ = fg.signature := (P.encode_eq_of_decode₀_eq_some hdecσ).symm
  dsimp only [lhsExtractFromSim, lhsExtractType2]
  simp only [show c.secParam = n from rfl, hm, hc, show c.desc = desc from rfl, hglen,
    Bool.or_false]
  rw [show lhsVerifySim P c (((List.range m).map fun j => lhsResolveTag P c simHT fg.id j
      (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)).map
      lhsResolvedHWord) fg = true from hvis]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [show ((stR.signedTable.map (lhsRealSignedEntryOf P desc d m gs α stR.hashTable)).filter
      fun e => decide (e.fid = fg.id)).isEmpty = false from hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show ((stR.signedTable.map (lhsRealSignedEntryOf P desc d m gs α stR.hashTable)).filter
      fun e => decide (e.fid = fg.id)).headD ⟨[], [], []⟩ =
      lhsRealSignedEntryOf P desc d m gs α stR.hashTable p from huniq]
  rw [show (lhsRealSignedEntryOf P desc d m gs α stR.hashTable p).basis = p.2 from rfl,
    ite_eq_right hAne, ← hencσ, elem₀OrZero_encode, hencσC, lhsNegWord₀_encode, P.G₀.add_encode,
    show c.u₀Word = P.G₀.encode desc (α • P.G₀.generator desc) from rfl, elem₀OrZero_encode,
    P.G₀.smul_encode, lhsNegWord₀_encode, P.G₀.add_encode, P.G₀.smul_encode, elem₀OrZero_encode,
    P.decode₀_encode, Option.getD_some]
  have hsum : σ + -((P.decode₀ desc (wordLinearComb₀ P desc fg.vec.coeff
      (lhsRealSignedEntryOf P desc d m gs α stR.hashTable p).sigs)).getD 0) +
      -((dotMod q Δs c.bList : ZMod q) • (α • P.G₀.generator desc)) =
      (dotMod q Δs c.aList : ZMod q) • ((α * β) • P.G₀.generator desc) := by
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, hdiff, hACast, hBCast]
    have hgs : ∀ i : Fin d,
        (tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) • gs i =
        ((tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) * aVec i * β +
         (tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) *
           (ys i - aVec i * β)) • P.G₀.generator desc := fun i => by
      simp only [gs, smul_smul]; congr 1; ring
    dsimp only [tv, q] at hgs
    simp_rw [hgs, ← Finset.sum_smul]
    rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1
    have hsum' : (∑ i : Fin d,
        ((tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) * aVec i * β +
         (tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) *
           (ys i - aVec i * β))) = A₂ * β + ∑ i : Fin d,
        (tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i) *
          (ys i - aVec i * β) := by
      simp only [Finset.sum_add_distrib, A₂, Finset.sum_mul]
    rw [hsum']; ring
  rw [hsum]
  exact modInv_smul_cancel (by rw [hACast]; exact hA₂) _

private theorem succProbability_uniform_linear_ge_half {q : ℕ} [Fact q.Prime]
    (coeff constVal : ZMod q) (hcoeff : coeff ≠ 0) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      ((PMF.uniformOfFintype (ZMod q)).map fun x => decide (coeff * x + constVal ≠ 0)) := by
  let xBad : ZMod q := -(coeff⁻¹ * constVal)
  have hne : ∀ x : ZMod q, x ≠ xBad →
      PMF.pure true = PMF.pure (decide (coeff * x + constVal ≠ 0)) := by
    intro x hx
    have hnz : coeff * x + constVal ≠ 0 := by
      intro h0; apply hx
      have h1 : coeff * x = -constVal := eq_neg_of_add_eq_zero_left h0
      calc x = coeff⁻¹ * (coeff * x) := by rw [← mul_assoc, inv_mul_cancel₀ hcoeff, one_mul]
        _ = xBad := by rw [h1]; simp [xBad]
    simp [hnz]
  have hadv := Game.advantage_uniform_bind_of_eq_of_ne xBad
    (fun _ => PMF.pure true) (fun x => PMF.pure (decide (coeff * x + constVal ≠ 0))) hne
  have hL : Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind fun _ => PMF.pure true) =
      1 := by simp [Game.succProbability]
  have hR : ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      PMF.pure (decide (coeff * x + constVal ≠ 0))) =
      (PMF.uniformOfFintype (ZMod q)).map fun x => decide (coeff * x + constVal ≠ 0) := rfl
  rw [hR] at hadv
  have hle := Game.succProbability_le_add_of_advantage_le hadv
  rw [hL] at hle
  have h2q : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).two_le
  have h1q : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2q
  have hle_r : (1 : ℝ) ≤ Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map
      fun x => decide (coeff * x + constVal ≠ 0)) + 1 / (q : ℝ) := by
    exact_mod_cast hle
  have : (1 / 2 : ℝ) ≤ Game.succProbability ((PMF.uniformOfFintype (ZMod q)).map
      fun x => decide (coeff * x + constVal ≠ 0)) := by linarith
  exact_mod_cast this

private theorem succProbability_bind_ge_half_of_linear {α : Type*} {q : ℕ} [Fact q.Prime]
    (μ : PMF α) (f : α → ZMod q → Bool)
    (h : ∀ a ∈ μ.support, ∃ coeff constVal : ZMod q,
      coeff ≠ 0 ∧ ∀ z, coeff * z + constVal ≠ 0 → f a z = true) :
    (1 / 2 : ℝ≥0) ≤
      Game.succProbability (μ.bind fun a => (PMF.uniformOfFintype (ZMod q)).map (f a)) := by
  have hmono : ∀ a ∈ μ.support,
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤
        ((PMF.uniformOfFintype (ZMod q)).map (f a) true) := by
    intro a ha
    obtain ⟨coeff, constVal, hcoeff, hok⟩ := h a ha
    have hpt := succProbability_uniform_linear_ge_half coeff constVal hcoeff
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤
        ((PMF.uniformOfFintype (ZMod q)).map fun z => decide (coeff * z + constVal ≠ 0)) true := by
      rw [← Game.coe_succProbability_ennreal]
      exact ENNReal.coe_le_coe.mpr hpt
    refine hcoe.trans ?_
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : coeff * z + constVal ≠ 0
    · simp [hz, hok z hz]
    · simp [hz]
  have hsum : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤
      (μ.bind fun a => (PMF.uniformOfFintype (ZMod q)).map (f a)) true := by
    calc ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ∑' a : α, μ a * ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' a : α, μ a * ((PMF.uniformOfFintype (ZMod q)).map (f a) true) := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ μ.support
          · gcongr; exact hmono a ha
          · rw [PMF.mem_support_iff, not_not] at ha
            simp [ha]
      _ = (μ.bind fun a => (PMF.uniformOfFintype (ZMod q)).map (f a)) true := by
          rw [PMF.bind_apply]
  rw [← Game.coe_succProbability_ennreal] at hsum
  exact ENNReal.coe_le_coe.mp hsum

private noncomputable def lhsInnerExtractGame (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc)) : Game :=
  let g₀ := P.G₀.generator desc
  let gs := fun i => ys i • g₀
  (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun aVec =>
    (lhsRealRelate P desc d m gs α β stR).bind fun simSt =>
      (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun cs =>
        let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
        let es := fun j => yMiss j - cs j * β
        decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c (fg, simSt)
          (List.ofFn fun j => (cs j).val)
          (List.ofFn fun j => (es j).val))).getD 0 = (α * β) • g₀)

private theorem lhsInnerExtractGame_eq_bind_aBase_update (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) (yMiss : Fin m → ZMod (P.G₀.order desc))
    (i₀ : Fin d) :
    let q := P.G₀.order desc
    let μ := (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun aBase =>
      (lhsRealHTToSim P desc β stR.hashTable).bind fun simHT =>
        (PMF.uniformOfFintype (Fin m → ZMod q)).map fun cs => (aBase, simHT, cs)
    lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss =
      μ.bind fun ctx =>
        (PMF.uniformOfFintype (ZMod q)).map fun z =>
          let aVec := Function.update ctx.1 i₀ z
          let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
          let simSt : LHSSimState :=
            { hashTable := ctx.2.1
              signedTable := stR.signedTable.map
                (lhsRealSignedEntryOf P desc d m (fun i => ys i • P.G₀.generator desc) α
                  stR.hashTable)
              seenIds := stR.seenIds
              collided := stR.collided }
          decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c (fg, simSt)
            (List.ofFn fun j => (ctx.2.2 j).val)
            (List.ofFn fun j => (yMiss j - ctx.2.2 j * β).val))).getD 0 =
            (α * β) • P.G₀.generator desc) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  intro q μ
  dsimp only [lhsInnerExtractGame, lhsRealRelate, μ]
  have hupd := PMF.iid_bind_update (PMF.uniformOfFintype (ZMod q)) i₀
  rw [PMF.iid_uniformOfFintype] at hupd
  conv_lhs => rw [← hupd]
  simp only [PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun aBase => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun simHT => ?_)
  rw [PMF.bind_comm]

private theorem lhsInnerExtractGame_type2_ge_half (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : lhsRealInv P desc d m stR)
    (p : List Bool × List (List ℕ)) (hp : p ∈ stR.signedTable) (hpfid : p.1 = fg.id)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  let δ : Fin d → ZMod q := fun i =>
    tv.data i - ∑ j : Fin m, tv.coeff j * toBasis (q := q) d m p.2 j i
  have hnotmem : tv.data ∉ Submodule.span (ZMod q) (Set.range (toBasis (q := q) d m p.2)) := by
    have hforg' := hforg
    simp only [lhsIsForgery, Bool.and_eq_true] at hforg'
    have hm := List.all_eq_true.mp hforg'.2 p hp
    simpa [hpfid] using hm
  have hne0 : ∃ i₀ : Fin d, δ i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hw : tv.data = (combineVec tv.coeff
        fun j => ⟨toBasis (q := q) d m p.2 j, Pi.single j 1⟩).data :=
      funext fun i => sub_eq_zero.mp (hall i)
    exact hnotmem (hw ▸ data_mem_span_of_combine_basis tv.coeff (toBasis (q := q) d m p.2))
  obtain ⟨i₀, hi₀⟩ := hne0
  rw [lhsInnerExtractGame_eq_bind_aBase_update P tagDim n desc d m α β ys fg stR yMiss i₀]
  refine succProbability_bind_ge_half_of_linear _ _ fun ctx hctx => ?_
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hctx
  rcases hctx with ⟨aBase, _, simHT, hsim, cs, _, rfl⟩
  let c0 : ZMod q := ∑ i ∈ Finset.univ.erase i₀, δ i * aBase i
  refine ⟨δ i₀, c0, hi₀, fun z hz => ?_⟩
  have hA : (∑ i : Fin d, δ i * Function.update aBase i₀ z i) = δ i₀ * z + c0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [decide_eq_true_iff]
  exact lhsExtractType2_ok P tagDim n desc d m hm α β ys (Function.update aBase i₀ z) fg stR
    hsim hc hinv yMiss cs p hp hpfid hforg (hA ▸ hz)

private theorem lhsInnerExtract_type1_data_linear (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aBase : Fin d → ZMod (P.G₀.order desc))
    (simHT : List LHSHashWordEntry) (fid : List Bool)
    (cs yMiss : Fin m → ZMod (P.G₀.order desc)) (tv : TaggedVec (P.G₀.order desc) d m)
    (i₀ : Fin d) (z : ZMod (P.G₀.order desc)) :
    let q := P.G₀.order desc
    let resolved0 := (List.range m).map fun j =>
      lhsResolveTag P (lhsExactCaller P n desc d α β aBase fun i => ys i - aBase i * β)
        simHT fid j (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)
    let resolvedZ := (List.range m).map fun k =>
      lhsResolveTag P (lhsExactCaller P n desc d α β (Function.update aBase i₀ z)
        fun i => ys i - Function.update aBase i₀ z i * β) simHT fid k
        (List.ofFn fun r => (cs r).val) (List.ofFn fun r => (yMiss r - cs r * β).val)
    (∑ i : Fin d, tv.data i * Function.update aBase i₀ z i +
      ∑ j : Fin m, tv.coeff j * ((resolvedZ.getD j.val (0, 0, [])).1 : ZMod q)) =
      tv.data i₀ * z + (∑ i ∈ Finset.univ.erase i₀, tv.data i * aBase i +
        ∑ j : Fin m, tv.coeff j * ((resolved0.getD j.val (0, 0, [])).1 : ZMod q)) := by
  intro q resolved0 resolvedZ
  have h1 : (∑ i : Fin d, tv.data i * Function.update aBase i₀ z i) =
      tv.data i₀ * z + ∑ i ∈ Finset.univ.erase i₀, tv.data i * aBase i := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h2 : (∑ j : Fin m, tv.coeff j * ((resolvedZ.getD j.val (0, 0, [])).1 : ZMod q)) =
      ∑ j : Fin m, tv.coeff j * ((resolved0.getD j.val (0, 0, [])).1 : ZMod q) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [resolved0, resolvedZ]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map,
      List.getElem_range]; rfl
  rw [h1, h2, add_assoc]

private theorem lhsInnerExtractGame_type1_data_ge_half (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : lhsRealInv P desc d m stR)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (i₀ : Fin d) (hi₀ : (fg.vec.toTaggedVec (P.G₀.order desc) d m).data i₀ ≠ 0) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  rw [lhsInnerExtractGame_eq_bind_aBase_update P tagDim n desc d m α β ys fg stR yMiss i₀]
  refine succProbability_bind_ge_half_of_linear _ _ fun ctx hctx => ?_
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hctx
  rcases hctx with ⟨aBase, _, simHT, hsim, cs, _, rfl⟩
  let resolved := (List.range m).map fun j =>
    lhsResolveTag P (lhsExactCaller P n desc d α β aBase fun i => ys i - aBase i * β)
      simHT fg.id j (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)
  let c0 : ZMod q := ∑ i ∈ Finset.univ.erase i₀, tv.data i * aBase i +
    ∑ j : Fin m, tv.coeff j * ((resolved.getD j.val (0, 0, [])).1 : ZMod q)
  refine ⟨tv.data i₀, c0, hi₀, fun z hz => ?_⟩
  rw [decide_eq_true_iff]
  exact lhsExtractType1_ok P tagDim n desc d m hm α β ys (Function.update aBase i₀ z) fg stR
    hsim hc hinv yMiss cs hforg hnone
    ((lhsInnerExtract_type1_data_linear P n desc d m α β ys aBase simHT fg.id cs yMiss tv i₀
      z).symm ▸ hz)

private theorem lhsInnerExtractGame_eq_bind_cs_update (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) (yMiss : Fin m → ZMod (P.G₀.order desc))
    (j₀ : Fin m) :
    let q := P.G₀.order desc
    let μ := (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun aVec =>
      (lhsRealHTToSim P desc β stR.hashTable).bind fun simHT =>
        (PMF.uniformOfFintype (Fin m → ZMod q)).map fun csBase => (aVec, simHT, csBase)
    lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss =
      μ.bind fun ctx =>
        (PMF.uniformOfFintype (ZMod q)).map fun z =>
          let cs := Function.update ctx.2.2 j₀ z
          let c := lhsExactCaller P n desc d α β ctx.1 fun i => ys i - ctx.1 i * β
          let simSt : LHSSimState :=
            { hashTable := ctx.2.1
              signedTable := stR.signedTable.map
                (lhsRealSignedEntryOf P desc d m (fun i => ys i • P.G₀.generator desc) α
                  stR.hashTable)
              seenIds := stR.seenIds
              collided := stR.collided }
          decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c (fg, simSt)
            (List.ofFn fun j => (cs j).val)
            (List.ofFn fun j => (yMiss j - cs j * β).val))).getD 0 =
            (α * β) • P.G₀.generator desc) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  intro q μ
  dsimp only [lhsInnerExtractGame, lhsRealRelate, μ]
  have hupd := PMF.iid_bind_update (PMF.uniformOfFintype (ZMod q)) j₀
  rw [PMF.iid_uniformOfFintype] at hupd
  conv_lhs => rw [← hupd]
  simp only [PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]; rfl

private theorem lhsInnerExtract_type1_coeff_miss_linear (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (simHT : List LHSHashWordEntry) (fid : List Bool)
    (csBase yMiss : Fin m → ZMod (P.G₀.order desc)) (tv : TaggedVec (P.G₀.order desc) d m)
    (j₀ : Fin m) (his : (lhsLookupSimHash simHT fid j₀.val).isEmpty = true)
    (z : ZMod (P.G₀.order desc)) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let resolved := (List.range m).map fun j =>
      lhsResolveTag P c simHT fid j (List.ofFn fun k => (csBase k).val)
        (List.ofFn fun k => (yMiss k - csBase k * β).val)
    let resolvedZ := (List.range m).map fun k =>
      lhsResolveTag P c simHT fid k (List.ofFn fun r => (Function.update csBase j₀ z r).val)
        (List.ofFn fun r => (yMiss r - Function.update csBase j₀ z r * β).val)
    (∑ i : Fin d, tv.data i * aVec i +
      ∑ j : Fin m, tv.coeff j * ((resolvedZ.getD j.val (0, 0, [])).1 : ZMod q)) =
      tv.coeff j₀ * z + (∑ i : Fin d, tv.data i * aVec i +
        ∑ j ∈ Finset.univ.erase j₀,
          tv.coeff j * ((resolved.getD j.val (0, 0, [])).1 : ZMod q)) := by
  have hqpos : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  intro q c resolved resolvedZ
  have hstep : ∀ j : Fin m, (resolvedZ.getD j.val (0, 0, [])).1 =
      if j = j₀ then z.val else (resolved.getD j.val (0, 0, [])).1 := by
    intro j
    dsimp only [resolved, resolvedZ]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map, List.getElem_range]
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      simp only [↓reduceIte, lhsResolveTag, his, modOrder, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp : j.val < (List.ofFn fun r : Fin m =>
          (Function.update csBase j z r).val).length),
        Option.getD_some, List.getElem_ofFn, Function.update_self, show c.desc = desc from rfl,
        hqpos.ne']
      exact Nat.mod_eq_of_lt (ZMod.val_lt z)
    · simp only [hjj₀, ↓reduceIte, lhsResolveTag]
      split_ifs with his'
      · simp only [modOrder, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp : j.val < (List.ofFn fun r : Fin m =>
            (Function.update csBase j₀ z r).val).length),
          List.getElem?_eq_getElem (by simp : j.val < (List.ofFn fun r : Fin m =>
            (csBase r).val).length),
          Option.getD_some, List.getElem_ofFn, Function.update_of_ne hjj₀]
      · rfl
  have hsum : (∑ j : Fin m, tv.coeff j * ((resolvedZ.getD j.val (0, 0, [])).1 : ZMod q)) =
      tv.coeff j₀ * z +
        ∑ j ∈ Finset.univ.erase j₀, tv.coeff j * ((resolved.getD j.val (0, 0, [])).1 : ZMod q) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [hstep j₀, ↓reduceIte, ZMod.natCast_zmod_val]
    congr 1; exact Finset.sum_congr rfl fun j hj => by
      rw [hstep j, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hsum]; ring

private theorem lhsInnerExtractGame_type1_coeff_miss_ge_half (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : lhsRealInv P desc d m stR)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (j₀ : Fin m) (hj₀ : (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j₀ ≠ 0)
    (hluR : lhsLookupRealHash stR.hashTable fg.id j₀.val = none) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  rw [lhsInnerExtractGame_eq_bind_cs_update P tagDim n desc d m α β ys fg stR yMiss j₀]
  refine succProbability_bind_ge_half_of_linear _ _ fun ctx hctx => ?_
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hctx
  rcases hctx with ⟨aVec, _, simHT, hsim, csBase, _, rfl⟩
  have his : (lhsLookupSimHash simHT fg.id j₀.val).isEmpty = true := by
    rw [(lhsLookupSimHash_htToSim P desc fg.id j₀.val
      (lhsRealHTToSim_spec P desc β stR.hashTable hsim)).1, hluR]; rfl
  let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
  let resolved := (List.range m).map fun j =>
    lhsResolveTag P c simHT fg.id j (List.ofFn fun k => (csBase k).val)
      (List.ofFn fun k => (yMiss k - csBase k * β).val)
  let c0 : ZMod q := ∑ i : Fin d, tv.data i * aVec i +
    ∑ j ∈ Finset.univ.erase j₀, tv.coeff j * ((resolved.getD j.val (0, 0, [])).1 : ZMod q)
  refine ⟨tv.coeff j₀, c0, hj₀, fun z hz => ?_⟩
  rw [decide_eq_true_iff]
  exact lhsExtractType1_ok P tagDim n desc d m hm α β ys aVec fg stR hsim hc hinv yMiss
    (Function.update csBase j₀ z) hforg hnone
    ((lhsInnerExtract_type1_coeff_miss_linear P n desc d m α β ys aVec simHT fg.id csBase yMiss
      tv j₀ his z).symm ▸ hz)

private theorem lhsInnerExtract_type1_coeff_hit_linear (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fid : List Bool) (cs yMiss : Fin m → ZMod (P.G₀.order desc))
    (tv : TaggedVec (P.G₀.order desc) d m) (j₀ : Fin m)
    (mk : ZMod (P.G₀.order desc) → List LHSHashWordEntry)
    (hlookJ : ∀ cv, (lhsLookupSimHash (mk cv) fid j₀.val).isEmpty = false ∧
      ((lhsLookupSimHash (mk cv) fid j₀.val).headD ⟨[], 0, 0, 0, []⟩).coeffV = cv.val)
    (hlookOther : ∀ cv f j', ¬(f = fid ∧ j' = j₀.val) →
      lhsLookupSimHash (mk cv) f j' = lhsLookupSimHash (mk 0) f j')
    (cv : ZMod (P.G₀.order desc)) :
    let q := P.G₀.order desc
    let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
    let resolved0 := (List.range m).map fun j =>
      lhsResolveTag P c (mk 0) fid j (List.ofFn fun k => (cs k).val)
        (List.ofFn fun k => (yMiss k - cs k * β).val)
    let resolvedCV := (List.range m).map fun k =>
      lhsResolveTag P c (mk cv) fid k (List.ofFn fun r => (cs r).val)
        (List.ofFn fun r => (yMiss r - cs r * β).val)
    (∑ i : Fin d, tv.data i * aVec i +
      ∑ j : Fin m, tv.coeff j * ((resolvedCV.getD j.val (0, 0, [])).1 : ZMod q)) =
      tv.coeff j₀ * cv + (∑ i : Fin d, tv.data i * aVec i +
        ∑ j ∈ Finset.univ.erase j₀,
          tv.coeff j * ((resolved0.getD j.val (0, 0, [])).1 : ZMod q)) := by
  intro q c resolved0 resolvedCV
  have hstep : ∀ j : Fin m, (resolvedCV.getD j.val (0, 0, [])).1 =
      if j = j₀ then cv.val else (resolved0.getD j.val (0, 0, [])).1 := by
    intro j
    dsimp only [resolved0, resolvedCV]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp),
      Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map, List.getElem_range]
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      have ⟨h1, h2⟩ := hlookJ cv
      simp only [lhsResolveTag, h1, Bool.false_eq_true, ↓reduceIte]
      simpa only [List.headD_eq_head?_getD] using h2
    · have hne' : ¬(fid = fid ∧ j.val = j₀.val) := fun ⟨_, heq⟩ => hjj₀ (Fin.ext heq)
      simp only [hjj₀, ↓reduceIte, lhsResolveTag, hlookOther cv fid j.val hne']
  have hsum : (∑ j : Fin m, tv.coeff j * ((resolvedCV.getD j.val (0, 0, [])).1 : ZMod q)) =
      tv.coeff j₀ * cv +
        ∑ j ∈ Finset.univ.erase j₀,
          tv.coeff j * ((resolved0.getD j.val (0, 0, [])).1 : ZMod q) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [hstep j₀, ↓reduceIte, ZMod.natCast_zmod_val]
    congr 1; exact Finset.sum_congr rfl fun j hj => by
      rw [hstep j, ite_eq_right (Finset.ne_of_mem_erase hj)]
  rw [hsum]; ring

private theorem lhsInnerExtractGame_type1_coeff_hit_ge_half (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : lhsRealInv P desc d m stR)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hFH : ∀ e ∈ stR.hashTable, e.fid = fg.id → e.fromHash = true)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (j₀ : Fin m) (hj₀ : (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j₀ ≠ 0)
    (eR : LHSRealHashEntry P desc)
    (hluR : lhsLookupRealHash stR.hashTable fg.id j₀.val = some eR) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  have hmemR : eR ∈ stR.hashTable := List.mem_of_find?_eq_some hluR
  have hspecR := List.find?_some hluR
  simp only [Bool.and_eq_true, beq_iff_eq] at hspecR
  obtain ⟨restPMF, hpmf, hmkSpec⟩ := lhsRealHTToSim_isolate P desc β fg.id j₀.val stR.hashTable
    eR hmemR hspecR.1 hspecR.2 (hFH eR hmemR hspecR.1) hinv.1.1
  let μ := (PMF.uniformOfFintype (Fin d → ZMod q)).bind fun aVec =>
    restPMF.bind fun mk => (PMF.uniformOfFintype (Fin m → ZMod q)).map fun cs => (aVec, mk, cs)
  have hrewrite : lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss =
      μ.bind fun ctx =>
        (PMF.uniformOfFintype (ZMod q)).map fun cv =>
          let c := lhsExactCaller P n desc d α β ctx.1 fun i => ys i - ctx.1 i * β
          let simSt : LHSSimState :=
            { hashTable := ctx.2.1 cv
              signedTable := stR.signedTable.map
                (lhsRealSignedEntryOf P desc d m (fun i => ys i • P.G₀.generator desc) α
                  stR.hashTable)
              seenIds := stR.seenIds
              collided := stR.collided }
          decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c (fg, simSt)
            (List.ofFn fun j => (ctx.2.2 j).val)
            (List.ofFn fun j => (yMiss j - ctx.2.2 j * β).val))).getD 0 =
            (α * β) • P.G₀.generator desc) := by
    dsimp only [lhsInnerExtractGame, lhsRealRelate, μ]; rw [hpmf]
    simp only [PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun aVec =>
      congrArg (PMF.bind _) (funext fun mk => ?_))
    rw [PMF.bind_comm]
  rw [hrewrite]
  refine succProbability_bind_ge_half_of_linear μ _ fun ctx hctx => ?_
  simp only [μ, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hctx
  rcases hctx with ⟨aVec, _, mk, hmk, cs, _, rfl⟩
  let c := lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β
  let resolved0 := (List.range m).map fun j =>
    lhsResolveTag P c (mk 0) fg.id j (List.ofFn fun k => (cs k).val)
      (List.ofFn fun k => (yMiss k - cs k * β).val)
  let c0 : ZMod q := ∑ i : Fin d, tv.data i * aVec i +
    ∑ j ∈ Finset.univ.erase j₀, tv.coeff j * ((resolved0.getD j.val (0, 0, [])).1 : ZMod q)
  refine ⟨tv.coeff j₀, c0, hj₀, fun cv hz => ?_⟩
  have hmkS : mk cv ∈ (lhsRealHTToSim P desc β stR.hashTable).support := by
    rw [hpmf, PMF.support_bind]; simp only [Set.mem_iUnion, PMF.support_map, Set.mem_image]
    exact ⟨mk, hmk, cv, PMF.mem_support_uniformOfFintype _, rfl⟩
  rw [decide_eq_true_iff]
  exact lhsExtractType1_ok P tagDim n desc d m hm α β ys aVec fg stR hmkS hc hinv yMiss cs
    hforg hnone
    ((lhsInnerExtract_type1_coeff_hit_linear P n desc d m α β ys aVec fg.id cs yMiss tv j₀ mk
      (fun cv' => ⟨by rw [(hmkSpec mk hmk cv').1]; rfl,
        by rw [(hmkSpec mk hmk cv').1]; rfl⟩)
      (fun cv' => (hmkSpec mk hmk cv').2) cv).symm ▸ hz)

private theorem lhsInnerExtractGame_type1_ge_half (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (yMiss : Fin m → ZMod (P.G₀.order desc))
    (hc : stR.collided = false) (hinv : lhsRealInv P desc d m stR)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability
      (lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss) := by
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  have hnz : tv ≠ ⟨0, 0⟩ := by
    have hforg' := hforg
    simp only [lhsIsForgery, Bool.and_eq_true, decide_eq_true_eq] at hforg'
    exact hforg'.1.2
  have hcases : (∃ i₀ : Fin d, tv.data i₀ ≠ 0) ∨ (∃ j₀ : Fin m, tv.coeff j₀ ≠ 0) := by
    by_contra h; push Not at h; apply hnz; ext i <;> [exact h.1 i; exact h.2 i]
  have hFH : ∀ e ∈ stR.hashTable, e.fid = fg.id → e.fromHash = true := by
    intro e he hfid
    cases hfrom : e.fromHash with
    | true => rfl
    | false =>
      exfalso
      obtain ⟨p, hp, hpe⟩ := hinv.2.2.2 e he hfrom
      have hmem : p ∈ stR.signedTable.filter (fun p => decide (p.1 = fg.id)) :=
        List.mem_filter.mpr ⟨hp, decide_eq_true (hpe.trans hfid)⟩
      rw [List.isEmpty_iff.mp hnone] at hmem; cases hmem
  rcases hcases with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · exact lhsInnerExtractGame_type1_data_ge_half P tagDim n desc d m hm α β ys fg stR yMiss
      hc hinv hnone hforg i₀ hi₀
  · cases hluR : lhsLookupRealHash stR.hashTable fg.id j₀.val with
    | none =>
      exact lhsInnerExtractGame_type1_coeff_miss_ge_half P tagDim n desc d m hm α β ys fg stR
        yMiss hc hinv hnone hforg j₀ hj₀ hluR
    | some eR =>
      exact lhsInnerExtractGame_type1_coeff_hit_ge_half P tagDim n desc d m hm α β ys fg stR
        yMiss hc hinv hnone hFH hforg j₀ hj₀ eR hluR

private theorem half_succProbability_bind_le {α : Type*} (μ : PMF α) (f : α → Bool)
    (G : α → Game) (h : ∀ x ∈ μ.support, f x = true → (1 / 2 : ℝ≥0) ≤ Game.succProbability (G x)) :
    Game.succProbability (μ.map f) ≤ 2 * Game.succProbability (μ.bind G) := by
  have h1 : (μ.map f true) ≤ 2 * (μ.bind G true) := by
    calc (μ.map f true) = ∑' x : α, μ x * (if f x then 1 else 0) := by
          rw [PMF.map_apply]
          refine tsum_congr fun x => by cases f x <;> simp
      _ ≤ ∑' x : α, μ x * (2 * (G x true)) := by
          refine tsum_le_tsum fun x => ?_
          by_cases hx : x ∈ μ.support
          · gcongr
            cases hfx : f x with
            | false => simp
            | true =>
              have hx2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ G x true := by
                rw [← Game.coe_succProbability_ennreal]
                exact ENNReal.coe_le_coe.mpr (h x hx hfx)
              have hmul : (1 : ℝ≥0∞) ≤ 2 * G x true := by
                have htwo : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 := by
                  rw [show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl, ← ENNReal.coe_mul]
                  norm_num
                calc (1 : ℝ≥0∞) = 2 * ((1 / 2 : ℝ≥0) : ℝ≥0∞) := htwo.symm
                  _ ≤ 2 * G x true := by gcongr
              simpa using hmul
          · rw [PMF.mem_support_iff, not_not] at hx
            simp [hx]
      _ = 2 * (μ.bind G true) := by
          rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          ring
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by rfl, ← ENNReal.coe_mul] at h1
  exact ENNReal.coe_le_coe.mp h1

private theorem lhsClean_eq_map_win (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    let d := dataDim n
    let m := tagDim n
    let μ := (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
        (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun ys =>
          (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n)
              (fun i => ys i • P.G₀.generator desc) α)
            (adversary n (encLHSWordPublicKey P.G₀
              (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
            (lhsRealInit P desc)).bind fun (fg, stR) =>
              (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun yMiss =>
                (α, β, ys, fg, stR, yMiss)
    let win : ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc) ×
        (Fin d → ZMod (P.G₀.order desc)) × LHSWordForgery × LHSRealState P desc ×
        (Fin m → ZMod (P.G₀.order desc)) → Bool := fun ⟨α, _, ys, fg, stR, yMiss⟩ =>
      !stR.collided &&
        lhsIsForgery P desc d m (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
          (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss)
          stR.signedTable fg
    ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) d).bind fun ys =>
        lhsCleanBody P desc d m (idLen n) adversary n sk ys) = μ.map win := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  intro d m μ win
  rw [PMF.iid_uniformOfFintype]
  dsimp only [μ, win]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  rw [← pmf_bind_const (PMF.uniformOfFintype (ZMod (P.G₀.order desc)))
    ((PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun ys =>
      lhsCleanBody P desc d m (idLen n) adversary n α ys)]
  exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun ys =>
    lhsCleanBody_eq_fillTags P desc d m (idLen n) adversary n α ys))

private theorem succProbability_lhsClean_le_twice_coCdhExact (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game.succProbability ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) (dataDim n)).bind fun ys =>
        lhsCleanBody P desc (dataDim n) (tagDim n) (idLen n) adversary n sk ys) ≤
      2 * Game.succProbability (lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let d := dataDim n
  let m := tagDim n
  let μ := (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
      (PMF.uniformOfFintype (Fin d → ZMod (P.G₀.order desc))).bind fun ys =>
        (ProbOracleComp.runWith (lhsNoCollOracle P desc d m (idLen n)
            (fun i => ys i • P.G₀.generator desc) α)
          (adversary n (encLHSWordPublicKey P.G₀
            (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)))
          (lhsRealInit P desc)).bind fun (fg, stR) =>
            (PMF.uniformOfFintype (Fin m → ZMod (P.G₀.order desc))).map fun yMiss =>
              (α, β, ys, fg, stR, yMiss)
  let G : ZMod (P.G₀.order desc) × ZMod (P.G₀.order desc) ×
      (Fin d → ZMod (P.G₀.order desc)) × LHSWordForgery × LHSRealState P desc ×
      (Fin m → ZMod (P.G₀.order desc)) → Game := fun ⟨α, β, ys, fg, stR, yMiss⟩ =>
    lhsInnerExtractGame P tagDim n desc d m α β ys fg stR yMiss
  have hR : lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc = μ.bind G := by
    rw [lhsCoCDHExactDesc_eq_reindexed]
    dsimp only [lhsCoCDHReindexed, μ, G, lhsInnerExtractGame, d, m]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [lhsClean_eq_map_win P dataDim tagDim idLen adversary n desc, hR]
  refine half_succProbability_bind_le μ _ G fun x hx hwin => ?_
  rcases x with ⟨α', β', ys', fg', stR', yMiss'⟩
  simp only [μ, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image,
    Prod.mk.injEq] at hx
  rcases hx with ⟨α, _, β, _, ys, _, ⟨fg, stR⟩, hsupp, yMiss, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwin
  have hinit : lhsRealInv P desc d m (lhsRealInit P desc) :=
    ⟨⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩, List.nodup_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  have hinv := ProbOracleComp.runWith_invariant (lhsNoCollOracle P desc d m (idLen n) _ α)
    (lhsRealInv P desc d m) (lhsNoCollOracle_preserves_inv P desc d m (idLen n) _ α)
    (adversary n _) (lhsRealInit P desc) hinit fg stR hsupp
  dsimp only [G]
  cases hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty with
  | true =>
    exact lhsInnerExtractGame_type1_ge_half P tagDim n desc d m rfl α β ys fg stR yMiss
      hwin.1 hinv hnone hwin.2
  | false =>
    have hhd : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).headD ([], []) ∈
        stR.signedTable.filter fun p => decide (p.1 = fg.id) :=
      headD_eq_head?_getD _ _ ▸ by
        cases hlt : stR.signedTable.filter fun p => decide (p.1 = fg.id) with
        | nil => rw [hlt] at hnone; simp at hnone
        | cons => simp
    rcases List.mem_filter.mp hhd with ⟨hp, hpfid⟩
    exact lhsInnerExtractGame_type2_ge_half P tagDim n desc d m rfl α β ys fg stR yMiss
      hwin.1 hinv _ hp (decide_eq_true_eq.mp hpfid) hwin.2

/-! ### Hop 4: Simulator sample closeness and reduction to `coCdhExperiment` -/

private theorem dotMod_mod_right {q : ℕ} (hq : q ≠ 0) (xs ys : List ℕ) :
    dotMod q xs (ys.map fun y : ℕ => (y : ZMod q).val) = dotMod q xs ys := by
  have hgen : ∀ (xs ys : List ℕ) (acc : ℕ),
      (xs.zip (ys.map fun y : ℕ => (y : ZMod q).val)).foldl
          (fun a p => modOrder q (a + p.1 * p.2)) acc =
        (xs.zip ys).foldl (fun a p => modOrder q (a + p.1 * p.2)) acc := by
    intro xs
    induction xs with
    | nil => intro ys acc; simp
    | cons x xs ih =>
      intro ys acc
      cases ys with
      | nil => simp
      | cons y ys =>
        have : NeZero q := ⟨hq⟩
        simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
        have hstep : modOrder q (acc + x * (y : ZMod q).val) = modOrder q (acc + x * y) := by
          dsimp only [modOrder]
          rw [ite_eq_right hq, ite_eq_right hq, ZMod.val_natCast, Nat.add_mod, Nat.mul_mod_mod]
          simp [Nat.add_mod]
        rw [hstep, ih]
  exact hgen xs ys 0

private theorem lhsResolveTag_modEq (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (table : List LHSHashWordEntry) (fid : List Bool) (j : ℕ) (cs es : List ℕ) :
    lhsResolveTag P c table fid j
        (cs.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)
        (es.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val) =
      lhsResolveTag P c table fid j cs es := by
  have hq : P.G₀.order c.desc ≠ 0 := (P.G₀.prime_order c.desc).ne_zero
  have : NeZero (P.G₀.order c.desc) := ⟨hq⟩
  dsimp only [lhsResolveTag]
  split_ifs with his
  · have hm : ∀ (l : List ℕ),
        modOrder (P.G₀.order c.desc)
            ((l.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val).getD j 0) =
          modOrder (P.G₀.order c.desc) (l.getD j 0) := fun l => by
      dsimp only [modOrder]
      rw [ite_eq_right hq, ite_eq_right hq, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_map]
      cases hl : l[j]? with
      | none => simp
      | some v => simp [ZMod.val_natCast]
    simp only [hm]
  · rfl

private theorem list_zip_zipIdx_map_eq {α β γ : Type*} (xs : List α) (ys : List β)
    (f : β → β) (F : (α × β) × ℕ → γ)
    (hF : ∀ x y k, F ((x, f y), k) = F ((x, y), k)) :
    ∀ k, ((xs.zip (ys.map f)).zipIdx k).map F = ((xs.zip ys).zipIdx k).map F := by
  induction xs generalizing ys with
  | nil => intro k; simp
  | cons x xs ih =>
    intro k
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
      rw [hF, ih]

private theorem lhsSimSignEntries_modEq (P : DecodablePairingGroupFamily) (c : LHSSimCaller P)
    (fid : List Bool) (basis : List (List ℕ)) (μs : List ℕ) :
    lhsSimSignEntries P c fid basis
        (μs.map fun μ : ℕ => (μ : ZMod (P.G₀.order c.desc)).val) =
      lhsSimSignEntries P c fid basis μs := by
  dsimp only [lhsSimSignEntries]
  have hsmul_gen : ∀ μ : ℕ,
      P.G₀.smul (c.desc, (μ : ZMod (P.G₀.order c.desc)).val,
          P.G₀.encode c.desc (P.G₀.generator c.desc)) =
        P.G₀.smul (c.desc, μ, P.G₀.encode c.desc (P.G₀.generator c.desc)) := fun μ => by
    simp only [P.G₀.smul_encode, ZMod.natCast_zmod_val]
  have hsmul_u0 : ∀ μ : ℕ,
      P.G₀.smul (c.desc, (μ : ZMod (P.G₀.order c.desc)).val, elem₀OrZero P c.desc c.u₀Word) =
        P.G₀.smul (c.desc, μ, elem₀OrZero P c.desc c.u₀Word) := fun μ => by
    simp only [elem₀OrZero_eq_encode, P.G₀.smul_encode, ZMod.natCast_zmod_val]
  refine Prod.ext ?_ ?_
  · refine list_zip_zipIdx_map_eq basis μs
      (fun μ : ℕ => (μ : ZMod (P.G₀.order c.desc)).val)
      (fun p => LHSHashWordEntry.mk fid p.2 0 0 (P.G₀.add (c.desc,
        P.G₀.smul (c.desc, p.1.2, P.G₀.encode c.desc (P.G₀.generator c.desc)),
        lhsNegWord₀ P c.desc (wordLinearComb₀ P c.desc p.1.1 c.gensEnc))))
      (fun row μ k => by dsimp only; rw [hsmul_gen]) 0
  · simp only [List.map_map, Function.comp_def, hsmul_u0]

private theorem lhsSimStep_modEq (tagDim : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimState)
    (r1 r2 : ℕ) (fid : List Bool) (μs : List ℕ) :
    lhsSimStep tagDim P c req st r1 r2 fid μs =
      lhsSimStep tagDim P c req st
        (r1 : ZMod (P.G₀.order c.desc)).val
        (r2 : ZMod (P.G₀.order c.desc)).val
        fid (μs.map fun μ : ℕ => (μ : ZMod (P.G₀.order c.desc)).val) := by
  have hq : P.G₀.order c.desc ≠ 0 := (P.G₀.prime_order c.desc).ne_zero
  have : NeZero (P.G₀.order c.desc) := ⟨hq⟩
  have hmod : ∀ r : ℕ,
      modOrder (P.G₀.order c.desc) (r : ZMod (P.G₀.order c.desc)).val =
        modOrder (P.G₀.order c.desc) r := fun r => by
    simp only [modOrder, hq, ↓reduceIte, ZMod.val_natCast, Nat.mod_mod]
  dsimp only [lhsSimStep]
  simp only [hmod, lhsSimSignEntries_modEq]

private theorem lhsSimOracle_with_lists (tagDim idLen : ℕ → ℕ)
    (P : DecodablePairingGroupFamily) (c : LHSSimCaller P) (aL bL : List ℕ) :
    lhsSimOracle tagDim idLen P { c with aList := aL, bList := bL } =
      lhsSimOracle tagDim idLen P c := by
  funext req st
  rfl

private theorem lhsExtractFromSim_with_lists (P : DecodablePairingGroupFamily)
    (tagDim : ℕ → ℕ) (c : LHSSimCaller P) (out : LHSWordForgery × LHSSimState)
    (aL bL cs es : List ℕ)
    (ha : aL.map (fun a : ℕ => (a : ZMod (P.G₀.order c.desc)).val) = c.aList)
    (hb : bL.map (fun b : ℕ => (b : ZMod (P.G₀.order c.desc)).val) = c.bList) :
    lhsExtractFromSim P tagDim { c with aList := aL, bList := bL } out cs es =
      lhsExtractFromSim P tagDim c out
        (cs.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)
        (es.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val) := by
  have hq : P.G₀.order c.desc ≠ 0 := (P.G₀.prime_order c.desc).ne_zero
  let c' : LHSSimCaller P := { c with aList := aL, bList := bL }
  have hres :
      (List.range (tagDim c.secParam)).map
          (fun j => lhsResolveTag P c' out.2.hashTable out.1.id j cs es) =
        (List.range (tagDim c.secParam)).map
          (fun j => lhsResolveTag P c out.2.hashTable out.1.id j
            (cs.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)
            (es.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)) := by
    refine List.map_congr_left fun j _ => ?_
    exact (lhsResolveTag_modEq P c out.2.hashTable out.1.id j cs es).symm
  dsimp only [lhsExtractFromSim]
  rw [hres]
  have hv : lhsVerifySim P c'
      (((List.range (tagDim c.secParam)).map (fun j => lhsResolveTag P c out.2.hashTable
        out.1.id j (cs.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)
        (es.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val))).map (·.2.2)) out.1 =
      lhsVerifySim P c
        (((List.range (tagDim c.secParam)).map (fun j => lhsResolveTag P c out.2.hashTable
          out.1.id j (cs.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val)
          (es.map fun x : ℕ => (x : ZMod (P.G₀.order c.desc)).val))).map (·.2.2)) out.1 := rfl
  change (if !lhsVerifySim P c' _ out.1 || out.2.collided then P.G₀.encode c.desc 0
    else elem₀OrZero P c.desc (if _ then lhsExtractType1 P c' _ out.1
      else lhsExtractType2 P c' _ out.1)) = _
  rw [hv]
  split_ifs with hbad his
  · rfl
  · congr 1
    dsimp only [lhsExtractType1, c']
    rw [← ha, ← hb, dotMod_mod_right hq, dotMod_mod_right hq]
  · congr 1
    dsimp only [lhsExtractType2, c']
    rw [← ha, ← hb, dotMod_mod_right hq, dotMod_mod_right hq]

private theorem closeTo_iid_sampleExp_zmod (F : PrimeOrderGroupFamily) (n m : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v i => (v i : ZMod (F.order d)))
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))
      ((m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [← Probability.PMF.iid_map _ (Nat.cast : ℕ → ZMod (F.order d)),
    ← Probability.PMF.piFin_const, ← PMF.iid_uniformOfFintype,
    ← Probability.PMF.piFin_const]
  exact Probability.CloseTo.piFin fun _ => (F.closeTo_uniform_sampleExp n d).symm

private noncomputable def lhsRedSample (q : ℕ) (r : ℕ × ℕ × List Bool × List ℕ) :
    ℕ × ℕ × List Bool × List ℕ :=
  ((r.1 : ZMod q).val, (r.2.1 : ZMod q).val, r.2.2.1,
    r.2.2.2.map fun μ : ℕ => (μ : ZMod q).val)

private theorem closeTo_lhsSimSample (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) :
    CloseTo ((ProbComp.eval (lhsSimSample tagDim idLen P c)).map (lhsRedSample (P.G₀.order c.desc)))
      (lhsSimExactSample tagDim idLen P c)
      (((2 + tagDim c.secParam : ℕ) : ℝ≥0) / 2 ^ c.secParam : ℝ≥0) := by
  have heval : (ProbComp.eval (lhsSimSample tagDim idLen P c)).map
        (lhsRedSample (P.G₀.order c.desc)) =
      ((ProbComp.eval (P.G₀.sampleExp c.secParam c.desc)).map Nat.cast).bind
          (fun r1 : ZMod (P.G₀.order c.desc) =>
        ((ProbComp.eval (P.G₀.sampleExp c.secParam c.desc)).map Nat.cast).bind
            (fun r2 : ZMod (P.G₀.order c.desc) =>
          (lhsSampleId (idLen c.secParam)).bind fun fid =>
            ((PMF.iid (ProbComp.eval (P.G₀.sampleExp c.secParam c.desc)) (tagDim c.secParam)).map
                fun v j => (v j : ZMod (P.G₀.order c.desc))).map fun μs =>
              (r1.val, r2.val, fid, List.ofFn fun j => (μs j).val))) := by
    dsimp only [lhsSimSample, lhsRedSample, lhsSampleId]
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, ProbComp.eval_uniform,
      ProbComp.eval_replicate_iid, PMF.map_bind, PMF.bind_map, PMF.map_comp, PMF.pure_map,
      Function.comp_def]
    dsimp only [lhsRedSample]
    simp only [List.map_ofFn, Function.comp_def, ← PMF.bind_pure_comp]
  have hone : CloseTo ((ProbComp.eval (P.G₀.sampleExp c.secParam c.desc)).map Nat.cast)
      (PMF.uniformOfFintype (ZMod (P.G₀.order c.desc))) (1 / 2 ^ c.secParam : ℝ≥0) :=
    (P.G₀.closeTo_uniform_sampleExp c.secParam c.desc).symm
  have hm := closeTo_iid_sampleExp_zmod P.G₀ c.secParam (tagDim c.secParam) c.desc
  have hbind := Probability.CloseTo.bind hone (fun (r1 : ZMod (P.G₀.order c.desc)) _ =>
    Probability.CloseTo.bind hone (fun (r2 : ZMod (P.G₀.order c.desc)) _ =>
      Probability.CloseTo.bind (Probability.CloseTo.refl (lhsSampleId (idLen c.secParam)))
        fun fid _ => hm.map fun μs => (r1.val, r2.val, fid, List.ofFn fun j => (μs j).val)))
  rw [← heval] at hbind
  have herr : ((1 / 2 ^ c.secParam : ℝ≥0) : ℝ≥0∞) + (((1 / 2 ^ c.secParam : ℝ≥0) : ℝ≥0∞) +
      (0 + (tagDim c.secParam : ℝ≥0∞) * ((1 / 2 ^ c.secParam : ℝ≥0) : ℝ≥0∞))) =
      (((2 + tagDim c.secParam : ℕ) : ℝ≥0) / 2 ^ c.secParam : ℝ≥0) := by
    have hnat : ((tagDim c.secParam : ℝ≥0∞)) = ((tagDim c.secParam : ℝ≥0) : ℝ≥0∞) := rfl
    rw [zero_add, hnat, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add]
    congr 1
    push_cast
    ring
  simpa only [lhsSimExactSample, herr] using hbind

private theorem closeTo_lhsSimOracle (tagDim idLen : ℕ → ℕ) (P : DecodablePairingGroupFamily)
    (c : LHSSimCaller P) (req : Bool × List Bool) (st : LHSSimState) :
    CloseTo (ProbComp.eval (lhsSimOracle tagDim idLen P c req st))
      (lhsSimExactOracle tagDim idLen P c req st)
      (((2 + tagDim c.secParam : ℕ) : ℝ≥0) / 2 ^ c.secParam : ℝ≥0) := by
  have heval : ProbComp.eval (lhsSimOracle tagDim idLen P c req st) =
      ((ProbComp.eval (lhsSimSample tagDim idLen P c)).map
        (lhsRedSample (P.G₀.order c.desc))).map
          fun r => lhsSimStep tagDim P c req st r.1 r.2.1 r.2.2.1 r.2.2.2 := by
    dsimp only [lhsSimOracle]
    rw [ProbComp.eval_map, PMF.map_comp]
    refine congrArg (fun f => (ProbComp.eval _).map f) (funext fun r => ?_)
    exact lhsSimStep_modEq tagDim P c req st r.1 r.2.1 r.2.2.1 r.2.2.2
  rw [heval]
  exact (closeTo_lhsSimSample tagDim idLen P c).map _

private theorem lhsExactCaller_gensEnc_of_raw (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d : ℕ) (α β : ZMod (P.G₀.order desc))
    (aRaw bRaw : Fin d → ℕ) :
    ((List.ofFn aRaw).zip (List.ofFn bRaw)).map (fun ⟨a, b⟩ =>
        P.G₀.add (desc, P.G₀.smul (desc, a, P.G₀.encode desc (β • P.G₀.generator desc)),
          P.G₀.smul (desc, b, P.G₀.encode desc (P.G₀.generator desc)))) =
      (lhsExactCaller P n desc d α β
        (fun i => (aRaw i : ZMod (P.G₀.order desc)))
        (fun i => (bRaw i : ZMod (P.G₀.order desc)))).gensEnc := by
  dsimp only [lhsExactCaller]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < d := by simpa using hi
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, P.G₀.smul_encode,
    P.G₀.add_encode]

private noncomputable def lhsCoCDHRealDesc (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    Game :=
  let d := dataDim n
  let m := tagDim n
  let μD := (PMF.iid (ProbComp.eval (P.G₀.sampleExp n desc)) d).map
    fun v i => (v i : ZMod (P.G₀.order desc))
  let μM := (PMF.iid (ProbComp.eval (P.G₀.sampleExp n desc)) m).map
    fun v j => (v j : ZMod (P.G₀.order desc))
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun β =>
      μD.bind fun aVec =>
        μD.bind fun bVec =>
          let c := lhsExactCaller P n desc d α β aVec bVec
          let pkWord := encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩
          (ProbOracleComp.runWith (fun q st => ProbComp.eval (lhsSimOracle tagDim idLen P c q st))
            (adversary n pkWord) ⟨[], [], [], false⟩).bind fun out =>
              μM.bind fun cs =>
                μM.map fun es =>
                  decide ((P.decode₀ desc (lhsExtractFromSim P tagDim c out
                    (List.ofFn fun j => (cs j).val)
                    (List.ofFn fun j => (es j).val))).getD 0 =
                    (α * β) • P.G₀.generator desc)

private theorem eval_coCdhExperiment_lhsToCoCDHAdversary_eq (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc) :
    ProbComp.eval (coCdhExperiment (P.G₀.order desc) (P.G₀.generator desc) (P.G₁.generator desc)
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary n desc)) =
      lhsCoCDHRealDesc P dataDim tagDim idLen adversary n desc := by
  dsimp only [coCdhExperiment, lhsToCoCDHAdversary, lhsCoCDHRealDesc]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    ProbComp.eval_replicate_iid, ProbOracleComp.eval_runState, PMF.bind_bind, PMF.bind_map,
    PMF.pure_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β =>
    congrArg (PMF.bind _) (funext fun aRaw => congrArg (PMF.bind _) (funext fun bRaw => ?_))))
  let aVec := fun i => (aRaw i : ZMod (P.G₀.order desc))
  let bVec := fun i => (bRaw i : ZMod (P.G₀.order desc))
  let c := lhsExactCaller P n desc (dataDim n) α β aVec bVec
  have hge := lhsExactCaller_gensEnc_of_raw P n desc (dataDim n) α β aRaw bRaw
  have hcall : LHSSimCaller.mk n desc (P.G₀.encode desc (α • P.G₀.generator desc))
      (P.G₁.encode desc (α • P.G₁.generator desc))
      (P.G₀.encode desc (β • P.G₀.generator desc))
      (List.ofFn aRaw) (List.ofFn bRaw)
      (((List.ofFn aRaw).zip (List.ofFn bRaw)).map fun ⟨a, b⟩ => P.G₀.add (desc,
        P.G₀.smul (desc, a, P.G₀.encode desc (β • P.G₀.generator desc)),
        P.G₀.smul (desc, b, P.G₀.encode desc (P.G₀.generator desc)))) =
      { c with aList := List.ofFn aRaw, bList := List.ofFn bRaw } := by
    rw [hge]; rfl
  have hpk : encLHSWordPublicKey P.G₀ (LHSWordPublicKey.mk desc
        (((List.ofFn aRaw).zip (List.ofFn bRaw)).map fun ⟨a, b⟩ => P.G₀.add (desc,
          P.G₀.smul (desc, a, P.G₀.encode desc (β • P.G₀.generator desc)),
          P.G₀.smul (desc, b, P.G₀.encode desc (P.G₀.generator desc))))
        (P.G₁.encode desc (α • P.G₁.generator desc))) =
      encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩ := by
    rw [hge]; rfl
  simp_rw [hcall, hpk, lhsSimOracle_with_lists]
  refine congrArg (PMF.bind _) (funext fun out => congrArg (PMF.bind _) (funext fun cRaw =>
    congrArg (PMF.bind _) (funext fun eRaw => ?_)))
  have hext := lhsExtractFromSim_with_lists P tagDim c out (List.ofFn aRaw) (List.ofFn bRaw)
    (List.ofFn cRaw) (List.ofFn eRaw)
    (by rw [List.map_ofFn]; rfl) (by rw [List.map_ofFn]; rfl)
  simp only [List.map_ofFn, Function.comp_def] at hext
  dsimp only [Function.comp_def]
  rw [hext]
  rfl

private theorem advantage_lhsCoCDHExactDesc_coCdhExperiment_le (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n : ℕ) (desc : P.G₀.Desc)
    {Q : ℕ}
    (hQ : ∀ α β (aVec bVec : Fin (dataDim n) → ZMod (P.G₀.order desc)),
      let c := lhsExactCaller P n desc (dataDim n) α β aVec bVec
      (adversary n (encLHSWordPublicKey P.G₀ ⟨desc, c.gensEnc, c.u₁Word⟩)).IsQueryBounded Q) :
    Game.advantage (lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc)
      (ProbComp.eval (coCdhExperiment (P.G₀.order desc) (P.G₀.generator desc) (P.G₁.generator desc)
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary n desc))) ≤
      ((2 * dataDim n + Q * (2 + tagDim n) + 2 * tagDim n : ℕ) : ℝ≥0) / 2 ^ n := by
  let d := dataDim n
  let m := tagDim n
  have hD := closeTo_iid_sampleExp_zmod P.G₀ n d desc
  have hM := closeTo_iid_sampleExp_zmod P.G₀ n m desc
  have hbind : CloseTo (lhsCoCDHRealDesc P dataDim tagDim idLen adversary n desc)
      (lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc)
      ((d : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) + ((d : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) +
        ((Q : ℝ≥0∞) * (((2 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) +
          ((m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) + (m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0))))) :=
    Probability.CloseTo.bind_right _ fun α _ =>
      Probability.CloseTo.bind_right _ fun β _ =>
        Probability.CloseTo.bind hD fun aVec _ =>
          Probability.CloseTo.bind hD fun bVec _ =>
            Probability.CloseTo.bind
              (closeTo_runWith _ _ _ (closeTo_lhsSimOracle tagDim idLen P
                (lhsExactCaller P n desc d α β aVec bVec))
                (hQ α β aVec bVec) ⟨[], [], [], false⟩) fun out _ =>
              Probability.CloseTo.bind hM fun cs _ => hM.map _
  have herr : (d : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) + ((d : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) +
      ((Q : ℝ≥0∞) * (((2 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) +
        ((m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) + (m : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0)))) =
      (((2 * d + Q * (2 + m) + 2 * m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    have hc2 : ((((2 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
        (((((2 + m : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞)) := by
      rw [ENNReal.coe_mul, ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_natCast,
        ENNReal.coe_pow, ENNReal.coe_ofNat, div_eq_mul_inv, one_div,
        ENNReal.coe_inv (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
    rw [hc2]
    simp only [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    rw [div_eq_mul_inv]
    push_cast
    ring
  rw [herr] at hbind
  rw [eval_coCdhExperiment_lhsToCoCDHAdversary_eq]
  exact Game.closeTo_iff_advantage_le.mp hbind.symm

private theorem succProbability_bind_le_mul_add {α : Type*} (μ : PMF α) (g₁ g₂ : α → Game)
    (k : ℕ) (ε : ℝ≥0)
    (h : ∀ a ∈ μ.support, (Game.succProbability (g₁ a) : ℝ) ≤
      (k : ℝ) * Game.succProbability (g₂ a) + (ε : ℝ)) :
    (Game.succProbability (μ.bind g₁) : ℝ) ≤
      (k : ℝ) * Game.succProbability (μ.bind g₂) + (ε : ℝ) := by
  have he : (μ.bind g₁) true ≤ (k : ℝ≥0∞) * (μ.bind g₂) true + (ε : ℝ≥0∞) := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left,
      ← mul_one (ε : ℝ≥0∞), ← μ.tsum_coe, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ μ.support
    · have ha' : Game.succProbability (g₁ a) ≤ k * Game.succProbability (g₂ a) + ε := by
        exact_mod_cast h a ha
      have hae := ENNReal.coe_le_coe.mpr ha'
      simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
        Game.coe_succProbability_ennreal] at hae
      calc
        μ a * g₁ a true ≤ μ a * ((k : ℝ≥0∞) * g₂ a true + ε) := by gcongr
        _ = (k : ℝ≥0∞) * (μ a * g₂ a true) + (ε : ℝ≥0∞) * μ a := by ring
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  rw [← Game.coe_succProbability_ennreal, ← Game.coe_succProbability_ennreal,
    ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add] at he
  exact_mod_cast ENNReal.coe_le_coe.mp he

private theorem succProbability_lhsUnforgeabilityDesc_le (P : DecodablePairingGroupFamily)
    (dataDim tagDim idLen : ℕ → ℕ) (adversary : LHSAdversary) (n Q : ℕ) (desc : P.G₀.Desc)
    (hQ : ∀ pk : LHSWordPublicKey P.G₀,
      pk.groupParameters = desc →
      pk.dataGenerators.length = dataDim n →
      (∀ g ∈ pk.dataGenerators, ∃ x : P.G₀.Carrier desc, g = P.G₀.encode desc x) →
      (∃ y : P.G₁.Carrier desc, pk.pkElement = P.G₁.encode desc y) →
      (adversary n (encLHSWordPublicKey P.G₀ pk)).IsQueryBounded Q) :
    (Game.succProbability ((ProbComp.eval (lhsWordKeyGen P dataDim n desc)).bind fun kp =>
        let d := dataDim n
        let m := tagDim n
        let gs := decode₀Fin P desc kp.publicKey.dataGenerators d
        let sk : ZMod (P.G₀.order desc) := (kp.secretKey : ZMod (P.G₀.order desc))
        let pkWord := encLHSWordPublicKey P.G₀ kp.publicKey
        (ProbOracleComp.runWith (lhsRealOracle P desc d m (idLen n) gs sk)
          (adversary n pkWord) (lhsRealInit P desc)).bind
          (lhsRealEvalForgery P desc d m kp.publicKey)) : ℝ) ≤
      2 * Game.succProbability (ProbComp.eval (coCdhExperiment (P.G₀.order desc)
        (P.G₀.generator desc) (P.G₁.generator desc)
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary n desc))) +
      ((1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ) / 2 ^ n +
      2 * ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen n := by
  let d := dataDim n
  let m := tagDim n
  have h1 := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (advantage_lhsReal_desc_le_uniform P dataDim tagDim idLen adversary n desc))
  let ε2 : ℝ≥0 := 2 * ((Q.choose 2 : ℕ) : ℝ≥0) / 2 ^ idLen n
  have h2 :
      (Game.succProbability ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) d).bind fun ys =>
            lhsRealBody P desc d m (idLen n) adversary n sk ys) : ℝ) ≤
        Game.succProbability ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) d).bind fun ys =>
            lhsCleanBody P desc d m (idLen n) adversary n sk ys) + (ε2 : ℝ) := by
    simpa only [Nat.cast_one, one_mul] using
      succProbability_bind_le_mul_add _ _ _ 1 ε2 fun sk _ => by
        simpa only [Nat.cast_one, one_mul] using
          succProbability_bind_le_mul_add _ _ _ 1 ε2 fun ys _ => by
            simpa only [Nat.cast_one, one_mul, ε2, NNReal.coe_div, NNReal.coe_mul,
              NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_pow] using
              succProbability_lhsRealBody_le_clean P desc d m (idLen n) adversary n sk ys
                (hQ (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) sk) rfl
                  (by dsimp only [d]; simp [lhsUniformPK]) (fun g hg => by
                    simp only [lhsUniformPK, List.mem_ofFn] at hg
                    rcases hg with ⟨i, rfl⟩; exact ⟨_, rfl⟩)
                  ⟨_, rfl⟩)
  have h3 := succProbability_lhsClean_le_twice_coCdhExact P dataDim tagDim idLen adversary n desc
  have h4 := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (advantage_lhsCoCDHExactDesc_coCdhExperiment_le P dataDim tagDim idLen adversary n desc
      fun α β aVec bVec => by
        dsimp only [d]
        exact hQ ⟨desc, (lhsExactCaller P n desc (dataDim n) α β aVec bVec).gensEnc,
            (lhsExactCaller P n desc (dataDim n) α β aVec bVec).u₁Word⟩
          rfl (by simp [lhsExactCaller])
          (fun g hg => by
            simp only [lhsExactCaller, List.mem_ofFn] at hg
            rcases hg with ⟨i, rfl⟩; exact ⟨_, rfl⟩)
          ⟨_, rfl⟩))
  have h3' : (Game.succProbability ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun sk =>
      (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) d).bind fun ys =>
        lhsCleanBody P desc d m (idLen n) adversary n sk ys) : ℝ) ≤
      2 * Game.succProbability (lhsCoCDHExactDesc P dataDim tagDim idLen adversary n desc) := by
    exact_mod_cast h3
  dsimp only [d, m, ε2] at h2 h3'
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_mul, Game.coe_succProbability] at h1 h2 h3' h4 ⊢
  have hsum : ((1 + dataDim n : ℕ) : ℝ) / 2 ^ n +
      2 * (((2 * dataDim n + Q * (2 + tagDim n) + 2 * tagDim n : ℕ) : ℝ) / 2 ^ n) =
      ((1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ) / 2 ^ n := by
    push_cast; ring
  linarith [h1, h2, h3', h4, hsum]

/-- **Concrete adaptive unforgeability reduction**:
from `LHSSecure` to `PrimeOrderGroupFamily.CoCDH`.
Given a query budget `Q` valid on every well-formed encoded public key for every description `desc`
in `(setup n).support`, the word-level unforgeability success probability at security parameter `n`
is bounded by twice the co-CDH success probability of `lhsToCoCDHAdversary` plus statistical
simulation and birthday-collision losses. -/
theorem succProbability_lhsUnforgeabilityGame_le (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (dataDim tagDim idLen : ℕ → ℕ)
    (adversary : LHSAdversary) (n Q : ℕ)
    (hQ : ∀ desc ∈ (setup n).support, ∀ pk : LHSWordPublicKey P.G₀,
      pk.groupParameters = desc →
      pk.dataGenerators.length = dataDim n →
      (∀ g ∈ pk.dataGenerators, ∃ x : P.G₀.Carrier desc, g = P.G₀.encode desc x) →
      (∃ y : P.G₁.Carrier desc, pk.pkElement = P.G₁.encode desc y) →
      (adversary n (encLHSWordPublicKey P.G₀ pk)).IsQueryBounded Q) :
    (Game.succProbability (lhsUnforgeabilityGame P setup dataDim tagDim idLen adversary n) : ℝ) ≤
      2 * Game.succProbability (P.G₀.coCdhGame P.G₁ setup
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary) n) +
      ((1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ) / 2 ^ n +
      2 * ((Q.choose 2 : ℕ) : ℝ) / 2 ^ idLen n := by
  let err : ℝ≥0 :=
    ((1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ≥0) / 2 ^ n +
    2 * ((Q.choose 2 : ℕ) : ℝ≥0) / 2 ^ idLen n
  have hbind := succProbability_bind_le_mul_add (setup n)
    (fun desc => (ProbComp.eval (lhsWordKeyGen P dataDim n desc)).bind fun kp =>
      let d := dataDim n
      let m := tagDim n
      let gs := decode₀Fin P desc kp.publicKey.dataGenerators d
      let sk : ZMod (P.G₀.order desc) := (kp.secretKey : ZMod (P.G₀.order desc))
      let pkWord := encLHSWordPublicKey P.G₀ kp.publicKey
      (ProbOracleComp.runWith (lhsRealOracle P desc d m (idLen n) gs sk)
        (adversary n pkWord) (lhsRealInit P desc)).bind
        (lhsRealEvalForgery P desc d m kp.publicKey))
    (fun desc => ProbComp.eval (coCdhExperiment (P.G₀.order desc) (P.G₀.generator desc)
      (P.G₁.generator desc) (lhsToCoCDHAdversary P dataDim tagDim idLen adversary n desc)))
    2 err fun desc hdesc => by
      have hdesc' := succProbability_lhsUnforgeabilityDesc_le P dataDim tagDim idLen adversary n Q
        desc (hQ desc hdesc)
      simpa only [err, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_ofNat, ← add_assoc] using hdesc'
  simpa only [lhsUnforgeabilityGame, PrimeOrderGroupFamily.coCdhGame, Game.withSetup, err,
    NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, Nat.cast_ofNat, ← add_assoc] using hbind

end GameHops

end Cslib.Crypto.LinearHomomorphicSig

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM
open scoped NNReal
open Cslib.Crypto LinearHomomorphicSig

private theorem length_encLHSWordPublicKey_le (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (gs : List (List Bool)) (pkElem : List Bool) (d L₀ L₁ : ℕ)
    (hlen : gs.length = d) (hgs : ∀ g ∈ gs, g.length ≤ L₀) (hpk : pkElem.length ≤ L₁) :
    (encLHSWordPublicKey P.G₀ ⟨desc, gs, pkElem⟩).length ≤
      2 * (P.G₀.encDesc desc).length + 2 * (d * (2 * L₀ + 1)) + L₁ + 3 := by
  have hlist : (encList encBits gs).length ≤ d * (2 * L₀ + 1) := by
    rw [← hlen]
    exact length_encList_le_const_sum encBits gs L₀ fun g hg => by
      simpa only [encBits, Function.Embedding.refl_apply] using hgs g hg
  change (encProd P.G₀.encDesc (encProd (encList encBits) encBits)
    (desc, gs, pkElem)).length ≤ _
  rw [length_encProd_apply, length_encProd_apply]
  have hbits : ((encList (Function.Embedding.refl (List Bool))) gs).length =
      (encList encBits gs).length := rfl
  simp only [encBits, Function.Embedding.refl_apply]
  rw [hbits]
  omega

private theorem polynomiallyBounded_of_unary {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) : PolynomiallyBounded f := by
  obtain ⟨c, k, hle⟩ := hf.polyBounded_length.exists_le
  exact PolynomiallyBounded.of_forall_le c k fun n => by
    simpa only [encUnary_apply, List.length_replicate] using hle n

private theorem exists_queryBound_lhsPK (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (dataDim : ℕ → ℕ) (adversary : LHSAdversary)
    (hadv : IsOraclePPT encLHSWordForgery adversary)
    (hsetup : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ n, ∀ desc ∈ (setup n).support, (P.G₀.encDesc desc).length ≤ p n)
    (hd : PolynomiallyBounded dataDim) :
    ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧
      ∀ n, ∀ desc ∈ (setup n).support, ∀ pk : LHSWordPublicKey P.G₀,
        pk.groupParameters = desc →
        pk.dataGenerators.length = dataDim n →
        (∀ g ∈ pk.dataGenerators, ∃ x : P.G₀.Carrier desc, g = P.G₀.encode desc x) →
        (∃ y : P.G₁.Carrier desc, pk.pkElement = P.G₁.encode desc y) →
        (adversary n (encLHSWordPublicKey P.G₀ pk)).IsQueryBounded (Q n) := by
  obtain ⟨p, hp, hdesc⟩ := hsetup
  obtain ⟨c₀, k₀, hlen₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cA, eA, hadvB⟩ := hadv.query_bounds
  let pkLen : ℕ → ℕ := fun n =>
    2 * p n + 2 * (dataDim n * (2 * (c₀ * (p n + 1) ^ k₀) + 1)) + c₁ * (p n + 1) ^ k₁ + 3
  let Q : ℕ → ℕ := fun n => cA * (n + pkLen n + 2) ^ eA
  refine ⟨Q, by fun_prop, fun n desc hdMem pk hpar hlen hgs hpk => ?_⟩
  have hdl := hdesc n desc hdMem
  have hgsLen : ∀ g ∈ pk.dataGenerators, g.length ≤ c₀ * (p n + 1) ^ k₀ := fun g hg => by
    obtain ⟨x, rfl⟩ := hgs g hg
    exact (hlen₀ desc x).trans
      (Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k₀))
  have hpkLen : pk.pkElement.length ≤ c₁ * (p n + 1) ^ k₁ := by
    obtain ⟨y, hy⟩ := hpk
    rw [hy]
    exact (hlen₁ desc y).trans
      (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.add_le_add_right hdl 1) k₁))
  have hwordLen : (encLHSWordPublicKey P.G₀ pk).length ≤ pkLen n := by
    rcases pk with ⟨desc', gs', pkElem'⟩
    dsimp only at hpar hlen
    rw [hpar]
    refine (length_encLHSWordPublicKey_le P desc gs' pkElem' (dataDim n)
      (c₀ * (p n + 1) ^ k₀) (c₁ * (p n + 1) ^ k₁) hlen
      (by simpa only [hpar] using hgsLen) hpkLen).trans ?_
    dsimp only [pkLen]
    omega
  exact (hadvB n (encLHSWordPublicKey P.G₀ pk)).1.mono
    (Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) eA))

/-- Adaptive ROM unforgeability (`LHSSecure`) of the word-level linearly homomorphic signature
scheme under the co-CDH assumption `P.G₀.CoCDH P.G₁ setup`, for polynomial-time parameter
schedules where `1 / 2 ^ idLen n` is negligible and every description in `(setup n).support` has
encoding length bounded by a fixed polynomial in `n`. -/
theorem CoCDH.lhsSecure (P : DecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {dataDim tagDim idLen : ℕ → ℕ}
    (hcoCDH : P.G₀.CoCDH P.G₁ setup)
    (hsetup : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ n, ∀ desc ∈ (setup n).support, (P.G₀.encDesc desc).length ≤ p n)
    (hd : ComputableInPolyTime dataDim encUnary encUnary)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    (hidNeg : Negligible fun n => (1 / 2 ^ idLen n : ℝ≥0)) :
    LHSSecure P setup dataDim tagDim idLen := by
  intro adversary hadv
  have hdPoly := polynomiallyBounded_of_unary hd
  have hmPoly := polynomiallyBounded_of_unary hm
  obtain ⟨Q, hQPoly, hQ⟩ := exists_queryBound_lhsPK P setup dataDim adversary hadv hsetup hdPoly
  have hredPPT := isPPT_lhsToCoCDHAdversary P hd hm hidLen hadv
  have hco := hcoCDH _ hredPPT
  have hnumPoly : PolynomiallyBounded fun n =>
      1 + 5 * dataDim n + 2 * Q n * (2 + tagDim n) + 4 * tagDim n := by fun_prop
  have herr1 : Negligible fun n =>
      ((1 + 5 * dataDim n + 2 * Q n * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ≥0) / 2 ^ n :=
    hnumPoly.negligible_div_two_pow
  have herr2 : Negligible fun n => 2 * ((Q n).choose 2 : ℝ≥0) / 2 ^ idLen n := by
    have hmul := (hidNeg.mul_polynomiallyBounded hQPoly.choose_two).const_mul 2
    refine negligible_of_le hmul fun n => ?_
    exact le_of_eq (by ring)
  have htot : Negligible fun n =>
      2 * Game.succProbability (P.G₀.coCdhGame P.G₁ setup
        (lhsToCoCDHAdversary P dataDim tagDim idLen adversary) n) +
      ((1 + 5 * dataDim n + 2 * Q n * (2 + tagDim n) + 4 * tagDim n : ℕ) : ℝ≥0) / 2 ^ n +
      2 * ((Q n).choose 2 : ℝ≥0) / 2 ^ idLen n :=
    ((hco.const_mul 2).add herr1).add herr2
  refine negligible_of_le htot fun n => ?_
  have hle := succProbability_lhsUnforgeabilityGame_le P setup dataDim tagDim idLen adversary
    n (Q n) (hQ n)
  exact_mod_cast hle

/-- Adaptive ROM unforgeability (`LHSSecure`) of the word-level linearly homomorphic signature
scheme for a deterministic family of group descriptions `description : ℕ → P.G₀.Desc` whose
encoded length is polynomially bounded in `n`. -/
theorem CoCDH.lhsSecure_of_description (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) {dataDim tagDim idLen : ℕ → ℕ}
    (hcoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    (hd : ComputableInPolyTime dataDim encUnary encUnary)
    (hm : ComputableInPolyTime tagDim encUnary encUnary)
    (hidLen : ComputableInPolyTime idLen encUnary encUnary)
    (hidNeg : Negligible fun n => (1 / 2 ^ idLen n : ℝ≥0)) :
    LHSSecure P (fun n => PMF.pure (description n)) dataDim tagDim idLen :=
  CoCDH.lhsSecure P _ hcoCDH
    ⟨_, hdescription, fun n desc hmem => by
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hmem
      exact hmem ▸ le_rfl⟩
    hd hm hidLen hidNeg

end Cslib.Crypto.PrimeOrderGroupFamily
