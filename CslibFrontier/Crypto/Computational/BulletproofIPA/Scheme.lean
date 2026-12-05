/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Crypto.Protocols.BulletproofIPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Word-Level Bulletproofs Inner-Product Argument (IPA) and Polynomial-Time Certificates

Word-level realization of the Bulletproofs inner-product argument (IPA) from
`CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`:

1. **Word-level data types and encodings (`IPAGensWord`, `IPAWitnessWord`, `IPARoundWord`,
   `IPAProofWord`):** bit-string and natural-number structures with `enc_structure` certificates
   and exact conversion maps (`IPAGens.toWord`, `IPAWitness.toWord`, `IPARound.toWord`,
   `IPAProof.toWord`).
2. **Generator setup sampling (`ipaSampleGensWord`, `ipaIdealGensLaw`):** fair-coin strict PPT
   word generator sampling (`isPPTOn_ipaSampleGensWord`) within statistical distance
   `(2 * len + 1) / 2 ^ n` of exact independent uniform generators (`closeTo_ipaSampleGensWord`).
3. **Word-level arithmetic and single-step operations (`invModNat`, `dotProductNat`,
   `groupMsmWord`, `ipaCommitWord`, `ipaCrossTermsWord`, `ipaFoldGeneratorsWord`,
   `ipaFoldWitnessWord`, `ipaFoldTargetWord`):** uniform `ComputableInPolyTime` certificates on
   valid group-element encodings and exact algebraic bridges to `Protocols.BulletproofIPA`.
4. **Word-level `k`-round verifier and prover (`ipaVerifyWord`, `ipaProveWord`):** uniform
   `ComputableInPolyTime` multi-round verification and scalar-matrix prover with exact completeness
   (`ipaVerifyWord_ipaProveWord_eq_true`) and faithfulness to `ipaVerify` and `ipaProve`.
5. **Pure-scalar 4-transcript step extractor (`IPABasisDecompWord`, `IPAExtractResultWord`,
   `ipaExtractStepWord`):** uniform `ComputableInPolyTime` 3-of-4 Lagrange Vandermonde inversion
   and 4th-transcript consistency check returning either an opening witness or a `DLRelation`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped ENNReal NNReal BigOperators

section WordTypes

/-- Word-level Pedersen vector generators `(g, h, u)` over a prime-order group family. -/
@[ext] structure IPAGensWord where
  /-- Encoded generators for the left witness vector `a`. -/
  g : List (List Bool)
  /-- Encoded generators for the right witness vector `b`. -/
  h : List (List Bool)
  /-- Encoded generator for the inner-product scalar `dotProduct a b`. -/
  u : List Bool
  deriving DecidableEq

/-- Word-level witness pair `(a, b)` with natural-number coordinates read modulo `F.order d`. -/
@[ext] structure IPAWitnessWord where
  /-- Left witness coordinates. -/
  a : List ℕ
  /-- Right witness coordinates. -/
  b : List ℕ
  deriving DecidableEq

/-- Word-level cross-term commitment pair `(L, R)` for one halving round. -/
@[ext] structure IPARoundWord where
  /-- Encoded cross-term commitment `L`. -/
  leftCommit : List Bool
  /-- Encoded cross-term commitment `R`. -/
  rightCommit : List Bool
  deriving DecidableEq

/-- Word-level `k`-round recursive IPA proof transcript. -/
@[ext] structure IPAProofWord where
  /-- Round-by-round cross-term commitments `(L, R)`. -/
  rounds : List IPARoundWord
  /-- Final reduced scalar `a_0`. -/
  finalA : ℕ
  /-- Final reduced scalar `b_0`. -/
  finalB : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `IPAGensWord`. -/
enc_structure encIPAGensWord : IPAGensWord where
  g : (encList encBits),
  h : (encList encBits),
  u : encBits

/-- Bit-string encoding of `IPAWitnessWord`. -/
enc_structure encIPAWitnessWord : IPAWitnessWord where
  a : (encList encNat),
  b : (encList encNat)

/-- Bit-string encoding of `IPARoundWord`. -/
enc_structure encIPARoundWord : IPARoundWord where
  leftCommit : encBits,
  rightCommit : encBits

/-- Bit-string encoding of `IPAProofWord`. -/
enc_structure encIPAProofWord : IPAProofWord where
  rounds : (encList encIPARoundWord),
  finalA : encNat,
  finalB : encNat

/-- Convert typed IPA generators into `IPAGensWord` via `F.encode d`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPAGens.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) {n : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) n) : IPAGensWord where
  g := List.ofFn fun i => F.encode d (gens.g i)
  h := List.ofFn fun i => F.encode d (gens.h i)
  u := F.encode d gens.u

/-- Convert a typed `ZMod q` witness pair into `IPAWitnessWord` via `ZMod.val`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPAWitness.toWord
    {q n : ℕ} (w : IPAWitness (ZMod q) n) : IPAWitnessWord where
  a := List.ofFn fun i => (w.a i).val
  b := List.ofFn fun i => (w.b i).val

/-- Convert a typed IPA round pair `(L, R)` into `IPARoundWord` via `F.encode d`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPARound.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) (rnd : IPARound (F.Carrier d)) : IPARoundWord where
  leftCommit := F.encode d rnd.L
  rightCommit := F.encode d rnd.R

/-- Convert a typed `k`-round IPA proof into `IPAProofWord`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPAProof.toWord
    (F : PrimeOrderGroupFamily) (d : F.Desc) {k : ℕ}
    (pf : IPAProof (ZMod (F.order d)) (F.Carrier d) k) : IPAProofWord where
  rounds := List.ofFn fun i => IPARound.toWord F d (pf.rounds i)
  finalA := pf.finalA.val
  finalB := pf.finalB.val

/-- Valid word-level IPA generators modulo `F.encode d`: matching lengths and every element lies
in `Set.range (F.encode d)`. -/
@[expose] def IPAGensWord.IsValid (F : PrimeOrderGroupFamily) (d : F.Desc)
    (gens : IPAGensWord) : Prop :=
  gens.g.length = gens.h.length ∧
    (∀ x ∈ gens.g, x ∈ Set.range (F.encode d)) ∧
    (∀ x ∈ gens.h, x ∈ Set.range (F.encode d)) ∧
    gens.u ∈ Set.range (F.encode d)

theorem isValid_toWord (F : PrimeOrderGroupFamily) (d : F.Desc) {n : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) n) :
    (gens.toWord F d).IsValid F d := by
  refine ⟨by simp [IPAGens.toWord], ?_, ?_, ⟨gens.u, rfl⟩⟩
  · intro x hx
    simp only [IPAGens.toWord, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨gens.g i, rfl⟩
  · intro x hx
    simp only [IPAGens.toWord, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨gens.h i, rfl⟩

/-- `IPAGens.toWord F d` is injective on `IPAGens (ZMod (F.order d)) (F.Carrier d) n`. -/
theorem toWord_injective (F : PrimeOrderGroupFamily) (d : F.Desc) (n : ℕ) :
    Function.Injective (IPAGens.toWord F d (n := n)) := by
  intro g₁ g₂ h
  have hg := List.ofFn_injective (congrArg IPAGensWord.g h)
  have hh := List.ofFn_injective (congrArg IPAGensWord.h h)
  have hu := F.encode_injective d (congrArg IPAGensWord.u h)
  cases g₁; cases g₂; congr 1
  · exact funext fun i => F.encode_injective d (congrFun hg i)
  · exact funext fun i => F.encode_injective d (congrFun hh i)

end WordTypes

section GeneratorSampling

variable (F : PrimeOrderGroupFamily)

/-- Build `IPAGensWord` of length `len` from `2 * len + 1` natural-number exponents. -/
@[expose] def ipaGensFromExps (d : F.Desc) (len : ℕ) (exps : List ℕ) : IPAGensWord :=
  let gWord := F.encode d (F.generator d)
  let gExps := exps.take len
  let hExps := (exps.drop len).take len
  let uExp := exps.getD (2 * len) 0
  ⟨gExps.map fun e => F.smul (d, e, gWord),
    hExps.map fun e => F.smul (d, e, gWord),
    F.smul (d, uExp, gWord)⟩

/-- Convert `(2 * len + 1)` `ZMod (F.order d)` exponents into typed `IPAGens`. -/
@[expose] def ipaGensOfExps (d : F.Desc) (len : ℕ) (exps : Fin (2 * len + 1) → ZMod (F.order d)) :
    IPAGens (ZMod (F.order d)) (F.Carrier d) len where
  g i := (exps ⟨i.val, by omega⟩) • F.generator d
  h i := (exps ⟨len + i.val, by omega⟩) • F.generator d
  u := (exps ⟨2 * len, by omega⟩) • F.generator d

theorem ipaGensFromExps_ofFn (d : F.Desc) (len : ℕ) (exps : Fin (2 * len + 1) → ℕ) :
    F.ipaGensFromExps d len (List.ofFn exps) =
      (F.ipaGensOfExps d len (fun i => (exps i : ZMod (F.order d)))).toWord F d := by
  apply IPAGensWord.ext
  · apply List.ext_getElem
    · simp only [ipaGensFromExps, IPAGens.toWord, List.length_map, List.length_take,
        List.length_ofFn]
      omega
    · intro i _ hi₂
      simp only [ipaGensFromExps, ipaGensOfExps, IPAGens.toWord, List.getElem_map,
        List.getElem_take, List.getElem_ofFn, F.smul_encode]
  · apply List.ext_getElem
    · simp only [ipaGensFromExps, IPAGens.toWord, List.length_map, List.length_take,
        List.length_drop, List.length_ofFn]
      omega
    · intro i _ hi₂
      simp only [ipaGensFromExps, ipaGensOfExps, IPAGens.toWord, List.getElem_map,
        List.getElem_take, List.getElem_drop, List.getElem_ofFn, F.smul_encode]
  · simp only [ipaGensFromExps, ipaGensOfExps, IPAGens.toWord, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dite_eq_left (by omega : 2 * len < 2 * len + 1), Option.getD_some,
      F.smul_encode]

theorem computableInPolyTime_ipaGensFromExps :
    ComputableInPolyTime
      (fun p : (F.Desc × ℕ) × List ℕ => F.ipaGensFromExps p.1.1 p.1.2 p.2)
      (encProd (encProd F.encDesc encUnary) (encList encNat)) encIPAGensWord := by
  let E := encProd (encProd F.encDesc encUnary) (encList encNat)
  have hd : ComputableInPolyTime (fun p : (F.Desc × ℕ) × List ℕ => p.1.1) E F.encDesc := by
    fun_prop
  have hlen : ComputableInPolyTime (fun p : (F.Desc × ℕ) × List ℕ => p.1.2) E encUnary := by
    fun_prop
  have hexps : ComputableInPolyTime (fun p : (F.Desc × ℕ) × List ℕ => p.2) E (encList encNat) := by
    fun_prop
  have hf : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × List ℕ) × ℕ =>
        F.smul (q.1.1.1, q.2, F.encode q.1.1.1 (F.generator q.1.1.1)))
      (encProd E encNat) encBits := by
    fun_prop
  have hg := ComputableInPolyTime.mapWith hf .id'
    (ComputableInPolyTime.listTakeWithInput hexps hlen)
  have hh := ComputableInPolyTime.mapWith hf .id'
    (ComputableInPolyTime.listTakeWithInput
      (ComputableInPolyTime.listDropWithInput hexps hlen) hlen)
  have hidx : ComputableInPolyTime (fun p : (F.Desc × ℕ) × List ℕ => 2 * p.1.2) E encUnary :=
    (ComputableInPolyTime.unary_add.comp (hlen.prod hlen)).of_enc_eq fun _ => by simp [Nat.two_mul]
  have hget := ComputableInPolyTime.listGetDWithInput (fallback := 0) hexps hidx
  have hu := computableInPolyTime_smul_comp hd hget (computableInPolyTime_encode_generator hd)
  exact (encIPAGensWord_mk_polyTime hg hh hu).of_enc_eq fun _ => rfl

/-- Sample `2 * len + 1` exponents with `F.sampleExp n d` and build encoded IPA generators. -/
@[expose] noncomputable def ipaSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) :
    ProbComp IPAGensWord := do
  let exps ← OracleComp.replicate (2 * len + 1) (F.sampleExp n d)
  return F.ipaGensFromExps d len exps

/-- Fair-coin IPA generator sampling is uniform strict PPT in `(1^n, d, 1^len)`. -/
theorem isPPTOn_ipaSampleGensWord :
    IsPPTOn (encProd encUnary (encProd F.encDesc encUnary)) encIPAGensWord
      (fun input => F.ipaSampleGensWord input.1 input.2.1 input.2.2) := by
  let E := encProd encUnary (encProd F.encDesc encUnary)
  have hn : ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ => x.1) E encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ => x.2.1) E F.encDesc := by fun_prop
  have hlen : ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ => x.2.2) E encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ => 2 * x.2.2) E encUnary :=
    (ComputableInPolyTime.unary_add.comp (hlen.prod hlen)).of_enc_eq fun _ => by simp [Nat.two_mul]
  have hcnt : ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ => 2 * x.2.2 + 1) E encUnary :=
    ComputableInPolyTime.unary_add.comp (h2.prod (.const 1))
  have hs := (F.isPPTOn_sampleExp hn hd).replicate hcnt
  have hfst : ComputableInPolyTime (fun p : (ℕ × F.Desc × ℕ) × List ℕ => ((p.1.2.1, p.1.2.2), p.2))
      (encProd E (encList encNat)) (encProd (encProd F.encDesc encUnary) (encList encNat)) := by
    fun_prop
  have hf : ComputableInPolyTime (fun p : (ℕ × F.Desc × ℕ) × List ℕ =>
      F.ipaGensFromExps p.1.2.1 p.1.2.2 p.2) (encProd E (encList encNat)) encIPAGensWord :=
    (F.computableInPolyTime_ipaGensFromExps.comp hfst).of_enc_eq fun _ => rfl
  have hmap := hs.map_with (f := fun x exps => F.ipaGensFromExps x.2.1 x.2.2 exps) hf
  refine hmap.congr fun x => ?_
  simp only [ipaSampleGensWord, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.map, Function.comp_def]

/-- Every supported word vector output of `ipaSampleGensWord` is a valid `IPAGens.toWord`
of length `len`. -/
theorem mem_support_ipaSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) {gw : IPAGensWord}
    (hgw : gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d len)).support) :
    ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) len, gw = gens.toWord F d := by
  simp only [ipaSampleGensWord, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hgw
  obtain ⟨exps, hexps, rfl⟩ := hgw
  obtain ⟨hlen, _⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hexps
  let v : Fin (2 * len + 1) → ℕ := fun i => exps.getD i.val 0
  have hv : List.ofFn v = exps := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i _ hi₂
      rw [List.getElem_ofFn]
      dsimp only [v]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
  refine ⟨F.ipaGensOfExps d len (fun i => (v i : ZMod (F.order d))), ?_⟩
  rw [← F.ipaGensFromExps_ofFn d len v, hv]

/-- Exact independent uniform IPA generator law over `F.Carrier d`. -/
@[expose] noncomputable def ipaIdealGensLaw (d : F.Desc) (len : ℕ) :
    PMF (IPAGens (ZMod (F.order d)) (F.Carrier d) len) :=
  (PMF.uniformOfFintype (Fin (2 * len + 1) → ZMod (F.order d))).map (F.ipaGensOfExps d len)

open Classical in
/-- Fair-coin `ipaSampleGensWord` is within statistical distance `(2 * len + 1) / 2 ^ n` of the
exact uniform `ipaIdealGensLaw`. -/
theorem closeTo_ipaSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) :
    CloseTo ((F.ipaIdealGensLaw d len).map (fun gens => gens.toWord F d))
      (ProbComp.eval (F.ipaSampleGensWord n d len))
      ((2 * len + 1 : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  refine Game.closeTo_of_advantage_decide_le fun E => ?_
  rw [Game.advantage_comm]
  have h1 : ProbComp.eval (F.ipaSampleGensWord n d len) =
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) (2 * len + 1)).map
        (fun a => F.ipaGensFromExps d len (List.ofFn a)) := by
    simp only [ipaSampleGensWord, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_replicate_iid, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  have h2 : (F.ipaIdealGensLaw d len).map (fun gens => gens.toWord F d) =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) (2 * len + 1)).map
        (fun a => (F.ipaGensOfExps d len a).toWord F d) := by
    simp only [ipaIdealGensLaw, PMF.map_comp, PMF.iid_uniformOfFintype]
    rfl
  rw [h1, h2, PMF.map, PMF.map]
  simp only [← PMF.bind_pure_comp, Function.comp_def, F.ipaGensFromExps_ofFn]
  have h := F.advantage_bind_iid_sampleExp_le n d (2 * len + 1)
    (fun a => PMF.pure (decide ((F.ipaGensOfExps d len a).toWord F d ∈ E)))
  simpa using h

end GeneratorSampling

section WordArithmetic

variable (F : PrimeOrderGroupFamily)

/-- Multiplicative inverse modulo prime `q`, computed via Fermat's little theorem. -/
@[expose] def invModNat (q x : ℕ) : ℕ :=
  (x % q) ^ (q - 2) % q

/-- Modulo a prime `q`, `invModNat q x` equals `(x : ZMod q)⁻¹` whenever `(x : ZMod q) ≠ 0`. -/
theorem invModNat_cast {q : ℕ} [Fact q.Prime] {x : ℕ} (hx : (x : ZMod q) ≠ 0) :
    (invModNat q x : ZMod q) = (x : ZMod q)⁻¹ := by
  simp only [invModNat, ZMod.natCast_mod, Nat.cast_pow]
  exact ZMod.pow_card_sub_two_eq_inv hx

private lemma invModNat_unit_val {q : ℕ} (hq : q.Prime) (x : (ZMod q)ˣ) :
    invModNat q x.val.val = (x⁻¹ : _).val.val := by
  suffices h : ∀ [Fact q.Prime], invModNat q x.val.val = (x⁻¹ : _).val.val from @h ⟨hq⟩
  intro _
  have hx0 : ((x.val.val : ℕ) : ZMod q) = x.val := ZMod.natCast_zmod_val x.val
  have hlt : invModNat q x.val.val < q := by simp only [invModNat]; exact Nat.mod_lt _ hq.pos
  have hc := invModNat_cast (q := q) (x := x.val.val) (by rw [hx0]; exact x.ne_zero)
  rw [hx0, ← Units.val_inv_eq_inv_val] at hc
  have hv := congrArg ZMod.val hc
  rwa [ZMod.val_natCast_of_lt hlt] at hv

/-- Modular dot product `∑ a_i * b_i % q` on natural-number lists. -/
@[expose] def dotProductNat (q : ℕ) (a b : List ℕ) : ℕ :=
  (a.zip b).foldl (fun acc p => (acc + p.1 * p.2) % q) 0

@[fun_prop]
theorem computableInPolyTime_invModNat {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => invModNat (F.order (d a)) (x a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  exact .binary_powMod (.binary_mod' hx hq) (.binary_sub' hq (.const 2)) hq
    fun a => (F.prime_order (d a)).pos

@[fun_prop]
theorem computableInPolyTime_dotProductNat {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {u v : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (hv : ComputableInPolyTime v enc (encList encNat)) :
    ComputableInPolyTime (fun a => dotProductNat (F.order (d a)) (u a) (v a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encProd encNat encNat) (encL := encList (encProd encNat encNat))
    (encB := encNat) (encP := encNat)
    (par := fun a => F.order (d a)) (list := fun a => (u a).zip (v a)) (init := fun _ => 0)
    (step := fun q acc p => (acc + p.1 * p.2) % q) hq (by fun_prop) (.const 0)
    (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' (by fun_prop)
        (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop))) (by fun_prop))
    (growth := fun a => (encNat (F.order (d a))).length) hq.polyBounded_length ?_
  intro a state value _
  have hlt := Nat.mod_lt (state + value.1 * value.2) (F.prime_order (d a)).pos
  simp only [encNat_apply, Nat.size_eq_bits_len] at *
  exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

private theorem foldl_dotProductNat_cast (q : ℕ) (l : List (ℕ × ℕ)) (init : ℕ) :
    ((l.foldl (fun acc p => (acc + p.1 * p.2) % q) init : ℕ) : ZMod q) =
      (init : ZMod q) + (l.map fun p => (p.1 : ZMod q) * p.2).sum := by
  induction l generalizing init with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_mul, add_assoc]

theorem dotProductNat_ofFn (q n : ℕ) [NeZero q] (a b : Fin n → ZMod q) :
    (dotProductNat q (List.ofFn fun i => (a i).val) (List.ofFn fun i => (b i).val) : ZMod q) =
      dotProduct a b := by
  rw [dotProductNat, foldl_dotProductNat_cast]
  simp only [Nat.cast_zero, zero_add, dotProduct]
  have hzip : (List.ofFn fun i => (a i).val).zip (List.ofFn fun i => (b i).val) =
      List.ofFn fun i => ((a i).val, (b i).val) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_zip, List.length_ofFn, min_self] at hi
    simp only [List.getElem_zip, List.getElem_ofFn]
  rw [hzip, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Function.comp_apply, ZMod.natCast_zmod_val]

/-- Multi-scalar group multiplication on encoded element words and natural-number scalars. -/
@[expose] def groupMsmWord (d : F.Desc) (scalars : List ℕ) (elems : List (List Bool)) : List Bool :=
  (scalars.zip elems).foldl (fun acc p => F.add (d, acc, F.smul (d, p.1, p.2))) (F.encode d 0)

private theorem foldl_groupMsmWord_encode (d : F.Desc) (pairs : List (ℕ × F.Carrier d))
    (init : F.Carrier d) :
    (pairs.map fun p => (p.1, F.encode d p.2)).foldl
        (fun acc p => F.add (d, acc, F.smul (d, p.1, p.2))) (F.encode d init) =
      F.encode d (init + (pairs.map fun p => (p.1 : ZMod (F.order d)) • p.2).sum) := by
  induction pairs generalizing init with
  | nil => simp
  | cons p pairs ih =>
    rw [List.map_cons, List.foldl_cons, F.smul_encode, F.add_encode, ih, List.map_cons,
      List.sum_cons, add_assoc]

theorem groupMsmWord_ofFn (d : F.Desc) {n : ℕ} (s : Fin n → ZMod (F.order d))
    (g : Fin n → F.Carrier d) :
    F.groupMsmWord d (List.ofFn fun i => (s i).val) (List.ofFn fun i => F.encode d (g i)) =
      F.encode d (∑ i : Fin n, s i • g i) := by
  rw [groupMsmWord]
  have hzip : (List.ofFn fun i => (s i).val).zip (List.ofFn fun i => F.encode d (g i)) =
      (List.ofFn fun i => ((s i).val, g i)).map fun p => (p.1, F.encode d p.2) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_zip, List.length_ofFn, min_self] at hi
    simp only [List.getElem_zip, List.getElem_map, List.getElem_ofFn]
  rw [hzip, foldl_groupMsmWord_encode, zero_add, List.map_ofFn, List.sum_ofFn]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp

theorem computableInPolyTime_groupMsmWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {scalars : α → List ℕ} {elems : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hscalars : ComputableInPolyTime scalars enc (encList encNat))
    (helems : ComputableInPolyTime elems enc (encList encBits))
    (hvalid : ∀ a, ∀ e ∈ elems a, e ∈ Set.range (F.encode (d a))) :
    ComputableInPolyTime (fun a => F.groupMsmWord (d a) (scalars a) (elems a)) enc encBits := by
  obtain ⟨c, k, hlen⟩ := F.exists_length_encode_le
  have hfold := (ComputableInPolyTime.foldlWith_spec
    (encA := encProd encNat encBits) (encL := encList (encProd encNat encBits))
    (encB := encBits) (encP := F.encDesc)
    (par := d) (list := fun a => (scalars a).zip (elems a))
    (init := fun a => F.encode (d a) 0)
    (step := fun d' acc p => F.add (d', acc, F.smul (d', p.1, p.2)))
    hd (by fun_prop) (computableInPolyTime_encode_zero hd) (by fun_prop)
    (fun a _ state => state ∈ Set.range (F.encode (d a)))
    (fun a => ⟨0, rfl⟩)
    (by
      rintro a consumed _ ⟨s, e⟩ hprefix ⟨g, rfl⟩
      have hmem : (s, e) ∈ (scalars a).zip (elems a) :=
        hprefix.subset (List.mem_append_right _ (List.mem_singleton_self _))
      have he : e ∈ elems a := (List.of_mem_zip hmem).2
      obtain ⟨x, rfl⟩ := hvalid a e he
      exact ⟨g + (s : ZMod (F.order (d a))) • x, by simp [F.smul_encode, F.add_encode]⟩)
    (size := fun a => c * ((F.encDesc (d a)).length + 1) ^ k)
    ((PolyBounded.const c).mul ((hd.polyBounded_length.add (.const 1)).pow k))
    (by rintro a _ _ _ ⟨g, rfl⟩; simpa using hlen (d a) g)).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Word-level Pedersen vector commitment `ipaCommit gens w`. -/
@[expose] def ipaCommitWord (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) : List Bool :=
  let gSum := F.groupMsmWord d w.a gens.g
  let hSum := F.groupMsmWord d w.b gens.h
  let z := dotProductNat (F.order d) w.a w.b
  F.add (d, F.add (d, gSum, hSum), F.smul (d, z, gens.u))

theorem ipaCommitWord_toWord (d : F.Desc) {n : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) n)
    (w : IPAWitness (ZMod (F.order d)) n) :
    F.ipaCommitWord d (gens.toWord F d) w.toWord = F.encode d (ipaCommit gens w) := by
  simp only [ipaCommitWord, IPAGens.toWord, IPAWitness.toWord,
    F.groupMsmWord_ofFn, F.add_encode, F.smul_encode, dotProductNat_ofFn, ipaCommit]

theorem computableInPolyTime_ipaCommitWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hvalid : ∀ a, (gens a).IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.ipaCommitWord (d a) (gens a) (w a)) enc encBits := by
  have hg := encIPAGensWord_g_polyTime hgens
  have hh := encIPAGensWord_h_polyTime hgens
  have hu := encIPAGensWord_u_polyTime hgens
  have ha := encIPAWitnessWord_a_polyTime hw
  have hb := encIPAWitnessWord_b_polyTime hw
  have hgSum := F.computableInPolyTime_groupMsmWord_on hd ha hg (fun a e he => (hvalid a).2.1 e he)
  have hhSum := F.computableInPolyTime_groupMsmWord_on hd hb hh
    (fun a e he => (hvalid a).2.2.1 e he)
  have hz := F.computableInPolyTime_dotProductNat hd ha hb
  have hf : ComputableInPolyTime (fun a => F.ipaCommitWord (d a) (gens a) (w a)) enc encBits := by
    dsimp only [ipaCommitWord]
    fun_prop
  exact hf

end WordArithmetic

section SingleStepWordOps

variable (F : PrimeOrderGroupFamily)

/-- Half of `n` computed directly in unary as a count over `List.range n`. -/
@[expose] def unaryHalf (n : ℕ) : ℕ :=
  (List.range n).countP fun i => decide (2 * i + 1 < n)

theorem unaryHalf_eq (n : ℕ) : unaryHalf n = n / 2 := by
  unfold unaryHalf
  have hn : n = n / 2 + (n - n / 2) := by omega
  rw [show List.range n = List.range (n / 2 + (n - n / 2)) from congrArg List.range hn]
  rw [List.range_add, List.countP_append,
    List.countP_eq_length.mpr (by intro i hi; simp only [List.mem_range] at hi; simp; omega)]
  have hzero : (List.map (fun x => n / 2 + x) (List.range (n - n / 2))).countP
      (fun i => decide (2 * i + 1 < n)) = 0 :=
    List.countP_eq_zero.mpr fun i hi => by
      simp only [List.mem_map, List.mem_range] at hi
      obtain ⟨j, _, rfl⟩ := hi
      simp; omega
  rw [hzero, Nat.add_zero, List.length_range]

@[fun_prop]
theorem computableInPolyTime_unaryHalf :
    ComputableInPolyTime unaryHalf encUnary encUnary := by
  unfold unaryHalf
  fun_prop

/-- Word-level single-round cross-term commitments `(L, R)`. -/
@[expose] def ipaCrossTermsWord (d : F.Desc) (gens : IPAGensWord)
    (w : IPAWitnessWord) : IPARoundWord :=
  let m := unaryHalf gens.g.length
  let q := F.order d
  let aL := w.a.take m
  let aR := w.a.drop m
  let bL := w.b.take m
  let bR := w.b.drop m
  let gL := gens.g.take m
  let gR := gens.g.drop m
  let hL := gens.h.take m
  let hR := gens.h.drop m
  let cL := F.add (d, F.add (d, F.groupMsmWord d aL gR, F.groupMsmWord d bR hL),
    F.smul (d, dotProductNat q aL bR, gens.u))
  let cR := F.add (d, F.add (d, F.groupMsmWord d aR gL, F.groupMsmWord d bL hR),
    F.smul (d, dotProductNat q aR bL, gens.u))
  ⟨cL, cR⟩

private theorem take_ofFn_half {α : Type*} {k : ℕ} (f : Fin (2 ^ (k + 1)) → α) :
    (List.ofFn f).take (2 ^ k) = List.ofFn (fun i : Fin (2 ^ k) => f (leftIdx i)) := by
  apply List.ext_getElem
  · rw [List.length_take, List.length_ofFn, List.length_ofFn]
    exact Nat.min_eq_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
  · intro i _ hi₂
    have hi : i < 2 ^ k := by simpa using hi₂
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    rfl

private theorem drop_ofFn_half {α : Type*} {k : ℕ} (f : Fin (2 ^ (k + 1)) → α) :
    (List.ofFn f).drop (2 ^ k) = List.ofFn (fun i : Fin (2 ^ k) => f (rightIdx i)) := by
  apply List.ext_getElem
  · rw [List.length_drop, List.length_ofFn, List.length_ofFn, Nat.pow_succ, Nat.mul_two,
      Nat.add_sub_cancel]
  · intro i _ hi₂
    have hi : i < 2 ^ k := by simpa using hi₂
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    rfl

theorem ipaCrossTermsWord_toWord (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1))) :
    F.ipaCrossTermsWord d (gens.toWord F d) w.toWord =
      IPARound.toWord F d (ipaCrossTerms gens w) := by
  have hm : unaryHalf (2 ^ (k + 1)) = 2 ^ k := by
    rw [unaryHalf_eq, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  simp only [ipaCrossTermsWord, IPAGens.toWord, IPAWitness.toWord, List.length_ofFn, hm,
    take_ofFn_half, drop_ofFn_half]
  apply IPARoundWord.ext
  · simp only [IPARound.toWord]
    have hL :
        F.add (d, F.add (d,
            F.groupMsmWord d (List.ofFn fun i => (w.a (leftIdx i)).val)
              (List.ofFn fun i => F.encode d (gens.g (rightIdx i))),
            F.groupMsmWord d (List.ofFn fun i => (w.b (rightIdx i)).val)
              (List.ofFn fun i => F.encode d (gens.h (leftIdx i)))),
          F.smul (d, dotProductNat (F.order d)
              (List.ofFn fun i => (w.a (leftIdx i)).val)
              (List.ofFn fun i => (w.b (rightIdx i)).val),
            F.encode d gens.u)) =
        F.encode d ((ipaCrossTerms gens w).L) := by
      simp only [F.groupMsmWord_ofFn, dotProductNat_ofFn, F.smul_encode, F.add_encode,
        ipaCrossTerms]
      rfl
    exact hL
  · simp only [IPARound.toWord]
    have hR :
        F.add (d, F.add (d,
            F.groupMsmWord d (List.ofFn fun i => (w.a (rightIdx i)).val)
              (List.ofFn fun i => F.encode d (gens.g (leftIdx i))),
            F.groupMsmWord d (List.ofFn fun i => (w.b (leftIdx i)).val)
              (List.ofFn fun i => F.encode d (gens.h (rightIdx i)))),
          F.smul (d, dotProductNat (F.order d)
              (List.ofFn fun i => (w.a (rightIdx i)).val)
              (List.ofFn fun i => (w.b (leftIdx i)).val),
            F.encode d gens.u)) =
        F.encode d ((ipaCrossTerms gens w).R) := by
      simp only [F.groupMsmWord_ofFn, dotProductNat_ofFn, F.smul_encode, F.add_encode,
        ipaCrossTerms]
      rfl
    exact hR

theorem computableInPolyTime_ipaCrossTermsWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hvalid : ∀ a, (gens a).IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.ipaCrossTermsWord (d a) (gens a) (w a))
      enc encIPARoundWord := by
  have hg := encIPAGensWord_g_polyTime hgens
  have hh := encIPAGensWord_h_polyTime hgens
  have hu := encIPAGensWord_u_polyTime hgens
  have ha := encIPAWitnessWord_a_polyTime hw
  have hb := encIPAWitnessWord_b_polyTime hw
  have hm : ComputableInPolyTime (fun a => unaryHalf (gens a).g.length) enc encUnary := by
    fun_prop
  have haL := ComputableInPolyTime.listTakeWithInput ha hm
  have haR := ComputableInPolyTime.listDropWithInput ha hm
  have hbL := ComputableInPolyTime.listTakeWithInput hb hm
  have hbR := ComputableInPolyTime.listDropWithInput hb hm
  have hgL := ComputableInPolyTime.listTakeWithInput hg hm
  have hgR := ComputableInPolyTime.listDropWithInput hg hm
  have hhL := ComputableInPolyTime.listTakeWithInput hh hm
  have hhR := ComputableInPolyTime.listDropWithInput hh hm
  have hm1 := F.computableInPolyTime_groupMsmWord_on hd haL hgR
    (fun a e he => (hvalid a).2.1 e (List.mem_of_mem_drop he))
  have hm2 := F.computableInPolyTime_groupMsmWord_on hd hbR hhL
    (fun a e he => (hvalid a).2.2.1 e (List.mem_of_mem_take he))
  have hm3 := F.computableInPolyTime_groupMsmWord_on hd haR hgL
    (fun a e he => (hvalid a).2.1 e (List.mem_of_mem_take he))
  have hm4 := F.computableInPolyTime_groupMsmWord_on hd hbL hhR
    (fun a e he => (hvalid a).2.2.1 e (List.mem_of_mem_drop he))
  have hzL := F.computableInPolyTime_dotProductNat hd haL hbR
  have hzR := F.computableInPolyTime_dotProductNat hd haR hbL
  have hcL : ComputableInPolyTime (fun a => (F.ipaCrossTermsWord (d a) (gens a) (w a)).leftCommit)
      enc encBits := by
    dsimp only [ipaCrossTermsWord]
    fun_prop
  have hcR : ComputableInPolyTime (fun a => (F.ipaCrossTermsWord (d a) (gens a) (w a)).rightCommit)
      enc encBits := by
    dsimp only [ipaCrossTermsWord]
    fun_prop
  exact (encIPARoundWord_mk_polyTime hcL hcR).of_enc_eq fun _ => rfl

/-- Word-level single-round generator folding on nonzero challenge `x : ℕ`. -/
@[expose] def ipaFoldGeneratorsWord (d : F.Desc) (gens : IPAGensWord) (x : ℕ) : IPAGensWord :=
  let m := unaryHalf gens.g.length
  let q := F.order d
  let xm := x % q
  let xi := invModNat q x
  let g' := ((gens.g.take m).zip (gens.g.drop m)).map fun p =>
    F.add (d, F.smul (d, xi, p.1), F.smul (d, xm, p.2))
  let h' := ((gens.h.take m).zip (gens.h.drop m)).map fun p =>
    F.add (d, F.smul (d, xm, p.1), F.smul (d, xi, p.2))
  ⟨g', h', gens.u⟩

theorem ipaFoldGeneratorsWord_toWord (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (x : (ZMod (F.order d))ˣ) :
    F.ipaFoldGeneratorsWord d (gens.toWord F d) x.val.val =
      (ipaFoldGenerators gens x).toWord F d := by
  have hm : unaryHalf (2 ^ (k + 1)) = 2 ^ k := by
    rw [unaryHalf_eq, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hx0 : ((x.val.val : ℕ) : ZMod (F.order d)) = x.val := ZMod.natCast_zmod_val x.val
  have hxne : ((x.val.val : ℕ) : ZMod (F.order d)) ≠ 0 := by rw [hx0]; exact x.ne_zero
  have hxi : (invModNat (F.order d) x.val.val : ZMod (F.order d)) = (x⁻¹ : _).val := by
    rw [invModNat_cast hxne, hx0, Units.val_inv_eq_inv_val]
  apply IPAGensWord.ext
  · simp only [ipaFoldGeneratorsWord, IPAGens.toWord, List.length_ofFn, hm,
      take_ofFn_half, drop_ofFn_half]
    apply List.ext_getElem
    · simp
    · intro i _ hi₂
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode,
        F.add_encode, ipaFoldGenerators, leftHalf, rightHalf]
      rw [ZMod.natCast_mod, hx0, hxi]
  · simp only [ipaFoldGeneratorsWord, IPAGens.toWord, List.length_ofFn, hm,
      take_ofFn_half, drop_ofFn_half]
    apply List.ext_getElem
    · simp
    · intro i _ hi₂
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, F.smul_encode,
        F.add_encode, ipaFoldGenerators, leftHalf, rightHalf]
      rw [ZMod.natCast_mod, hx0, hxi]
  · simp only [ipaFoldGeneratorsWord, IPAGens.toWord, ipaFoldGenerators]

theorem computableInPolyTime_ipaFoldGeneratorsWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => F.ipaFoldGeneratorsWord (d a) (gens a) (x a))
      enc encIPAGensWord := by
  let P := encProd (encProd F.encDesc encNat) encNat
  have hg := encIPAGensWord_g_polyTime hgens
  have hh := encIPAGensWord_h_polyTime hgens
  have hu := encIPAGensWord_u_polyTime hgens
  have hstep : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × ℕ) × (List Bool × List Bool) =>
        F.add (q.1.1.1, F.smul (q.1.1.1, q.1.2, q.2.1), F.smul (q.1.1.1, q.1.1.2, q.2.2)))
      (encProd P (encProd encBits encBits)) encBits := by
    fun_prop
  have hstep' : ComputableInPolyTime
      (fun q : ((F.Desc × ℕ) × ℕ) × (List Bool × List Bool) =>
        F.add (q.1.1.1, F.smul (q.1.1.1, q.1.1.2, q.2.1), F.smul (q.1.1.1, q.1.2, q.2.2)))
      (encProd P (encProd encBits encBits)) encBits := by
    fun_prop
  have hpar : ComputableInPolyTime
      (fun a => ((d a, x a % F.order (d a)), invModNat (F.order (d a)) (x a))) enc P := by
    have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
      F.computableInPolyTime_order.comp hd
    exact (hd.prod (ComputableInPolyTime.binary_mod' hx hq)).prod
      (F.computableInPolyTime_invModNat hd hx)
  have hm : ComputableInPolyTime (fun a => unaryHalf (gens a).g.length) enc encUnary := by
    fun_prop
  have hg' := ComputableInPolyTime.mapWith hstep hpar
    ((ComputableInPolyTime.zip encBits encBits).comp
      ((ComputableInPolyTime.listTakeWithInput hg hm).prod
        (ComputableInPolyTime.listDropWithInput hg hm)))
  have hh' := ComputableInPolyTime.mapWith hstep' hpar
    ((ComputableInPolyTime.zip encBits encBits).comp
      ((ComputableInPolyTime.listTakeWithInput hh hm).prod
        (ComputableInPolyTime.listDropWithInput hh hm)))
  exact (encIPAGensWord_mk_polyTime hg' hh' hu).of_enc_eq fun _ => rfl

/-- Word-level single-round witness folding on nonzero challenge `x : ℕ`. -/
@[expose] def ipaFoldWitnessWord (q : ℕ) (w : IPAWitnessWord) (x : ℕ) : IPAWitnessWord :=
  let m := unaryHalf w.a.length
  let xm := x % q
  let xi := invModNat q x
  let a' := ((w.a.take m).zip (w.a.drop m)).map fun p => (xm * p.1 + xi * p.2) % q
  let b' := ((w.b.take m).zip (w.b.drop m)).map fun p => (xi * p.1 + xm * p.2) % q
  ⟨a', b'⟩

theorem ipaFoldWitnessWord_toWord {q k : ℕ} [Fact q.Prime]
    (w : IPAWitness (ZMod q) (2 ^ (k + 1))) (x : (ZMod q)ˣ) :
    ipaFoldWitnessWord q w.toWord x.val.val = (ipaFoldWitness w x).toWord := by
  have hm : unaryHalf (2 ^ (k + 1)) = 2 ^ k := by
    rw [unaryHalf_eq, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  have hx0 : ((x.val.val : ℕ) : ZMod q) = x.val := ZMod.natCast_zmod_val x.val
  have hxne : ((x.val.val : ℕ) : ZMod q) ≠ 0 := by rw [hx0]; exact x.ne_zero
  have hxi : (invModNat q x.val.val : ZMod q) = (x⁻¹ : _).val := by
    rw [invModNat_cast hxne, hx0, Units.val_inv_eq_inv_val]
  apply IPAWitnessWord.ext
  · simp only [ipaFoldWitnessWord, IPAWitness.toWord, List.length_ofFn, hm,
      take_ofFn_half, drop_ofFn_half]
    apply List.ext_getElem
    · simp
    · intro i _ hi₂
      have hi : i < 2 ^ k := by simpa using hi₂
      have hcast : (((x.val.val % q * (w.a (leftIdx ⟨i, hi⟩)).val +
          invModNat q x.val.val * (w.a (rightIdx ⟨i, hi⟩)).val) % q : ℕ) : ZMod q) =
          (ipaFoldWitness w x).a ⟨i, hi⟩ := by
        simp only [ipaFoldWitness, leftHalf, rightHalf]
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod, hx0, hxi,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hlt : (x.val.val % q * (w.a (leftIdx ⟨i, hi⟩)).val +
          invModNat q x.val.val * (w.a (rightIdx ⟨i, hi⟩)).val) % q < q :=
        Nat.mod_lt _ (Fact.out : q.Prime).pos
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hlt] at hv
      simpa only [List.getElem_map, List.getElem_zip, List.getElem_ofFn] using hv
  · simp only [ipaFoldWitnessWord, IPAWitness.toWord, List.length_ofFn, hm,
      take_ofFn_half, drop_ofFn_half]
    apply List.ext_getElem
    · simp
    · intro i _ hi₂
      have hi : i < 2 ^ k := by simpa using hi₂
      have hcast : (((invModNat q x.val.val * (w.b (leftIdx ⟨i, hi⟩)).val +
          x.val.val % q * (w.b (rightIdx ⟨i, hi⟩)).val) % q : ℕ) : ZMod q) =
          (ipaFoldWitness w x).b ⟨i, hi⟩ := by
        simp only [ipaFoldWitness, leftHalf, rightHalf]
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod, hx0, hxi,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hlt : (invModNat q x.val.val * (w.b (leftIdx ⟨i, hi⟩)).val +
          x.val.val % q * (w.b (rightIdx ⟨i, hi⟩)).val) % q < q :=
        Nat.mod_lt _ (Fact.out : q.Prime).pos
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt hlt] at hv
      simpa only [List.getElem_map, List.getElem_zip, List.getElem_ofFn] using hv

@[fun_prop]
theorem computableInPolyTime_ipaFoldWitnessWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {w : α → IPAWitnessWord} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => ipaFoldWitnessWord (F.order (d a)) (w a) (x a))
      enc encIPAWitnessWord := by
  let P := encProd encNat (encProd encNat encNat)
  have ha := encIPAWitnessWord_a_polyTime hw
  have hb := encIPAWitnessWord_b_polyTime hw
  have hstep1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => (q.1.2.1 * q.2.1 + q.1.2.2 * q.2.2) % q.1.1)
      (encProd P (encProd encNat encNat)) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop))) (by fun_prop)
  have hstep2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => (q.1.2.2 * q.2.1 + q.1.2.1 * q.2.2) % q.1.1)
      (encProd P (encProd encNat encNat)) encNat :=
    ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop))) (by fun_prop)
  have hpar : ComputableInPolyTime
      (fun a => (F.order (d a), x a % F.order (d a), invModNat (F.order (d a)) (x a))) enc P := by
    have hq := F.computableInPolyTime_order.comp hd
    exact hq.prod ((ComputableInPolyTime.binary_mod' hx hq).prod
      (F.computableInPolyTime_invModNat hd hx))
  have hm : ComputableInPolyTime (fun a => unaryHalf (w a).a.length) enc encUnary := by
    fun_prop
  have ha' := ComputableInPolyTime.mapWith hstep1 hpar
    ((ComputableInPolyTime.zip encNat encNat).comp
      ((ComputableInPolyTime.listTakeWithInput ha hm).prod
        (ComputableInPolyTime.listDropWithInput ha hm)))
  have hb' := ComputableInPolyTime.mapWith hstep2 hpar
    ((ComputableInPolyTime.zip encNat encNat).comp
      ((ComputableInPolyTime.listTakeWithInput hb hm).prod
        (ComputableInPolyTime.listDropWithInput hb hm)))
  exact (encIPAWitnessWord_mk_polyTime ha' hb').of_enc_eq fun _ => rfl

/-- Word-level single-round target commitment folding `x ^ 2 • L + P + x⁻¹ ^ 2 • R`. -/
@[expose] def ipaFoldTargetWord (d : F.Desc) (P : List Bool) (rnd : IPARoundWord)
    (x : ℕ) : List Bool :=
  let q := F.order d
  let xm := x % q
  let xi := invModNat q x
  let xSq := (xm * xm) % q
  let xiSq := (xi * xi) % q
  F.add (d, F.add (d, F.smul (d, xSq, rnd.leftCommit), P), F.smul (d, xiSq, rnd.rightCommit))

theorem ipaFoldTargetWord_toWord (d : F.Desc) (P : F.Carrier d) (rnd : IPARound (F.Carrier d))
    (x : (ZMod (F.order d))ˣ) :
    F.ipaFoldTargetWord d (F.encode d P) (IPARound.toWord F d rnd) x.val.val =
      F.encode d (ipaFoldTarget P rnd x) := by
  have hx0 : ((x.val.val : ℕ) : ZMod (F.order d)) = x.val := ZMod.natCast_zmod_val x.val
  have hxne : ((x.val.val : ℕ) : ZMod (F.order d)) ≠ 0 := by rw [hx0]; exact x.ne_zero
  have hxi : (invModNat (F.order d) x.val.val : ZMod (F.order d)) = (x⁻¹ : _).val := by
    rw [invModNat_cast hxne, hx0, Units.val_inv_eq_inv_val]
  simp only [ipaFoldTargetWord, IPARound.toWord, F.smul_encode, F.add_encode, ipaFoldTarget,
    ZMod.natCast_mod, Nat.cast_mul, hx0, hxi, sq]

@[fun_prop]
theorem computableInPolyTime_ipaFoldTargetWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {P : α → List Bool} {rnd : α → IPARoundWord} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hP : ComputableInPolyTime P enc encBits)
    (hrnd : ComputableInPolyTime rnd enc encIPARoundWord)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => F.ipaFoldTargetWord (d a) (P a) (rnd a) (x a))
      enc encBits := by
  have hl := encIPARoundWord_leftCommit_polyTime hrnd
  have hr := encIPARoundWord_rightCommit_polyTime hrnd
  have hq := F.computableInPolyTime_order.comp hd
  have hxm := ComputableInPolyTime.binary_mod' hx hq
  have hxi := F.computableInPolyTime_invModNat hd hx
  have hxSq := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hxm hxm) hq
  have hxiSq := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hxi hxi) hq
  dsimp only [ipaFoldTargetWord]
  fun_prop

end SingleStepWordOps

section RecursiveProtocolWordOps

variable (F : PrimeOrderGroupFamily)

/-- Capped power `min (2 ^ xs.length) (target + 1)` computed without exponential unary blowup. -/
@[expose] def pow2Capped {α : Type*} (target : ℕ) (xs : List α) : ℕ :=
  xs.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) 1

private theorem foldl_pow2Capped_step (target : ℕ) {α : Type*} (l : List α) :
    (l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) (target + 1)) =
      target + 1 := by
  induction l with
  | nil => rfl
  | cons _ l ih =>
    have hnot : ¬ (target + 1 ≤ target) := by omega
    simp only [List.foldl_cons, ite_eq_right_iff.mpr fun h => absurd h hnot, ih]

theorem pow2Capped_eq_pow {α : Type*} (target : ℕ) (xs : List α) (h : 2 ^ xs.length ≤ target) :
    pow2Capped target xs = 2 ^ xs.length := by
  have aux (a : ℕ) (l : List α) (hl : a * 2 ^ l.length ≤ target) :
      l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) a = a * 2 ^ l.length := by
    induction l generalizing a with
    | nil => simp
    | cons _ l ih =>
      have hat : a ≤ target := by
        have h1 : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
        simp only [List.length_cons, Nat.pow_succ] at hl
        nlinarith
      rw [List.foldl_cons, ite_eq_left_iff.mpr fun hno => absurd hat hno, ih (2 * a) (by
        simp only [List.length_cons, Nat.pow_succ] at hl; nlinarith)]
      rw [List.length_cons, Nat.pow_succ]; ring
  unfold pow2Capped
  simpa using aux 1 xs (by simpa using h)

theorem pow_eq_of_pow2Capped_eq {α : Type*} {target : ℕ} {xs : List α} (_ht : 0 < target)
    (h : pow2Capped target xs = target) :
    target = 2 ^ xs.length := by
  have aux (a : ℕ) (l : List α)
      (hl : l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) a ≤ target) :
      a ≤ target ∧ l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) a =
        a * 2 ^ l.length := by
    induction l generalizing a with
    | nil =>
      simp only [List.foldl_nil, List.length_nil, pow_zero, mul_one, and_true] at hl ⊢
      exact hl
    | cons _ l ih =>
      rw [List.foldl_cons] at hl ⊢
      by_cases hat : a ≤ target
      · rw [ite_eq_left_iff.mpr fun hno => absurd hat hno] at hl ⊢
        obtain ⟨_, heq⟩ := ih (2 * a) hl
        refine ⟨hat, ?_⟩
        rw [heq, List.length_cons, Nat.pow_succ]; ring
      · rw [ite_eq_right_iff.mpr fun hyes => absurd hyes hat, foldl_pow2Capped_step] at hl
        omega
  have h1 := (aux 1 xs (by unfold pow2Capped at h; omega)).2
  unfold pow2Capped at h
  rw [h, one_mul] at h1
  exact h1

@[fun_prop]
theorem computableInPolyTime_pow2Capped {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {target : α → ℕ} {xs : α → List β}
    (ht : ComputableInPolyTime target enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encB)) :
    ComputableInPolyTime (fun a => pow2Capped (target a) (xs a)) enc encUnary := by
  let step : ℕ → ℕ → β → ℕ := fun t acc _ => if decide (acc ≤ t) then 2 * acc else t + 1
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × β => step q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encB) encUnary := by
    have h1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × β => q.1.2)
        (encProd (encProd encUnary encUnary) encB) encUnary := by fun_prop
    have h0 : ComputableInPolyTime (fun q : (ℕ × ℕ) × β => q.1.1)
        (encProd (encProd encUnary encUnary) encB) encUnary := by fun_prop
    have hle : ComputableInPolyTime (fun q : (ℕ × ℕ) × β => decide (q.1.2 ≤ q.1.1))
        (encProd (encProd encUnary encUnary) encB) encBool :=
      ComputableInPolyTime.unary_le' h1 h0
    have hmul : ComputableInPolyTime (fun q : (ℕ × ℕ) × β => 2 * q.1.2)
        (encProd (encProd encUnary encUnary) encB) encUnary :=
      (ComputableInPolyTime.unary_add.comp (h1.prod h1)).of_enc_eq fun _ => by simp [Nat.two_mul]
    have hadd : ComputableInPolyTime (fun q : (ℕ × ℕ) × β => q.1.1 + 1)
        (encProd (encProd encUnary encUnary) encB) encUnary :=
      ComputableInPolyTime.unary_add.comp (h0.prod (.const 1))
    exact (ComputableInPolyTime.ite' hle hmul hadd).of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.foldlWith_inv (encP := encUnary) (encB := encUnary)
    (encA := encB) (encL := encList encB) (step := step)
    ht hxs (.const 1) hstep (fun a acc => acc ≤ 2 * target a + 1)
    (fun a => by omega)
    (fun a acc _ _ hacc => by dsimp [step]; simp only [decide_eq_true_eq]; split_ifs <;> omega)
    (size := fun a => 2 * target a + 1)
    (((PolyBounded.const 2).mul ht.polyBounded).add (.const 1))
    (fun a acc h => by simpa [encUnary_apply, List.length_replicate] using h)).of_enc_eq
      fun _ => by simp [pow2Capped, step]

/-- Update scalar generator weights `(gWeights, hWeights)` for one IPA challenge `x : ℕ`. -/
@[expose] def ipaStepWeights (q : ℕ) (st : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
  let xm := x % q
  let xi := invModNat q x
  (st.1.flatMap fun c => [(c * xi) % q, (c * xm) % q],
    st.2.flatMap fun c => [(c * xm) % q, (c * xi) % q])

private theorem ipaStepWeights_append (q : ℕ) (xs : List ℕ)
    (l₁ l₂ r₁ r₂ : List ℕ) :
    xs.foldl (ipaStepWeights q) (l₁ ++ l₂, r₁ ++ r₂) =
      ((xs.foldl (ipaStepWeights q) (l₁, r₁)).1 ++ (xs.foldl (ipaStepWeights q) (l₂, r₂)).1,
       (xs.foldl (ipaStepWeights q) (l₁, r₁)).2 ++ (xs.foldl (ipaStepWeights q) (l₂, r₂)).2) := by
  induction xs generalizing l₁ l₂ r₁ r₂ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ipaStepWeights, List.flatMap_append]
    exact ih _ _ _ _

private theorem ipaStepWeights_length (q : ℕ) (xs l r : List ℕ) :
    (xs.foldl (ipaStepWeights q) (l, r)).1.length = l.length * 2 ^ xs.length ∧
      (xs.foldl (ipaStepWeights q) (l, r)).2.length = r.length * 2 ^ xs.length := by
  induction xs generalizing l r with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ipaStepWeights]
    have h1 : (l.flatMap fun c => [(c * invModNat q x) % q, (c * (x % q)) % q]).length =
        2 * l.length := by
      rw [List.length_flatMap]; simp [List.map_const', Nat.mul_comm]
    have h2 : (r.flatMap fun c => [(c * (x % q)) % q, (c * invModNat q x) % q]).length =
        2 * r.length := by
      rw [List.length_flatMap]; simp [List.map_const', Nat.mul_comm]
    obtain ⟨ih1, ih2⟩ := ih _ _
    rw [h1] at ih1
    rw [h2] at ih2
    simp only [List.length_cons, Nat.pow_succ]
    exact ⟨by linarith, by linarith⟩

private theorem ipaStepWeights_lt {q : ℕ} (hq : 0 < q) (xs l r : List ℕ)
    (hl : ∀ v ∈ l, v < q) (hr : ∀ v ∈ r, v < q) :
    (∀ v ∈ (xs.foldl (ipaStepWeights q) (l, r)).1, v < q) ∧
      (∀ v ∈ (xs.foldl (ipaStepWeights q) (l, r)).2, v < q) := by
  induction xs generalizing l r with
  | nil => exact ⟨hl, hr⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, ipaStepWeights]
    refine ih _ _ ?_ ?_
    · intro v hv
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨c, _, rfl | rfl⟩ <;> exact Nat.mod_lt _ hq
    · intro v hv
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨c, _, rfl | rfl⟩ <;> exact Nat.mod_lt _ hq

private theorem zip_map_encode (F : PrimeOrderGroupFamily) (d : F.Desc)
    (s : List ℕ) (e : List (F.Carrier d)) :
    s.zip (e.map (F.encode d)) = (s.zip e).map fun p => (p.1, F.encode d p.2) := by
  induction s generalizing e with
  | nil => simp
  | cons a s ih =>
    cases e with
    | nil => simp
    | cons b e => simp [ih]

private theorem groupMsmWord_append (d : F.Desc) (s₁ s₂ : List ℕ) (e₁ e₂ : List (F.Carrier d))
    (hlen : s₁.length = e₁.length) :
    F.groupMsmWord d (s₁ ++ s₂) ((e₁ ++ e₂).map (F.encode d)) =
      F.add (d, F.groupMsmWord d s₁ (e₁.map (F.encode d)),
        F.groupMsmWord d s₂ (e₂.map (F.encode d))) := by
  have hz := fun l init => foldl_groupMsmWord_encode F d l init
  have hA : (s₁ ++ s₂).zip ((e₁ ++ e₂).map (F.encode d)) =
      (s₁.zip e₁ ++ s₂.zip e₂).map fun p => (p.1, F.encode d p.2) := by
    rw [zip_map_encode, List.zip_append hlen, List.map_append]
  rw [groupMsmWord, groupMsmWord, groupMsmWord, hA, zip_map_encode, zip_map_encode,
    hz, hz, hz, zero_add, zero_add, zero_add, List.map_append, List.sum_append, F.add_encode]

/-- Word-level `k`-round IPA verifier matching `ipaVerify` for arbitrary depth `k`. -/
@[expose] def ipaVerifyWord (d : F.Desc) (gens : IPAGensWord) (P : List Bool) (xs : List ℕ)
    (pf : IPAProofWord) : Bool :=
  let q := F.order d
  let okLen := decide (0 < gens.g.length) && decide (gens.g.length = gens.h.length) &&
    decide (xs.length = pf.rounds.length) && decide (pow2Capped gens.g.length xs = gens.g.length)
  let okXs := xs.all fun x => decide (x % q ≠ 0)
  let xsSafe := if okLen then xs else []
  let wt := xsSafe.foldl (ipaStepWeights q) ([1 % q], [1 % q])
  let lhs := F.add (d, F.add (d,
    F.groupMsmWord d (wt.1.map fun c => (c * pf.finalA) % q) gens.g,
    F.groupMsmWord d (wt.2.map fun c => (c * pf.finalB) % q) gens.h),
    F.smul (d, (pf.finalA * pf.finalB) % q, gens.u))
  let lSum := F.groupMsmWord d (xs.map fun x => let xm := x % q; (xm * xm) % q)
    (pf.rounds.map IPARoundWord.leftCommit)
  let rSum := F.groupMsmWord d (xs.map fun x => let xi := invModNat q x; (xi * xi) % q)
    (pf.rounds.map IPARoundWord.rightCommit)
  let rhs := F.add (d, F.add (d, lSum, P), rSum)
  okLen && okXs && decide (lhs = rhs)

private theorem ipaFinalGens_g_indep_h {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (xs : Fin k → Fˣ) (g : Fin (2 ^ k) → G) (h₁ h₂ : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨g, h₁, u⟩ xs).g = (ipaFinalGens ⟨g, h₂, u⟩ xs).g
  | 0, _, _, _, _, _ => rfl
  | _ + 1, xs, _, _, _, _ => by
    simp only [ipaFinalGens, ipaFoldGenerators]; exact ipaFinalGens_g_indep_h (Fin.tail xs) _ _ _ _

private theorem ipaFinalGens_h_indep_g {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (xs : Fin k → Fˣ) (g₁ g₂ : Fin (2 ^ k) → G) (h : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨g₁, h, u⟩ xs).h = (ipaFinalGens ⟨g₂, h, u⟩ xs).h
  | 0, _, _, _, _, _ => rfl
  | _ + 1, xs, _, _, _, _ => by
    simp only [ipaFinalGens, ipaFoldGenerators]; exact ipaFinalGens_h_indep_g (Fin.tail xs) _ _ _ _

private theorem ipaFinalGens_g_linear {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (xs : Fin k → Fˣ) (α β : F) (g₁ g₂ : Fin (2 ^ k) → G)
      (h : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨fun i => α • g₁ i + β • g₂ i, h, u⟩ xs).g 0 =
        α • (ipaFinalGens ⟨g₁, h, u⟩ xs).g 0 + β • (ipaFinalGens ⟨g₂, h, u⟩ xs).g 0
  | 0, _, _, _, _, _, _, _ => by simp [ipaFinalGens]
  | k + 1, xs, α, β, g₁, g₂, h, u => by
    simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
    have hg : (fun i => (xs 0)⁻¹.val • (α • g₁ (leftIdx i) + β • g₂ (leftIdx i)) +
        (xs 0).val • (α • g₁ (rightIdx i) + β • g₂ (rightIdx i))) =
        fun i => α • ((xs 0)⁻¹.val • g₁ (leftIdx i) + (xs 0).val • g₁ (rightIdx i)) +
          β • ((xs 0)⁻¹.val • g₂ (leftIdx i) + (xs 0).val • g₂ (rightIdx i)) := by
      funext i; simp only [smul_add, smul_smul, mul_comm]; abel
    rw [hg]
    exact ipaFinalGens_g_linear (Fin.tail xs) α β _ _ _ u

private theorem ipaFinalGens_h_linear {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (xs : Fin k → Fˣ) (α β : F) (g h₁ h₂ : Fin (2 ^ k) → G) (u : G),
      (ipaFinalGens ⟨g, fun i => α • h₁ i + β • h₂ i, u⟩ xs).h 0 =
        α • (ipaFinalGens ⟨g, h₁, u⟩ xs).h 0 + β • (ipaFinalGens ⟨g, h₂, u⟩ xs).h 0
  | 0, _, _, _, _, _, _, _ => by simp [ipaFinalGens]
  | k + 1, xs, α, β, g, h₁, h₂, u => by
    simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
    have hh : (fun i => (xs 0).val • (α • h₁ (leftIdx i) + β • h₂ (leftIdx i)) +
        (xs 0)⁻¹.val • (α • h₁ (rightIdx i) + β • h₂ (rightIdx i))) =
        fun i => α • ((xs 0).val • h₁ (leftIdx i) + (xs 0)⁻¹.val • h₁ (rightIdx i)) +
          β • ((xs 0).val • h₂ (leftIdx i) + (xs 0)⁻¹.val • h₂ (rightIdx i)) := by
      funext i; simp only [smul_add, smul_smul, mul_comm]; abel
    rw [hh]
    exact ipaFinalGens_h_linear (Fin.tail xs) α β _ _ _ u

private lemma list_ofFn_map_halves {α β : Type*} (k : ℕ) (f : Fin (2 ^ (k + 1)) → α)
    (g : α → β) :
    (List.ofFn fun i : Fin (2 ^ (k + 1)) => g (f i)) =
      (List.ofFn (fun i : Fin (2 ^ k) => f (leftIdx i)) ++
        List.ofFn (fun i : Fin (2 ^ k) => f (rightIdx i))).map g := by
  have hraw : (List.ofFn fun i : Fin (2 ^ (k + 1)) => g (f i)) =
      (List.ofFn fun i : Fin (2 ^ (k + 1)) => f i).map g := by
    simp [List.map_ofFn]; rfl
  rw [hraw, ← take_ofFn_half f, ← drop_ofFn_half f, List.take_append_drop]

private lemma ipaFinalGens_weights_succ_fold_eq (d : F.Desc) {k : ℕ}
    (xs : Fin (k + 1) → (ZMod (F.order d))ˣ) (cG cH : ZMod (F.order d)) :
    (List.ofFn fun i => (xs i).val.val).foldl (ipaStepWeights (F.order d))
        ([cG.val], [cH.val]) =
      (((List.ofFn fun i : Fin k => (xs i.succ).val.val).foldl (ipaStepWeights (F.order d))
          ([(cG * (xs 0)⁻¹.val).val], [(cH * (xs 0).val).val])).1 ++
        ((List.ofFn fun i : Fin k => (xs i.succ).val.val).foldl (ipaStepWeights (F.order d))
          ([(cG * (xs 0).val).val], [(cH * (xs 0)⁻¹.val).val])).1,
       ((List.ofFn fun i : Fin k => (xs i.succ).val.val).foldl (ipaStepWeights (F.order d))
          ([(cG * (xs 0)⁻¹.val).val], [(cH * (xs 0).val).val])).2 ++
        ((List.ofFn fun i : Fin k => (xs i.succ).val.val).foldl (ipaStepWeights (F.order d))
          ([(cG * (xs 0).val).val], [(cH * (xs 0)⁻¹.val).val])).2) := by
  have hxi_val := invModNat_unit_val (F.prime_order d) (xs 0)
  have hx_val : (xs 0).val.val % F.order d = (xs 0).val.val := Nat.mod_eq_of_lt (ZMod.val_lt _)
  have hm1 : (cG.val * invModNat (F.order d) (xs 0).val.val) % F.order d =
      (cG * (xs 0)⁻¹.val).val := by rw [hxi_val, ZMod.val_mul]
  have hm2 : (cG.val * ((xs 0).val.val % F.order d)) % F.order d =
      (cG * (xs 0).val).val := by rw [hx_val, ZMod.val_mul]
  have hn1 : (cH.val * ((xs 0).val.val % F.order d)) % F.order d =
      (cH * (xs 0).val).val := by rw [hx_val, ZMod.val_mul]
  have hn2 : (cH.val * invModNat (F.order d) (xs 0).val.val) % F.order d =
      (cH * (xs 0)⁻¹.val).val := by rw [hxi_val, ZMod.val_mul]
  rw [List.ofFn_succ, List.foldl_cons]
  simp only [ipaStepWeights, List.flatMap_cons, List.flatMap_nil, List.append_nil, hm1, hm2,
    hn1, hn2]
  exact ipaStepWeights_append (F.order d) (List.ofFn fun i : Fin k => (xs i.succ).val.val)
    [(cG * (xs 0)⁻¹.val).val] [(cG * (xs 0).val).val]
    [(cH * (xs 0).val).val] [(cH * (xs 0)⁻¹.val).val]

private theorem ipaFinalGens_weights_succ (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (xs : Fin (k + 1) → (ZMod (F.order d))ˣ) (cG cH a b : ZMod (F.order d))
    (ihL :
      F.groupMsmWord d
          (((List.ofFn fun i : Fin k => (xs i.succ).val.val).foldl
            (ipaStepWeights (F.order d)) ([(cG * (xs 0)⁻¹.val).val], [(cH * (xs 0).val).val])).1.map
            fun c => (c * a.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.g (leftIdx i))) =
        F.encode d ((cG * (xs 0)⁻¹.val * a) •
          (ipaFinalGens ⟨fun i => gens.g (leftIdx i),
            fun i => gens.h (leftIdx i), gens.u⟩ (Fin.tail xs)).g 0) ∧
      F.groupMsmWord d
          (((List.ofFn fun i : Fin k => (xs i.succ).val.val).foldl
            (ipaStepWeights (F.order d)) ([(cG * (xs 0)⁻¹.val).val], [(cH * (xs 0).val).val])).2.map
            fun c => (c * b.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.h (leftIdx i))) =
        F.encode d ((cH * (xs 0).val * b) •
          (ipaFinalGens ⟨fun i => gens.g (leftIdx i),
            fun i => gens.h (leftIdx i), gens.u⟩ (Fin.tail xs)).h 0))
    (ihR :
      F.groupMsmWord d
          (((List.ofFn fun i : Fin k => (xs i.succ).val.val).foldl
            (ipaStepWeights (F.order d)) ([(cG * (xs 0).val).val], [(cH * (xs 0)⁻¹.val).val])).1.map
            fun c => (c * a.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.g (rightIdx i))) =
        F.encode d ((cG * (xs 0).val * a) •
          (ipaFinalGens ⟨fun i => gens.g (rightIdx i),
            fun i => gens.h (rightIdx i), gens.u⟩ (Fin.tail xs)).g 0) ∧
      F.groupMsmWord d
          (((List.ofFn fun i : Fin k => (xs i.succ).val.val).foldl
            (ipaStepWeights (F.order d)) ([(cG * (xs 0).val).val], [(cH * (xs 0)⁻¹.val).val])).2.map
            fun c => (c * b.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.h (rightIdx i))) =
        F.encode d ((cH * (xs 0)⁻¹.val * b) •
          (ipaFinalGens ⟨fun i => gens.g (rightIdx i),
            fun i => gens.h (rightIdx i), gens.u⟩ (Fin.tail xs)).h 0)) :
    let wt := (List.ofFn fun i => (xs i).val.val).foldl (ipaStepWeights (F.order d))
      ([cG.val], [cH.val])
    F.groupMsmWord d (wt.1.map fun c => (c * a.val) % F.order d)
        (List.ofFn fun i => F.encode d (gens.g i)) =
      F.encode d ((cG * a) • (ipaFinalGens gens xs).g 0) ∧
    F.groupMsmWord d (wt.2.map fun c => (c * b.val) % F.order d)
        (List.ofFn fun i => F.encode d (gens.h i)) =
      F.encode d ((cH * b) • (ipaFinalGens gens xs).h 0) := by
  have hlen := ipaStepWeights_length (F.order d)
    (List.ofFn fun i : Fin k => (xs i.succ).val.val)
    [(cG * (xs 0)⁻¹.val).val] [(cH * (xs 0).val).val]
  simp only [List.length_singleton, List.length_ofFn, one_mul] at hlen
  have hG := list_ofFn_map_halves k gens.g (F.encode d)
  have hH := list_ofFn_map_halves k gens.h (F.encode d)
  have hfold_eq := F.ipaFinalGens_weights_succ_fold_eq d xs cG cH
  constructor
  · rw [hfold_eq, List.map_append, hG,
      F.groupMsmWord_append _ _ _ _ _ (by rw [List.length_map, hlen.1, List.length_ofFn]),
      List.map_ofFn, List.map_ofFn]
    dsimp only [Function.comp_def]
    rw [ihL.1, ihR.1, F.add_encode]
    congr 1
    simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
    rw [ipaFinalGens_g_linear]
    simp only [smul_smul, smul_add, Units.val_inv_eq_inv_val]
    have hl : cG * a * (xs 0).val⁻¹ = cG * (xs 0).val⁻¹ * a := by ring
    have hr : cG * a * (xs 0).val = cG * (xs 0).val * a := by ring
    rw [hl, hr]
    simp only [ipaFinalGens_g_indep_h (Fin.tail xs) _ _ (fun _ => (0 : F.Carrier d)) gens.u]
  · rw [hfold_eq, List.map_append, hH,
      F.groupMsmWord_append _ _ _ _ _ (by rw [List.length_map, hlen.2, List.length_ofFn]),
      List.map_ofFn, List.map_ofFn]
    dsimp only [Function.comp_def]
    rw [ihL.2, ihR.2, F.add_encode]
    congr 1
    simp only [ipaFinalGens, ipaFoldGenerators, leftHalf, rightHalf]
    rw [ipaFinalGens_h_linear]
    simp only [smul_smul, smul_add, Units.val_inv_eq_inv_val]
    have hl : cH * b * (xs 0).val = cH * (xs 0).val * b := by ring
    have hr : cH * b * (xs 0).val⁻¹ = cH * (xs 0).val⁻¹ * b := by ring
    rw [hl, hr]
    simp only [ipaFinalGens_h_indep_g (Fin.tail xs) _ (fun _ => (0 : F.Carrier d)) _ gens.u]

private theorem ipaFinalGens_weights_aux (d : F.Desc) :
    ∀ {k : ℕ} (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
      (xs : Fin k → (ZMod (F.order d))ˣ) (cG cH a b : ZMod (F.order d)),
      let wt := (List.ofFn fun i => (xs i).val.val).foldl (ipaStepWeights (F.order d))
        ([cG.val], [cH.val])
      F.groupMsmWord d (wt.1.map fun c => (c * a.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.g i)) =
        F.encode d ((cG * a) • (ipaFinalGens gens xs).g 0) ∧
      F.groupMsmWord d (wt.2.map fun c => (c * b.val) % F.order d)
          (List.ofFn fun i => F.encode d (gens.h i)) =
        F.encode d ((cH * b) • (ipaFinalGens gens xs).h 0)
  | 0, gens, xs, cG, cH, a, b => by
    simp only [List.ofFn_zero, List.foldl_nil, List.map_cons, List.map_nil, ipaFinalGens]
    have h1 : (List.ofFn fun i : Fin (2 ^ 0) => F.encode d (gens.g i)) =
        List.ofFn fun _ : Fin 1 => F.encode d (gens.g 0) := rfl
    have h2 : (List.ofFn fun i : Fin (2 ^ 0) => F.encode d (gens.h i)) =
        List.ofFn fun _ : Fin 1 => F.encode d (gens.h 0) := rfl
    have hsg : [(cG.val * a.val) % F.order d] = List.ofFn fun _ : Fin 1 => ((cG * a).val) := by
      simp [ZMod.val_mul]
    have hsh : [(cH.val * b.val) % F.order d] = List.ofFn fun _ : Fin 1 => ((cH * b).val) := by
      simp [ZMod.val_mul]
    rw [h1, h2, hsg, hsh, F.groupMsmWord_ofFn, F.groupMsmWord_ofFn]
    simp [Finset.univ_unique]
  | k + 1, gens, xs, cG, cH, a, b =>
    F.ipaFinalGens_weights_succ d gens xs cG cH a b
      (ipaFinalGens_weights_aux d ⟨fun i => gens.g (leftIdx i),
        fun i => gens.h (leftIdx i), gens.u⟩ (Fin.tail xs)
        (cG * (xs 0)⁻¹.val) (cH * (xs 0).val) a b)
      (ipaFinalGens_weights_aux d ⟨fun i => gens.g (rightIdx i),
        fun i => gens.h (rightIdx i), gens.u⟩ (Fin.tail xs)
        (cG * (xs 0).val) (cH * (xs 0)⁻¹.val) a b)

private theorem ipaFinalTarget_eq_sum {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (P : G) (rnds : Fin k → IPARound G) (xs : Fin k → Fˣ),
      (∑ j : Fin k, (xs j).val ^ 2 • (rnds j).L) + P +
          (∑ j : Fin k, (xs j)⁻¹.val ^ 2 • (rnds j).R) =
        ipaFinalTarget P rnds xs
  | 0, P, rnds, xs => by simp [ipaFinalTarget]
  | k + 1, P, rnds, xs => by
    have ih := ipaFinalTarget_eq_sum (ipaFoldTarget P (rnds 0) (xs 0))
      (Fin.tail rnds) (Fin.tail xs)
    simp only [Fin.tail, ipaFoldTarget, Units.val_inv_eq_inv_val] at ih
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ipaFinalTarget]
    simp only [ipaFoldTarget, Units.val_inv_eq_inv_val]
    rw [← ih]
    abel

private theorem ipaFinalGens_u {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (gens : IPAGens F G (2 ^ k)) (xs : Fin k → Fˣ),
      (ipaFinalGens gens xs).u = gens.u
  | 0, _, _ => rfl
  | k + 1, gens, xs => by simp only [ipaFinalGens, ipaFoldGenerators]; exact ipaFinalGens_u _ _

private lemma ipaVerifyWord_toWord_lrSums (d : F.Desc) {k : ℕ}
    (xs : Fin k → (ZMod (F.order d))ˣ) (pf : IPAProof (ZMod (F.order d)) (F.Carrier d) k) :
    F.groupMsmWord d
        ((List.ofFn fun i => (xs i).val.val).map fun x =>
          let xm := x % F.order d; (xm * xm) % F.order d)
        ((pf.toWord F d).rounds.map IPARoundWord.leftCommit) =
      F.encode d (∑ j : Fin k, (xs j).val ^ 2 • (pf.rounds j).L) ∧
    F.groupMsmWord d
        ((List.ofFn fun i => (xs i).val.val).map fun x =>
          let xi := invModNat (F.order d) x; (xi * xi) % F.order d)
        ((pf.toWord F d).rounds.map IPARoundWord.rightCommit) =
      F.encode d (∑ j : Fin k, (xs j)⁻¹.val ^ 2 • (pf.rounds j).R) := by
  constructor
  · have hs : ((List.ofFn fun i : Fin k => (xs i).val.val).map fun x =>
        (x % F.order d * (x % F.order d)) % F.order d) =
        List.ofFn fun j => ((xs j).val ^ 2).val := by
      simp only [List.map_ofFn]; congr 1; funext j
      rw [Function.comp_apply, Nat.mod_eq_of_lt (ZMod.val_lt _), ← ZMod.val_mul, sq]
    have he : ((pf.toWord F d).rounds.map IPARoundWord.leftCommit) =
        List.ofFn fun j => F.encode d (pf.rounds j).L := by
      simp only [IPAProof.toWord, IPARound.toWord, List.map_ofFn]; rfl
    rw [hs, he, F.groupMsmWord_ofFn]
  · have hs : ((List.ofFn fun i : Fin k => (xs i).val.val).map fun x =>
        (invModNat (F.order d) x * invModNat (F.order d) x) % F.order d) =
        List.ofFn fun j => ((xs j)⁻¹.val ^ 2).val := by
      simp only [List.map_ofFn]; congr 1; funext j
      rw [Function.comp_apply, invModNat_unit_val (F.prime_order d), ← ZMod.val_mul, sq]
    have he : ((pf.toWord F d).rounds.map IPARoundWord.rightCommit) =
        List.ofFn fun j => F.encode d (pf.rounds j).R := by
      simp only [IPAProof.toWord, IPARound.toWord, List.map_ofFn]; rfl
    rw [hs, he, F.groupMsmWord_ofFn]

theorem ipaVerifyWord_toWord (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (P : F.Carrier d) (xs : Fin k → (ZMod (F.order d))ˣ)
    (pf : IPAProof (ZMod (F.order d)) (F.Carrier d) k) :
    F.ipaVerifyWord d (gens.toWord F d) (F.encode d P)
        (List.ofFn fun i => (xs i).val.val) (pf.toWord F d) =
      ipaVerify gens P xs pf := by
  have hpow : pow2Capped (2 ^ k) (List.ofFn fun i : Fin k => (xs i).val.val) = 2 ^ k := by
    simpa only [List.length_ofFn] using pow2Capped_eq_pow (2 ^ k)
      (List.ofFn fun i : Fin k => (xs i).val.val) (by rw [List.length_ofFn])
  have hxsAll : (List.ofFn fun i : Fin k => (xs i).val.val).all
      (fun x => decide (x % F.order d ≠ 0)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩ h0
    have h1 : ((xs i).val.val : ZMod (F.order d)) = 0 := by
      rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
    rw [ZMod.natCast_zmod_val] at h1
    exact (xs i).ne_zero h1
  have hwt := F.ipaFinalGens_weights_aux d gens xs 1 1 pf.finalA pf.finalB
  have hq1 : (1 : ZMod (F.order d)).val = 1 % F.order d := by
    rw [← Nat.cast_one (R := ZMod (F.order d)), ZMod.val_natCast]
  have hul : (pf.finalA.val * pf.finalB.val) % F.order d = (pf.finalA * pf.finalB).val := by
    rw [ZMod.val_mul]
  obtain ⟨hlSum, hrSum⟩ := F.ipaVerifyWord_toWord_lrSums d xs pf
  have hokLen : (decide (0 < (gens.toWord F d).g.length) &&
      decide ((gens.toWord F d).g.length = (gens.toWord F d).h.length) &&
      decide ((List.ofFn fun i => (xs i).val.val).length = (pf.toWord F d).rounds.length) &&
      decide (pow2Capped (gens.toWord F d).g.length (List.ofFn fun i => (xs i).val.val) =
        (gens.toWord F d).g.length)) = true := by
    simp [IPAGens.toWord, IPAProof.toWord, hpow]
  simp only [ipaVerifyWord, hokLen, ↓reduceIte, hxsAll, Bool.true_and]
  have hlhs : F.add (d, F.add (d,
      F.groupMsmWord d
        (((List.ofFn fun i => (xs i).val.val).foldl (ipaStepWeights (F.order d))
          ([1 % F.order d], [1 % F.order d])).1.map
            fun c => (c * (pf.toWord F d).finalA) % F.order d)
        (gens.toWord F d).g,
      F.groupMsmWord d
        (((List.ofFn fun i => (xs i).val.val).foldl (ipaStepWeights (F.order d))
          ([1 % F.order d], [1 % F.order d])).2.map
            fun c => (c * (pf.toWord F d).finalB) % F.order d)
        (gens.toWord F d).h),
      F.smul (d, ((pf.toWord F d).finalA * (pf.toWord F d).finalB) % F.order d,
        (gens.toWord F d).u)) =
      F.encode d (ipaCommit (ipaFinalGens gens xs) ⟨fun _ => pf.finalA, fun _ => pf.finalB⟩) := by
    simp only [IPAGens.toWord, IPAProof.toWord, ← hq1, hwt.1, hwt.2, one_mul, hul, F.add_encode,
      F.smul_encode, ipaCommit, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      ipaFinalGens_u]
    simp [dotProduct]
  have hrhs : F.add (d, F.add (d,
      F.groupMsmWord d ((List.ofFn fun i => (xs i).val.val).map fun x =>
        let xm := x % F.order d; (xm * xm) % F.order d)
        ((pf.toWord F d).rounds.map IPARoundWord.leftCommit),
      F.encode d P),
      F.groupMsmWord d ((List.ofFn fun i => (xs i).val.val).map fun x =>
        let xi := invModNat (F.order d) x; (xi * xi) % F.order d)
        ((pf.toWord F d).rounds.map IPARoundWord.rightCommit)) =
      F.encode d (ipaFinalTarget P pf.rounds xs) := by
    rw [hlSum, hrSum, F.add_encode, F.add_encode, ipaFinalTarget_eq_sum]
  simp only [hlhs, hrhs, (F.encode_injective d).eq_iff, ipaVerify]

private theorem computableInPolyTime_ipaStepWeights_step :
    ComputableInPolyTime
      (fun p : (F.Desc × (List ℕ × List ℕ)) × ℕ =>
        ipaStepWeights (F.order p.1.1) p.1.2 p.2)
      (encProd (encProd F.encDesc (encProd (encList encNat) (encList encNat))) encNat)
      (encProd (encList encNat) (encList encNat)) := by
  let E := encProd (encProd F.encDesc (encProd (encList encNat) (encList encNat))) encNat
  let P := encProd encNat (encProd encNat encNat)
  have hd : ComputableInPolyTime (fun p : (F.Desc × (List ℕ × List ℕ)) × ℕ => p.1.1)
      E F.encDesc := by fun_prop
  have hx : ComputableInPolyTime (fun p : (F.Desc × (List ℕ × List ℕ)) × ℕ => p.2)
      E encNat := by fun_prop
  have hq : ComputableInPolyTime (fun p : (F.Desc × (List ℕ × List ℕ)) × ℕ => F.order p.1.1)
      E encNat := F.computableInPolyTime_order.comp hd
  have hpar : ComputableInPolyTime
      (fun p : (F.Desc × (List ℕ × List ℕ)) × ℕ =>
        (F.order p.1.1, p.2 % F.order p.1.1, invModNat (F.order p.1.1) p.2)) E P :=
    hq.prod ((ComputableInPolyTime.binary_mod' hx hq).prod (F.computableInPolyTime_invModNat hd hx))
  have hl : ComputableInPolyTime (fun p : (F.Desc × (List ℕ × List ℕ)) × ℕ => p.1.2.1)
      E (encList encNat) := by fun_prop
  have hr : ComputableInPolyTime (fun p : (F.Desc × (List ℕ × List ℕ)) × ℕ => p.1.2.2)
      E (encList encNat) := by fun_prop
  have hf1 : ComputableInPolyTime
      (fun z : (ℕ × ℕ × ℕ) × ℕ => [(z.2 * z.1.2.2) % z.1.1, (z.2 * z.1.2.1) % z.1.1])
      (encProd P encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' (by fun_prop)
        (by fun_prop)) (by fun_prop)).prod
      ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' (by fun_prop)
          (by fun_prop)) (by fun_prop)).prod (.const []))))
  have hf2 : ComputableInPolyTime
      (fun z : (ℕ × ℕ × ℕ) × ℕ => [(z.2 * z.1.2.1) % z.1.1, (z.2 * z.1.2.2) % z.1.1])
      (encProd P encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' (by fun_prop)
        (by fun_prop)) (by fun_prop)).prod
      ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' (by fun_prop)
          (by fun_prop)) (by fun_prop)).prod (.const []))))
  exact ((ComputableInPolyTime.flatMapWith hf1 hpar hl).prod
    (ComputableInPolyTime.flatMapWith hf2 hpar hr)).of_enc_eq fun _ => rfl

private lemma ipaVerifyWord_weights_lenBound (d : F.Desc) (gens : IPAGensWord)
    (xs : List ℕ) (pf : IPAProofWord) (i : ℕ) :
    let okLen := decide (0 < gens.g.length) && decide (gens.g.length = gens.h.length) &&
      decide (xs.length = pf.rounds.length) &&
      decide (pow2Capped gens.g.length xs = gens.g.length)
    i ≤ (if okLen then xs else []).length →
      (((if okLen then xs else []).take i).foldl
          (ipaStepWeights (F.order d)) ([1 % F.order d], [1 % F.order d])).1.length ≤
        gens.g.length + 1 ∧
      (((if okLen then xs else []).take i).foldl
          (ipaStepWeights (F.order d)) ([1 % F.order d], [1 % F.order d])).2.length ≤
        gens.g.length + 1 := by
  intro okLen hi
  by_cases hokT : okLen = true
  · obtain ⟨hl, hr⟩ := ipaStepWeights_length (F.order d)
      (xs.take i) [1 % F.order d] [1 % F.order d]
    simp only [List.length_singleton, one_mul] at hl hr
    simp only [hokT, ↓reduceIte] at hi ⊢
    simp only [okLen, Bool.and_eq_true, decide_eq_true_eq] at hokT
    have hgpow := pow_eq_of_pow2Capped_eq hokT.1.1.1 hokT.2
    have hpow : 2 ^ (xs.take i).length ≤ gens.g.length := by
      rw [List.length_take, Nat.min_eq_left hi, hgpow]
      exact Nat.pow_le_pow_right (by norm_num) hi
    omega
  · have hf : (okLen = true) = False := eq_false hokT
    simp only [hf, ↓reduceIte] at hi ⊢
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp only [List.take_nil, List.foldl_nil, List.length_singleton]
    omega

private theorem computableInPolyTime_ipaVerifyWord_weights {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {xs : α → List ℕ} {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord) :
    let okLen := fun a =>
      decide (0 < (gens a).g.length) && decide ((gens a).g.length = (gens a).h.length) &&
      decide ((xs a).length = (pf a).rounds.length) &&
      decide (pow2Capped (gens a).g.length (xs a) = (gens a).g.length)
    ComputableInPolyTime (fun a => (if okLen a then xs a else []).foldl
        (fun st x => ipaStepWeights (F.order (d a)) st x)
        ([1 % F.order (d a)], [1 % F.order (d a)]))
      enc (encProd (encList encNat) (encList encNat)) := by
  intro okLen
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hgl : ComputableInPolyTime (fun a => (gens a).g.length) enc encUnary := by
    have := encIPAGensWord_g_polyTime hgens; fun_prop
  have hhl : ComputableInPolyTime (fun a => (gens a).h.length) enc encUnary := by
    have := encIPAGensWord_h_polyTime hgens; fun_prop
  have hrnds : ComputableInPolyTime (fun a => (pf a).rounds) enc (encList encIPARoundWord) :=
    encIPAProofWord_rounds_polyTime hpf
  have hok : ComputableInPolyTime okLen enc encBool := by dsimp [okLen]; fun_prop
  have hxsSafe : ComputableInPolyTime (fun a => if okLen a then xs a else [])
      enc (encList encNat) :=
    (ComputableInPolyTime.ite' hok hxs (.const [])).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun a => ([1 % F.order (d a)], [1 % F.order (d a)]))
      enc (encProd (encList encNat) (encList encNat)) := by
    have h1 : ComputableInPolyTime (fun a => [1 % F.order (d a)]) enc (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.binary_mod' (.const 1) hq).prod (.const []))
    exact h1.prod h1
  let B := fun a => 3 * (((gens a).g.length + 1) * (2 * (encNat (F.order (d a))).length + 1)) + 1
  have hB : PolyBounded (fun a => (enc a).length) B :=
    ((PolyBounded.const 3).mul ((hgl.polyBounded.add (.const 1)).mul
      (((PolyBounded.const 2).mul hq.polyBounded_length).add (.const 1)))).add (.const 1)
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encProd (encList encNat) (encList encNat)) (encP := F.encDesc)
    (step := fun d st x => ipaStepWeights (F.order d) st x)
    hd hxsSafe hinit (F.computableInPolyTime_ipaStepWeights_step) hB ?_
  intro a i hi
  have hlenBound := F.ipaVerifyWord_weights_lenBound (d a) (gens a) (xs a) (pf a) i hi
  have hinitLt : ∀ v ∈ [1 % F.order (d a)], v < F.order (d a) := fun v hv => by
    have hqp := (F.prime_order (d a)).pos
    rcases List.mem_singleton.mp hv with rfl; exact Nat.mod_lt _ hqp
  obtain ⟨hlt1, hlt2⟩ := ipaStepWeights_lt (F.prime_order (d a)).pos
    ((if okLen a then xs a else []).take i) [1 % F.order (d a)] [1 % F.order (d a)]
    hinitLt hinitLt
  have h1 := length_encList_le_mul encNat hlenBound.1 fun v hv => length_encNat_mono (hlt1 v hv).le
  have h2 := length_encList_le_mul encNat hlenBound.2 fun v hv => length_encNat_mono (hlt2 v hv).le
  dsimp only [okLen, B] at *
  simp only [length_encProd, encNat_apply] at *
  rw [show (fun st x => ipaStepWeights (F.order (d a)) st x) =
    ipaStepWeights (F.order (d a)) from rfl] at *
  linarith

private theorem computableInPolyTime_ipaVerifyWord_lhs {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {xs : α → List ℕ} {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord)
    (hgens_valid : ∀ a, (gens a).IsValid F (d a)) :
    let okLen := fun a =>
      decide (0 < (gens a).g.length) && decide ((gens a).g.length = (gens a).h.length) &&
      decide ((xs a).length = (pf a).rounds.length) &&
      decide (pow2Capped (gens a).g.length (xs a) = (gens a).g.length)
    let wt := fun a => (if okLen a then xs a else []).foldl (ipaStepWeights (F.order (d a)))
      ([1 % F.order (d a)], [1 % F.order (d a)])
    ComputableInPolyTime (fun a => F.add (d a, F.add (d a,
        F.groupMsmWord (d a) ((wt a).1.map fun c => (c * (pf a).finalA) % F.order (d a))
          (gens a).g,
        F.groupMsmWord (d a) ((wt a).2.map fun c => (c * (pf a).finalB) % F.order (d a))
          (gens a).h),
        F.smul (d a, ((pf a).finalA * (pf a).finalB) % F.order (d a), (gens a).u)))
      enc encBits := by
  intro okLen wt
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hg := encIPAGensWord_g_polyTime hgens
  have hh := encIPAGensWord_h_polyTime hgens
  have hu := encIPAGensWord_u_polyTime hgens
  have hfa := encIPAProofWord_finalA_polyTime hpf
  have hfb := encIPAProofWord_finalB_polyTime hpf
  have hwt := F.computableInPolyTime_ipaVerifyWord_weights hd hgens hxs hpf
  have hwt1 : ComputableInPolyTime (fun a => (wt a).1) enc (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hwt
  have hwt2 : ComputableInPolyTime (fun a => (wt a).2) enc (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hwt
  have hmapStep : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.2 * p.1.2) % p.1.1)
      (encProd (encProd encNat encNat) encNat) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.snd (encProd encNat encNat) encNat)
      ((ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.fst (encProd encNat encNat) encNat)))
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.fst (encProd encNat encNat) encNat))
  have hs1 := ComputableInPolyTime.mapWith hmapStep (hq.prod hfa) hwt1
  have hs2 := ComputableInPolyTime.mapWith hmapStep (hq.prod hfb) hwt2
  have hmg := F.computableInPolyTime_groupMsmWord_on hd hs1 hg fun a e he =>
    (hgens_valid a).2.1 e he
  have hmh := F.computableInPolyTime_groupMsmWord_on hd hs2 hh fun a e he =>
    (hgens_valid a).2.2.1 e he
  exact F.computableInPolyTime_add_comp hd (F.computableInPolyTime_add_comp hd hmg hmh)
    (F.computableInPolyTime_smul_comp hd
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hfa hfb) hq) hu)

private theorem computableInPolyTime_ipaVerifyWord_rhs {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {P : α → List Bool} {xs : α → List ℕ} {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc) (hP : ComputableInPolyTime P enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord)
    (hrnds_valid : ∀ a, ∀ r ∈ (pf a).rounds,
      r.leftCommit ∈ Set.range (F.encode (d a)) ∧
      r.rightCommit ∈ Set.range (F.encode (d a))) :
    ComputableInPolyTime (fun a => F.add (d a, F.add (d a,
        F.groupMsmWord (d a) ((xs a).map fun x => let xm := x % F.order (d a);
          (xm * xm) % F.order (d a)) ((pf a).rounds.map IPARoundWord.leftCommit), P a),
        F.groupMsmWord (d a) ((xs a).map fun x => let xi := invModNat (F.order (d a)) x;
          (xi * xi) % F.order (d a)) ((pf a).rounds.map IPARoundWord.rightCommit)))
      enc encBits := by
  have hq := F.computableInPolyTime_order.comp hd
  have hrnds := encIPAProofWord_rounds_polyTime hpf
  have hls : ComputableInPolyTime
      (fun a => (xs a).map fun x => let xm := x % F.order (d a); (xm * xm) % F.order (d a))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWith (encA := encNat)
      (f := fun p : ℕ × ℕ => let xm := p.2 % p.1; (xm * xm) % p.1)
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encNat encNat)
          (ComputableInPolyTime.fst encNat encNat))
        (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encNat encNat)
          (ComputableInPolyTime.fst encNat encNat)))
        (ComputableInPolyTime.fst encNat encNat)) hq hxs
  have hrs : ComputableInPolyTime
      (fun a => (xs a).map fun x =>
        let xi := invModNat (F.order (d a)) x; (xi * xi) % F.order (d a))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWith (encA := encNat)
      (f := fun p : F.Desc × ℕ =>
        let xi := invModNat (F.order p.1) p.2; (xi * xi) % F.order p.1)
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
        (F.computableInPolyTime_invModNat (ComputableInPolyTime.fst F.encDesc encNat)
          (ComputableInPolyTime.snd F.encDesc encNat))
        (F.computableInPolyTime_invModNat (ComputableInPolyTime.fst F.encDesc encNat)
          (ComputableInPolyTime.snd F.encDesc encNat)))
        (F.computableInPolyTime_order.comp (ComputableInPolyTime.fst F.encDesc encNat))) hd hxs
  have hlElems : ComputableInPolyTime
      (fun a => (pf a).rounds.map IPARoundWord.leftCommit) enc (encList encBits) :=
    ComputableInPolyTime.mapWith
      (f := fun p : Unit × IPARoundWord => p.2.leftCommit)
      (encIPARoundWord_leftCommit_polyTime (ComputableInPolyTime.snd encUnit encIPARoundWord))
      (.const ()) hrnds
  have hrElems : ComputableInPolyTime
      (fun a => (pf a).rounds.map IPARoundWord.rightCommit) enc (encList encBits) :=
    ComputableInPolyTime.mapWith
      (f := fun p : Unit × IPARoundWord => p.2.rightCommit)
      (encIPARoundWord_rightCommit_polyTime (ComputableInPolyTime.snd encUnit encIPARoundWord))
      (.const ()) hrnds
  have hlSum := F.computableInPolyTime_groupMsmWord_on hd hls hlElems fun a e he => by
    simp only [List.mem_map] at he; obtain ⟨r, hr, rfl⟩ := he; exact (hrnds_valid a r hr).1
  have hrSum := F.computableInPolyTime_groupMsmWord_on hd hrs hrElems fun a e he => by
    simp only [List.mem_map] at he; obtain ⟨r, hr, rfl⟩ := he; exact (hrnds_valid a r hr).2
  exact F.computableInPolyTime_add_comp hd (F.computableInPolyTime_add_comp hd hlSum hP) hrSum

theorem computableInPolyTime_ipaVerifyWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {P : α → List Bool} {xs : α → List ℕ}
    {pf : α → IPAProofWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hP : ComputableInPolyTime P enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hpf : ComputableInPolyTime pf enc encIPAProofWord)
    (hgens_valid : ∀ a, (gens a).IsValid F (d a))
    (hrnds_valid : ∀ a, ∀ r ∈ (pf a).rounds,
      r.leftCommit ∈ Set.range (F.encode (d a)) ∧
      r.rightCommit ∈ Set.range (F.encode (d a))) :
    ComputableInPolyTime (fun a => F.ipaVerifyWord (d a) (gens a) (P a) (xs a) (pf a))
      enc encBool := by
  have hq := F.computableInPolyTime_order.comp hd
  have hg := encIPAGensWord_g_polyTime hgens
  have hh := encIPAGensWord_h_polyTime hgens
  have hrnds := encIPAProofWord_rounds_polyTime hpf
  have hgl : ComputableInPolyTime (fun a => (gens a).g.length) enc encUnary := by fun_prop
  have hhl : ComputableInPolyTime (fun a => (gens a).h.length) enc encUnary := by fun_prop
  have hokLen : ComputableInPolyTime (fun a =>
      decide (0 < (gens a).g.length) && decide ((gens a).g.length = (gens a).h.length) &&
      decide ((xs a).length = (pf a).rounds.length) &&
      decide (pow2Capped (gens a).g.length (xs a) = (gens a).g.length)) enc encBool := by fun_prop
  have hokXs : ComputableInPolyTime
      (fun a => (xs a).all fun x => decide (x % F.order (d a) ≠ 0)) enc encBool :=
    ComputableInPolyTime.allWith (encA := encNat)
      (test := fun q : ℕ × ℕ => decide (q.2 % q.1 ≠ 0))
      (ComputableInPolyTime.decide_ne (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.fst encNat encNat))
        (.const 0)) hq hxs
  have heq := ComputableInPolyTime.decide_eq'
    (F.computableInPolyTime_ipaVerifyWord_lhs hd hgens hxs hpf hgens_valid)
    (F.computableInPolyTime_ipaVerifyWord_rhs hd hP hxs hpf hrnds_valid)
  exact ((hokLen.bool_and' hokXs).bool_and' heq).of_enc_eq fun _ => rfl

/-- Scalar round instructions expressing each round's cross-terms directly in terms of the initial
generators `(gens.g, gens.h, gens.u)`. -/
@[ext] structure IPAScalarRound where
  /-- Generator-`g` scalars for `L`. -/
  gL : List ℕ
  /-- Generator-`h` scalars for `L`. -/
  hL : List ℕ
  /-- Generator-`u` scalar for `L`. -/
  zL : ℕ
  /-- Generator-`g` scalars for `R`. -/
  gR : List ℕ
  /-- Generator-`h` scalars for `R`. -/
  hR : List ℕ
  /-- Generator-`u` scalar for `R`. -/
  zR : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `IPAScalarRound`. -/
enc_structure encIPAScalarRound : IPAScalarRound where
  gL : (encList encNat),
  hL : (encList encNat),
  zL : encNat,
  gR : (encList encNat),
  hR : (encList encNat),
  zR : encNat

/-- Pure-scalar intermediate prover state inside the challenge fold. -/
@[ext] structure IPAProveState where
  /-- Current linear combinations for folded `g` generators over initial `gens.g`. -/
  gRows : List (List ℕ)
  /-- Current linear combinations for folded `h` generators over initial `gens.h`. -/
  hRows : List (List ℕ)
  /-- Current reduced witness `(a, b)`. -/
  w : IPAWitnessWord
  /-- Accumulated scalar round cross-terms in reverse order. -/
  rounds : List IPAScalarRound
  deriving DecidableEq

/-- Bit-string encoding of `IPAProveState`. -/
enc_structure encIPAProveState : IPAProveState where
  gRows : (encList (encList encNat)),
  hRows : (encList (encList encNat)),
  w : encIPAWitnessWord,
  rounds : (encList encIPAScalarRound)

/-- Scalar `n × n` identity matrix modulo `q` used to track generator weights in `ipaProveWord`. -/
@[expose] def eyeMod (q n : ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => if decide (i = j) then 1 % q else 0

/-- Single accumulator step for `combineRows` modulo `q`. -/
@[expose] def combineRowsStep (q : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) : List ℕ :=
  (acc.zip p.2).map fun u => (u.1 + p.1 * u.2) % q

/-- Scalar linear combination `∑ cs[i] • rows[i] mod q` of length-`n` coefficient rows. -/
@[expose] def combineRows (q n : ℕ) (cs : List ℕ) (rows : List (List ℕ)) : List ℕ :=
  (cs.zip rows).foldl (combineRowsStep q) (List.replicate n 0)

/-- Fold rows in halves with coefficients `(aCoeff, bCoeff)` modulo `q`. -/
@[expose] def foldRows (q aCoeff bCoeff : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  let m := unaryHalf rows.length
  ((rows.take m).zip (rows.drop m)).map fun p =>
    (p.1.zip p.2).map fun u => (u.1 * aCoeff + u.2 * bCoeff) % q

/-- Single scalar-multiplier halving step of `ipaProveWord` on challenge `x`. -/
@[expose] def ipaProveWordStep (q n : ℕ) (st : IPAProveState) (x : ℕ) : IPAProveState :=
  let m := unaryHalf st.w.a.length
  let aL := st.w.a.take m
  let aR := st.w.a.drop m
  let bL := st.w.b.take m
  let bR := st.w.b.drop m
  let gLRows := st.gRows.take m
  let gRRows := st.gRows.drop m
  let hLRows := st.hRows.take m
  let hRRows := st.hRows.drop m
  let sr : IPAScalarRound :=
    { gL := combineRows q n aL gRRows
      hL := combineRows q n bR hLRows
      zL := dotProductNat q aL bR
      gR := combineRows q n aR gLRows
      hR := combineRows q n bL hRRows
      zR := dotProductNat q aR bL }
  let xm := x % q
  let xi := invModNat q x
  { gRows := foldRows q xi xm st.gRows
    hRows := foldRows q xm xi st.hRows
    w := ipaFoldWitnessWord q st.w x
    rounds := sr :: st.rounds }

/-- Well-formedness check on input vector lengths and challenge count for `ipaProveWord`. -/
@[expose] def ipaProveOkLen (gens : IPAGensWord) (w : IPAWitnessWord) (xs : List ℕ) : Bool :=
  decide (0 < gens.g.length) && decide (gens.g.length = gens.h.length) &&
  decide (w.a.length = gens.g.length) && decide (w.b.length = gens.g.length) &&
  decide (pow2Capped gens.g.length xs = gens.g.length)

/-- Initial matrix-multiplier accumulator state for `ipaProveWord`. -/
@[expose] def ipaProveInitState (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    IPAProveState :=
  { gRows := eyeMod (F.order d) gens.g.length
    hRows := eyeMod (F.order d) gens.g.length
    w := ⟨w.a.map (· % F.order d), w.b.map (· % F.order d)⟩
    rounds := [] }

/-- Word-level `k`-round IPA prover matching `ipaProve` on canonical word encodings. -/
@[expose] def ipaProveWord (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord)
    (xs : List ℕ) : IPAProofWord :=
  let q := F.order d
  let n := gens.g.length
  let xsSafe := if ipaProveOkLen gens w xs then xs else []
  let st := xsSafe.foldl (ipaProveWordStep q n) (F.ipaProveInitState d gens w)
  let rnds := st.rounds.reverse.map fun sr =>
    let cL := F.add (d, F.add (d, F.groupMsmWord d sr.gL gens.g, F.groupMsmWord d sr.hL gens.h),
      F.smul (d, sr.zL, gens.u))
    let cR := F.add (d, F.add (d, F.groupMsmWord d sr.gR gens.g, F.groupMsmWord d sr.hR gens.h),
      F.smul (d, sr.zR, gens.u))
    ⟨cL, cR⟩
  ⟨rnds, st.w.a.headD 0, st.w.b.headD 0⟩

private theorem eyeMod_spec {q n : ℕ} (hq : 0 < q) :
    (eyeMod q n).length = n ∧ ∀ r ∈ eyeMod q n, r.length = n ∧ ∀ v ∈ r, v < q := by
  refine ⟨by simp [eyeMod], ?_⟩
  intro r hr
  simp only [eyeMod, List.mem_map, List.mem_range] at hr
  obtain ⟨i, _, rfl⟩ := hr
  refine ⟨by simp, fun v hv => ?_⟩
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨j, _, rfl⟩ := hv
  split_ifs
  · exact Nat.mod_lt _ hq
  · exact hq

private theorem combineRowsStep_spec {q n : ℕ} (hq : 0 < q) {acc r : List ℕ} {c : ℕ}
    (hacc : acc.length ≤ n) :
    (combineRowsStep q acc (c, r)).length ≤ n ∧
      ∀ v ∈ combineRowsStep q acc (c, r), v < q := by
  refine ⟨by simp only [combineRowsStep, List.length_map, List.length_zip]; omega, ?_⟩
  intro v hv
  simp only [combineRowsStep, List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  exact Nat.mod_lt _ hq

private theorem combineRows_spec {q n : ℕ} (hq : 0 < q) (cs : List ℕ) (rows : List (List ℕ)) :
    (combineRows q n cs rows).length ≤ n ∧ ∀ v ∈ combineRows q n cs rows, v < q := by
  have aux : ∀ (l : List (ℕ × List ℕ)) (acc : List ℕ),
      acc.length ≤ n → (∀ v ∈ acc, v < q) →
      (l.foldl (combineRowsStep q) acc).length ≤ n ∧
        ∀ v ∈ l.foldl (combineRowsStep q) acc, v < q := by
    intro l
    induction l with
    | nil => intro acc hl hv; exact ⟨hl, hv⟩
    | cons p l ih =>
      intro acc hl _
      obtain ⟨hl', hv'⟩ := combineRowsStep_spec hq hl (r := p.2) (c := p.1)
      exact ih _ hl' hv'
  refine aux (cs.zip rows) (List.replicate n 0) (by simp) fun v hv => ?_
  rcases List.mem_replicate.mp hv with ⟨_, rfl⟩
  exact hq

private theorem foldRows_spec {q n : ℕ} (a b : ℕ) (hq : 0 < q) {rows : List (List ℕ)}
    (hr : rows.length ≤ n) (helems : ∀ r ∈ rows, r.length ≤ n) :
    (foldRows q a b rows).length ≤ n ∧
      ∀ r ∈ foldRows q a b rows, r.length ≤ n ∧ ∀ v ∈ r, v < q := by
  refine ⟨?_, ?_⟩
  · simp only [foldRows, List.length_map, List.length_zip, List.length_take]
    rw [unaryHalf_eq]
    omega
  · intro r' hr'
    simp only [foldRows, List.mem_map] at hr'
    obtain ⟨p, hp, rfl⟩ := hr'
    have hp1 : p.1 ∈ rows := List.mem_of_mem_take (List.of_mem_zip hp).1
    have hlen1 := helems p.1 hp1
    refine ⟨by simp only [List.length_map, List.length_zip]; omega, fun v hv => ?_⟩
    simp only [List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv
    exact Nat.mod_lt _ hq

private theorem ipaFoldWitnessWord_spec {q n : ℕ} (hq : 0 < q) (w : IPAWitnessWord) (x : ℕ)
    (ha : w.a.length ≤ n) (hb : w.b.length ≤ n) :
    (ipaFoldWitnessWord q w x).a.length ≤ n ∧ (ipaFoldWitnessWord q w x).b.length ≤ n ∧
      (∀ v ∈ (ipaFoldWitnessWord q w x).a, v < q) ∧
      (∀ v ∈ (ipaFoldWitnessWord q w x).b, v < q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ipaFoldWitnessWord, List.length_map, List.length_zip, List.length_take]
    rw [unaryHalf_eq]; omega
  · simp only [ipaFoldWitnessWord, List.length_map, List.length_zip, List.length_take]
    rw [unaryHalf_eq]; omega
  · intro v hv
    simp only [ipaFoldWitnessWord, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ hq
  · intro v hv
    simp only [ipaFoldWitnessWord, List.mem_map] at hv
    obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ hq

private theorem computableInPolyTime_eyeMod {α : Type} {enc : α ↪ List Bool}
    {q n : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => eyeMod (q a) (n a)) enc (encList (encList encNat)) := by
  have h1q : ComputableInPolyTime (fun a => 1 % q a) enc encNat :=
    ComputableInPolyTime.binary_mod' (.const 1) hq
  let P := encProd encNat encUnary
  let E := encProd P encUnary
  have hf1 : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.1) E encNat :=
    (ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.fst P encUnary)
  have hf2 : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => z.1.2) E encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.fst P encUnary)
  have hf3 : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => z.2) E encUnary :=
    ComputableInPolyTime.snd P encUnary
  have hf : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => if decide (z.1.2 = z.2) then z.1.1 else 0)
      E encNat :=
    (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hf2 hf3) hf1 (.const 0)).of_enc_eq
      fun _ => rfl
  have hcap : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.2))
      (encProd P encUnary) (encProd encNat encUnary) :=
    ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.fst P encUnary)).prod
      (ComputableInPolyTime.snd P encUnary)
  have hrow : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ =>
      (List.range p.1.2).map fun j => if decide (p.2 = j) then p.1.1 else 0)
      (encProd P encUnary) (encList encNat) :=
    (ComputableInPolyTime.mapWith hf hcap
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.snd encNat encUnary).comp
          (ComputableInPolyTime.fst P encUnary)))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWith hrow (h1q.prod hn)
    (ComputableInPolyTime.range.comp hn)).of_enc_eq fun _ => by
      dsimp [eyeMod]

private theorem computableInPolyTime_combineRows {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {n : α → ℕ} {cs : α → List ℕ} {rows : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hn : ComputableInPolyTime n enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encNat))
    (hrows : ComputableInPolyTime rows enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => combineRows (F.order (d a)) (n a) (cs a) (rows a))
      enc (encList encNat) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List ℕ) × (ℕ × List ℕ) =>
        combineRowsStep (F.order p.1.1) p.1.2 p.2)
      (encProd (encProd F.encDesc (encList encNat)) (encProd encNat (encList encNat)))
      (encList encNat) := by
    let E := encProd (encProd F.encDesc (encList encNat)) (encProd encNat (encList encNat))
    have hq' : ComputableInPolyTime (fun p : (F.Desc × List ℕ) × (ℕ × List ℕ) =>
        (F.order p.1.1, p.2.1)) E (encProd encNat encNat) := by fun_prop
    have hf : ComputableInPolyTime (fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
        (z.2.1 + z.1.2 * z.2.2) % z.1.1)
        (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat :=
      ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_add' (by fun_prop)
          (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop))) (by fun_prop)
    have hz : ComputableInPolyTime (fun p : (F.Desc × List ℕ) × (ℕ × List ℕ) =>
        p.1.2.zip p.2.2) E (encList (encProd encNat encNat)) := by fun_prop
    exact (ComputableInPolyTime.mapWith hf hq' hz).of_enc_eq fun _ => rfl
  let B := fun a => n a * (2 * (encNat (F.order (d a))).length + 1)
  have hB : PolyBounded (fun a => (enc a).length) B :=
    hn.polyBounded.mul (((PolyBounded.const 2).mul hq.polyBounded_length).add (.const 1))
  have hinit : ComputableInPolyTime (fun a => List.replicate (n a) 0) enc (encList encNat) :=
    ComputableInPolyTime.replicate hn (.const 0)
  have hzip : ComputableInPolyTime (fun a => (cs a).zip (rows a))
      enc (encList (encProd encNat (encList encNat))) := by fun_prop
  refine (ComputableInPolyTime.foldlWith (encA := encProd encNat (encList encNat))
    (encB := encList encNat) (encP := F.encDesc)
    (step := fun d acc p => combineRowsStep (F.order d) acc p)
    hd hzip hinit hstep hB ?_).of_enc_eq fun _ => rfl
  intro a i _
  have hinv : ∀ (l : List (ℕ × List ℕ)) (acc : List ℕ),
      acc.length ≤ n a → (∀ v ∈ acc, v < F.order (d a)) →
      (l.foldl (combineRowsStep (F.order (d a))) acc).length ≤ n a ∧
        ∀ v ∈ l.foldl (combineRowsStep (F.order (d a))) acc, v < F.order (d a) := by
    intro l
    induction l with
    | nil => intro acc hl hv; exact ⟨hl, hv⟩
    | cons p l ih =>
      intro acc hl _
      obtain ⟨hl', hv'⟩ := combineRowsStep_spec (F.prime_order (d a)).pos hl (r := p.2) (c := p.1)
      exact ih _ hl' hv'
  obtain ⟨hl, hv⟩ := hinv (((cs a).zip (rows a)).take i) (List.replicate (n a) 0) (by simp)
    (fun v hv => by
      rcases List.mem_replicate.mp hv with ⟨_, rfl⟩
      exact (F.prime_order (d a)).pos)
  exact length_encList_le_mul encNat hl fun v hvm => length_encNat_mono (hv v hvm).le

private theorem computableInPolyTime_foldRows {α : Type} {enc : α ↪ List Bool}
    {q aCoeff bCoeff : α → ℕ} {rows : α → List (List ℕ)}
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime aCoeff enc encNat)
    (hb : ComputableInPolyTime bCoeff enc encNat)
    (hrows : ComputableInPolyTime rows enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => foldRows (q a) (aCoeff a) (bCoeff a) (rows a))
      enc (encList (encList encNat)) := by
  have hm : ComputableInPolyTime (fun a => unaryHalf (rows a).length) enc encUnary := by fun_prop
  have hpairs : ComputableInPolyTime
      (fun a => ((rows a).take (unaryHalf (rows a).length)).zip
        ((rows a).drop (unaryHalf (rows a).length)))
      enc (encList (encProd (encList encNat) (encList encNat))) := by fun_prop
  have hf : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List ℕ × List ℕ) =>
        (p.2.1.zip p.2.2).map fun u => (u.1 * p.1.2.1 + u.2 * p.1.2.2) % p.1.1)
      (encProd (encProd encNat (encProd encNat encNat)) (encProd (encList encNat) (encList encNat)))
      (encList encNat) := by
    have hf1 : ComputableInPolyTime
        (fun z : (ℕ × ℕ × ℕ) × (ℕ × ℕ) => (z.2.1 * z.1.2.1 + z.2.2 * z.1.2.2) % z.1.1)
        (encProd (encProd encNat (encProd encNat encNat)) (encProd encNat encNat)) encNat :=
      ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop))
          (ComputableInPolyTime.binary_mul' (by fun_prop) (by fun_prop))) (by fun_prop)
    exact (ComputableInPolyTime.mapWith hf1
      (ComputableInPolyTime.fst _ _) (by fun_prop)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.mapWith hf (hq.prod (ha.prod hb)) hpairs).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_ipaProveWordStep :
    ComputableInPolyTime
      (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ =>
        ipaProveWordStep (F.order p.1.1.1) p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd F.encDesc encUnary) encIPAProveState) encNat)
      encIPAProveState := by
  let E := encProd (encProd (encProd F.encDesc encUnary) encIPAProveState) encNat
  have hd : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ => p.1.1.1)
      E F.encDesc := by fun_prop
  have hn : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ => p.1.1.2)
      E encUnary := by fun_prop
  have hst : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ => p.1.2)
      E encIPAProveState := by fun_prop
  have hx : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ => p.2)
      E encNat := by fun_prop
  have hgRows := encIPAProveState_gRows_polyTime hst
  have hhRows := encIPAProveState_hRows_polyTime hst
  have hw := encIPAProveState_w_polyTime hst
  have hrnds := encIPAProveState_rounds_polyTime hst
  have ha := encIPAWitnessWord_a_polyTime hw
  have hb := encIPAWitnessWord_b_polyTime hw
  have hm : ComputableInPolyTime
      (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ => unaryHalf p.1.2.w.a.length) E encUnary := by
    fun_prop
  have haL := ComputableInPolyTime.listTakeWithInput ha hm
  have haR := ComputableInPolyTime.listDropWithInput ha hm
  have hbL := ComputableInPolyTime.listTakeWithInput hb hm
  have hbR := ComputableInPolyTime.listDropWithInput hb hm
  have hgL := ComputableInPolyTime.listTakeWithInput hgRows hm
  have hgR := ComputableInPolyTime.listDropWithInput hgRows hm
  have hhL := ComputableInPolyTime.listTakeWithInput hhRows hm
  have hhR := ComputableInPolyTime.listDropWithInput hhRows hm
  have hcgL := F.computableInPolyTime_combineRows hd hn haL hgR
  have hchL := F.computableInPolyTime_combineRows hd hn hbR hhL
  have hczL := F.computableInPolyTime_dotProductNat hd haL hbR
  have hcgR := F.computableInPolyTime_combineRows hd hn haR hgL
  have hchR := F.computableInPolyTime_combineRows hd hn hbL hhR
  have hczR := F.computableInPolyTime_dotProductNat hd haR hbL
  have hsr := encIPAScalarRound_mk_polyTime hcgL hchL hczL hcgR hchR hczR
  have hq : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ =>
      F.order p.1.1.1) E encNat := F.computableInPolyTime_order.comp hd
  have hxm : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ =>
      p.2 % F.order p.1.1.1) E encNat := ComputableInPolyTime.binary_mod' hx hq
  have hxi : ComputableInPolyTime (fun p : ((F.Desc × ℕ) × IPAProveState) × ℕ =>
      invModNat (F.order p.1.1.1) p.2) E encNat := F.computableInPolyTime_invModNat hd hx
  have hgRows' := computableInPolyTime_foldRows hq hxi hxm hgRows
  have hhRows' := computableInPolyTime_foldRows hq hxm hxi hhRows
  have hw' := F.computableInPolyTime_ipaFoldWitnessWord hd hw hx
  have hrnds' := (ComputableInPolyTime.cons encIPAScalarRound).comp (hsr.prod hrnds)
  exact (encIPAProveState_mk_polyTime hgRows' hhRows' hw' hrnds').of_enc_eq fun _ => rfl

private theorem length_encList_nat_bound {l : List ℕ} {m q : ℕ}
    (hl : l.length ≤ m) (hv : ∀ v ∈ l, v < q) :
    (encList encNat l).length ≤ m * (2 * (encNat q).length + 1) :=
  length_encList_le_mul encNat hl fun v hvm => length_encNat_mono (hv v hvm).le

private structure IPAProveStateBounded (q n nw : ℕ) (st : IPAProveState) : Prop where
  gLen : st.gRows.length ≤ n
  gRows : ∀ r ∈ st.gRows, r.length ≤ n ∧ ∀ v ∈ r, v < q
  hLen : st.hRows.length ≤ n
  hRows : ∀ r ∈ st.hRows, r.length ≤ n ∧ ∀ v ∈ r, v < q
  waLen : st.w.a.length ≤ nw
  wbLen : st.w.b.length ≤ nw
  waLt : ∀ v ∈ st.w.a, v < q
  wbLt : ∀ v ∈ st.w.b, v < q
  rnds : ∀ sr ∈ st.rounds,
    sr.gL.length ≤ n ∧ sr.hL.length ≤ n ∧ sr.gR.length ≤ n ∧ sr.hR.length ≤ n ∧
    (∀ v ∈ sr.gL, v < q) ∧ (∀ v ∈ sr.hL, v < q) ∧ sr.zL < q ∧
    (∀ v ∈ sr.gR, v < q) ∧ (∀ v ∈ sr.hR, v < q) ∧ sr.zR < q

private theorem ipaProveWordStep_bounded {q n nw : ℕ} (hq : 0 < q) (st : IPAProveState) (x : ℕ)
    (hst : IPAProveStateBounded q n nw st) :
    IPAProveStateBounded q n nw (ipaProveWordStep q n st x) := by
  have hg' := foldRows_spec (invModNat q x) (x % q) hq hst.gLen fun r hrm => (hst.gRows r hrm).1
  have hh' := foldRows_spec (x % q) (invModNat q x) hq hst.hLen fun r hrm => (hst.hRows r hrm).1
  have hw' := ipaFoldWitnessWord_spec hq st.w x hst.waLen hst.wbLen
  have c1 := combineRows_spec (n := n) hq (st.w.a.take (unaryHalf st.w.a.length))
    (st.gRows.drop (unaryHalf st.w.a.length))
  have c2 := combineRows_spec (n := n) hq (st.w.b.drop (unaryHalf st.w.a.length))
    (st.hRows.take (unaryHalf st.w.a.length))
  have c3 := combineRows_spec (n := n) hq (st.w.a.drop (unaryHalf st.w.a.length))
    (st.gRows.take (unaryHalf st.w.a.length))
  have c4 := combineRows_spec (n := n) hq (st.w.b.take (unaryHalf st.w.a.length))
    (st.hRows.drop (unaryHalf st.w.a.length))
  have hdot {l₁ l₂ : List ℕ} : dotProductNat q l₁ l₂ < q := by
    unfold dotProductNat
    have aux : ∀ (p : List (ℕ × ℕ)) (acc : ℕ), acc < q →
        (p.foldl (fun acc u => (acc + u.1 * u.2) % q) acc) < q := by
      intro p
      induction p with
      | nil => intro acc hacc; exact hacc
      | cons _ p ih => intro acc _; exact ih _ (Nat.mod_lt _ hq)
    exact aux _ 0 hq
  refine ⟨hg'.1, hg'.2, hh'.1, hh'.2, hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2, ?_⟩
  intro sr hsr
  simp only [ipaProveWordStep, List.mem_cons] at hsr
  rcases hsr with rfl | hsr
  · exact ⟨c1.1, c2.1, c3.1, c4.1, c1.2, c2.2, hdot, c3.2, c4.2, hdot⟩
  · exact hst.rnds sr hsr

private theorem ipaProveWord_foldl_bounded {q n nw : ℕ} (hq : 0 < q) (l : List ℕ)
    (st : IPAProveState) (hst : IPAProveStateBounded q n nw st) :
    IPAProveStateBounded q n nw (l.foldl (ipaProveWordStep q n) st) ∧
      (l.foldl (ipaProveWordStep q n) st).rounds.length = st.rounds.length + l.length := by
  induction l generalizing st with
  | nil => exact ⟨hst, by simp⟩
  | cons x l ih =>
    obtain ⟨hb, hl⟩ := ih (ipaProveWordStep q n st x) (ipaProveWordStep_bounded hq st x hst)
    refine ⟨hb, ?_⟩
    rw [List.foldl_cons, hl]
    dsimp [ipaProveWordStep]
    omega

private theorem length_encIPAScalarRound_le {sr : IPAScalarRound} {n q : ℕ}
    (hsr : sr.gL.length ≤ n ∧ sr.hL.length ≤ n ∧ sr.gR.length ≤ n ∧ sr.hR.length ≤ n ∧
      (∀ v ∈ sr.gL, v < q) ∧ (∀ v ∈ sr.hL, v < q) ∧ sr.zL < q ∧
      (∀ v ∈ sr.gR, v < q) ∧ (∀ v ∈ sr.hR, v < q) ∧ sr.zR < q) :
    (encIPAScalarRound sr).length ≤
      16 * (n * (2 * (encNat q).length + 1) + (encNat q).length + 4) := by
  have h1 := length_encList_nat_bound hsr.1 hsr.2.2.2.2.1
  have h2 := length_encList_nat_bound hsr.2.1 hsr.2.2.2.2.2.1
  have h3 := length_encList_nat_bound hsr.2.2.1 hsr.2.2.2.2.2.2.2.1
  have h4 := length_encList_nat_bound hsr.2.2.2.1 hsr.2.2.2.2.2.2.2.2.1
  have hzL := length_encNat_mono hsr.2.2.2.2.2.2.1.le
  have hzR := length_encNat_mono hsr.2.2.2.2.2.2.2.2.2.le
  enc_len [encIPAScalarRound_apply]

private def ipaProveStateBound (bq n nw rLen : ℕ) : ℕ :=
  16 * (n * (2 * (n * (2 * bq + 1)) + 1) + nw * (2 * bq + 1) +
    rLen * (2 * (16 * (n * (2 * bq + 1) + bq + 4)) + 1) + 16)

private theorem length_encIPAProveState_le {q n nw rLen : ℕ} {st : IPAProveState}
    (hst : IPAProveStateBounded q n nw st) (hr : st.rounds.length ≤ rLen) :
    (encIPAProveState st).length ≤ ipaProveStateBound (encNat q).length n nw rLen := by
  have hgr := length_encList_le_mul (encList encNat) hst.gLen fun r hrm =>
    length_encList_nat_bound (hst.gRows r hrm).1 (hst.gRows r hrm).2
  have hhr := length_encList_le_mul (encList encNat) hst.hLen fun r hrm =>
    length_encList_nat_bound (hst.hRows r hrm).1 (hst.hRows r hrm).2
  have hwa := length_encList_nat_bound hst.waLen hst.waLt
  have hwb := length_encList_nat_bound hst.wbLen hst.wbLt
  have hrnds := length_encList_le_mul encIPAScalarRound hr fun sr hsrm =>
    length_encIPAScalarRound_le (hst.rnds sr hsrm)
  unfold ipaProveStateBound
  enc_len [encIPAProveState_apply, encIPAWitnessWord_apply]

private theorem ipaProveWord_init_bounded {q n : ℕ} (hq : 0 < q) (wa wb : List ℕ) :
    IPAProveStateBounded q n (wa.length + wb.length)
      { gRows := eyeMod q n
        hRows := eyeMod q n
        w := ⟨wa.map (· % q), wb.map (· % q)⟩
        rounds := [] } := by
  obtain ⟨hel, hev⟩ := eyeMod_spec (n := n) hq
  refine ⟨hel.le, fun r hr => ⟨(hev r hr).1.le, (hev r hr).2⟩,
    hel.le, fun r hr => ⟨(hev r hr).1.le, (hev r hr).2⟩,
    by simp, by simp, ?_, ?_, by simp⟩
  · intro v hv; simp only [List.mem_map] at hv; obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ hq
  · intro v hv; simp only [List.mem_map] at hv; obtain ⟨_, _, rfl⟩ := hv; exact Nat.mod_lt _ hq

private theorem computableInPolyTime_ipaProveOkLen {α : Type} {enc : α ↪ List Bool}
    {gens : α → IPAGensWord} {w : α → IPAWitnessWord} {xs : α → List ℕ}
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => ipaProveOkLen (gens a) (w a) (xs a)) enc encBool := by
  have hg := encIPAGensWord_g_polyTime hgens
  have hh := encIPAGensWord_h_polyTime hgens
  have hwa := encIPAWitnessWord_a_polyTime hw
  have hwb := encIPAWitnessWord_b_polyTime hw
  have hn : ComputableInPolyTime (fun a => (gens a).g.length) enc encUnary := by fun_prop
  have h1 : ComputableInPolyTime (fun a => decide (0 < (gens a).g.length)) enc encBool := by
    fun_prop
  have h2 : ComputableInPolyTime (fun a => decide ((gens a).g.length = (gens a).h.length))
      enc encBool := by fun_prop
  have h3 : ComputableInPolyTime (fun a => decide ((w a).a.length = (gens a).g.length))
      enc encBool := by fun_prop
  have h4 : ComputableInPolyTime (fun a => decide ((w a).b.length = (gens a).g.length))
      enc encBool := by fun_prop
  have h5 : ComputableInPolyTime
      (fun a => decide (pow2Capped (gens a).g.length (xs a) = (gens a).g.length)) enc encBool :=
    ComputableInPolyTime.decide_eq' (computableInPolyTime_pow2Capped hn hxs) hn
  exact (((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5

private theorem polyBounded_ipaProveStateBound {α : Type} {f : α → ℕ}
    {bq n nw rLen : α → ℕ} (hbq : PolyBounded f bq) (hn : PolyBounded f n)
    (hnw : PolyBounded f nw) (hr : PolyBounded f rLen) :
    PolyBounded f (fun a => ipaProveStateBound (bq a) (n a) (nw a) (rLen a)) := by
  unfold ipaProveStateBound
  have hbr := hn.mul (((PolyBounded.const 2).mul hbq).add (.const 1))
  have hbrows := hn.mul (((PolyBounded.const 2).mul hbr).add (.const 1))
  have hbw := hnw.mul (((PolyBounded.const 2).mul hbq).add (.const 1))
  have hbsr := (PolyBounded.const 16).mul ((hbr.add hbq).add (.const 4))
  exact (PolyBounded.const 16).mul
    (((hbrows.add hbw).add (hr.mul (((PolyBounded.const 2).mul hbsr).add (.const 1)))).add
      (.const 16))

private theorem ipaProveWord_prefix_bound (d : F.Desc) (gens : IPAGensWord)
    (w : IPAWitnessWord) (xs : List ℕ) (i : ℕ) :
    (encIPAProveState (((if ipaProveOkLen gens w xs then xs else []).take i).foldl
        (ipaProveWordStep (F.order d) gens.g.length)
        (F.ipaProveInitState d gens w))).length ≤
      ipaProveStateBound (encNat (F.order d)).length gens.g.length (w.a.length + w.b.length)
        xs.length := by
  obtain ⟨hb, hl⟩ := ipaProveWord_foldl_bounded (F.prime_order d).pos
    ((if ipaProveOkLen gens w xs then xs else []).take i)
    (F.ipaProveInitState d gens w)
    (ipaProveWord_init_bounded (F.prime_order d).pos w.a w.b)
  have hrLen : (((if ipaProveOkLen gens w xs then xs else []).take i).foldl
      (ipaProveWordStep (F.order d) gens.g.length)
      (F.ipaProveInitState d gens w)).rounds.length ≤ xs.length := by
    rw [hl, show (F.ipaProveInitState d gens w).rounds.length = 0 from rfl, zero_add,
      List.length_take]
    by_cases hokT : ipaProveOkLen gens w xs = true
    · simp [hokT]
    · simp [hokT]
  exact length_encIPAProveState_le hb hrLen

private theorem computableInPolyTime_ipaProveWord_fold {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => (if ipaProveOkLen (gens a) (w a) (xs a) then xs a else []).foldl
        (ipaProveWordStep (F.order (d a)) (gens a).g.length)
        (F.ipaProveInitState (d a) (gens a) (w a)))
      enc encIPAProveState := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hwa := encIPAWitnessWord_a_polyTime hw
  have hwb := encIPAWitnessWord_b_polyTime hw
  have hn : ComputableInPolyTime (fun a => (gens a).g.length) enc encUnary := by
    have hg := encIPAGensWord_g_polyTime hgens; fun_prop
  have hok := computableInPolyTime_ipaProveOkLen hgens hw hxs
  have hxsSafe : ComputableInPolyTime
      (fun a => if ipaProveOkLen (gens a) (w a) (xs a) then xs a else [])
      enc (encList encNat) :=
    (ComputableInPolyTime.ite' hok hxs (.const [])).of_enc_eq fun _ => rfl
  have heye := computableInPolyTime_eyeMod hq hn
  have hwMod : ComputableInPolyTime
      (fun a => IPAWitnessWord.mk ((w a).a.map (· % F.order (d a)))
        ((w a).b.map (· % F.order (d a)))) enc encIPAWitnessWord := by
    have hfMod : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % p.1)
        (encProd encNat encNat) encNat :=
      ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat)
    exact (encIPAWitnessWord_mk_polyTime
      (ComputableInPolyTime.mapWith hfMod hq hwa)
      (ComputableInPolyTime.mapWith hfMod hq hwb)).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime (fun a => F.ipaProveInitState (d a) (gens a) (w a))
      enc encIPAProveState :=
    (encIPAProveState_mk_polyTime heye heye hwMod (.const [])).of_enc_eq fun _ => rfl
  have hBwa : PolyBounded (fun a => (enc a).length) (fun a => (w a).a.length) :=
    (ComputableInPolyTime.length_list encNat |>.comp hwa).polyBounded
  have hBwb : PolyBounded (fun a => (enc a).length) (fun a => (w a).b.length) :=
    (ComputableInPolyTime.length_list encNat |>.comp hwb).polyBounded
  have hBxs : PolyBounded (fun a => (enc a).length) (fun a => (xs a).length) :=
    (ComputableInPolyTime.length_list encNat |>.comp hxs).polyBounded
  let B := fun a => ipaProveStateBound (encNat (F.order (d a))).length (gens a).g.length
    ((w a).a.length + (w a).b.length) (xs a).length
  have hB : PolyBounded (fun a => (enc a).length) B :=
    polyBounded_ipaProveStateBound hq.polyBounded_length hn.polyBounded (hBwa.add hBwb) hBxs
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encIPAProveState) (encP := encProd F.encDesc encUnary)
    (par := fun a => (d a, (gens a).g.length))
    (list := fun a => if ipaProveOkLen (gens a) (w a) (xs a) then xs a else [])
    (init := fun a => F.ipaProveInitState (d a) (gens a) (w a))
    (step := fun p st x => ipaProveWordStep (F.order p.1) p.2 st x)
    (hd.prod hn) hxsSafe hinit F.computableInPolyTime_ipaProveWordStep hB ?_
  intro a i _
  exact F.ipaProveWord_prefix_bound (d a) (gens a) (w a) (xs a) i

theorem computableInPolyTime_ipaProveWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hvalid : ∀ a, (gens a).IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.ipaProveWord (d a) (gens a) (w a) (xs a))
      enc encIPAProofWord := by
  have hfold := F.computableInPolyTime_ipaProveWord_fold hd hgens hw hxs
  have hrndsRev : ComputableInPolyTime
      (fun a => ((if ipaProveOkLen (gens a) (w a) (xs a) then xs a else []).foldl
        (ipaProveWordStep (F.order (d a)) (gens a).g.length)
        (F.ipaProveInitState (d a) (gens a) (w a))).rounds.reverse)
      enc (encList encIPAScalarRound) :=
    (ComputableInPolyTime.listReverse encIPAScalarRound).comp
      (encIPAProveState_rounds_polyTime hfold)
  have hmapStep : ComputableInPolyTime (fun p : α × IPAScalarRound =>
      IPARoundWord.mk
        (F.add (d p.1, F.add (d p.1, F.groupMsmWord (d p.1) p.2.gL (gens p.1).g,
          F.groupMsmWord (d p.1) p.2.hL (gens p.1).h),
          F.smul (d p.1, p.2.zL, (gens p.1).u)))
        (F.add (d p.1, F.add (d p.1, F.groupMsmWord (d p.1) p.2.gR (gens p.1).g,
          F.groupMsmWord (d p.1) p.2.hR (gens p.1).h),
          F.smul (d p.1, p.2.zR, (gens p.1).u))))
      (encProd enc encIPAScalarRound) encIPARoundWord := by
    have hd' : ComputableInPolyTime (fun p : α × IPAScalarRound => d p.1)
        (encProd enc encIPAScalarRound) F.encDesc := hd.comp (ComputableInPolyTime.fst _ _)
    have hg' : ComputableInPolyTime (fun p : α × IPAScalarRound => (gens p.1).g)
        (encProd enc encIPAScalarRound) (encList encBits) :=
      (encIPAGensWord_g_polyTime hgens).comp (ComputableInPolyTime.fst _ _)
    have hh' : ComputableInPolyTime (fun p : α × IPAScalarRound => (gens p.1).h)
        (encProd enc encIPAScalarRound) (encList encBits) :=
      (encIPAGensWord_h_polyTime hgens).comp (ComputableInPolyTime.fst _ _)
    have hu' : ComputableInPolyTime (fun p : α × IPAScalarRound => (gens p.1).u)
        (encProd enc encIPAScalarRound) encBits :=
      (encIPAGensWord_u_polyTime hgens).comp (ComputableInPolyTime.fst _ _)
    have hsr : ComputableInPolyTime (fun p : α × IPAScalarRound => p.2)
        (encProd enc encIPAScalarRound) encIPAScalarRound := ComputableInPolyTime.snd _ _
    have mgL := F.computableInPolyTime_groupMsmWord_on hd' (encIPAScalarRound_gL_polyTime hsr) hg'
      fun p e he => (hvalid p.1).2.1 e he
    have mhL := F.computableInPolyTime_groupMsmWord_on hd' (encIPAScalarRound_hL_polyTime hsr) hh'
      fun p e he => (hvalid p.1).2.2.1 e he
    have mgR := F.computableInPolyTime_groupMsmWord_on hd' (encIPAScalarRound_gR_polyTime hsr) hg'
      fun p e he => (hvalid p.1).2.1 e he
    have mhR := F.computableInPolyTime_groupMsmWord_on hd' (encIPAScalarRound_hR_polyTime hsr) hh'
      fun p e he => (hvalid p.1).2.2.1 e he
    have hzL := encIPAScalarRound_zL_polyTime hsr
    have hzR := encIPAScalarRound_zR_polyTime hsr
    have hcL := F.computableInPolyTime_add_comp hd' (F.computableInPolyTime_add_comp hd' mgL mhL)
      (F.computableInPolyTime_smul_comp hd' hzL hu')
    have hcR := F.computableInPolyTime_add_comp hd' (F.computableInPolyTime_add_comp hd' mgR mhR)
      (F.computableInPolyTime_smul_comp hd' hzR hu')
    exact (encIPARoundWord_mk_polyTime hcL hcR).of_enc_eq fun _ => rfl
  have hrnds := ComputableInPolyTime.mapWith hmapStep (ComputableInPolyTime.id') hrndsRev
  have hwOut := encIPAProveState_w_polyTime hfold
  have hfa := ComputableInPolyTime.listHeadDWithInput (fallback := fun _ => 0)
    (encIPAWitnessWord_a_polyTime hwOut) (.const 0)
  have hfb := ComputableInPolyTime.listHeadDWithInput (fallback := fun _ => 0)
    (encIPAWitnessWord_b_polyTime hwOut) (.const 0)
  exact (encIPAProofWord_mk_polyTime hrnds hfa hfb).of_enc_eq fun _ => rfl

private theorem combineRowsStep_ofFn (q n : ℕ) [NeZero q] (acc r : Fin n → ZMod q)
    (c : ZMod q) :
    combineRowsStep q (List.ofFn fun j => (acc j).val)
        (c.val, List.ofFn fun j => (r j).val) =
      List.ofFn fun j => (acc j + c * r j).val := by
  apply List.ext_getElem
  · simp [combineRowsStep, List.length_map, List.length_zip]
  · intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp only [combineRowsStep, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    have hlt : ((acc ⟨i, hi₂⟩).val + c.val * (r ⟨i, hi₂⟩).val) % q < q :=
      Nat.mod_lt _ (NeZero.pos q)
    have hcast : ((((acc ⟨i, hi₂⟩).val + c.val * (r ⟨i, hi₂⟩).val) % q : ℕ) : ZMod q) =
        acc ⟨i, hi₂⟩ + c * r ⟨i, hi₂⟩ := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hlt] at hv

private theorem combineRows_ofFn (d : F.Desc) {m n : ℕ} (cs : Fin m → ZMod (F.order d))
    (M : Fin m → Fin n → ZMod (F.order d)) :
    combineRows (F.order d) n (List.ofFn fun i => (cs i).val)
        (List.ofFn fun i => List.ofFn fun j => (M i j).val) =
      List.ofFn fun j => (∑ i : Fin m, cs i * M i j).val := by
  have aux : ∀ (l : List (ZMod (F.order d) × (Fin n → ZMod (F.order d))))
      (acc : Fin n → ZMod (F.order d)),
      ((l.map fun p => (p.1.val, List.ofFn fun j => (p.2 j).val)).foldl
          (combineRowsStep (F.order d)) (List.ofFn fun j => (acc j).val)) =
        List.ofFn fun j => (acc j + (l.map fun p => fun k => p.1 * p.2 k).sum j).val := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p l ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons, combineRowsStep_ofFn, ih]
      congr 1; funext j; simp [add_assoc]
  have hzip : (List.ofFn fun i => (cs i).val).zip
        (List.ofFn fun i => List.ofFn fun j => (M i j).val) =
      (List.ofFn fun i => (cs i, M i)).map fun p =>
        (p.1.val, List.ofFn fun j => (p.2 j).val) := by
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_map, List.length_ofFn] at hi₂
    simp only [List.getElem_zip, List.getElem_map, List.getElem_ofFn]
  have hrep : List.replicate n 0 = List.ofFn fun _ : Fin n => (0 : ZMod (F.order d)).val := by
    apply List.ext_getElem <;> simp
  rw [combineRows, hzip, hrep, aux]
  congr 1; funext j
  simp [List.map_ofFn, List.sum_ofFn]

private theorem groupMsmWord_combineRows (d : F.Desc) {m n : ℕ}
    (cs : Fin m → ZMod (F.order d)) (M : Fin m → Fin n → ZMod (F.order d))
    (g0 : Fin n → F.Carrier d) (g' : Fin m → F.Carrier d)
    (hM : ∀ i, ∑ j : Fin n, M i j • g0 j = g' i) :
    F.groupMsmWord d (combineRows (F.order d) n (List.ofFn fun i => (cs i).val)
        (List.ofFn fun i => List.ofFn fun j => (M i j).val))
        (List.ofFn fun j => F.encode d (g0 j)) =
      F.encode d (∑ i : Fin m, cs i • g' i) := by
  rw [combineRows_ofFn, F.groupMsmWord_ofFn]
  congr 1
  simp_rw [Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← hM i, Finset.smul_sum]

private theorem eyeMod_ofFn (d : F.Desc) (n : ℕ) :
    eyeMod (F.order d) n =
      List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
        (if i = j then (1 : ZMod (F.order d)) else 0).val := by
  apply List.ext_getElem (by simp [eyeMod])
  intro i _ hi₂
  simp only [List.length_ofFn] at hi₂
  simp only [eyeMod, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro j _ hj₂
  simp only [List.length_ofFn] at hj₂
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases hij : i = j
  · subst hij
    simp only [decide_true, ↓reduceIte]
    rw [← Nat.cast_one (R := ZMod (F.order d)), ZMod.val_natCast]
  · have hne : decide (i = j) = false := decide_eq_false hij
    rw [hne]
    have hfn : (⟨i, hi₂⟩ : Fin n) ≠ ⟨j, hj₂⟩ := fun h => hij (congrArg Fin.val h)
    simp [hfn, ZMod.val_zero]

private theorem foldRows_ofFn (d : F.Desc) {k n : ℕ}
    (aCoeff bCoeff : ZMod (F.order d))
    (M : Fin (2 ^ (k + 1)) → Fin n → ZMod (F.order d)) :
    foldRows (F.order d) aCoeff.val bCoeff.val
        (List.ofFn fun i => List.ofFn fun j => (M i j).val) =
      List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j : Fin n =>
        (aCoeff * M (leftIdx i) j + bCoeff * M (rightIdx i) j).val := by
  have hm : unaryHalf (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
      List.ofFn fun j : Fin n => (M i j).val).length = 2 ^ k := by
    rw [List.length_ofFn, unaryHalf_eq, Nat.pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  simp only [foldRows, hm, take_ofFn_half, drop_ofFn_half]
  apply List.ext_getElem (by simp)
  intro i _ hi₂
  simp only [List.length_ofFn] at hi₂
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro j _ hj₂
  simp only [List.length_ofFn] at hj₂
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  have hlt : ((M (leftIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩).val * aCoeff.val +
      (M (rightIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩).val * bCoeff.val) % F.order d < F.order d :=
    Nat.mod_lt _ (F.prime_order d).pos
  have hcast : ((((M (leftIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩).val * aCoeff.val +
      (M (rightIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩).val * bCoeff.val) % F.order d : ℕ) : ZMod (F.order d)) =
      aCoeff * M (leftIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩ + bCoeff * M (rightIdx ⟨i, hi₂⟩) ⟨j, hj₂⟩ := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    ring
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt hlt] at hv

private theorem ipaProveWordStep_round (d : F.Desc) {k n0 : ℕ}
    (gens0 : IPAGens (ZMod (F.order d)) (F.Carrier d) n0)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (Mg Mh : Fin (2 ^ (k + 1)) → Fin n0 → ZMod (F.order d))
    (hMg : ∀ i, ∑ j : Fin n0, Mg i j • gens0.g j = gens.g i)
    (hMh : ∀ i, ∑ j : Fin n0, Mh i j • gens0.h j = gens.h i)
    (hU : gens.u = gens0.u)
    (w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1))) :
    let m := unaryHalf w.toWord.a.length
    let gR := (List.ofFn fun i => List.ofFn fun j => (Mg i j).val).drop m
    let gL := (List.ofFn fun i => List.ofFn fun j => (Mg i j).val).take m
    let hL := (List.ofFn fun i => List.ofFn fun j => (Mh i j).val).take m
    let hR := (List.ofFn fun i => List.ofFn fun j => (Mh i j).val).drop m
    let sr : IPAScalarRound :=
      { gL := combineRows (F.order d) n0 (w.toWord.a.take m) gR
        hL := combineRows (F.order d) n0 (w.toWord.b.drop m) hL
        zL := dotProductNat (F.order d) (w.toWord.a.take m) (w.toWord.b.drop m)
        gR := combineRows (F.order d) n0 (w.toWord.a.drop m) gL
        hR := combineRows (F.order d) n0 (w.toWord.b.take m) hR
        zR := dotProductNat (F.order d) (w.toWord.a.drop m) (w.toWord.b.take m) }
    IPARoundWord.mk
      (F.add (d, F.add (d, F.groupMsmWord d sr.gL (gens0.toWord F d).g,
        F.groupMsmWord d sr.hL (gens0.toWord F d).h), F.smul (d, sr.zL, (gens0.toWord F d).u)))
      (F.add (d, F.add (d, F.groupMsmWord d sr.gR (gens0.toWord F d).g,
        F.groupMsmWord d sr.hR (gens0.toWord F d).h), F.smul (d, sr.zR, (gens0.toWord F d).u))) =
      IPARound.toWord F d (ipaCrossTerms gens w) := by
  have hm : unaryHalf w.toWord.a.length = 2 ^ k := by
    simp [IPAWitness.toWord, unaryHalf_eq, Nat.pow_succ]
  have haL : w.toWord.a.take (2 ^ k) = List.ofFn fun i : Fin (2 ^ k) => (w.a (leftIdx i)).val := by
    simpa [IPAWitness.toWord] using take_ofFn_half (fun i => (w.a i).val)
  have haR : w.toWord.a.drop (2 ^ k) = List.ofFn fun i : Fin (2 ^ k) => (w.a (rightIdx i)).val := by
    simpa [IPAWitness.toWord] using drop_ofFn_half (fun i => (w.a i).val)
  have hbL : w.toWord.b.take (2 ^ k) = List.ofFn fun i : Fin (2 ^ k) => (w.b (leftIdx i)).val := by
    simpa [IPAWitness.toWord] using take_ofFn_half (fun i => (w.b i).val)
  have hbR : w.toWord.b.drop (2 ^ k) = List.ofFn fun i : Fin (2 ^ k) => (w.b (rightIdx i)).val := by
    simpa [IPAWitness.toWord] using drop_ofFn_half (fun i => (w.b i).val)
  have hgL : (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
        List.ofFn fun j => (Mg i j).val).take (2 ^ k) =
      List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j => (Mg (leftIdx i) j).val :=
    take_ofFn_half (fun i => List.ofFn fun j => (Mg i j).val)
  have hgR : (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
        List.ofFn fun j => (Mg i j).val).drop (2 ^ k) =
      List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j => (Mg (rightIdx i) j).val :=
    drop_ofFn_half (fun i => List.ofFn fun j => (Mg i j).val)
  have hhL : (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
        List.ofFn fun j => (Mh i j).val).take (2 ^ k) =
      List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j => (Mh (leftIdx i) j).val :=
    take_ofFn_half (fun i => List.ofFn fun j => (Mh i j).val)
  have hhR : (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
        List.ofFn fun j => (Mh i j).val).drop (2 ^ k) =
      List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j => (Mh (rightIdx i) j).val :=
    drop_ofFn_half (fun i => List.ofFn fun j => (Mh i j).val)
  dsimp only
  rw [hm]
  have hg0 : (gens0.toWord F d).g = List.ofFn fun j => F.encode d (gens0.g j) := rfl
  have hh0 : (gens0.toWord F d).h = List.ofFn fun j => F.encode d (gens0.h j) := rfl
  have hu0 : (gens0.toWord F d).u = F.encode d gens0.u := rfl
  rw [hg0, hh0, hu0, ← hU, haL, haR, hbL, hbR, hgL, hgR, hhL, hhR,
    groupMsmWord_combineRows F d _ _ gens0.g _ (fun i => hMg (rightIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.h _ (fun i => hMh (leftIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.g _ (fun i => hMg (leftIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.h _ (fun i => hMh (rightIdx i))]
  simp only [IPARound.toWord, F.smul_encode, F.add_encode, dotProductNat_ofFn, ipaCrossTerms]
  rfl

private theorem ipaProveWord_fold_aux (d : F.Desc) {n0 : ℕ}
    (gens0 : IPAGens (ZMod (F.order d)) (F.Carrier d) n0) :
    ∀ {k : ℕ} (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
      (Mg Mh : Fin (2 ^ k) → Fin n0 → ZMod (F.order d))
      (_hMg : ∀ i, ∑ j : Fin n0, Mg i j • gens0.g j = gens.g i)
      (_hMh : ∀ i, ∑ j : Fin n0, Mh i j • gens0.h j = gens.h i)
      (_hU : gens.u = gens0.u)
      (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
      (xs : Fin k → (ZMod (F.order d))ˣ) (acc : List IPAScalarRound),
      let st := (List.ofFn fun i => (xs i).val.val).foldl (ipaProveWordStep (F.order d) n0)
        { gRows := List.ofFn fun i => List.ofFn fun j => (Mg i j).val
          hRows := List.ofFn fun i => List.ofFn fun j => (Mh i j).val
          w := w.toWord
          rounds := acc }
      let mapSr := fun sr : IPAScalarRound =>
        IPARoundWord.mk
          (F.add (d, F.add (d, F.groupMsmWord d sr.gL (gens0.toWord F d).g,
            F.groupMsmWord d sr.hL (gens0.toWord F d).h),
            F.smul (d, sr.zL, (gens0.toWord F d).u)))
          (F.add (d, F.add (d, F.groupMsmWord d sr.gR (gens0.toWord F d).g,
            F.groupMsmWord d sr.hR (gens0.toWord F d).h),
            F.smul (d, sr.zR, (gens0.toWord F d).u)))
      st.rounds.reverse.map mapSr =
        acc.reverse.map mapSr ++
          List.ofFn (fun i => IPARound.toWord F d ((ipaProve gens w xs).rounds i)) ∧
      st.w.a.headD 0 = (ipaProve gens w xs).finalA.val ∧
      st.w.b.headD 0 = (ipaProve gens w xs).finalB.val
  | 0, gens, Mg, Mh, hMg, hMh, hU, w, xs, acc => by
    simp [ipaProve, IPAWitness.toWord]
  | k + 1, gens, Mg, Mh, hMg, hMh, hU, w, xs, acc => by
    have hxi := invModNat_unit_val (F.prime_order d) (xs 0)
    have hx_val : (xs 0).val.val % F.order d = (xs 0).val.val :=
      Nat.mod_eq_of_lt (ZMod.val_lt _)
    have hfoldG := F.foldRows_ofFn d (xs 0)⁻¹.val (xs 0).val Mg
    have hfoldH := F.foldRows_ofFn d (xs 0).val (xs 0)⁻¹.val Mh
    rw [← hx_val, ← hxi] at hfoldG hfoldH
    let sr0 : IPAScalarRound :=
      { gL := combineRows (F.order d) n0 (w.toWord.a.take (unaryHalf w.toWord.a.length))
          ((List.ofFn fun i => List.ofFn fun j => (Mg i j).val).drop
            (unaryHalf w.toWord.a.length))
        hL := combineRows (F.order d) n0 (w.toWord.b.drop (unaryHalf w.toWord.a.length))
          ((List.ofFn fun i => List.ofFn fun j => (Mh i j).val).take
            (unaryHalf w.toWord.a.length))
        zL := dotProductNat (F.order d) (w.toWord.a.take (unaryHalf w.toWord.a.length))
          (w.toWord.b.drop (unaryHalf w.toWord.a.length))
        gR := combineRows (F.order d) n0 (w.toWord.a.drop (unaryHalf w.toWord.a.length))
          ((List.ofFn fun i => List.ofFn fun j => (Mg i j).val).take
            (unaryHalf w.toWord.a.length))
        hR := combineRows (F.order d) n0 (w.toWord.b.take (unaryHalf w.toWord.a.length))
          ((List.ofFn fun i => List.ofFn fun j => (Mh i j).val).drop
            (unaryHalf w.toWord.a.length))
        zR := dotProductNat (F.order d) (w.toWord.a.drop (unaryHalf w.toWord.a.length))
          (w.toWord.b.take (unaryHalf w.toWord.a.length)) }
    have ih := ipaProveWord_fold_aux d gens0 (ipaFoldGenerators gens (xs 0))
      (fun i j => (xs 0)⁻¹.val * Mg (leftIdx i) j + (xs 0).val * Mg (rightIdx i) j)
      (fun i j => (xs 0).val * Mh (leftIdx i) j + (xs 0)⁻¹.val * Mh (rightIdx i) j)
      (fun i => by
        simp only [ipaFoldGenerators, leftHalf, rightHalf, add_smul, Finset.sum_add_distrib]
        simp_rw [← smul_smul, ← Finset.smul_sum, hMg (leftIdx i), hMg (rightIdx i)])
      (fun i => by
        simp only [ipaFoldGenerators, leftHalf, rightHalf, add_smul, Finset.sum_add_distrib]
        simp_rw [← smul_smul, ← Finset.smul_sum, hMh (leftIdx i), hMh (rightIdx i)])
      hU (ipaFoldWitness w (xs 0)) (Fin.tail xs) (sr0 :: acc)
    have hrnd := F.ipaProveWordStep_round d gens0 gens Mg Mh hMg hMh hU w
    have hstep : (List.ofFn fun i : Fin (k + 1) => (xs i).val.val).foldl
        (ipaProveWordStep (F.order d) n0)
        { gRows := List.ofFn fun i => List.ofFn fun j => (Mg i j).val
          hRows := List.ofFn fun i => List.ofFn fun j => (Mh i j).val
          w := w.toWord, rounds := acc } =
        (List.ofFn fun i : Fin k => ((Fin.tail xs) i).val.val).foldl
          (ipaProveWordStep (F.order d) n0)
          { gRows := List.ofFn fun i => List.ofFn fun j =>
              ((xs 0)⁻¹.val * Mg (leftIdx i) j + (xs 0).val * Mg (rightIdx i) j).val
            hRows := List.ofFn fun i => List.ofFn fun j =>
              ((xs 0).val * Mh (leftIdx i) j + (xs 0)⁻¹.val * Mh (rightIdx i) j).val
            w := (ipaFoldWitness w (xs 0)).toWord, rounds := sr0 :: acc } := by
      rw [List.ofFn_succ, List.foldl_cons]
      simp only [ipaProveWordStep, hfoldG, hfoldH,
        @ipaFoldWitnessWord_toWord (F.order d) k ⟨F.prime_order d⟩ w (xs 0)]
      rfl
    rw [hstep]
    refine ⟨?_, ih.2.1, ih.2.2⟩
    rw [ih.1, List.reverse_cons, List.map_append, List.map_singleton, hrnd, List.append_assoc,
      List.singleton_append]
    congr 1
    simp only [ipaProve, List.ofFn_succ]; rfl

theorem ipaProveWord_toWord (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
    (xs : Fin k → (ZMod (F.order d))ˣ) :
    F.ipaProveWord d (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val) =
      (ipaProve gens w xs).toWord F d := by
  have hpow : pow2Capped (2 ^ k) (List.ofFn fun i : Fin k => (xs i).val.val) = 2 ^ k := by
    simpa only [List.length_ofFn] using pow2Capped_eq_pow (2 ^ k)
      (List.ofFn fun i : Fin k => (xs i).val.val) (by rw [List.length_ofFn])
  have hok : ipaProveOkLen (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val) =
      true := by
    simp [ipaProveOkLen, IPAGens.toWord, IPAWitness.toWord, hpow]
  have hwaMod : w.toWord.a.map (· % F.order d) = w.toWord.a := by
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [IPAWitness.toWord, List.length_ofFn] at hi₂
    simp only [IPAWitness.toWord, List.getElem_map, List.getElem_ofFn,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hwbMod : w.toWord.b.map (· % F.order d) = w.toWord.b := by
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [IPAWitness.toWord, List.length_ofFn] at hi₂
    simp only [IPAWitness.toWord, List.getElem_map, List.getElem_ofFn,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have haux := F.ipaProveWord_fold_aux d gens gens
    (fun i j => if i = j then (1 : ZMod (F.order d)) else 0)
    (fun i j => if i = j then (1 : ZMod (F.order d)) else 0)
    (fun i => by simp) (fun i => by simp) rfl w xs []
  simp only [List.reverse_nil, List.map_nil, List.nil_append] at haux
  have hlenG : (gens.toWord F d).g.length = 2 ^ k := by simp [IPAGens.toWord]
  have hinitEq : F.ipaProveInitState d (gens.toWord F d) w.toWord =
      { gRows := List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j : Fin (2 ^ k) =>
          (if i = j then (1 : ZMod (F.order d)) else 0).val
        hRows := List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j : Fin (2 ^ k) =>
          (if i = j then (1 : ZMod (F.order d)) else 0).val
        w := w.toWord
        rounds := [] } := by
    simp [ipaProveInitState, hlenG, eyeMod_ofFn F d (2 ^ k), hwaMod, hwbMod]
  dsimp only [ipaProveWord]
  rw [hok]
  simp only [↓reduceIte, hlenG, hinitEq]
  exact IPAProofWord.ext haux.1 haux.2.1 haux.2.2

theorem ipaVerifyWord_ipaProveWord_eq_true (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
    (xs : Fin k → (ZMod (F.order d))ˣ) :
    F.ipaVerifyWord d (gens.toWord F d) (F.encode d (ipaCommit gens w))
        (List.ofFn fun i => (xs i).val.val)
        (F.ipaProveWord d (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val)) =
      true := by
  rw [F.ipaProveWord_toWord d gens w xs, F.ipaVerifyWord_toWord d gens (ipaCommit gens w) xs]
  exact ipaVerify_ipaProve_eq_true gens w xs

end RecursiveProtocolWordOps

section ScalarStepExtraction

open Cslib.Crypto.Protocols.BulletproofIPA

variable (F : PrimeOrderGroupFamily)

/-- Word-level generator-basis decomposition `(a, b, z)` matching `IPABasisDecomp`. -/
@[ext] structure IPABasisDecompWord where
  /-- Scalar weights on generator vector `g`. -/
  a : List ℕ
  /-- Scalar weights on generator vector `h`. -/
  b : List ℕ
  /-- Scalar weight on generator `u`. -/
  z : ℕ
  deriving DecidableEq, Repr

/-- Word encoding `enc_structure encIPABasisDecompWord` for `IPABasisDecompWord`. -/
enc_structure encIPABasisDecompWord : IPABasisDecompWord where
  a : (encList encNat),
  b : (encList encNat),
  z : encNat

/-- Encode a field-valued generator-basis decomposition into an `IPABasisDecompWord`. -/
@[expose] def _root_.Cslib.Crypto.Protocols.BulletproofIPA.IPABasisDecomp.toWord {q n : ℕ}
    (dec : IPABasisDecomp (ZMod q) n) : IPABasisDecompWord where
  a := List.ofFn fun i => (dec.a i).val
  b := List.ofFn fun i => (dec.b i).val
  z := dec.z.val

/-- Output of the word-level single-step extractor: either a folded-up witness `IPAWitnessWord` or
a nontrivial generator-basis relation `IPABasisDecompWord`. -/
inductive IPAExtractResultWord where
  | witness (w : IPAWitnessWord)
  | relation (rel : IPABasisDecompWord)
  deriving DecidableEq

private def IPAExtractResultWord.toSum :
    IPAExtractResultWord → IPAWitnessWord ⊕ IPABasisDecompWord
  | .witness w => .inl w
  | .relation rel => .inr rel

/-- Extract `some w` when the step extractor returned `.witness w`, else `none`. -/
@[expose] def IPAExtractResultWord.witness? : IPAExtractResultWord → Option IPAWitnessWord
  | .witness w => some w
  | .relation _ => none

/-- Extract `some rel` when the step extractor returned `.relation rel`, else `none`. -/
@[expose] def IPAExtractResultWord.relation? : IPAExtractResultWord → Option IPABasisDecompWord
  | .witness _ => none
  | .relation rel => some rel

/-- Word encoding for `IPAExtractResultWord` backed by `encSum`. -/
def encIPAExtractResultWord : IPAExtractResultWord ↪ List Bool where
  toFun r := encSum encIPAWitnessWord encIPABasisDecompWord r.toSum
  inj' a b h := by
    have hab := (encSum encIPAWitnessWord encIPABasisDecompWord).injective h
    cases a <;> cases b <;> simp_all [IPAExtractResultWord.toSum]

@[fun_prop] theorem computableInPolyTime_ipaExtractWitness :
    ComputableInPolyTime IPAExtractResultWord.witness encIPAWitnessWord encIPAExtractResultWord :=
  (ComputableInPolyTime.sumInl encIPAWitnessWord encIPABasisDecompWord).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_ipaExtractRelation :
    ComputableInPolyTime IPAExtractResultWord.relation
      encIPABasisDecompWord encIPAExtractResultWord :=
  (ComputableInPolyTime.sumInr encIPAWitnessWord encIPABasisDecompWord).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_ipaExtractWitness? {α : Type} {enc : α ↪ List Bool}
    {r : α → IPAExtractResultWord}
    (hr : ComputableInPolyTime r enc encIPAExtractResultWord) :
    ComputableInPolyTime (fun a => (r a).witness?) enc (encSilentOption encIPAWitnessWord) :=
  let hsum : ComputableInPolyTime (fun a => (r a).toSum) enc
      (encSum encIPAWitnessWord encIPABasisDecompWord) := hr.of_enc_eq fun _ => rfl
  (ComputableInPolyTime.sumGetLeft? hsum).of_enc_eq fun a => by cases r a <;> rfl

@[fun_prop] theorem computableInPolyTime_ipaExtractRelation? {α : Type} {enc : α ↪ List Bool}
    {r : α → IPAExtractResultWord}
    (hr : ComputableInPolyTime r enc encIPAExtractResultWord) :
    ComputableInPolyTime (fun a => (r a).relation?) enc
      (encSilentOption encIPABasisDecompWord) :=
  let hsum : ComputableInPolyTime (fun a => (r a).toSum) enc
      (encSum encIPAWitnessWord encIPABasisDecompWord) := hr.of_enc_eq fun _ => rfl
  (ComputableInPolyTime.sumGetRight? hsum).of_enc_eq fun a => by cases r a <;> rfl

/-- Modular subtraction on natural numbers reduced modulo `q`. -/
@[expose] def subModNat (q a b : ℕ) : ℕ :=
  (a % q + q - b % q) % q

/-- Modular negation on natural numbers reduced modulo `q`. -/
@[expose] def negModNat (q a : ℕ) : ℕ :=
  (q - a % q) % q

/-- Componentwise sum modulo `q` of two generator-basis decompositions. -/
@[expose] def basisAddWord (q : ℕ) (d₁ d₂ : IPABasisDecompWord) : IPABasisDecompWord where
  a := (d₁.a.zip d₂.a).map fun p => (p.1 + p.2) % q
  b := (d₁.b.zip d₂.b).map fun p => (p.1 + p.2) % q
  z := (d₁.z + d₂.z) % q

/-- Componentwise difference modulo `q` of two generator-basis decompositions. -/
@[expose] def basisSubWord (q : ℕ) (d₁ d₂ : IPABasisDecompWord) : IPABasisDecompWord where
  a := (d₁.a.zip d₂.a).map fun p => subModNat q p.1 p.2
  b := (d₁.b.zip d₂.b).map fun p => subModNat q p.1 p.2
  z := subModNat q d₁.z d₂.z

/-- Componentwise scalar multiplication modulo `q` of a generator-basis decomposition. -/
@[expose] def basisSMulWord (q c : ℕ) (d : IPABasisDecompWord) : IPABasisDecompWord where
  a := d.a.map fun v => (c * v) % q
  b := d.b.map fun v => (c * v) % q
  z := (c * d.z) % q

/-- Expand a folded witness `w'` at challenge `x` into its un-folded generator-basis coordinates. -/
@[expose] def foldDecompWord (d : F.Desc) (x : ℕ) (w' : IPAWitnessWord) : IPABasisDecompWord :=
  let q := F.order d
  let xm := x % q
  let xi := invModNat q x
  { a := (w'.a.map fun v => (xi * v) % q) ++ (w'.a.map fun v => (xm * v) % q)
    b := (w'.b.map fun v => (xm * v) % q) ++ (w'.b.map fun v => (xi * v) % q)
    z := dotProductNat q w'.a w'.b }

/-- Lagrange denominator `(a - b) * (a - c) mod q`. -/
@[expose] def lagrangeDenomWord (q a b c : ℕ) : ℕ :=
  (subModNat q a b * subModNat q a c) % q

/-- Three-term weighted linear combination of `IPABasisDecompWord`s modulo `q`. -/
@[expose] def weightedDecomp3Word (q c0 c1 c2 : ℕ)
    (d0 d1 d2 : IPABasisDecompWord) : IPABasisDecompWord :=
  basisAddWord q (basisSMulWord q c0 d0)
    (basisAddWord q (basisSMulWord q c1 d1) (basisSMulWord q c2 d2))

/-- Word-level 3-of-4 Lagrange Vandermonde reconstruction of `(L, P, R)` decompositions. -/
@[expose] def ipaExtract3Word (d : F.Desc) (x0 x1 x2 : ℕ)
    (w0 w1 w2 : IPAWitnessWord) : IPABasisDecompWord × IPABasisDecompWord × IPABasisDecompWord :=
  let q := F.order d
  let x0m := x0 % q
  let x1m := x1 % q
  let x2m := x2 % q
  let y0 := (x0m * x0m) % q
  let y1 := (x1m * x1m) % q
  let y2 := (x2m * x2m) % q
  let inv0 := invModNat q (lagrangeDenomWord q y0 y1 y2)
  let inv1 := invModNat q (lagrangeDenomWord q y1 y0 y2)
  let inv2 := invModNat q (lagrangeDenomWord q y2 y0 y1)
  let f0 := F.foldDecompWord d x0 w0
  let f1 := F.foldDecompWord d x1 w1
  let f2 := F.foldDecompWord d x2 w2
  let decL := weightedDecomp3Word q ((inv0 * y0) % q) ((inv1 * y1) % q) ((inv2 * y2) % q)
    f0 f1 f2
  let p0 := (negModNat q ((y1 + y2) % q) * inv0) % q
  let p1 := (negModNat q ((y0 + y2) % q) * inv1) % q
  let p2 := (negModNat q ((y0 + y1) % q) * inv2) % q
  let decP := weightedDecomp3Word q ((p0 * y0) % q) ((p1 * y1) % q) ((p2 * y2) % q) f0 f1 f2
  let r0 := (((y1 * y2) % q) * inv0) % q
  let r1 := (((y0 * y2) % q) * inv1) % q
  let r2 := (((y0 * y1) % q) * inv2) % q
  let decR := weightedDecomp3Word q ((r0 * y0) % q) ((r1 * y1) % q) ((r2 * y2) % q) f0 f1 f2
  (decL, decP, decR)

/-- Discrepancy decomposition `x^2 • decL + decP + x^{-2} • decR - foldDecomp x w'` modulo `q`. -/
@[expose] def stepDiscrepancyWord (d : F.Desc) (decL decP decR : IPABasisDecompWord)
    (x : ℕ) (w' : IPAWitnessWord) : IPABasisDecompWord :=
  let q := F.order d
  let xm := x % q
  let xi := invModNat q x
  let x2 := (xm * xm) % q
  let xi2 := (xi * xi) % q
  let lhs := basisAddWord q (basisSMulWord q x2 decL)
    (basisAddWord q decP (basisSMulWord q xi2 decR))
  basisSubWord q lhs (F.foldDecompWord d x w')

/-- Boolean check whether `dec` has at least one nonzero entry modulo `q`. -/
@[expose] def decompIsNonzeroWord (q : ℕ) (dec : IPABasisDecompWord) : Bool :=
  decide ((dec.a.all fun v => decide (v % q = 0)) = false) ||
  decide ((dec.b.all fun v => decide (v % q = 0)) = false) ||
  decide (dec.z % q ≠ 0)

/-- Word-level pure-scalar 4-transcript single-step IPA extractor matching `ipaExtractStep`. -/
@[expose] def ipaExtractStepWord (d : F.Desc) (x0 x1 x2 x3 : ℕ)
    (w0 w1 w2 w3 : IPAWitnessWord) : IPAExtractResultWord :=
  let q := F.order d
  let (decL, decP, decR) := F.ipaExtract3Word d x0 x1 x2 w0 w1 w2
  let δ0 := F.stepDiscrepancyWord d decL decP decR x0 w0
  let δ1 := F.stepDiscrepancyWord d decL decP decR x1 w1
  let δ2 := F.stepDiscrepancyWord d decL decP decR x2 w2
  let δ3 := F.stepDiscrepancyWord d decL decP decR x3 w3
  if decompIsNonzeroWord q δ0 then .relation δ0
  else if decompIsNonzeroWord q δ1 then .relation δ1
  else if decompIsNonzeroWord q δ2 then .relation δ2
  else if decompIsNonzeroWord q δ3 then .relation δ3
  else .witness ⟨decP.a, decP.b⟩

private theorem computableInPolyTime_subModNat {α : Type} {enc : α ↪ List Bool}
    {q a b : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => subModNat (q x) (a x) (b x)) enc encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mod' ha hq) hq)
      (ComputableInPolyTime.binary_mod' hb hq))
    hq

private theorem computableInPolyTime_negModNat {α : Type} {enc : α ↪ List Bool}
    {q a : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun x => negModNat (q x) (a x)) enc encNat :=
  ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_sub' hq (ComputableInPolyTime.binary_mod' ha hq)) hq

private theorem computableInPolyTime_basisAddWord {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {d₁ d₂ : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat)
    (h1 : ComputableInPolyTime d₁ enc encIPABasisDecompWord)
    (h2 : ComputableInPolyTime d₂ enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => basisAddWord (q a) (d₁ a) (d₂ a))
      enc encIPABasisDecompWord := by
  have ha1 := encIPABasisDecompWord_a_polyTime h1
  have ha2 := encIPABasisDecompWord_a_polyTime h2
  have hb1 := encIPABasisDecompWord_b_polyTime h1
  have hb2 := encIPABasisDecompWord_b_polyTime h2
  have hz1 := encIPABasisDecompWord_z_polyTime h1
  have hz2 := encIPABasisDecompWord_z_polyTime h2
  have hf : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => (p.2.1 + p.2.2) % p.1)
      (encProd encNat (encProd encNat encNat)) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add'
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.fst _ _)
  have hza : ComputableInPolyTime (fun a => (d₁ a).a.zip (d₂ a).a) enc
      (encList (encProd encNat encNat)) := by fun_prop
  have hzb : ComputableInPolyTime (fun a => (d₁ a).b.zip (d₂ a).b) enc
      (encList (encProd encNat encNat)) := by fun_prop
  have ha := ComputableInPolyTime.mapWith hf hq hza
  have hb := ComputableInPolyTime.mapWith hf hq hzb
  have hz := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hz1 hz2) hq
  exact (encIPABasisDecompWord_mk_polyTime ha hb hz).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_basisSubWord {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {d₁ d₂ : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat)
    (h1 : ComputableInPolyTime d₁ enc encIPABasisDecompWord)
    (h2 : ComputableInPolyTime d₂ enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => basisSubWord (q a) (d₁ a) (d₂ a))
      enc encIPABasisDecompWord := by
  have ha1 := encIPABasisDecompWord_a_polyTime h1
  have ha2 := encIPABasisDecompWord_a_polyTime h2
  have hb1 := encIPABasisDecompWord_b_polyTime h1
  have hb2 := encIPABasisDecompWord_b_polyTime h2
  have hz1 := encIPABasisDecompWord_z_polyTime h1
  have hz2 := encIPABasisDecompWord_z_polyTime h2
  have hf : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => subModNat p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encNat :=
    computableInPolyTime_subModNat (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
  have hza : ComputableInPolyTime (fun a => (d₁ a).a.zip (d₂ a).a) enc
      (encList (encProd encNat encNat)) := by fun_prop
  have hzb : ComputableInPolyTime (fun a => (d₁ a).b.zip (d₂ a).b) enc
      (encList (encProd encNat encNat)) := by fun_prop
  have ha := ComputableInPolyTime.mapWith hf hq hza
  have hb := ComputableInPolyTime.mapWith hf hq hzb
  have hz := computableInPolyTime_subModNat hq hz1 hz2
  exact (encIPABasisDecompWord_mk_polyTime ha hb hz).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_basisSMulWord {α : Type} {enc : α ↪ List Bool}
    {q c : α → ℕ} {d : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat) (hc : ComputableInPolyTime c enc encNat)
    (hd : ComputableInPolyTime d enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => basisSMulWord (q a) (c a) (d a))
      enc encIPABasisDecompWord := by
  have ha := encIPABasisDecompWord_a_polyTime hd
  have hb := encIPABasisDecompWord_b_polyTime hd
  have hz := encIPABasisDecompWord_z_polyTime hd
  have hf : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.2 * p.2) % p.1.1)
      (encProd (encProd encNat encNat) encNat) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _))
  have ha' := ComputableInPolyTime.mapWith hf (hq.prod hc) ha
  have hb' := ComputableInPolyTime.mapWith hf (hq.prod hc) hb
  have hz' := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hc hz) hq
  exact (encIPABasisDecompWord_mk_polyTime ha' hb' hz').of_enc_eq fun _ => rfl

private theorem computableInPolyTime_foldDecompWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x : α → ℕ} {w' : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat)
    (hw : ComputableInPolyTime w' enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.foldDecompWord (d a) (x a) (w' a))
      enc encIPABasisDecompWord := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hxm := ComputableInPolyTime.binary_mod' hx hq
  have hxi := F.computableInPolyTime_invModNat hd hx
  have ha := encIPAWitnessWord_a_polyTime hw
  have hb := encIPAWitnessWord_b_polyTime hw
  have hf : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => (p.1.2 * p.2) % p.1.1)
      (encProd (encProd encNat encNat) encNat) encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst _ _))
  have haL := ComputableInPolyTime.mapWith hf (hq.prod hxi) ha
  have haR := ComputableInPolyTime.mapWith hf (hq.prod hxm) ha
  have hbL := ComputableInPolyTime.mapWith hf (hq.prod hxm) hb
  have hbR := ComputableInPolyTime.mapWith hf (hq.prod hxi) hb
  have haOut := (ComputableInPolyTime.listAppend encNat).comp (haL.prod haR)
  have hbOut := (ComputableInPolyTime.listAppend encNat).comp (hbL.prod hbR)
  have hzOut := F.computableInPolyTime_dotProductNat hd ha hb
  exact (encIPABasisDecompWord_mk_polyTime haOut hbOut hzOut).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_weightedDecomp3Word {α : Type} {enc : α ↪ List Bool}
    {q c0 c1 c2 : α → ℕ} {d0 d1 d2 : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat)
    (hc0 : ComputableInPolyTime c0 enc encNat) (hc1 : ComputableInPolyTime c1 enc encNat)
    (hc2 : ComputableInPolyTime c2 enc encNat)
    (hd0 : ComputableInPolyTime d0 enc encIPABasisDecompWord)
    (hd1 : ComputableInPolyTime d1 enc encIPABasisDecompWord)
    (hd2 : ComputableInPolyTime d2 enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => weightedDecomp3Word (q a) (c0 a) (c1 a) (c2 a)
      (d0 a) (d1 a) (d2 a)) enc encIPABasisDecompWord :=
  computableInPolyTime_basisAddWord hq (computableInPolyTime_basisSMulWord hq hc0 hd0)
    (computableInPolyTime_basisAddWord hq (computableInPolyTime_basisSMulWord hq hc1 hd1)
      (computableInPolyTime_basisSMulWord hq hc2 hd2))

private theorem computableInPolyTime_ipaExtract3Word {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x0 x1 x2 : α → ℕ} {w0 w1 w2 : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx0 : ComputableInPolyTime x0 enc encNat) (hx1 : ComputableInPolyTime x1 enc encNat)
    (hx2 : ComputableInPolyTime x2 enc encNat)
    (hw0 : ComputableInPolyTime w0 enc encIPAWitnessWord)
    (hw1 : ComputableInPolyTime w1 enc encIPAWitnessWord)
    (hw2 : ComputableInPolyTime w2 enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.ipaExtract3Word (d a) (x0 a) (x1 a) (x2 a)
        (w0 a) (w1 a) (w2 a))
      enc (encProd encIPABasisDecompWord
        (encProd encIPABasisDecompWord encIPABasisDecompWord)) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hsq (x : α → ℕ) (hx : ComputableInPolyTime x enc encNat) : ComputableInPolyTime
      (fun a => ((x a % F.order (d a)) * (x a % F.order (d a))) % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_mod' hx hq) (ComputableInPolyTime.binary_mod' hx hq)) hq
  have hy0 := hsq x0 hx0
  have hy1 := hsq x1 hx1
  have hy2 := hsq x2 hx2
  have hden {u v w : α → ℕ} (hu : ComputableInPolyTime u enc encNat)
      (hv : ComputableInPolyTime v enc encNat) (hw' : ComputableInPolyTime w enc encNat) :
      ComputableInPolyTime
        (fun a => invModNat (F.order (d a)) (lagrangeDenomWord (F.order (d a)) (u a) (v a) (w a)))
        enc encNat :=
    F.computableInPolyTime_invModNat hd (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (computableInPolyTime_subModNat hq hu hv) (computableInPolyTime_subModNat hq hu hw')) hq)
  have hi0 := hden hy0 hy1 hy2
  have hi1 := hden hy1 hy0 hy2
  have hi2 := hden hy2 hy0 hy1
  have hf0 := F.computableInPolyTime_foldDecompWord hd hx0 hw0
  have hf1 := F.computableInPolyTime_foldDecompWord hd hx1 hw1
  have hf2 := F.computableInPolyTime_foldDecompWord hd hx2 hw2
  have hmulq {u v : α → ℕ} (hu : ComputableInPolyTime u enc encNat)
      (hv : ComputableInPolyTime v enc encNat) :
      ComputableInPolyTime (fun a => (u a * v a) % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hu hv) hq
  have hL := computableInPolyTime_weightedDecomp3Word hq
    (hmulq hi0 hy0) (hmulq hi1 hy1) (hmulq hi2 hy2) hf0 hf1 hf2
  have hp {u v inv : α → ℕ} (hu : ComputableInPolyTime u enc encNat)
      (hv : ComputableInPolyTime v enc encNat) (hi : ComputableInPolyTime inv enc encNat) :
      ComputableInPolyTime (fun a => (negModNat (F.order (d a)) ((u a + v a) % F.order (d a)) *
        inv a) % F.order (d a)) enc encNat :=
    hmulq (computableInPolyTime_negModNat hq
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hu hv) hq)) hi
  have hP := computableInPolyTime_weightedDecomp3Word hq
    (hmulq (hp hy1 hy2 hi0) hy0) (hmulq (hp hy0 hy2 hi1) hy1) (hmulq (hp hy0 hy1 hi2) hy2)
    hf0 hf1 hf2
  have hR := computableInPolyTime_weightedDecomp3Word hq
    (hmulq (hmulq (hmulq hy1 hy2) hi0) hy0)
    (hmulq (hmulq (hmulq hy0 hy2) hi1) hy1)
    (hmulq (hmulq (hmulq hy0 hy1) hi2) hy2) hf0 hf1 hf2
  exact (hL.prod (hP.prod hR)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_stepDiscrepancyWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {decL decP decR : α → IPABasisDecompWord} {x : α → ℕ}
    {w' : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hL : ComputableInPolyTime decL enc encIPABasisDecompWord)
    (hP : ComputableInPolyTime decP enc encIPABasisDecompWord)
    (hR : ComputableInPolyTime decR enc encIPABasisDecompWord)
    (hx : ComputableInPolyTime x enc encNat)
    (hw : ComputableInPolyTime w' enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.stepDiscrepancyWord (d a) (decL a) (decP a) (decR a)
        (x a) (w' a))
      enc encIPABasisDecompWord := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have hxi := F.computableInPolyTime_invModNat hd hx
  have hxm := ComputableInPolyTime.binary_mod' hx hq
  have hx2 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hxm hxm) hq
  have hxi2 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hxi hxi) hq
  have hlhs := computableInPolyTime_basisAddWord hq (computableInPolyTime_basisSMulWord hq hx2 hL)
    (computableInPolyTime_basisAddWord hq hP (computableInPolyTime_basisSMulWord hq hxi2 hR))
  exact computableInPolyTime_basisSubWord hq hlhs (F.computableInPolyTime_foldDecompWord hd hx hw)

private theorem computableInPolyTime_decompIsNonzeroWord {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {dec : α → IPABasisDecompWord}
    (hq : ComputableInPolyTime q enc encNat)
    (hdec : ComputableInPolyTime dec enc encIPABasisDecompWord) :
    ComputableInPolyTime (fun a => decompIsNonzeroWord (q a) (dec a)) enc encBool := by
  have ha := encIPABasisDecompWord_a_polyTime hdec
  have hb := encIPABasisDecompWord_b_polyTime hdec
  have hz := encIPABasisDecompWord_z_polyTime hdec
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 % p.1 = 0))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _)) (.const 0)
  have h1 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.allWith htest hq ha) (.const false)
  have h2 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.allWith htest hq hb) (.const false)
  have h3 := ComputableInPolyTime.decide_ne (ComputableInPolyTime.binary_mod' hz hq) (.const 0)
  exact ((h1.bool_or' h2).bool_or' h3).of_enc_eq fun _ => rfl

/-- `ipaExtractStepWord` is uniformly computable in polynomial time. -/
theorem computableInPolyTime_ipaExtractStepWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x0 x1 x2 x3 : α → ℕ} {w0 w1 w2 w3 : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx0 : ComputableInPolyTime x0 enc encNat) (hx1 : ComputableInPolyTime x1 enc encNat)
    (hx2 : ComputableInPolyTime x2 enc encNat) (hx3 : ComputableInPolyTime x3 enc encNat)
    (hw0 : ComputableInPolyTime w0 enc encIPAWitnessWord)
    (hw1 : ComputableInPolyTime w1 enc encIPAWitnessWord)
    (hw2 : ComputableInPolyTime w2 enc encIPAWitnessWord)
    (hw3 : ComputableInPolyTime w3 enc encIPAWitnessWord) :
    ComputableInPolyTime (fun a => F.ipaExtractStepWord (d a) (x0 a) (x1 a) (x2 a) (x3 a)
        (w0 a) (w1 a) (w2 a) (w3 a))
      enc encIPAExtractResultWord := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat :=
    F.computableInPolyTime_order.comp hd
  have h3 := F.computableInPolyTime_ipaExtract3Word hd hx0 hx1 hx2 hw0 hw1 hw2
  have hL : ComputableInPolyTime (fun a =>
      (F.ipaExtract3Word (d a) (x0 a) (x1 a) (x2 a) (w0 a) (w1 a) (w2 a)).1)
      enc encIPABasisDecompWord := (ComputableInPolyTime.fst _ _).comp h3
  have hP : ComputableInPolyTime (fun a =>
      (F.ipaExtract3Word (d a) (x0 a) (x1 a) (x2 a) (w0 a) (w1 a) (w2 a)).2.1)
      enc encIPABasisDecompWord :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp h3
  have hR : ComputableInPolyTime (fun a =>
      (F.ipaExtract3Word (d a) (x0 a) (x1 a) (x2 a) (w0 a) (w1 a) (w2 a)).2.2)
      enc encIPABasisDecompWord :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp h3
  have hδ0 := F.computableInPolyTime_stepDiscrepancyWord hd hL hP hR hx0 hw0
  have hδ1 := F.computableInPolyTime_stepDiscrepancyWord hd hL hP hR hx1 hw1
  have hδ2 := F.computableInPolyTime_stepDiscrepancyWord hd hL hP hR hx2 hw2
  have hδ3 := F.computableInPolyTime_stepDiscrepancyWord hd hL hP hR hx3 hw3
  have hb0 := computableInPolyTime_decompIsNonzeroWord hq hδ0
  have hb1 := computableInPolyTime_decompIsNonzeroWord hq hδ1
  have hb2 := computableInPolyTime_decompIsNonzeroWord hq hδ2
  have hb3 := computableInPolyTime_decompIsNonzeroWord hq hδ3
  have hwOut : ComputableInPolyTime (fun a => IPAExtractResultWord.witness ⟨(F.ipaExtract3Word
        (d a) (x0 a) (x1 a) (x2 a) (w0 a) (w1 a) (w2 a)).2.1.a,
      (F.ipaExtract3Word (d a) (x0 a) (x1 a) (x2 a) (w0 a) (w1 a) (w2 a)).2.1.b⟩)
      enc encIPAExtractResultWord :=
    computableInPolyTime_ipaExtractWitness.comp
      ((encIPAWitnessWord_mk_polyTime (encIPABasisDecompWord_a_polyTime hP)
        (encIPABasisDecompWord_b_polyTime hP)).of_enc_eq fun _ => rfl)
  have hr0 := computableInPolyTime_ipaExtractRelation.comp hδ0
  have hr1 := computableInPolyTime_ipaExtractRelation.comp hδ1
  have hr2 := computableInPolyTime_ipaExtractRelation.comp hδ2
  have hr3 := computableInPolyTime_ipaExtractRelation.comp hδ3
  exact (ComputableInPolyTime.ite' hb0 hr0
    (ComputableInPolyTime.ite' hb1 hr1
      (ComputableInPolyTime.ite' hb2 hr2
        (ComputableInPolyTime.ite' hb3 hr3 hwOut)))).of_enc_eq fun _ => rfl

private theorem subModNat_cast {q : ℕ} [NeZero q] (a b : ZMod q) :
    subModNat q a.val b.val = (a - b).val := by
  have hq : 0 < q := NeZero.pos q
  have hle : b.val % q ≤ a.val % q + q :=
    (Nat.mod_lt _ hq).le.trans (Nat.le_add_left _ _)
  have hcast : ((subModNat q a.val b.val : ℕ) : ZMod q) = a - b := by
    simp only [subModNat, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self,
      add_zero, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (show subModNat q a.val b.val < q from Nat.mod_lt _ hq)] at hv

private theorem negModNat_cast {q : ℕ} [NeZero q] (a : ZMod q) :
    negModNat q a.val = (-a).val := by
  have hq : 0 < q := NeZero.pos q
  have hle : a.val % q ≤ q := (Nat.mod_lt _ hq).le
  have hcast : ((negModNat q a.val : ℕ) : ZMod q) = -a := by
    simp only [negModNat, ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self,
      ZMod.natCast_zmod_val, zero_sub]
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (show negModNat q a.val < q from Nat.mod_lt _ hq)] at hv

private theorem leftIdx_val {k : ℕ} (i : Fin (2 ^ k)) : (leftIdx i).val = i.val := by
  have h := congrArg (fun l => l[i.val]?)
    (take_ofFn_half (fun j : Fin (2 ^ (k + 1)) => j.val))
  have hi : i.val < 2 ^ k := i.isLt
  have hi2 : i.val < 2 ^ (k + 1) := lt_of_lt_of_le hi (by rw [Nat.pow_succ]; omega)
  simpa [hi, hi2] using h.symm

private theorem rightIdx_val {k : ℕ} (i : Fin (2 ^ k)) : (rightIdx i).val = 2 ^ k + i.val := by
  have h := congrArg (fun l => l[i.val]?)
    (drop_ofFn_half (fun j : Fin (2 ^ (k + 1)) => j.val))
  have hi : i.val < 2 ^ k := i.isLt
  have hi2 : 2 ^ k + i.val < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  simpa [hi, hi2] using h.symm

private def zHalvesCat {G : Type*} {k : ℕ} (u v : Fin (2 ^ k) → G) : Fin (2 ^ (k + 1)) → G :=
  fun j => if h : j.val < 2 ^ k then u ⟨j.val, h⟩
    else v ⟨j.val - 2 ^ k, by
      have hj : j.val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using j.isLt
      omega⟩

private theorem zHalvesCat_leftIdx {G : Type*} {k : ℕ} (u v : Fin (2 ^ k) → G)
    (i : Fin (2 ^ k)) : zHalvesCat u v (leftIdx i) = u i := by
  simp [zHalvesCat, leftIdx_val, i.isLt]

private theorem zHalvesCat_rightIdx {G : Type*} {k : ℕ} (u v : Fin (2 ^ k) → G)
    (i : Fin (2 ^ k)) : zHalvesCat u v (rightIdx i) = v i := by
  simp [zHalvesCat, rightIdx_val]

private theorem pow2_succ_cases {k : ℕ} (P : Fin (2 ^ (k + 1)) → Prop)
    (hl : ∀ i : Fin (2 ^ k), P (leftIdx i)) (hr : ∀ i : Fin (2 ^ k), P (rightIdx i))
    (j : Fin (2 ^ (k + 1))) : P j := by
  by_cases hlt : j.val < 2 ^ k
  · convert hl ⟨j.val, hlt⟩ using 1; exact Fin.ext (by simp [leftIdx_val])
  · have hj : j.val < 2 ^ k * 2 := by simpa [Nat.pow_succ] using j.isLt
    convert hr ⟨j.val - 2 ^ k, by omega⟩ using 1; exact Fin.ext (by simp [rightIdx_val]; omega)

private theorem sum_pow2_succ_eq {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (2 ^ (k + 1)) → M) :
    (∑ j : Fin (2 ^ (k + 1)), f j) =
      (∑ i : Fin (2 ^ k), f (leftIdx i)) + (∑ i : Fin (2 ^ k), f (rightIdx i)) := by
  have hsplit := Fin.sum_univ_add (a := 2 ^ k) (b := 2 ^ k)
    (fun i : Fin (2 ^ k + 2 ^ k) => f (i.cast (by rw [Nat.pow_succ, Nat.mul_two])))
  have hl : (∑ i : Fin (2 ^ k), f ((Fin.castAdd (2 ^ k) i).cast
      (by rw [Nat.pow_succ, Nat.mul_two]))) = ∑ i : Fin (2 ^ k), f (leftIdx i) :=
    Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by simp [leftIdx_val]))
  have hr : (∑ i : Fin (2 ^ k), f ((Fin.natAdd (2 ^ k) i).cast
      (by rw [Nat.pow_succ, Nat.mul_two]))) = ∑ i : Fin (2 ^ k), f (rightIdx i) :=
    Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by simp [rightIdx_val, Nat.add_comm]))
  have htot : (∑ j : Fin (2 ^ (k + 1)), f j) =
      ∑ i : Fin (2 ^ k + 2 ^ k), f (i.cast (by rw [Nat.pow_succ, Nat.mul_two])) :=
    (Finset.sum_equiv (Fin.castOrderIso (by rw [Nat.pow_succ, Nat.mul_two])).symm.toEquiv
      (by simp) (by intro x _; simp)).symm
  rw [htot, hsplit, hl, hr]

private def zAdd {F : Type*} [Add F] {n : ℕ} (d₁ d₂ : IPABasisDecomp F n) :
    IPABasisDecomp F n where
  a i := d₁.a i + d₂.a i
  b i := d₁.b i + d₂.b i
  z := d₁.z + d₂.z

private def zSub {F : Type*} [Sub F] {n : ℕ} (d₁ d₂ : IPABasisDecomp F n) :
    IPABasisDecomp F n where
  a i := d₁.a i - d₂.a i
  b i := d₁.b i - d₂.b i
  z := d₁.z - d₂.z

private def zSMul {F : Type*} [Mul F] {n : ℕ} (c : F) (d : IPABasisDecomp F n) :
    IPABasisDecomp F n where
  a i := c * d.a i
  b i := c * d.b i
  z := c * d.z

private def zFoldDecomp {F : Type*} [Field F] {k : ℕ}
    (x : Fˣ) (w' : IPAWitness F (2 ^ k)) : IPABasisDecomp F (2 ^ (k + 1)) where
  a := zHalvesCat (fun i => (x⁻¹ : Fˣ).val * w'.a i) (fun i => x.val * w'.a i)
  b := zHalvesCat (fun i => x.val * w'.b i) (fun i => (x⁻¹ : Fˣ).val * w'.b i)
  z := dotProduct w'.a w'.b

private def zLagDenom {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => (y 0 - y 1) * (y 0 - y 2)
  | 1 => (y 1 - y 0) * (y 1 - y 2)
  | 2 => (y 2 - y 0) * (y 2 - y 1)

private def zLagR {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => (y 1 * y 2) / zLagDenom y 0
  | 1 => (y 0 * y 2) / zLagDenom y 1
  | 2 => (y 0 * y 1) / zLagDenom y 2

private def zLagP {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => -(y 1 + y 2) / zLagDenom y 0
  | 1 => -(y 0 + y 2) / zLagDenom y 1
  | 2 => -(y 0 + y 1) / zLagDenom y 2

private def zLagL {F : Type*} [Field F] (y : Fin 3 → F) : Fin 3 → F
  | 0 => 1 / zLagDenom y 0
  | 1 => 1 / zLagDenom y 1
  | 2 => 1 / zLagDenom y 2

private def zWeighted3 {F : Type*} [Field F] {n : ℕ} (c : Fin 3 → F)
    (ds : Fin 3 → IPABasisDecomp F n) : IPABasisDecomp F n :=
  zAdd (zSMul (c 0) (ds 0)) (zAdd (zSMul (c 1) (ds 1)) (zSMul (c 2) (ds 2)))

private def zExtract3 {F : Type*} [Field F] {k : ℕ}
    (x : Fin 3 → Fˣ) (w' : Fin 3 → IPAWitness F (2 ^ k)) : IPATripleDecomp F (2 ^ (k + 1)) :=
  let y : Fin 3 → F := fun j => (x j).val ^ 2
  let ds : Fin 3 → IPABasisDecomp F (2 ^ (k + 1)) := fun j => zFoldDecomp (x j) (w' j)
  { L := zWeighted3 (fun j => zLagL y j * y j) ds
    P := zWeighted3 (fun j => zLagP y j * y j) ds
    R := zWeighted3 (fun j => zLagR y j * y j) ds }

private def zStepDisc {F : Type*} [Field F] {k : ℕ}
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fˣ) (w' : IPAWitness F (2 ^ k)) :
    IPABasisDecomp F (2 ^ (k + 1)) :=
  zSub (zAdd (zSMul (x.val ^ 2) dec.L) (zAdd dec.P (zSMul ((x⁻¹ : Fˣ).val ^ 2) dec.R)))
    (zFoldDecomp x w')

private theorem basisAddWord_toWord {q n : ℕ} [NeZero q] (d₁ d₂ : IPABasisDecomp (ZMod q) n) :
    basisAddWord q d₁.toWord d₂.toWord = (zAdd d₁ d₂).toWord := by
  apply IPABasisDecompWord.ext
  · simp only [basisAddWord, IPABasisDecomp.toWord, zAdd]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_add]
  · simp only [basisAddWord, IPABasisDecomp.toWord, zAdd]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_add]
  · simp [basisAddWord, IPABasisDecomp.toWord, zAdd, ZMod.val_add]

private theorem basisSubWord_toWord {q n : ℕ} [NeZero q] (d₁ d₂ : IPABasisDecomp (ZMod q) n) :
    basisSubWord q d₁.toWord d₂.toWord = (zSub d₁ d₂).toWord := by
  apply IPABasisDecompWord.ext
  · simp only [basisSubWord, IPABasisDecomp.toWord, zSub]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [subModNat_cast]
  · simp only [basisSubWord, IPABasisDecomp.toWord, zSub]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [subModNat_cast]
  · simp [basisSubWord, IPABasisDecomp.toWord, zSub, subModNat_cast]

private theorem basisSMulWord_toWord {q n : ℕ} (c : ZMod q)
    (d : IPABasisDecomp (ZMod q) n) :
    basisSMulWord q c.val d.toWord = (zSMul c d).toWord := by
  apply IPABasisDecompWord.ext
  · simp only [basisSMulWord, IPABasisDecomp.toWord, zSMul]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_mul]
  · simp only [basisSMulWord, IPABasisDecomp.toWord, zSMul]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_mul]
  · simp [basisSMulWord, IPABasisDecomp.toWord, zSMul, ZMod.val_mul]

private theorem foldDecompWord_toWord (d : F.Desc) {k : ℕ} (x : (ZMod (F.order d))ˣ)
    (w' : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.foldDecompWord d x.val.val w'.toWord = (zFoldDecomp x w').toWord := by
  have hxi := invModNat_unit_val (F.prime_order d) x
  have hcat (u v : Fin (2 ^ k) → ZMod (F.order d)) :
      (List.ofFn fun i => (u i).val) ++ (List.ofFn fun i => (v i).val) =
        List.ofFn fun j : Fin (2 ^ (k + 1)) => (zHalvesCat u v j).val := by
    apply List.ext_getElem (by simp [Nat.pow_succ, Nat.mul_two])
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    by_cases hlt : i < 2 ^ k
    · simp [hlt, zHalvesCat]
    · have hge : (List.ofFn fun i => (u i).val).length ≤ i := by simp; omega
      simp [List.getElem_append_right hge, hlt, zHalvesCat]
  have hmap (c : ZMod (F.order d)) (f : Fin (2 ^ k) → ZMod (F.order d)) :
      (List.ofFn fun i => (f i).val).map (fun v => (c.val * v) % F.order d) =
        List.ofFn fun i => (c * f i).val := by
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_mul]
  apply IPABasisDecompWord.ext
  · simp only [foldDecompWord, IPABasisDecomp.toWord, IPAWitness.toWord, zFoldDecomp, hxi,
      hmap, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    exact hcat _ _
  · simp only [foldDecompWord, IPABasisDecomp.toWord, IPAWitness.toWord, zFoldDecomp, hxi,
      hmap, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    exact hcat _ _
  · simp only [foldDecompWord, IPABasisDecomp.toWord, IPAWitness.toWord, zFoldDecomp]
    have hd := congrArg ZMod.val
      (@dotProductNat_ofFn (F.order d) (2 ^ k) ⟨(F.prime_order d).ne_zero⟩ w'.a w'.b)
    have hlt : dotProductNat (F.order d) (List.ofFn fun i => (w'.a i).val)
        (List.ofFn fun i => (w'.b i).val) < F.order d := by
      unfold dotProductNat
      have aux : ∀ (p : List (ℕ × ℕ)) (acc : ℕ), acc < F.order d →
          p.foldl (fun acc u => (acc + u.1 * u.2) % F.order d) acc < F.order d := by
        intro p
        induction p with
        | nil => intro acc hacc; exact hacc
        | cons _ p ih => intro acc _; exact ih _ (Nat.mod_lt _ (F.prime_order d).pos)
      exact aux _ 0 (F.prime_order d).pos
    rwa [ZMod.val_natCast_of_lt hlt] at hd

private lemma lagrangeDenom_invModNat {q : ℕ} (hq : q.Prime) (a b c : ZMod q)
    (hab : a ≠ b) (hac : a ≠ c) :
    invModNat q (lagrangeDenomWord q a.val b.val c.val) = ((a - b) * (a - c))⁻¹.val := by
  suffices h : ∀ [Fact q.Prime],
      invModNat q (lagrangeDenomWord q a.val b.val c.val) = ((a - b) * (a - c))⁻¹.val from
    @h ⟨hq⟩
  intro _
  have hcast : ((lagrangeDenomWord q a.val b.val c.val : ℕ) : ZMod q) = (a - b) * (a - c) := by
    simp [lagrangeDenomWord, subModNat_cast]
  have hne : ((lagrangeDenomWord q a.val b.val c.val : ℕ) : ZMod q) ≠ 0 := by
    rw [hcast]; exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
  have hc := invModNat_cast (q := q) hne
  rw [hcast] at hc
  have hv := congrArg ZMod.val hc
  have hlt : invModNat q (lagrangeDenomWord q a.val b.val c.val) < q := by
    simp only [invModNat]; exact Nat.mod_lt _ hq.pos
  rwa [ZMod.val_natCast_of_lt hlt] at hv

private theorem ipaExtract3Word_toWord (d : F.Desc) {k : ℕ}
    (x : Fin 3 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    let ext := zExtract3 x w'
    F.ipaExtract3Word d (x 0).val.val (x 1).val.val (x 2).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord =
      (ext.L.toWord, ext.P.toWord, ext.R.toWord) := by
  let y : Fin 3 → ZMod (F.order d) := fun j => (x j).val ^ 2
  have hi0 := lagrangeDenom_invModNat (F.prime_order d) (y 0) (y 1) (y 2)
    (hx (by decide)) (hx (by decide))
  have hi1 := lagrangeDenom_invModNat (F.prime_order d) (y 1) (y 0) (y 2)
    (hx (by decide)) (hx (by decide))
  have hi2 := lagrangeDenom_invModNat (F.prime_order d) (y 2) (y 0) (y 1)
    (hx (by decide)) (hx (by decide))
  have hyv (j : Fin 3) : ((x j).val.val % F.order d * ((x j).val.val % F.order d)) %
      F.order d = (y j).val := by
    simp [y, sq, ZMod.val_mul]
  have hm (c0 c1 c2 : ZMod (F.order d)) :
      weightedDecomp3Word (F.order d) c0.val c1.val c2.val
        (F.foldDecompWord d (x 0).val.val (w' 0).toWord)
        (F.foldDecompWord d (x 1).val.val (w' 1).toWord)
        (F.foldDecompWord d (x 2).val.val (w' 2).toWord) =
        (zWeighted3 ![c0, c1, c2] (fun j => zFoldDecomp (x j) (w' j))).toWord := by
    rw [foldDecompWord_toWord, foldDecompWord_toWord, foldDecompWord_toWord]
    simp [weightedDecomp3Word, zWeighted3, basisSMulWord_toWord, basisAddWord_toWord]
  have hcL (a b c d0 : ZMod (F.order d)) :
      ((a - b) * (a - c))⁻¹.val * d0.val % F.order d = (1 / ((a - b) * (a - c)) * d0).val := by
    simp only [one_div, ZMod.val_mul]
  have hcP (u v a b c d0 : ZMod (F.order d)) :
      negModNat (F.order d) ((u.val + v.val) % F.order d) *
          ((a - b) * (a - c))⁻¹.val % F.order d * d0.val % F.order d =
        (-(u + v) / ((a - b) * (a - c)) * d0).val := by
    simp only [div_eq_mul_inv, ZMod.val_mul, negModNat_cast, ← ZMod.val_add]
  have hcR (u v a b c d0 : ZMod (F.order d)) :
      u.val * v.val % F.order d * ((a - b) * (a - c))⁻¹.val % F.order d * d0.val % F.order d =
        ((u * v) / ((a - b) * (a - c)) * d0).val := by
    simp only [div_eq_mul_inv, ZMod.val_mul]
  have hfn (f : Fin 3 → ZMod (F.order d)) : ![f 0, f 1, f 2] = f := by ext j; fin_cases j <;> rfl
  dsimp only [ipaExtract3Word, zExtract3]
  simp only [hyv, hi0, hi1, hi2, hcL, hcP, hcR]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [show (1 / ((y 0 - y 1) * (y 0 - y 2)) * y 0) = zLagL y 0 * y 0 from rfl,
      show (1 / ((y 1 - y 0) * (y 1 - y 2)) * y 1) = zLagL y 1 * y 1 from rfl,
      show (1 / ((y 2 - y 0) * (y 2 - y 1)) * y 2) = zLagL y 2 * y 2 from rfl, hm,
      hfn (fun j => zLagL y j * y j)]
  · dsimp only
    rw [show (-(y 1 + y 2) / ((y 0 - y 1) * (y 0 - y 2)) * y 0) = zLagP y 0 * y 0 from rfl,
      show (-(y 0 + y 2) / ((y 1 - y 0) * (y 1 - y 2)) * y 1) = zLagP y 1 * y 1 from rfl,
      show (-(y 0 + y 1) / ((y 2 - y 0) * (y 2 - y 1)) * y 2) = zLagP y 2 * y 2 from rfl, hm,
      hfn (fun j => zLagP y j * y j)]
  · dsimp only
    rw [show (y 1 * y 2 / ((y 0 - y 1) * (y 0 - y 2)) * y 0) = zLagR y 0 * y 0 from rfl,
      show (y 0 * y 2 / ((y 1 - y 0) * (y 1 - y 2)) * y 1) = zLagR y 1 * y 1 from rfl,
      show (y 0 * y 1 / ((y 2 - y 0) * (y 2 - y 1)) * y 2) = zLagR y 2 * y 2 from rfl, hm,
      hfn (fun j => zLagR y j * y j)]

private theorem stepDiscrepancyWord_toWord (d : F.Desc) {k : ℕ}
    (dec : IPATripleDecomp (ZMod (F.order d)) (2 ^ (k + 1)))
    (x : (ZMod (F.order d))ˣ) (w' : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.stepDiscrepancyWord d dec.L.toWord dec.P.toWord dec.R.toWord x.val.val w'.toWord =
      (zStepDisc dec x w').toWord := by
  have hxi := invModNat_unit_val (F.prime_order d) x
  have hx2 : (x.val.val % F.order d * (x.val.val % F.order d)) % F.order d =
      (x.val ^ 2).val := by
    simp [sq, ZMod.val_mul]
  have hxi2 : (invModNat (F.order d) x.val.val * invModNat (F.order d) x.val.val) % F.order d =
      ((x⁻¹ : _).val ^ 2).val := by
    rw [hxi, sq, ZMod.val_mul]
  dsimp only [stepDiscrepancyWord, zStepDisc]
  rw [hx2, hxi2, foldDecompWord_toWord, basisSMulWord_toWord, basisSMulWord_toWord,
    basisAddWord_toWord, basisAddWord_toWord, basisSubWord_toWord]

private theorem decompIsNonzeroWord_toWord {q n : ℕ} [NeZero q] (dec : IPABasisDecomp (ZMod q) n) :
    decompIsNonzeroWord q dec.toWord = decide (dec.a ≠ 0 ∨ dec.b ≠ 0 ∨ dec.z ≠ 0) := by
  have hall {m : ℕ} (f : Fin m → ZMod q) :
      ((List.ofFn fun i => (f i).val).all fun v => decide (v % q = 0)) = false ↔ f ≠ 0 := by
    simp only [List.all_eq_false, List.mem_ofFn, ne_eq, Function.ne_iff]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact ⟨i, fun h => hi (by simp [h])⟩
    · rintro ⟨i, hi⟩
      simp only [Pi.zero_apply] at hi
      exact ⟨(f i).val, ⟨i, rfl⟩, fun h => hi (by
        have hv : (f i).val = 0 := by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using h
        rw [← ZMod.natCast_zmod_val (f i), hv, Nat.cast_zero])⟩
  have hz : dec.z.val % q ≠ 0 ↔ dec.z ≠ 0 := by
    simp only [Nat.mod_eq_of_lt (ZMod.val_lt _), ne_eq, not_iff_not]
    exact ⟨fun h => by rw [← ZMod.natCast_zmod_val dec.z, h, Nat.cast_zero], fun h => by simp [h]⟩
  apply Bool.eq_iff_iff.mpr
  simp only [decompIsNonzeroWord, IPABasisDecomp.toWord, Bool.or_eq_true, decide_eq_true_eq,
    hall, hz, or_assoc]

private theorem ipaBasisCommit_zAdd {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (d₁ d₂ : IPABasisDecomp F n) :
    ipaBasisCommit gens (zAdd d₁ d₂) = ipaBasisCommit gens d₁ + ipaBasisCommit gens d₂ := by
  simp only [ipaBasisCommit, zAdd, add_smul, Finset.sum_add_distrib]; abel

private theorem ipaBasisCommit_zSub {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (d₁ d₂ : IPABasisDecomp F n) :
    ipaBasisCommit gens (zSub d₁ d₂) = ipaBasisCommit gens d₁ - ipaBasisCommit gens d₂ := by
  simp only [ipaBasisCommit, zSub, sub_smul, Finset.sum_sub_distrib]; abel

private theorem ipaBasisCommit_zSMul {F G : Type*} [CommSemiring F] [AddCommGroup G] [Module F G]
    {n : ℕ} (gens : IPAGens F G n) (c : F) (d : IPABasisDecomp F n) :
    ipaBasisCommit gens (zSMul c d) = c • ipaBasisCommit gens d := by
  simp only [ipaBasisCommit, zSMul, smul_add, Finset.smul_sum, smul_smul]

private theorem ipaBasisCommit_zFoldDecomp {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (x : Fˣ) (w' : IPAWitness F (2 ^ k)) :
    ipaBasisCommit gens (zFoldDecomp x w') = ipaCommit (ipaFoldGenerators gens x) w' := by
  simp only [ipaBasisCommit, zFoldDecomp, ipaCommit, ipaFoldGenerators, smul_add, smul_smul,
    Finset.sum_add_distrib]
  rw [sum_pow2_succ_eq (fun j => zHalvesCat _ _ j • gens.g j),
    sum_pow2_succ_eq (fun j => zHalvesCat _ _ j • gens.h j)]
  simp_rw [zHalvesCat_leftIdx, zHalvesCat_rightIdx, mul_comm (w'.a _) _, mul_comm (w'.b _) _]
  rfl

private def zVandermonde3Inv {F : Type*} [Field F] (y : Fin 3 → F) (k j : Fin 3) : F :=
  match k with
  | 0 => zLagR y j
  | 1 => zLagP y j
  | 2 => zLagL y j

private theorem zVandermonde3Inv_mul {F : Type*} [Field F] {y : Fin 3 → F}
    (hy : Pairwise (fun i j => y i ≠ y j)) (k m : Fin 3) :
    (∑ j : Fin 3, zVandermonde3Inv y k j * ![1, y j, y j ^ 2] m) = if k = m then 1 else 0 := by
  have h01 : y 0 - y 1 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h02 : y 0 - y 2 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h10 : y 1 - y 0 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h12 : y 1 - y 2 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h20 : y 2 - y 0 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  have h21 : y 2 - y 1 ≠ 0 := sub_ne_zero.mpr (hy (by decide))
  fin_cases k <;> fin_cases m <;>
    simp [Fin.sum_univ_three, zVandermonde3Inv, zLagR, zLagP, zLagL, zLagDenom] <;>
    field_simp [h01, h02, h10, h12, h20, h21] <;> ring

private theorem zExtract3_spec {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G) (round : IPARound G)
    (x : Fin 3 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 3 → IPAWitness F (2 ^ k))
    (hw : ∀ j : Fin 3, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
      ipaFoldTarget P round (x j)) :
    let ext := zExtract3 x w'
    ipaBasisCommit gens ext.L = round.L ∧
      ipaBasisCommit gens ext.P = P ∧
      ipaBasisCommit gens ext.R = round.R := by
  let y : Fin 3 → F := fun j => (x j).val ^ 2
  have hterm (c : Fin 3 → F) (j : Fin 3) :
      ipaBasisCommit gens (zSMul (c j * y j) (zFoldDecomp (x j) (w' j))) =
        (c j * 1) • round.R + (c j * y j) • P + (c j * y j ^ 2) • round.L := by
    simp only [ipaBasisCommit_zSMul, ipaBasisCommit_zFoldDecomp, hw j, ipaFoldTarget, smul_add,
      smul_smul, Units.val_inv_eq_inv_val]
    have hxinv : (c j * y j) * ((x j).val⁻¹) ^ 2 = c j * 1 := by
      dsimp only [y]; field_simp [(x j).ne_zero]
    rw [hxinv, show (c j * y j) * (x j).val ^ 2 = c j * y j ^ 2 by dsimp only [y]; ring]
    abel
  have hcom (c : Fin 3 → F) :
      ipaBasisCommit gens (zWeighted3 (fun j => c j * y j) (fun j => zFoldDecomp (x j) (w' j))) =
        (∑ j : Fin 3, c j * 1) • round.R + (∑ j : Fin 3, c j * y j) • P +
          (∑ j : Fin 3, c j * y j ^ 2) • round.L := by
    simp only [zWeighted3, ipaBasisCommit_zAdd, hterm, Fin.sum_univ_three, add_smul]
    abel
  have hrow (k m : Fin 3) :
      (∑ j : Fin 3, zVandermonde3Inv y k j * ![1, y j, y j ^ 2] m) = if k = m then 1 else 0 := by
    simpa only [Fin.sum_univ_three] using zVandermonde3Inv_mul hx k m
  have hy_eq : (fun j : Fin 3 => (x j).val ^ 2) = y := rfl
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [zExtract3] <;> rw [hcom, hy_eq]
  · rw [show (∑ j : Fin 3, zLagL y j * 1) = 0 from by simpa [zVandermonde3Inv] using hrow 2 0,
      show (∑ j : Fin 3, zLagL y j * y j) = 0 from by simpa [zVandermonde3Inv] using hrow 2 1,
      show (∑ j : Fin 3, zLagL y j * y j ^ 2) = 1 from by simpa [zVandermonde3Inv] using hrow 2 2]
    simp
  · rw [show (∑ j : Fin 3, zLagP y j * 1) = 0 from by simpa [zVandermonde3Inv] using hrow 1 0,
      show (∑ j : Fin 3, zLagP y j * y j) = 1 from by simpa [zVandermonde3Inv] using hrow 1 1,
      show (∑ j : Fin 3, zLagP y j * y j ^ 2) = 0 from by simpa [zVandermonde3Inv] using hrow 1 2]
    simp
  · rw [show (∑ j : Fin 3, zLagR y j * 1) = 1 from by simpa [zVandermonde3Inv] using hrow 0 0,
      show (∑ j : Fin 3, zLagR y j * y j) = 0 from by simpa [zVandermonde3Inv] using hrow 0 1,
      show (∑ j : Fin 3, zLagR y j * y j ^ 2) = 0 from by simpa [zVandermonde3Inv] using hrow 0 2]
    simp

private theorem zPoly_coeff_eq_zero {F : Type*} [Field F] {n : ℕ}
    (c : Fin (n + 1) → F) {y : Fin (n + 1) → F} (hy : Pairwise (fun i j => y i ≠ y j))
    (hroots : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1), c k * y j ^ k.val) = 0)
    (k : Fin (n + 1)) : c k = 0 := by
  let p : Polynomial F := ∑ m : Fin (n + 1), Polynomial.C (c m) * Polynomial.X ^ m.val
  have hdeg : p.natDegree < Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin, Nat.lt_succ_iff]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ m.isLt)
  have hev (j : Fin (n + 1)) : p.eval (y j) = 0 := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hroots j]
  have hp : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (fun _ _ h => Classical.byContradiction fun hne => hy hne h) hev hdeg
  have hc := congrArg (fun q : Polynomial F => q.coeff k.val) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_eq_single k] at hc
  · simpa only [↓reduceIte] using hc
  · intro m _ hm; rw [ite_eq_right fun h => hm (Fin.ext h.symm)]
  · exact fun hk => absurd (Finset.mem_univ _) hk

private theorem zScalar_fold_consistency {F : Type*} [Field F]
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (L₁ P₁ R₁ L₂ P₂ R₂ : F) (v : Fin 4 → F)
    (h₁ : ∀ m : Fin 4,
      (x m).val ^ 2 * L₁ + P₁ + ((x m)⁻¹ : Fˣ).val ^ 2 * R₁ = ((x m)⁻¹ : Fˣ).val * v m)
    (h₂ : ∀ m : Fin 4,
      (x m).val ^ 2 * L₂ + P₂ + ((x m)⁻¹ : Fˣ).val ^ 2 * R₂ = (x m).val * v m)
    (j : Fin 4) :
    v j = (x j).val * P₁ + ((x j)⁻¹ : Fˣ).val * P₂ := by
  have hroots (m : Fin 4) :
      ∑ k : Fin 4, ![-R₂, R₁ - P₂, P₁ - L₂, L₁] k * ((x m).val ^ 2) ^ k.val = 0 := by
    have hm1 := h₁ m
    have hm2 := h₂ m
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Units.val_inv_eq_inv_val] at hm1 hm2
    simp only [Fin.sum_univ_four, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [(x m).ne_zero] at hm1 hm2 ⊢
    linear_combination (x m).val ^ 2 * hm1 - hm2
  have hL1 : L₁ = 0 := by simpa using zPoly_coeff_eq_zero _ hx hroots 3
  have hR1 : R₁ = P₂ := sub_eq_zero.mp (by simpa using zPoly_coeff_eq_zero _ hx hroots 1)
  have hj1 := h₁ j
  rw [hL1, hR1] at hj1
  simp only [Units.val_inv_eq_inv_val] at hj1 ⊢
  field_simp [(x j).ne_zero] at hj1 ⊢
  linear_combination -hj1

private theorem zFoldWitness_of_all_disc_zero {F : Type*} [Field F] {k : ℕ}
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (x : Fin 4 → Fˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hzero : ∀ j : Fin 4, zStepDisc dec (x j) (w' j) = ⟨0, 0, 0⟩) (j : Fin 4) :
    w' j = ipaFoldWitness ⟨dec.P.a, dec.P.b⟩ (x j) := by
  ext i
  · refine zScalar_fold_consistency x hx (leftHalf dec.L.a i) (leftHalf dec.P.a i)
      (leftHalf dec.R.a i) (rightHalf dec.L.a i) (rightHalf dec.P.a i)
      (rightHalf dec.R.a i) (fun m => (w' m).a i) (fun m => ?_) (fun m => ?_) j
    · have h := congrArg (fun d => d.a (leftIdx i)) (hzero m)
      simpa [zStepDisc, zSub, zAdd, zSMul, zFoldDecomp, zHalvesCat_leftIdx, leftHalf,
        sub_eq_zero, add_assoc] using h
    · have h := congrArg (fun d => d.a (rightIdx i)) (hzero m)
      simpa [zStepDisc, zSub, zAdd, zSMul, zFoldDecomp, zHalvesCat_rightIdx, rightHalf,
        sub_eq_zero, add_assoc] using h
  · simp only [ipaFoldWitness]
    rw [add_comm (((x j)⁻¹ : Fˣ).val * leftHalf dec.P.b i)]
    refine zScalar_fold_consistency x hx (rightHalf dec.L.b i) (rightHalf dec.P.b i)
      (rightHalf dec.R.b i) (leftHalf dec.L.b i) (leftHalf dec.P.b i)
      (leftHalf dec.R.b i) (fun m => (w' m).b i) (fun m => ?_) (fun m => ?_) j
    · have h := congrArg (fun d => d.b (rightIdx i)) (hzero m)
      simpa [zStepDisc, zSub, zAdd, zSMul, zFoldDecomp, zHalvesCat_rightIdx, rightHalf,
        sub_eq_zero, add_assoc] using h
    · have h := congrArg (fun d => d.b (leftIdx i)) (hzero m)
      simpa [zStepDisc, zSub, zAdd, zSMul, zFoldDecomp, zHalvesCat_leftIdx, leftHalf,
        sub_eq_zero, add_assoc] using h

private theorem zExtract_witness_of_all_disc_zero {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] {k : ℕ} (gens : IPAGens F G (2 ^ (k + 1))) (P : G)
    (dec : IPATripleDecomp F (2 ^ (k + 1))) (hP : ipaBasisCommit gens dec.P = P)
    (x : Fin 4 → Fˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness F (2 ^ k))
    (hzero : ∀ j : Fin 4, zStepDisc dec (x j) (w' j) = ⟨0, 0, 0⟩) :
    ipaCommit gens ⟨dec.P.a, dec.P.b⟩ = P := by
  have hz_eq (j : Fin 3) :
      ∑ m : Fin 3, ![dec.R.z - dotProduct (rightHalf dec.P.a) (leftHalf dec.P.b),
          dec.P.z - dotProduct dec.P.a dec.P.b,
          dec.L.z - dotProduct (leftHalf dec.P.a) (rightHalf dec.P.b)] m *
        ((x j.castSucc).val ^ 2) ^ m.val = 0 := by
    have hz := congrArg IPABasisDecomp.z (hzero j.castSucc)
    simp only [zStepDisc, zSub, zAdd, zSMul, zFoldDecomp] at hz
    rw [zFoldWitness_of_all_disc_zero dec x hx w' hzero j.castSucc] at hz
    have hdp : dotProduct (ipaFoldWitness ⟨dec.P.a, dec.P.b⟩ (x j.castSucc)).a
        (ipaFoldWitness ⟨dec.P.a, dec.P.b⟩ (x j.castSucc)).b =
        (x j.castSucc).val ^ 2 * dotProduct (leftHalf dec.P.a) (rightHalf dec.P.b) +
        (dotProduct (leftHalf dec.P.a) (leftHalf dec.P.b) +
          dotProduct (rightHalf dec.P.a) (rightHalf dec.P.b)) +
        ((x j.castSucc)⁻¹ : Fˣ).val ^ 2 * dotProduct (rightHalf dec.P.a) (leftHalf dec.P.b) := by
      simp only [dotProduct, ipaFoldWitness, add_mul, mul_add, Finset.sum_add_distrib]
      have hl : ∀ (c d : F) (u v : Fin (2 ^ k) → F),
          (∑ i, (c * u i) * (d * v i)) = c * d * ∑ i, u i * v i := by
        intro c d u v
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hl, Units.val_inv_eq_inv_val]
      field_simp [(x j.castSucc).ne_zero]; ring
    have hsplit : dotProduct dec.P.a dec.P.b =
        dotProduct (leftHalf dec.P.a) (leftHalf dec.P.b) +
        dotProduct (rightHalf dec.P.a) (rightHalf dec.P.b) :=
      sum_pow2_succ_eq fun i => dec.P.a i * dec.P.b i
    rw [hdp, ← hsplit] at hz
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Units.val_inv_eq_inv_val] at hz ⊢
    field_simp [(x j.castSucc).ne_zero] at hz ⊢
    linear_combination hz
  have hy3 : Pairwise (fun i j : Fin 3 => (x i.castSucc).val ^ 2 ≠ (x j.castSucc).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  have hPz : dec.P.z = dotProduct dec.P.a dec.P.b :=
    sub_eq_zero.mp (by simpa using zPoly_coeff_eq_zero _ hy3 hz_eq 1)
  simpa [ipaCommit, ipaBasisCommit, hPz] using hP

private def zExtractStep {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (x : Fin 4 → Fˣ) (w' : Fin 4 → IPAWitness F (2 ^ k)) :
    IPAWitness F (2 ^ (k + 1)) ⊕ IPABasisDecomp F (2 ^ (k + 1)) :=
  let dec := zExtract3 (fun j : Fin 3 => x j.castSucc) (fun j => w' j.castSucc)
  let δ0 := zStepDisc dec (x 0) (w' 0)
  let δ1 := zStepDisc dec (x 1) (w' 1)
  let δ2 := zStepDisc dec (x 2) (w' 2)
  let δ3 := zStepDisc dec (x 3) (w' 3)
  if δ0.a ≠ 0 ∨ δ0.b ≠ 0 ∨ δ0.z ≠ 0 then .inr δ0
  else if δ1.a ≠ 0 ∨ δ1.b ≠ 0 ∨ δ1.z ≠ 0 then .inr δ1
  else if δ2.a ≠ 0 ∨ δ2.b ≠ 0 ∨ δ2.z ≠ 0 then .inr δ2
  else if δ3.a ≠ 0 ∨ δ3.b ≠ 0 ∨ δ3.z ≠ 0 then .inr δ3
  else .inl ⟨dec.P.a, dec.P.b⟩

private theorem ipaExtractStepWord_eq_zExtractStep (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord =
      (zExtractStep x w').elim (fun w => .witness w.toWord) (fun r => .relation r.toWord) := by
  have hx3 : Pairwise (fun i j : Fin 3 =>
      (x i.castSucc).val ^ 2 ≠ (x j.castSucc).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  have h3 := F.ipaExtract3Word_toWord d (fun j : Fin 3 => x j.castSucc) hx3
    (fun j => w' j.castSucc)
  change F.ipaExtract3Word d (x 0).val.val (x 1).val.val (x 2).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord = _ at h3
  dsimp only [ipaExtractStepWord, zExtractStep]
  rw [h3]
  dsimp only
  simp only [stepDiscrepancyWord_toWord, decompIsNonzeroWord_toWord, decide_eq_true_eq]
  split_ifs <;> rfl

/-- When `ipaExtractStepWord` returns `.witness wWord`, `wWord` encodes a valid witness `w` for
`P` that folds to each `w' j`. -/
theorem ipaExtractStepWord_witness_spec (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1))) (P : F.Carrier d)
    (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hw : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j)) (w' j) = ipaFoldTarget P round (x j))
    {wWord : IPAWitnessWord}
    (hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord = .witness wWord) :
    ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)),
      w.toWord = wWord ∧ ipaCommit gens w = P ∧ ∀ j : Fin 4, w' j = ipaFoldWitness w (x j) := by
  rw [F.ipaExtractStepWord_eq_zExtractStep d x hx w'] at hext
  let x3 : Fin 3 → (ZMod (F.order d))ˣ := fun j => x j.castSucc
  have hx3 : Pairwise (fun i j : Fin 3 => (x3 i).val ^ 2 ≠ (x3 j).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  obtain ⟨_, hP, _⟩ := zExtract3_spec gens P round x3 hx3 (fun j => w' j.castSucc)
    (fun j => hw j.castSucc)
  dsimp only [zExtractStep] at hext
  split_ifs at hext with h0 h1 h2 h3
  · simp at hext
  · simp at hext
  · simp at hext
  · simp at hext
  · cases hext
    have hzero : ∀ j : Fin 4,
        zStepDisc (zExtract3 x3 fun j => w' j.castSucc) (x j) (w' j) = ⟨0, 0, 0⟩ := by
      intro j; fin_cases j <;> exact IPABasisDecomp.ext (by tauto) (by tauto) (by tauto)
    exact ⟨⟨(zExtract3 x3 fun j => w' j.castSucc).P.a,
        (zExtract3 x3 fun j => w' j.castSucc).P.b⟩,
      rfl, zExtract_witness_of_all_disc_zero gens P _ hP x hx w' hzero,
      zFoldWitness_of_all_disc_zero _ x hx w' hzero⟩

/-- When `ipaExtractStepWord` returns `.relation relWord`, `relWord` encodes a non-trivial
discrete-log relation among `gens`. -/
theorem ipaExtractStepWord_relation_spec (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1))) (P : F.Carrier d)
    (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hw : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j)) (w' j) = ipaFoldTarget P round (x j))
    {relWord : IPABasisDecompWord}
    (hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord = .relation relWord) :
    ∃ rel : DLRelation gens, rel.coeffs.toWord = relWord := by
  rw [F.ipaExtractStepWord_eq_zExtractStep d x hx w'] at hext
  let x3 : Fin 3 → (ZMod (F.order d))ˣ := fun j => x j.castSucc
  have hx3 : Pairwise (fun i j : Fin 3 => (x3 i).val ^ 2 ≠ (x3 j).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  obtain ⟨hL, hP, hR⟩ := zExtract3_spec gens P round x3 hx3 (fun j => w' j.castSucc)
    (fun j => hw j.castSucc)
  have hzero (j : Fin 4) :
      ipaBasisCommit gens (zStepDisc (zExtract3 x3 fun j => w' j.castSucc) (x j) (w' j)) = 0 := by
    simp only [zStepDisc, ipaBasisCommit_zSub, ipaBasisCommit_zAdd, ipaBasisCommit_zSMul,
      ipaBasisCommit_zFoldDecomp, hL, hP, hR, hw j, ipaFoldTarget]
    abel
  have hnt {δ : IPABasisDecomp (ZMod (F.order d)) (2 ^ (k + 1))}
      (h : δ.a ≠ 0 ∨ δ.b ≠ 0 ∨ δ.z ≠ 0) :
      (∃ i, δ.a i ≠ 0) ∨ (∃ i, δ.b i ≠ 0) ∨ δ.z ≠ 0 := by
    rcases h with ha | hb | hz
    · exact Or.inl (Function.ne_iff.mp ha)
    · exact Or.inr (Or.inl (Function.ne_iff.mp hb))
    · exact Or.inr (Or.inr hz)
  dsimp only [zExtractStep] at hext
  split_ifs at hext with h0 h1 h2 h3
  · cases hext; exact ⟨⟨_, hnt h0, hzero 0⟩, rfl⟩
  · cases hext; exact ⟨⟨_, hnt h1, hzero 1⟩, rfl⟩
  · cases hext; exact ⟨⟨_, hnt h2, hzero 2⟩, rfl⟩
  · cases hext; exact ⟨⟨_, hnt h3, hzero 3⟩, rfl⟩
  · simp at hext

private theorem zFoldDecomp_ipaFoldWitness {F : Type*} [Field F] {k : ℕ}
    (w : IPAWitness F (2 ^ (k + 1))) (u : Fˣ) :
    let L0 : IPABasisDecomp F (2 ^ (k + 1)) :=
      ⟨zHalvesCat 0 (leftHalf w.a), zHalvesCat (rightHalf w.b) 0,
        dotProduct (leftHalf w.a) (rightHalf w.b)⟩
    let P0 : IPABasisDecomp F (2 ^ (k + 1)) := ⟨w.a, w.b, dotProduct w.a w.b⟩
    let R0 : IPABasisDecomp F (2 ^ (k + 1)) :=
      ⟨zHalvesCat (rightHalf w.a) 0, zHalvesCat 0 (leftHalf w.b),
        dotProduct (rightHalf w.a) (leftHalf w.b)⟩
    zFoldDecomp u (ipaFoldWitness w u) =
      zAdd (zSMul (u.val ^ 2) L0) (zAdd P0 (zSMul ((u⁻¹ : Fˣ).val ^ 2) R0)) := by
  intro L0 P0 R0
  apply IPABasisDecomp.ext
  · funext j
    refine pow2_succ_cases (fun j => (zFoldDecomp u (ipaFoldWitness w u)).a j =
        (zAdd (zSMul (u.val ^ 2) L0) (zAdd P0 (zSMul ((u⁻¹ : Fˣ).val ^ 2) R0))).a j)
      (fun i => ?_) (fun i => ?_) j
    · simp [zFoldDecomp, zAdd, zSMul, zHalvesCat_leftIdx, ipaFoldWitness, leftHalf, rightHalf,
        L0, P0, R0, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]
    · simp [zFoldDecomp, zAdd, zSMul, zHalvesCat_rightIdx, ipaFoldWitness, leftHalf, rightHalf,
        L0, P0, R0, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]
  · funext j
    refine pow2_succ_cases (fun j => (zFoldDecomp u (ipaFoldWitness w u)).b j =
        (zAdd (zSMul (u.val ^ 2) L0) (zAdd P0 (zSMul ((u⁻¹ : Fˣ).val ^ 2) R0))).b j)
      (fun i => ?_) (fun i => ?_) j
    · simp [zFoldDecomp, zAdd, zSMul, zHalvesCat_leftIdx, ipaFoldWitness, leftHalf, rightHalf,
        L0, P0, R0, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]; ring
    · simp [zFoldDecomp, zAdd, zSMul, zHalvesCat_rightIdx, ipaFoldWitness, leftHalf, rightHalf,
        L0, P0, R0, Units.val_inv_eq_inv_val]
      field_simp [u.ne_zero]; ring
  · simp only [zFoldDecomp, zAdd, zSMul, dotProduct, ipaFoldWitness, L0, P0, R0, add_mul,
      mul_add, Finset.sum_add_distrib]
    have hl : ∀ (c d : F) (v₁ v₂ : Fin (2 ^ k) → F),
        (∑ i, (c * v₁ i) * (d * v₂ i)) = c * d * ∑ i, v₁ i * v₂ i := by
      intro c d v₁ v₂
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hl, Units.val_inv_eq_inv_val]
    have hsplit : (∑ j : Fin (2 ^ (k + 1)), w.a j * w.b j) =
        (∑ i : Fin (2 ^ k), leftHalf w.a i * leftHalf w.b i) +
          ∑ i : Fin (2 ^ k), rightHalf w.a i * rightHalf w.b i :=
      sum_pow2_succ_eq fun i => w.a i * w.b i
    rw [hsplit]
    field_simp [u.ne_zero]; ring

private lemma zExtract3_foldWitness_eq {K : Type*} [Field K] {k : ℕ}
    (x : Fin 3 → Kˣ) (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w : IPAWitness K (2 ^ (k + 1))) (w' : Fin 3 → IPAWitness K (2 ^ k))
    (hw' : ∀ j : Fin 3, w' j = ipaFoldWitness w (x j)) :
    zExtract3 x w' =
      { L := ⟨zHalvesCat 0 (leftHalf w.a), zHalvesCat (rightHalf w.b) 0,
          dotProduct (leftHalf w.a) (rightHalf w.b)⟩
        P := ⟨w.a, w.b, dotProduct w.a w.b⟩
        R := ⟨zHalvesCat (rightHalf w.a) 0, zHalvesCat 0 (leftHalf w.b),
          dotProduct (rightHalf w.a) (leftHalf w.b)⟩ } := by
  let L0 : IPABasisDecomp K (2 ^ (k + 1)) :=
    ⟨zHalvesCat 0 (leftHalf w.a), zHalvesCat (rightHalf w.b) 0,
      dotProduct (leftHalf w.a) (rightHalf w.b)⟩
  let P0 : IPABasisDecomp K (2 ^ (k + 1)) := ⟨w.a, w.b, dotProduct w.a w.b⟩
  let R0 : IPABasisDecomp K (2 ^ (k + 1)) :=
    ⟨zHalvesCat (rightHalf w.a) 0, zHalvesCat 0 (leftHalf w.b),
      dotProduct (rightHalf w.a) (leftHalf w.b)⟩
  have hdec (c : Fin 3 → K) :
      zWeighted3 (fun j => c j * (x j).val ^ 2) (fun j => zFoldDecomp (x j) (w' j)) =
        zAdd (zSMul (∑ j : Fin 3, c j * ((x j).val ^ 2) ^ 2) L0)
          (zAdd (zSMul (∑ j : Fin 3, c j * (x j).val ^ 2) P0)
            (zSMul (∑ j : Fin 3, c j * 1) R0)) := by
    have ht (j : Fin 3) :
        zSMul (c j * (x j).val ^ 2) (zFoldDecomp (x j) (w' j)) =
          zAdd (zSMul (c j * ((x j).val ^ 2) ^ 2) L0)
            (zAdd (zSMul (c j * (x j).val ^ 2) P0) (zSMul (c j * 1) R0)) := by
      rw [hw' j, zFoldDecomp_ipaFoldWitness]
      ext i <;> simp only [zSMul, zAdd, Units.val_inv_eq_inv_val] <;>
        field_simp [(x j).ne_zero] <;> ring
    simp only [zWeighted3, ht, Fin.sum_univ_three]
    ext i <;> simp only [zAdd, zSMul] <;> ring
  have hrow (r m : Fin 3) :
      zVandermonde3Inv (fun i => (x i).val ^ 2) r 0 * ![1, (x 0).val ^ 2, ((x 0).val ^ 2) ^ 2] m +
      zVandermonde3Inv (fun i => (x i).val ^ 2) r 1 * ![1, (x 1).val ^ 2, ((x 1).val ^ 2) ^ 2] m +
      zVandermonde3Inv (fun i => (x i).val ^ 2) r 2 * ![1, (x 2).val ^ 2, ((x 2).val ^ 2) ^ 2] m =
      if r = m then 1 else 0 := by
    simpa only [Fin.sum_univ_three] using zVandermonde3Inv_mul hx r m
  have hcoord (r : Fin 3) (c : Fin 3 → K)
      (hc : ∀ j : Fin 3, c j = zVandermonde3Inv (fun i => (x i).val ^ 2) r j) :
      zWeighted3 (fun j => c j * (x j).val ^ 2) (fun j => zFoldDecomp (x j) (w' j)) =
        zAdd (zSMul (if r = 2 then 1 else 0) L0)
          (zAdd (zSMul (if r = 1 then 1 else 0) P0) (zSMul (if r = 0 then 1 else 0) R0)) := by
    rw [hdec]
    have h0 : ∑ j : Fin 3, c j * 1 = if r = 0 then 1 else 0 := by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← hc] using hrow r 0
    have h1 : ∑ j : Fin 3, c j * (x j).val ^ 2 = if r = 1 then 1 else 0 := by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← hc] using hrow r 1
    have h2 : ∑ j : Fin 3, c j * ((x j).val ^ 2) ^ 2 = if r = 2 then 1 else 0 := by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← hc] using hrow r 2
    rw [h0, h1, h2]
  have hL : (zExtract3 x w').L = L0 := by
    dsimp only [zExtract3]
    rw [hcoord 2 (zLagL fun j => (x j).val ^ 2) (fun _ => rfl)]; ext <;> simp [zAdd, zSMul]
  have hP : (zExtract3 x w').P = P0 := by
    dsimp only [zExtract3]
    rw [hcoord 1 (zLagP fun j => (x j).val ^ 2) (fun _ => rfl)]; ext <;> simp [zAdd, zSMul]
  have hR : (zExtract3 x w').R = R0 := by
    dsimp only [zExtract3]
    rw [hcoord 0 (zLagR fun j => (x j).val ^ 2) (fun _ => rfl)]; ext <;> simp [zAdd, zSMul]
  rw [show zExtract3 x w' = ⟨(zExtract3 x w').L, (zExtract3 x w').P, (zExtract3 x w').R⟩ from rfl,
    hL, hP, hR]

/-- When every `w' j` is honestly formed as `ipaFoldWitness w (x j)`, `ipaExtractStepWord` returns
`.witness w.toWord`. -/
theorem ipaExtractStepWord_of_foldWitness (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hw' : ∀ j : Fin 4, w' j = ipaFoldWitness w (x j)) :
    F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord = .witness w.toWord := by
  rw [F.ipaExtractStepWord_eq_zExtractStep d x hx w']
  let x3 : Fin 3 → (ZMod (F.order d))ˣ := fun j => x j.castSucc
  have hx3 : Pairwise (fun i j : Fin 3 => (x3 i).val ^ 2 ≠ (x3 j).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  have hext := zExtract3_foldWitness_eq x3 hx3 w
    (fun j => w' j.castSucc) (fun j => hw' j.castSucc)
  let dec0 : IPATripleDecomp (ZMod (F.order d)) (2 ^ (k + 1)) :=
    { L := ⟨zHalvesCat 0 (leftHalf w.a), zHalvesCat (rightHalf w.b) 0,
        dotProduct (leftHalf w.a) (rightHalf w.b)⟩
      P := ⟨w.a, w.b, dotProduct w.a w.b⟩
      R := ⟨zHalvesCat (rightHalf w.a) 0, zHalvesCat 0 (leftHalf w.b),
        dotProduct (rightHalf w.a) (leftHalf w.b)⟩ }
  have hext0 : zExtract3 (fun j => x j.castSucc) (fun j => w' j.castSucc) = dec0 := hext
  have hdisc (j : Fin 4) : zStepDisc dec0 (x j) (w' j) = ⟨0, 0, 0⟩ := by
    rw [zStepDisc, hw' j, zFoldDecomp_ipaFoldWitness]
    apply IPABasisDecomp.ext <;> (try funext _) <;> simp only [dec0, zSub, sub_self, Pi.zero_apply]
  have hf (j : Fin 4) : ¬ ((zStepDisc dec0 (x j) (w' j)).a ≠ 0 ∨
      (zStepDisc dec0 (x j) (w' j)).b ≠ 0 ∨ (zStepDisc dec0 (x j) (w' j)).z ≠ 0) := by
    simp [hdisc j]
  change (zExtractStep x w').elim _ _ = _
  dsimp only [zExtractStep]
  rw [hext0]
  simp only [hf 0, hf 1, hf 2, hf 3, ↓reduceIte, Sum.elim_inl]
  rfl

end ScalarStepExtraction

end Cslib.Crypto.PrimeOrderGroupFamily
