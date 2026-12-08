/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Protocols.BulletproofIPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases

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
3. **Word-level IPA single-step operations (`ipaCommitWord`, `ipaCrossTermsWord`,
   `ipaFoldWitnessWord`):** uniform `ComputableInPolyTime` certificates on valid group-element
   encodings and exact algebraic bridges to `Protocols.BulletproofIPA` (built on generic word
   arithmetic in `DiscreteLog.WordArithmetic`).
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

/-- Decode a word witness `w` into `IPAWitness (ZMod q) m` by reading its entries modulo `q`. -/
@[expose] def wordToWitness (q m : ℕ) (w : IPAWitnessWord) : IPAWitness (ZMod q) m where
  a i := (w.a.getD i.val 0 : ZMod q)
  b i := (w.b.getD i.val 0 : ZMod q)

end WordTypes

section GeneratorSampling

variable (F : PrimeOrderGroupFamily)

/-- Build `IPAGensWord` of length `len` from `2 * len + 1` natural-number exponents. -/
private def ipaGensFromExps (d : F.Desc) (len : ℕ) (exps : List ℕ) : IPAGensWord :=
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

private theorem ipaGensFromExps_ofFn (d : F.Desc) (len : ℕ) (exps : Fin (2 * len + 1) → ℕ) :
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

private theorem computableInPolyTime_ipaGensFromExps :
    ComputableInPolyTime
      (fun p : (F.Desc × ℕ) × List ℕ => F.ipaGensFromExps p.1.1 p.1.2 p.2)
      (encProd (encProd F.encDesc encUnary) (encList encNat)) encIPAGensWord := by
  let E := encProd (encProd F.encDesc encUnary) (encList encNat)
  have hd : ComputableInPolyTime (fun p : (F.Desc × ℕ) × List ℕ => p.1.1) E F.encDesc := by
    polytime
  have hlen : ComputableInPolyTime (fun p : (F.Desc × ℕ) × List ℕ => p.1.2) E encUnary := by
    polytime
  have hexps : ComputableInPolyTime (fun p : (F.Desc × ℕ) × List ℕ => p.2) E (encList encNat) := by
    polytime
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
  have hidx : ComputableInPolyTime (fun p : (F.Desc × ℕ) × List ℕ => 2 * p.1.2) E encUnary := by
    polytime
  have hget := ComputableInPolyTime.listGetDWithInput (fallback := 0) hexps hidx
  have hu := computableInPolyTime_smul_comp hd hget (computableInPolyTime_encode_generator hd)
  exact (encIPAGensWord_mk_polyTime hg hh hu).of_enc_eq fun _ => rfl

/-- Sample `2 * len + 1` exponents with `F.sampleExp n d` and build encoded IPA generators. -/
noncomputable def ipaSampleGensWord (n : ℕ) (d : F.Desc) (len : ℕ) :
    ProbComp IPAGensWord := do
  let exps ← OracleComp.replicate (2 * len + 1) (F.sampleExp n d)
  return F.ipaGensFromExps d len exps

/-- Fair-coin IPA generator sampling is uniform strict PPT in `(1^n, d, 1^len)`. -/
theorem isPPTOn_ipaSampleGensWord :
    IsPPTOn (encProd encUnary (encProd F.encDesc encUnary)) encIPAGensWord
      (fun input => F.ipaSampleGensWord input.1 input.2.1 input.2.2) := by
  let E := encProd encUnary (encProd F.encDesc encUnary)
  have hn : ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ => x.1) E encUnary := by polytime
  have hd : ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ => x.2.1) E F.encDesc := by polytime
  have hcnt : ComputableInPolyTime (fun x : ℕ × F.Desc × ℕ => 2 * x.2.2 + 1) E encUnary := by
    polytime
  have hs := (F.isPPTOn_sampleExp hn hd).replicate hcnt
  have hfst : ComputableInPolyTime (fun p : (ℕ × F.Desc × ℕ) × List ℕ => ((p.1.2.1, p.1.2.2), p.2))
      (encProd E (encList encNat)) (encProd (encProd F.encDesc encUnary) (encList encNat)) := by
    polytime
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
  dsimp only [ipaSampleGensWord] at hgw
  supp_cases hgw with ⟨exps, hexps, rfl⟩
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

/-- Word-level Pedersen vector commitment `ipaCommit gens w`. -/
def ipaCommitWord (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) : List Bool :=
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
private def unaryHalf (n : ℕ) : ℕ :=
  (List.range n).countP fun i => decide (2 * i + 1 < n)

private theorem unaryHalf_eq (n : ℕ) : unaryHalf n = n / 2 := by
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
private theorem computableInPolyTime_unaryHalf :
    ComputableInPolyTime unaryHalf encUnary encUnary := by
  unfold unaryHalf
  fun_prop

/-- Word-level single-round cross-term commitments `(L, R)`. -/
def ipaCrossTermsWord (d : F.Desc) (gens : IPAGensWord)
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

/-- Word-level single-round witness folding on nonzero challenge `x : ℕ`. -/
def ipaFoldWitnessWord (q : ℕ) (w : IPAWitnessWord) (x : ℕ) : IPAWitnessWord :=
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

end SingleStepWordOps

section RecursiveProtocolWordOps

variable (F : PrimeOrderGroupFamily)

/-- Capped power `min (2 ^ xs.length) (target + 1)` computed without exponential unary blowup. -/
private def pow2Capped {α : Type*} (target : ℕ) (xs : List α) : ℕ :=
  xs.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) 1

private theorem foldl_pow2Capped_step (target : ℕ) {α : Type*} (l : List α) :
    (l.foldl (fun acc _ => if acc ≤ target then 2 * acc else target + 1) (target + 1)) =
      target + 1 := by
  induction l with
  | nil => rfl
  | cons _ l ih =>
    have hnot : ¬ (target + 1 ≤ target) := by omega
    simp only [List.foldl_cons, ite_eq_right_iff.mpr fun h => absurd h hnot, ih]

private theorem pow2Capped_eq_pow {α : Type*} (target : ℕ) (xs : List α)
    (h : 2 ^ xs.length ≤ target) :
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

private theorem pow_eq_of_pow2Capped_eq {α : Type*} {target : ℕ} {xs : List α}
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
private theorem computableInPolyTime_pow2Capped {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool}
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
private def ipaStepWeights (q : ℕ) (st : List ℕ × List ℕ) (x : ℕ) : List ℕ × List ℕ :=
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

/-- Word-level `k`-round IPA verifier matching `ipaVerify` for arbitrary depth `k`. -/
def ipaVerifyWord (d : F.Desc) (gens : IPAGensWord) (P : List Bool) (xs : List ℕ)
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
  have hpair (f₁ f₂ : (ℕ × ℕ × ℕ) × ℕ → ℕ)
      (hf₁ : ComputableInPolyTime f₁ (encProd P encNat) encNat)
      (hf₂ : ComputableInPolyTime f₂ (encProd P encNat) encNat) :
      ComputableInPolyTime
        (fun z : (ℕ × ℕ × ℕ) × ℕ => [(z.2 * f₁ z) % z.1.1, (z.2 * f₂ z) % z.1.1])
        (encProd P encNat) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' (by fun_prop) hf₁)
        (by fun_prop)).prod
      ((ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' (by fun_prop) hf₂)
          (by fun_prop)).prod (.const []))))
  have hf1 := hpair (fun z => z.1.2.2) (fun z => z.1.2.1) (by fun_prop) (by fun_prop)
  have hf2 := hpair (fun z => z.1.2.1) (fun z => z.1.2.2) (by fun_prop) (by fun_prop)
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
    have hgpow := pow_eq_of_pow2Capped_eq hokT.2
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
      enc (encList encNat) := by
    have hxm : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 % p.1)
        (encProd encNat encNat) encNat :=
      .binary_mod' (by polytime) (by polytime)
    have hf : ComputableInPolyTime
        (fun p : ℕ × ℕ => (p.2 % p.1) * (p.2 % p.1) % p.1)
        (encProd encNat encNat) encNat :=
      .binary_mod' (by polytime) (by polytime)
    exact ComputableInPolyTime.mapWith (encA := encNat) hf hq hxs
  have hrs : ComputableInPolyTime
      (fun a => (xs a).map fun x =>
        let xi := invModNat (F.order (d a)) x; (xi * xi) % F.order (d a))
      enc (encList encNat) := by
    have hxi : ComputableInPolyTime (fun p : F.Desc × ℕ => invModNat (F.order p.1) p.2)
        (encProd F.encDesc encNat) encNat :=
      F.computableInPolyTime_invModNat (ComputableInPolyTime.fst F.encDesc encNat)
        (ComputableInPolyTime.snd F.encDesc encNat)
    have hq' : ComputableInPolyTime (fun p : F.Desc × ℕ => F.order p.1)
        (encProd F.encDesc encNat) encNat :=
      F.computableInPolyTime_order.comp (ComputableInPolyTime.fst F.encDesc encNat)
    have hf : ComputableInPolyTime
        (fun p : F.Desc × ℕ =>
          (invModNat (F.order p.1) p.2 * invModNat (F.order p.1) p.2) % F.order p.1)
        (encProd F.encDesc encNat) encNat :=
      ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hxi hxi) hq'
    exact ComputableInPolyTime.mapWith (encA := encNat) hf hd hxs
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
    simp only [List.mem_map] at he
    obtain ⟨r, hr, rfl⟩ := he
    exact (hrnds_valid a r hr).1
  have hrSum := F.computableInPolyTime_groupMsmWord_on hd hrs hrElems fun a e he => by
    simp only [List.mem_map] at he
    obtain ⟨r, hr, rfl⟩ := he
    exact (hrnds_valid a r hr).2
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
@[ext] private structure IPAScalarRound where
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
private enc_structure encIPAScalarRound : IPAScalarRound where
  gL : (encList encNat),
  hL : (encList encNat),
  zL : encNat,
  gR : (encList encNat),
  hR : (encList encNat),
  zR : encNat

/-- Pure-scalar intermediate prover state inside the challenge fold. -/
@[ext] private structure IPAProveState where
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
private enc_structure encIPAProveState : IPAProveState where
  gRows : (encList (encList encNat)),
  hRows : (encList (encList encNat)),
  w : encIPAWitnessWord,
  rounds : (encList encIPAScalarRound)

/-- Scalar `n × n` identity matrix modulo `q` used to track generator weights in `ipaProveWord`. -/
private def eyeMod (q n : ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => if decide (i = j) then 1 % q else 0

/-- Single accumulator step for `combineRows` modulo `q`. -/
private def combineRowsStep (q : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) : List ℕ :=
  (acc.zip p.2).map fun u => (u.1 + p.1 * u.2) % q

/-- Scalar linear combination `∑ cs[i] • rows[i] mod q` of length-`n` coefficient rows. -/
private def combineRows (q n : ℕ) (cs : List ℕ) (rows : List (List ℕ)) : List ℕ :=
  (cs.zip rows).foldl (combineRowsStep q) (List.replicate n 0)

/-- Fold rows in halves with coefficients `(aCoeff, bCoeff)` modulo `q`. -/
private def foldRows (q aCoeff bCoeff : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  let m := unaryHalf rows.length
  ((rows.take m).zip (rows.drop m)).map fun p =>
    (p.1.zip p.2).map fun u => (u.1 * aCoeff + u.2 * bCoeff) % q

/-- Single scalar-multiplier halving step of `ipaProveWord` on challenge `x`. -/
private def ipaProveWordStep (q n : ℕ) (st : IPAProveState) (x : ℕ) : IPAProveState :=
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
private def ipaProveOkLen (gens : IPAGensWord) (w : IPAWitnessWord) (xs : List ℕ) : Bool :=
  decide (0 < gens.g.length) && decide (gens.g.length = gens.h.length) &&
  decide (w.a.length = gens.g.length) && decide (w.b.length = gens.g.length) &&
  decide (pow2Capped gens.g.length xs = gens.g.length)

/-- Initial matrix-multiplier accumulator state for `ipaProveWord`. -/
private def ipaProveInitState (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    IPAProveState :=
  { gRows := eyeMod (F.order d) gens.g.length
    hRows := eyeMod (F.order d) gens.g.length
    w := ⟨w.a.map (· % F.order d), w.b.map (· % F.order d)⟩
    rounds := [] }

/-- Word-level `k`-round IPA prover matching `ipaProve` on canonical word encodings. -/
def ipaProveWord (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord)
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
  have hdot {l₁ l₂ : List ℕ} : dotProductNat q l₁ l₂ < q := dotProductNat_lt hq l₁ l₂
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
  have hMtake (M : Fin (2 ^ (k + 1)) → Fin n0 → ZMod (F.order d)) :
      (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
          List.ofFn fun j => (M i j).val).take (2 ^ k) =
        List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j => (M (leftIdx i) j).val :=
    take_ofFn_half (fun i => List.ofFn fun j => (M i j).val)
  have hMdrop (M : Fin (2 ^ (k + 1)) → Fin n0 → ZMod (F.order d)) :
      (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
          List.ofFn fun j => (M i j).val).drop (2 ^ k) =
        List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j => (M (rightIdx i) j).val :=
    drop_ofFn_half (fun i => List.ofFn fun j => (M i j).val)
  dsimp only
  rw [hm]
  have hg0 : (gens0.toWord F d).g = List.ofFn fun j => F.encode d (gens0.g j) := rfl
  have hh0 : (gens0.toWord F d).h = List.ofFn fun j => F.encode d (gens0.h j) := rfl
  have hu0 : (gens0.toWord F d).u = F.encode d gens0.u := rfl
  rw [hg0, hh0, hu0, ← hU, haL, haR, hbL, hbR, hMtake Mg, hMdrop Mg, hMtake Mh, hMdrop Mh,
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
private def subModNat (q a b : ℕ) : ℕ :=
  (a % q + q - b % q) % q

/-- Componentwise sum modulo `q` of two generator-basis decompositions. -/
private def basisAddWord (q : ℕ) (d₁ d₂ : IPABasisDecompWord) : IPABasisDecompWord where
  a := (d₁.a.zip d₂.a).map fun p => (p.1 + p.2) % q
  b := (d₁.b.zip d₂.b).map fun p => (p.1 + p.2) % q
  z := (d₁.z + d₂.z) % q

/-- Componentwise difference modulo `q` of two generator-basis decompositions. -/
private def basisSubWord (q : ℕ) (d₁ d₂ : IPABasisDecompWord) : IPABasisDecompWord where
  a := (d₁.a.zip d₂.a).map fun p => subModNat q p.1 p.2
  b := (d₁.b.zip d₂.b).map fun p => subModNat q p.1 p.2
  z := subModNat q d₁.z d₂.z

/-- Componentwise scalar multiplication modulo `q` of a generator-basis decomposition. -/
private def basisSMulWord (q c : ℕ) (d : IPABasisDecompWord) : IPABasisDecompWord where
  a := d.a.map fun v => (c * v) % q
  b := d.b.map fun v => (c * v) % q
  z := (c * d.z) % q

/-- Expand a folded witness `w'` at challenge `x` into its un-folded generator-basis coordinates. -/
private def foldDecompWord (d : F.Desc) (x : ℕ) (w' : IPAWitnessWord) : IPABasisDecompWord :=
  let q := F.order d
  let xm := x % q
  let xi := invModNat q x
  { a := (w'.a.map fun v => (xi * v) % q) ++ (w'.a.map fun v => (xm * v) % q)
    b := (w'.b.map fun v => (xm * v) % q) ++ (w'.b.map fun v => (xi * v) % q)
    z := dotProductNat q w'.a w'.b }

/-- Lagrange denominator `(a - b) * (a - c) mod q`. -/
private def lagrangeDenomWord (q a b c : ℕ) : ℕ :=
  (subModNat q a b * subModNat q a c) % q

/-- Three-term weighted linear combination of `IPABasisDecompWord`s modulo `q`. -/
private def weightedDecomp3Word (q c0 c1 c2 : ℕ)
    (d0 d1 d2 : IPABasisDecompWord) : IPABasisDecompWord :=
  basisAddWord q (basisSMulWord q c0 d0)
    (basisAddWord q (basisSMulWord q c1 d1) (basisSMulWord q c2 d2))

/-- Word-level 3-of-4 Lagrange Vandermonde reconstruction of `(L, P, R)` decompositions. -/
private def ipaExtract3Word (d : F.Desc) (x0 x1 x2 : ℕ)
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
private def stepDiscrepancyWord (d : F.Desc) (decL decP decR : IPABasisDecompWord)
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
private def decompIsNonzeroWord (q : ℕ) (dec : IPABasisDecompWord) : Bool :=
  decide ((dec.a.all fun v => decide (v % q = 0)) = false) ||
  decide ((dec.b.all fun v => decide (v % q = 0)) = false) ||
  decide (dec.z % q ≠ 0)

/-- Word-level pure-scalar 4-transcript single-step IPA extractor matching `ipaExtractStep`. -/
def ipaExtractStepWord (d : F.Desc) (x0 x1 x2 x3 : ℕ)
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

private theorem basisAddWord_toWord {q n : ℕ} [NeZero q] (d₁ d₂ : IPABasisDecomp (ZMod q) n) :
    basisAddWord q d₁.toWord d₂.toWord =
      (IPABasisDecomp.mk (fun i => d₁.a i + d₂.a i) (fun i => d₁.b i + d₂.b i)
        (d₁.z + d₂.z)).toWord := by
  apply IPABasisDecompWord.ext
  · simp only [basisAddWord, IPABasisDecomp.toWord]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_add]
  · simp only [basisAddWord, IPABasisDecomp.toWord]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_add]
  · simp [basisAddWord, IPABasisDecomp.toWord, ZMod.val_add]

private theorem basisSubWord_toWord {q n : ℕ} [NeZero q] (d₁ d₂ : IPABasisDecomp (ZMod q) n) :
    basisSubWord q d₁.toWord d₂.toWord =
      (IPABasisDecomp.mk (fun i => d₁.a i - d₂.a i) (fun i => d₁.b i - d₂.b i)
        (d₁.z - d₂.z)).toWord := by
  apply IPABasisDecompWord.ext
  · simp only [basisSubWord, IPABasisDecomp.toWord]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [subModNat_cast]
  · simp only [basisSubWord, IPABasisDecomp.toWord]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [subModNat_cast]
  · simp [basisSubWord, IPABasisDecomp.toWord, subModNat_cast]

private theorem basisSMulWord_toWord {q n : ℕ} (c : ZMod q)
    (d : IPABasisDecomp (ZMod q) n) :
    basisSMulWord q c.val d.toWord =
      (IPABasisDecomp.mk (fun i => c * d.a i) (fun i => c * d.b i) (c * d.z)).toWord := by
  apply IPABasisDecompWord.ext
  · simp only [basisSMulWord, IPABasisDecomp.toWord]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_mul]
  · simp only [basisSMulWord, IPABasisDecomp.toWord]
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_mul]
  · simp [basisSMulWord, IPABasisDecomp.toWord, ZMod.val_mul]

private theorem foldDecompWord_toWord (d : F.Desc) {k : ℕ} (x : (ZMod (F.order d))ˣ)
    (w' : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.foldDecompWord d x.val.val w'.toWord = (ipaFoldDecomp x w').toWord := by
  have hxi := invModNat_unit_val (F.prime_order d) x
  have hcat (u v : Fin (2 ^ k) → ZMod (F.order d)) :
      (List.ofFn fun i => (u i).val) ++ (List.ofFn fun i => (v i).val) =
        List.ofFn fun j : Fin (2 ^ (k + 1)) => (combineHalves u v j).val := by
    apply List.ext_getElem (by simp [Nat.pow_succ, Nat.mul_two])
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    by_cases hlt : i < 2 ^ k
    · simp [hlt, combineHalves]
    · have hge : (List.ofFn fun i => (u i).val).length ≤ i := by simp; omega
      simp [List.getElem_append_right hge, hlt, combineHalves]
  have hmap (c : ZMod (F.order d)) (f : Fin (2 ^ k) → ZMod (F.order d)) :
      (List.ofFn fun i => (f i).val).map (fun v => (c.val * v) % F.order d) =
        List.ofFn fun i => (c * f i).val := by
    apply List.ext_getElem (by simp)
    intro i _ hi₂
    simp only [List.length_ofFn] at hi₂
    simp [ZMod.val_mul]
  apply IPABasisDecompWord.ext
  · simp only [foldDecompWord, IPABasisDecomp.toWord, IPAWitness.toWord, ipaFoldDecomp, hxi,
      hmap, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    exact hcat _ _
  · simp only [foldDecompWord, IPABasisDecomp.toWord, IPAWitness.toWord, ipaFoldDecomp, hxi,
      hmap, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    exact hcat _ _
  · simp only [foldDecompWord, IPABasisDecomp.toWord, IPAWitness.toWord, ipaFoldDecomp]
    have hd := congrArg ZMod.val
      (@dotProductNat_ofFn (F.order d) (2 ^ k) ⟨(F.prime_order d).ne_zero⟩ w'.a w'.b)
    have hlt := dotProductNat_lt (F.prime_order d).pos
      (List.ofFn fun i => (w'.a i).val) (List.ofFn fun i => (w'.b i).val)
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
    let ext := ipaExtract3 x w'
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
  let f (j : Fin 3) := ipaFoldDecomp (x j) (w' j)
  have hm (c0 c1 c2 : ZMod (F.order d)) :
      weightedDecomp3Word (F.order d) c0.val c1.val c2.val
        (F.foldDecompWord d (x 0).val.val (w' 0).toWord)
        (F.foldDecompWord d (x 1).val.val (w' 1).toWord)
        (F.foldDecompWord d (x 2).val.val (w' 2).toWord) =
        (IPABasisDecomp.mk
          (fun i => c0 * (f 0).a i + (c1 * (f 1).a i + c2 * (f 2).a i))
          (fun i => c0 * (f 0).b i + (c1 * (f 1).b i + c2 * (f 2).b i))
          (c0 * (f 0).z + (c1 * (f 1).z + c2 * (f 2).z))).toWord := by
    rw [foldDecompWord_toWord, foldDecompWord_toWord, foldDecompWord_toWord]
    simp only [weightedDecomp3Word, basisSMulWord_toWord, basisAddWord_toWord]
    rfl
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
  obtain ⟨hL, hP, hR⟩ := ipaExtract3_coords x w'
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hL hP hR
  dsimp only [ipaExtract3Word]
  simp only [hyv, hi0, hi1, hi2, hcL, hcP, hcR]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only; rw [hm, ← hL]
  · dsimp only; rw [hm, ← hP]
  · dsimp only; rw [hm, ← hR]

private theorem stepDiscrepancyWord_toWord (d : F.Desc) {k : ℕ}
    (dec : IPATripleDecomp (ZMod (F.order d)) (2 ^ (k + 1)))
    (x : (ZMod (F.order d))ˣ) (w' : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.stepDiscrepancyWord d dec.L.toWord dec.P.toWord dec.R.toWord x.val.val w'.toWord =
      (ipaStepDiscrepancy dec x w').toWord := by
  have hxi := invModNat_unit_val (F.prime_order d) x
  have hx2 : (x.val.val % F.order d * (x.val.val % F.order d)) % F.order d =
      (x.val ^ 2).val := by
    simp [sq, ZMod.val_mul]
  have hxi2 : (invModNat (F.order d) x.val.val * invModNat (F.order d) x.val.val) % F.order d =
      ((x⁻¹ : _).val ^ 2).val := by
    rw [hxi, sq, ZMod.val_mul]
  dsimp only [stepDiscrepancyWord]
  rw [hx2, hxi2, foldDecompWord_toWord, basisSMulWord_toWord, basisSMulWord_toWord,
    basisAddWord_toWord, basisAddWord_toWord, basisSubWord_toWord, ipaStepDiscrepancy_eq]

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

private theorem ipaExtractStepWord_eq_scalar (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord =
      (ipaExtractStepScalar x w').elim (fun w => .witness w.toWord)
        (fun r => .relation r.toWord) := by
  have hx3 : Pairwise (fun i j : Fin 3 =>
      (x i.castSucc).val ^ 2 ≠ (x j.castSucc).val ^ 2) :=
    fun i j hij => hx (Fin.castSucc_injective 3 |>.ne hij)
  have h3 := F.ipaExtract3Word_toWord d (fun j : Fin 3 => x j.castSucc) hx3
    (fun j => w' j.castSucc)
  change F.ipaExtract3Word d (x 0).val.val (x 1).val.val (x 2).val.val
      (w' 0).toWord (w' 1).toWord (w' 2).toWord = _ at h3
  rw [ipaExtractStepScalar_eq_ite]
  dsimp only [ipaExtractStepWord]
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
  rw [F.ipaExtractStepWord_eq_scalar d x hx w'] at hext
  cases hsc : ipaExtractStepScalar x w' with
  | inr δ => rw [hsc] at hext; cases hext
  | inl w =>
    rw [hsc] at hext
    cases hext
    have hspec := ipaExtractStepScalar_witness_spec gens P round x hx w' hw hsc
    exact ⟨w, rfl, hspec.1, hspec.2⟩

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
  rw [F.ipaExtractStepWord_eq_scalar d x hx w'] at hext
  cases hsc : ipaExtractStepScalar x w' with
  | inl w => rw [hsc] at hext; cases hext
  | inr δ =>
    rw [hsc] at hext
    cases hext
    have hspec := ipaExtractStepScalar_relation_spec gens P round x hx w' hw hsc
    exact ⟨⟨δ, hspec.1, hspec.2⟩, rfl⟩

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
  rw [F.ipaExtractStepWord_eq_scalar d x hx w', ipaExtractStepScalar_of_foldWitness x hx w w' hw']
  rfl

private theorem foldDecompWord_wordToWitness (d : F.Desc) {k : ℕ}
    (x : (ZMod (F.order d))ˣ) (xv : ℕ) (hx : (xv : ZMod (F.order d)) = x.val)
    (w : IPAWitnessWord) (ha : w.a.length = 2 ^ k) (hb : w.b.length = 2 ^ k) :
    F.foldDecompWord d xv w =
      F.foldDecompWord d x.val.val (wordToWitness (F.order d) (2 ^ k) w).toWord := by
  have hxm : xv % F.order d = x.val.val := by
    have := congrArg ZMod.val hx
    simpa [ZMod.val_natCast] using this
  have hxi : invModNat (F.order d) xv = invModNat (F.order d) x.val.val := by
    simp only [invModNat, hxm, Nat.mod_eq_of_lt (ZMod.val_lt x.val)]
  have hmap (s : ℕ) (l : List ℕ) (hl : l.length = 2 ^ k) :
      (l.map fun v => (s * v) % F.order d) =
        ((List.ofFn fun i : Fin (2 ^ k) => ((l.getD i.val 0 : ZMod (F.order d)).val)).map
          fun v => (s * v) % F.order d) := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi _; simp [hl] at hi
      simp only [List.getElem_map, List.getElem_ofFn, ZMod.val_natCast,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl.symm ▸ hi), Option.getD_some,
        Nat.mul_mod_mod]
  have hdot : dotProductNat (F.order d) w.a w.b =
      dotProductNat (F.order d) (wordToWitness (F.order d) (2 ^ k) w).toWord.a
        (wordToWitness (F.order d) (2 ^ k) w).toWord.b := by
    have hlt1 := dotProductNat_lt (F.prime_order d).pos w.a w.b
    have hlt2 := dotProductNat_lt (F.prime_order d).pos
      (wordToWitness (F.order d) (2 ^ k) w).toWord.a
      (wordToWitness (F.order d) (2 ^ k) w).toWord.b
    have hc : (dotProductNat (F.order d) w.a w.b : ZMod (F.order d)) =
        (dotProductNat (F.order d) (wordToWitness (F.order d) (2 ^ k) w).toWord.a
          (wordToWitness (F.order d) (2 ^ k) w).toWord.b : ZMod (F.order d)) := by
      dsimp only [IPAWitness.toWord]
      rw [dotProductNat_cast, dotProductNat_ofFn]
      have hzip : w.a.zip w.b =
          List.ofFn fun i : Fin (2 ^ k) => (w.a.getD i.val 0, w.b.getD i.val 0) := by
        apply List.ext_getElem
        · simp [ha, hb]
        · intro i hi _; simp [ha, hb] at hi
          simp only [List.getElem_zip, List.getElem_ofFn, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (ha.symm ▸ hi), List.getElem?_eq_getElem (hb.symm ▸ hi),
            Option.getD_some]
      rw [hzip, List.map_ofFn, List.sum_ofFn]
      rfl
    have hv := congrArg ZMod.val hc
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  simp only [foldDecompWord, hxm, hxi, IPAWitness.toWord, wordToWitness, hmap _ w.a ha,
    hmap _ w.b hb, hdot, Nat.mod_eq_of_lt (ZMod.val_lt x.val)]

/-- Word-to-witness invariant for `ipaExtractStepWord`. -/
theorem ipaExtractStepWord_wordToWitness (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ) (xs : Fin 4 → ℕ)
    (hx : ∀ j : Fin 4, (xs j : ZMod (F.order d)) = (x j).val)
    (ws : Fin 4 → IPAWitnessWord)
    (hws : ∀ j : Fin 4, (ws j).a.length = 2 ^ k ∧ (ws j).b.length = 2 ^ k) :
    F.ipaExtractStepWord d (xs 0) (xs 1) (xs 2) (xs 3) (ws 0) (ws 1) (ws 2) (ws 3) =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (wordToWitness (F.order d) (2 ^ k) (ws 0)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 1)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 2)).toWord
        (wordToWitness (F.order d) (2 ^ k) (ws 3)).toWord := by
  have hxm (j : Fin 4) : xs j % F.order d = (x j).val.val := by
    have := congrArg ZMod.val (hx j)
    simpa [ZMod.val_natCast] using this
  have hxi (j : Fin 4) : invModNat (F.order d) (xs j) = invModNat (F.order d) (x j).val.val := by
    simp only [invModNat, hxm j, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hf (j : Fin 4) := F.foldDecompWord_wordToWitness d (x j) (xs j) (hx j) (ws j)
    (hws j).1 (hws j).2
  unfold ipaExtractStepWord ipaExtract3Word stepDiscrepancyWord
  simp only [hxm 0, hxm 1, hxm 2, hxm 3, hxi 0, hxi 1, hxi 2, hxi 3, hf 0, hf 1, hf 2, hf 3]
  have hxmv (j : Fin 4) : (x j).val.val % F.order d = (x j).val.val :=
    Nat.mod_eq_of_lt (ZMod.val_lt _)
  simp only [hxmv 0, hxmv 1, hxmv 2, hxmv 3]

end ScalarStepExtraction

end Cslib.Crypto.PrimeOrderGroupFamily
