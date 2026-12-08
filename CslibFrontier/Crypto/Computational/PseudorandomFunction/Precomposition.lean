/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.BlockDomain
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.PrefixFree
public import CslibFrontier.Crypto.Primitives.PRF.PrefixFreeEncoding
public import CslibFrontier.Foundations.Data.BitString.Pad10Star
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Crypto.Computational.PseudorandomFunction.GuardedGame
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Pseudorandom functions under injective precomposition

An efficiently computable injection into the valid query domain of a secure word PRF preserves
pseudorandomness. The reduction forwards valid queries and rejects malformed requests. Its
ideal oracle rekeys the memo table, preserving the answers to repeated queries.

## Main results

* `Cslib.Crypto.PseudorandomFunctionOn.precompose_injective`: security over a general word domain.
* `Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_prefixFreeEncoding`:
  deterministic prefix-free encoding composition.
* `Cslib.Crypto.PseudorandomFunctionOn.toBitwise`: Theorem 6.10 ([BonehShoup2023], Version 0.6,
  §6.8, printed pp. 239–240) in the word model with bit blocks.

The key and output widths may differ from the block width. The security parameter is the key
length. Block sequences are represented by their concatenated bits, with a positive block width
and at most the prescribed number of blocks. The source's example padding adds a `true` bit and
enough `false` bits to reach the next block boundary.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM
open Cslib.Encoding (encProd)

private def reduction (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (outLen : ℕ → ℕ) (A : OracleDistinguisher) : OracleDistinguisher := fun n aux =>
  ProbOracleComp.simulate (precomposeWordOracleQuery (valid n) (encode n) (outLen n)) (A n aux)

private theorem queriesSatisfy_forward (valid : List Bool → Bool)
    (encode : List Bool → List Bool) (width : ℕ) (request : Unit × List Bool) :
    (precomposeWordOracleQuery valid encode width request).QueriesSatisfy
      (fun q => ∃ input, valid input = true ∧ encode input = q.2) := by
  unfold precomposeWordOracleQuery
  split
  next hvalid =>
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
      (ProbOracleComp.QueriesSatisfy.query ⟨request.2, hvalid, rfl⟩)
  next => exact OracleComp.QueriesSatisfy.pure []

private theorem real_reduction (valid targetValid : ℕ → List Bool → Bool)
    (encode : ℕ → List Bool → List Bool) (outLen : ℕ → ℕ) (F : List Bool → List Bool → List Bool)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hF : ∀ key query, targetValid key.length query = true →
      (F key query).length = outLen key.length)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGameOn valid (fun key q => F key (encode key.length q)) A n) =
      ProbComp.eval (prfRealGameOn targetValid F (reduction valid encode outLen A) n) := by
  simp only [prfRealGameOn, reduction, ProbOracleComp.run_simulate, ProbComp.eval_bind,
    BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key hkeyMem => ?_
  have hkey := BitString.length_of_mem_support_uniformList hkeyMem
  refine congrArg (fun oracle => ProbComp.eval ((A n []).run oracle)) (funext fun req => ?_)
  by_cases hq : valid n req.2 = true
  · have htarget := ht n req.2 hq
    have htarget' : targetValid key.length (encode n req.2) = true := by
      rwa [hkey]
    have hwidth := (hF key _ htarget').trans (congrArg outLen hkey)
    simp only [prfOracleOn, precomposeWordOracleQuery, hq, htarget, hkey, ite_true,
      ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, List.take_of_length_le hwidth.le]
  · simp only [prfOracleOn, precomposeWordOracleQuery, ite_eq_right hq, ProbOracleComp.run_pure]


private theorem isOraclePPT_reduction {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (reduction valid encode outLen A) := by
  unfold reduction
  simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact hA.interpret_wordGuard hvalid
    (IsOraclePPTOn.query_take () hencode (houtLen.comp (ComputableInPolyTime.fst encUnary encBits)))
    (fun _ _ => rfl)

private theorem precompose {Admissible : OracleDistinguisher → Prop}
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hpolyTime : ComputableInPolyTime (fun pair => F pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, targetValid key.length query = true →
      (F key query).length = outLen key.length)
    (hsecure : Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prfRealGameOn targetValid F adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn targetValid outLen adversary n))
      Admissible)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hi : ∀ n, Set.InjOn (encode n) {q | valid n q = true})
    (hB : ∀ A, IsOraclePPT encBool A → Admissible (reduction valid encode outLen A)) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) where
  polyTime := by realize_ppt
  length_eq key query hquery := hlen key _ (ht key.length query hquery)
  secure := by
    intro A hA
    refine negligible_of_le (hsecure _ (hB A hA)) fun n => ?_
    have hideal : ProbComp.eval (prfIdealGameOn valid outLen A n) =
        ProbComp.eval (prfIdealGameOn targetValid outLen (reduction valid encode outLen A) n) :=
      eval_prfIdealGameOn_injective_precomposition (hi n) (ht n) A
    simp only [real_reduction valid targetValid encode outLen F ht hlen A n, hideal, le_refl]

/-- An efficient injection from a recognized word domain to the valid query domain of a PRF
preserves pseudorandomness. The strict oracle-PPT simulation rejects invalid queries with empty
replies and gives repeated queries consistent answers. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.precompose_injective
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn targetValid outLen F)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hi : ∀ n, Set.InjOn (encode n) {query | valid n query = true}) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) :=
  precompose hF.polyTime hF.length_eq hF.secure hencode ht hi
    (fun _ => isOraclePPT_reduction hvalid hencode houtLen)

/-- Word-model composition lemma toward [BonehShoup2023], v0.6, §6.6, Theorem 6.8
(printed p. 235). The independent source check and registration of the cited result are tracked
in #5801.

Encode each valid message into a nonempty word in the target domain, representing a block
sequence by its concatenated bits. The reduction forwards only encodings of valid messages, so
its oracle queries are prefix-free. The real and ideal game laws are preserved exactly,
including repeated valid queries and empty replies to malformed queries. -/
theorem _root_.Cslib.Crypto.PrefixFreePseudorandomFunctionOn.precompose_prefixFreeEncoding
    {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn targetValid outLen F)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encProd encUnary encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (ht : ∀ n query, valid n query = true → targetValid n (encode n query) = true)
    (hprefix : ∀ n, IsPrefixFreeEncoding (fun q : {q // valid n q = true} => encode n q.val)) :
    PseudorandomFunctionOn valid outLen (fun key query => F key (encode key.length query)) := by
  refine precompose hF.polyTime hF.length_eq hF.secure hencode ht ?_ ?_
  · intro n x hx y hy heq
    have hxy : (⟨x, hx⟩ : {q // valid n q = true}) = ⟨y, hy⟩ :=
      (hprefix n).injective heq
    exact congrArg Subtype.val hxy
  · intro A hA
    refine ⟨isOraclePPT_reduction hvalid hencode houtLen hA, ?_⟩
    intro n oracle _ _ result hr x hx _ y hy _ hne hpre
    have hQueries := ProbOracleComp.queriesSatisfy_simulate
      (queriesSatisfy_forward (valid n) (encode n) (outLen n)) (A n [])
    obtain ⟨a, ha, rfl⟩ := mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hr hx
    obtain ⟨b, hb, rfl⟩ := mem_wordQueryRunDist_of_queriesSatisfy oracle hQueries hr hy
    exact hne ((hprefix n).isPrefixFree_range _ ⟨⟨a, ha⟩, rfl⟩ _ ⟨⟨b, hb⟩, rfl⟩ hpre)

/-- The collision reductions require positive width on every admitted word. -/
@[expose] def positiveBlockDomain (width : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (n : ℕ) (word : List Bool) : Bool :=
  decide (0 < width n) && valid n word

/-- Guard a polynomial-time word domain by positive block width. -/
theorem computableInPolyTime_positiveBlockDomain
    {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime (fun p : ℕ × List Bool => positiveBlockDomain width valid p.1 p.2)
      (encProd encUnary encBits) encBool := by
  realize_ppt [positiveBlockDomain]

/-- An accepted word has positive block width and lies in the original domain. -/
theorem positiveBlockDomain_spec {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {word : List Bool} (h : positiveBlockDomain width valid n word = true) :
    0 < width n ∧ valid n word = true :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

/-- Test whether the bit length fits the block limit. At width zero all words are rejected. -/
@[expose] def boundedBitWordValid (blockWidth maxBlocks : ℕ → ℕ) (n : ℕ)
    (word : List Bool) : Bool :=
  decide (0 < blockWidth n ∧ word.length ≤ blockWidth n * maxBlocks n)

private theorem boundedBlockWordValid_pad10star {blockWidth maxBlocks : ℕ → ℕ} {n : ℕ}
    {word : List Bool} (hword : boundedBitWordValid blockWidth maxBlocks n word = true) :
    boundedBlockWordValid blockWidth (fun n => maxBlocks n + 1) n
      (BitString.pad10star (blockWidth n) word) = true := by
  obtain ⟨hpos, hlen⟩ := of_decide_eq_true hword
  refine boundedBlockWordValid_spec.mpr ⟨BitString.dvd_length_pad10star hpos word, ?_⟩
  rw [BitString.length_pad10star hpos]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.div_le_of_le_mul hlen))

/-- Theorem 6.10 ([BonehShoup2023], v0.6, §6.8, printed pp. 239–240) for concatenated bit
blocks. With positive block width, a secure PRF on aligned words of up to `maxBlocks n + 1`
blocks yields a secure PRF on arbitrary bit words of length at most `blockWidth n * maxBlocks n`.
The block width and limit use unary inputs and outputs. At a parameter with zero block width
the derived game rejects all queries. The encoding uses the delimiter padding from the source. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOn.toBitwise {blockWidth maxBlocks outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn
      (boundedBlockWordValid blockWidth (fun n => maxBlocks n + 1)) outLen F)
    (hblock : ComputableInPolyTime blockWidth encUnary encUnary)
    (hblocks : ComputableInPolyTime maxBlocks encUnary encUnary) :
    PseudorandomFunctionOn (boundedBitWordValid blockWidth maxBlocks) outLen
      (fun key word => F key (BitString.pad10star (blockWidth key.length) word)) := by
  have hout : ComputableInPolyTime outLen encUnary encUnary := by
    refine prfOutLen_polyTime_of_query hF.polyTime (.const []) fun n => ?_
    simpa only [List.length_replicate] using
      hF.length_eq (List.replicate n false) [] (by simp [boundedBlockWordValid_spec])
  refine hF.precompose_injective ?_ ?_ hout
    (fun _ _ hword => boundedBlockWordValid_pad10star hword)
    (fun n => (BitString.pad10star_injective (blockWidth n)).injOn)
  · realize_ppt [boundedBitWordValid]
  · realize_ppt [BitString.pad10star]

end Cslib.Crypto.PRF
