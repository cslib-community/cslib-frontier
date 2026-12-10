/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.DigestReduction
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Evaluation
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.TaggedDomain
import CslibFrontier.Crypto.Primitives.PRF.PMAC0.InnerSwitch
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind

/-!
# The PMAC0 real word game

In the flat-word adaptation of [BonehShoup2023], v0.6, §6.11, Figure 6.9, the real
game agrees with the deterministic evaluator. The inner PRF sees only encoded
residues. The real digest consumes a fixed-width prefix from each accepted reply.

## Main definitions

* `Cslib.Crypto.PRF.pmac0RealWordGame`: the real flat-word experiment with three private keys.

## Main results

* `Cslib.Crypto.PRF.queriesSatisfy_pmac0MaskReduction_residue`: fixed-width residue queries.
* `Cslib.Crypto.PRF.eval_hashThenPRFWordRealGame_pmac0DigestReduction`: the three-key game law.
* `Cslib.Crypto.PRF.eval_pmac0RealWordGame_congr_inner`: the real game only evaluates residues.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability

/-- The inner challenger receives only fixed-width encodings of residues.
This holds for any message adversary and any replies from the inner challenger. -/
theorem queriesSatisfy_pmac0MaskReduction_residue {p ℓ width digestWidth : ℕ → ℕ}
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) (hfit : p n ≤ 2 ^ width n) :
    (hashThenPRFWordReduction (fun k => pmac0MaskKeyWidth (p k) k) digestWidth
      (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) (pmac0MaskWordHash p ℓ width)
      A n aux).QueriesSatisfy
        (fun q => q.2.length = width n ∧ BitString.binaryValue q.2 < p n) := by
  refine queriesSatisfy_hashThenPRFWordReduction _ _ _ _ A n aux
    (P := fun word => word.length = width n ∧ BitString.binaryValue word < p n)
    fun key word _ hword => ?_
  simp only [pmac0TaggedWordValid, Bool.and_eq_true, decide_eq_true_eq] at hword
  exact pmac0MaskWordHash_width_and_residue hfit (Nat.zero_lt_of_lt hword.1.2) key word

/-- The flat-word PMAC0 game samples independent fair-bit words for the mask, inner and
outer keys. The evaluator interprets the mask modulo `p n`, XORs the inner evaluations
of masked blocks and applies the keyed outer function. It caps replies at `outWidth n`
and gives the empty reply to malformed words. -/
@[expose] noncomputable def pmac0RealWordGame (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp Bool := do
  let maskKey ← BitString.sampleList (pmac0MaskKeyWidth (p n) n)
  let innerKey ← BitString.sampleList n
  let outerKey ← BitString.sampleList n
  (A n []).run fun q => pure (pmac0WordEval p ℓ width digestWidth outWidth inner outer
    ⟨n, maskKey, innerKey, outerKey, q.2⟩)

/-- Only the digest-width prefixes of inner replies on residues affect the real PMAC0 game.
At modulus zero there are no such residues, so every accepted word makes no inner calls. -/
theorem eval_pmac0RealWordGame_congr_inner {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {inner inner' : List Bool → List Bool → List Bool}
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (hfit : p n ≤ 2 ^ width n)
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n →
      (inner key query).take (digestWidth n) = (inner' key query).take (digestWidth n)) :
    ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n) =
      ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner' outer A n) := by
  simp only [pmac0RealWordGame, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun maskKey _ =>
    PMF.bind_congr_on_support _ _ _ fun innerKey hkey =>
      congrArg (PMF.bind _) (funext fun outerKey => ?_)
  refine congrArg (fun oracle => ProbComp.eval ((A n []).run oracle)) (funext fun req => ?_)
  dsimp only [pmac0WordEval]
  split_ifs with hvalid
  · apply congrArg pure
    refine congrArg (fun digest => (outer outerKey digest).take (outWidth n)) ?_
    unfold BitString.listXor
    apply List.map_congr_left
    intro bit hbit
    apply congrArg (List.foldl Bool.xor false)
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    rintro ⟨block, i⟩ hmem
    have hrow := List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hmem)
    simp only [pmac0MessageWordValid, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hvalid
    obtain ⟨hwidth, hresidue⟩ := pmac0MaskWordHash_width_and_residue (ℓ := ℓ) hfit
      (Nat.zero_lt_of_lt (hvalid.2 block hrow)) maskKey (UHF.xorHashTaggedWord (ℓ n) block i)
    have hprefix := hinner _ _ (BitString.length_of_mem_support_uniformList hkey)
      hwidth hresidue
    simpa only [List.getElem?_take_of_lt (List.mem_range.mp hbit)] using
      congrArg (fun word : List Bool => word[bit]?.getD false) hprefix
  · rfl

/-- The real inner experiment of the reduction implements the flat-word PMAC0 game
when the keyed inner function supplies at least the declared digest width on encoded
residues. The digest consumes only that prefix. -/
theorem eval_hashThenPRFWordRealGame_pmac0DigestReduction
    {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (inner outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (hfit : p n ≤ 2 ^ width n)
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → digestWidth n ≤ (inner key query).length) :
    ProbComp.eval (hashThenPRFWordRealGame (fun k => pmac0MaskKeyWidth (p k) k)
      (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) (pmac0MaskWordHash p ℓ width)
      inner (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) n) =
      ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n) := by
  simp only [hashThenPRFWordRealGame, pmac0RealWordGame, pmac0WordEval_eq_table,
    ProbComp.eval_bind, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun maskKey _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun innerKey hkey => ?_
  let table : BitString (ℓ n + width n) → BitString (digestWidth n) := fun q =>
    BitString.ofList (digestWidth n)
      (inner innerKey (pmac0MaskWordHash p ℓ width n maskKey (List.ofFn q)))
  have hrun := run_pmac0DigestReduction_randomFunctionOracle
    p ℓ width digestWidth outWidth outer A n [] table
  have htake := run_pmac0DigestReduction_take_reply p ℓ width digestWidth outWidth outer A n []
    (fun word => if pmac0TaggedWordValid (p n) (ℓ n) (width n) word then
      hashThenPRF (pmac0MaskWordHash p ℓ width n) inner (maskKey, innerKey) word else [])
  rw [← htake]
  refine (ProbOracleComp.QueriesSatisfy.eval_run_congr
    (queriesSatisfy_pmac0DigestReduction_tagged p ℓ width digestWidth outWidth outer A n [])
    (oracle' := fun q => pure (randomFunctionOracle (ℓ n + width n) table q.2))
    fun q ⟨hq, hlen⟩ => ?_).trans (by
      simpa only [ProbComp.eval_bind, BitString.eval_sampleList, table] using
        congrArg ProbComp.eval hrun)
  have hp : 0 < p n := by
    simp only [pmac0TaggedWordValid, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact Nat.zero_lt_of_lt hq.1.2
  obtain ⟨hmasked, hresidue⟩ :=
    pmac0MaskWordHash_width_and_residue (ℓ := ℓ) hfit hp maskKey q.2
  have hkeyLen := BitString.length_of_mem_support_uniformList hkey
  have hreply := hinner innerKey (pmac0MaskWordHash p ℓ width n maskKey q.2)
    hkeyLen hmasked hresidue
  simp only [hq, ite_true, hashThenPRF, ProbComp.eval_pure, randomFunctionOracle,
    ite_eq_left hlen, BitString.ofFn_ofList hlen, table, BitString.ofFn_ofList_eq_take,
    List.take_append_of_le_length hreply]

end Cslib.Crypto.PRF
