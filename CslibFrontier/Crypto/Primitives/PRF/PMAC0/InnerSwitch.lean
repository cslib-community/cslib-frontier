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
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Bind

/-!
# The PMAC0 inner games on flat words

The flat-word digest in [BonehShoup2023], v0.6, §6.11, Figure 6.9 makes only
canonical tagged requests to the mask oracle. This property applies to
every adversary trace and every possible inner reply. The real game calls the
deterministic evaluator, and the lazy ideal inner game agrees with a uniform tagged table.

## Main definitions

* `Cslib.Crypto.PRF.pmac0RealWordGame`: the real flat-word experiment with three private keys.

## Main results

* `Cslib.Crypto.PRF.queriesSatisfy_pmac0DigestReduction_tagged`: canonical inner requests.
* `Cslib.Crypto.PRF.queriesSatisfy_pmac0MaskReduction_residue`: fixed-width residue queries.
* `Cslib.Crypto.PRF.eval_hashThenPRFWordRealGame_pmac0DigestReduction`: the three-key game law.
* `Cslib.Crypto.PRF.eval_pmac0RealWordGame_congr_inner`: the real game only evaluates residues.
* `Cslib.Crypto.PRF.eval_pmac0DigestReduction_idealRun`: the decision law with a uniform table.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability
open scoped ENNReal

private theorem queriesSatisfy_pmac0DigestReduction_taggedWidth
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).QueriesSatisfy
      (fun q => pmac0TaggedWordValid (p n) (ℓ n) (width n) q.2 = true ∧
        q.2.length = ℓ n + width n) := by
  let valid (q : List Bool) :=
    pmac0TaggedWordValid (p n) (ℓ n) (width n) q = true ∧ q.length = ℓ n + width n
  refine queriesSatisfy_pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux
    (valid := valid) fun word hword => ?_
  unfold pmac0DigestQueries
  refine UHF.queriesSatisfy_xorHashWordQueries (valid := valid) fun block hmem i hi => ?_
  have hwidth := BitString.length_of_mem_listRows hmem
  refine ⟨?_, (UHF.length_xorHashTaggedWord hi.le block).trans (congrArg (ℓ n + ·) hwidth)⟩
  simp only [pmac0MessageWordValid, Bool.and_eq_true] at hword
  have hres := of_decide_eq_true (List.all_eq_true.mp hword.2 block hmem)
  have hblock : BitString.binaryWord (width n) (BitString.binaryValue block) = block := by
    simpa only [hwidth] using BitString.binaryWord_binaryValue block
  let _ : NeZero (p n) := ⟨(Nat.zero_lt_of_lt hres).ne'⟩
  exact pmac0TaggedWordValid_iff.mpr
    ⟨(BitString.binaryValue block : ZMod (p n)), ⟨i, hi⟩, by
      rw [ZMod.val_natCast_of_lt hres, hblock]⟩

/-- All inner calls of the flat-word reduction are canonical tagged residue words. -/
theorem queriesSatisfy_pmac0DigestReduction_tagged
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).QueriesSatisfy
      (fun q => pmac0TaggedWordValid (p n) (ℓ n) (width n) q.2 = true) :=
  (queriesSatisfy_pmac0DigestReduction_taggedWidth p ℓ width digestWidth outWidth outer A n aux)
    |>.mono fun _ h => h.1

private theorem pmac0MaskWordHash_width_and_residue {p ℓ width : ℕ → ℕ} {n : ℕ}
    (hfit : p n ≤ 2 ^ width n) (hp : 0 < p n) (key word : List Bool) :
    (pmac0MaskWordHash p ℓ width n key word).length = width n ∧
      BitString.binaryValue (pmac0MaskWordHash p ℓ width n key word) < p n := by
  refine ⟨length_pmac0MaskedWord _ hp hfit, ?_⟩
  simp only [pmac0MaskWordHash, pmac0MaskedWord, BitString.binaryValue_binaryWord]
  exact Nat.mod_lt _ hp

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
    fun key word hword => ?_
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

/-- Only the inner evaluator's values on encoded residues affect the real PMAC0 game.
At modulus zero there are no such residues, so every accepted word makes no inner calls. -/
theorem eval_pmac0RealWordGame_congr_inner {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {inner inner' : List Bool → List Bool → List Bool}
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (hfit : p n ≤ 2 ^ width n)
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → inner key query = inner' key query) :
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
    refine congrArg (fun replies =>
      (outer outerKey (BitString.listXor (digestWidth n) replies)).take (outWidth n)) ?_
    apply List.map_congr_left
    rintro ⟨block, i⟩ hmem
    have hrow := List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hmem)
    simp only [pmac0MessageWordValid, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hvalid
    obtain ⟨hwidth, hresidue⟩ := pmac0MaskWordHash_width_and_residue (ℓ := ℓ) hfit
      (Nat.zero_lt_of_lt (hvalid.2 block hrow)) maskKey (UHF.xorHashTaggedWord (ℓ n) block i)
    exact hinner _ _ (BitString.length_of_mem_support_uniformList hkey) hwidth hresidue
  · rfl

/-- The real inner experiment of the reduction implements the flat-word PMAC0 game
when the keyed inner function returns the declared width on encoded residues. -/
theorem eval_hashThenPRFWordRealGame_pmac0DigestReduction
    {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (inner outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (hfit : p n ≤ 2 ^ width n)
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → (inner key query).length = digestWidth n) :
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
  refine (ProbOracleComp.QueriesSatisfy.eval_run_congr
    (queriesSatisfy_pmac0DigestReduction_taggedWidth p ℓ width digestWidth outWidth outer A n [])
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
    ite_eq_left hlen, BitString.ofFn_ofList hlen, table, BitString.ofFn_ofList hreply]

/-- The lazy canonical-tag oracle can be replaced by a uniform table on all tagged words
of the scheduled width. Every request that the reduction can make satisfies both guards. -/
theorem eval_pmac0DigestReduction_idealRun
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) :
    let B := pmac0DigestReduction p ℓ width digestWidth outWidth outer A
    (ProbComp.eval (hashThenPRFWordIdealRun digestWidth
      (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) B (n, []))).map Prod.fst =
      ProbComp.eval (prfIdealGame (fun k => ℓ k + width k) digestWidth B n) := by
  intro B
  rw [← eval_prfIdealGameOn_length_eq]
  simp only [hashThenPRFWordIdealRun, prfIdealGameOn, ProbOracleComp.runState, ProbComp.eval_map]
  apply congrArg (fun run : StateT (List (List Bool × List Bool)) ProbComp Bool =>
    (ProbComp.eval (run.run [])).map Prod.fst)
  refine OracleComp.QueriesSatisfy.interpret_congr
    (queriesSatisfy_pmac0DigestReduction_taggedWidth p ℓ width digestWidth outWidth outer A n [])
    fun q hq => ?_
  cases q with
  | inl _ => rfl
  | inr request =>
    obtain ⟨hvalid, hlen⟩ := hq
    change pmac0TaggedWordValid (p n) (ℓ n) (width n) request.2 = true at hvalid
    change request.2.length = ℓ n + width n at hlen
    simp only [cachedRandomFunctionOracle]
    funext cache
    simp [cachedSamplerOracle, hvalid, hlen]

end Cslib.Crypto.PRF
