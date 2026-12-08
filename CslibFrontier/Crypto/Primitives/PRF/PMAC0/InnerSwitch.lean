/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.DigestReduction
public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.TaggedDomain
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr

/-!
# The PMAC0 ideal inner game

PMAC0 applies its inner function to the masked blocks and XORs the replies
([BonehShoup2023], v0.6, §6.11, Figure 6.9). In the flat-word adaptation, the
digest reduction sends canonical fixed-width tagged words. The lazy oracle
for those words agrees with a uniform table of the declared width on every
adversary trace.

## Main results

* `Cslib.Crypto.PRF.queriesSatisfy_pmac0DigestReduction_tagged`: canonical fixed-width requests.
* `Cslib.Crypto.PRF.eval_pmac0DigestReduction_idealRun`: the decision law with a uniform table.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib.Probability

/-- Every digest-reduction request is a canonical tag followed by a fixed-width residue. -/
theorem queriesSatisfy_pmac0DigestReduction_tagged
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
  refine UHF.queriesSatisfy_xorHashWordQueries (valid := valid) ?_
  rintro ⟨block, i⟩ hpair
  have hmem := List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hpair)
  have hidx := List.snd_lt_add_of_mem_zipIdx hpair
  rw [Nat.zero_add] at hidx
  have hi := hidx.trans_le (List.length_take_le _ _)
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
    (queriesSatisfy_pmac0DigestReduction_tagged p ℓ width digestWidth outWidth outer A n [])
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
