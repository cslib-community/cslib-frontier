/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.CMAC.Cascade
import CslibFrontier.Crypto.Computational.CMAC.SingleMaskConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.List.Last

/-!
# Tests for randomized prefix-free encodings

Checks the book's corollaries through the library theorems, pins `cmacRpf` to the two output lines
of Boneh–Shoup §6.10 on concrete inputs, and gives a counterexample for each hypothesis the library
adds: non-empty messages for the one-key encoding, `0 < n` and `1 ≤ ℓ` for CMAC, and two
independent CMAC keys.
-/

set_option linter.privateModule false

namespace Cslib.Tests.RandPrefixFreeEncoding

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- The cascade key and reply width can be one bit smaller than the input block width.
The real game still samples two masks of the input block width. -/
example {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver (fun n => n + 1) id F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
        (fun i => BitString.sampleList ((i + 1) + (i + 1)))
        (boundedBitWordValid (fun i => i + 1) (fun _ => 2)) (fun i => cmacRpfWord (i + 1))
        (cascadeFamily (fun i => i + 1) F) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (boundedBitWordValid (fun i => i + 1) (fun _ => 2)) id A n))
      (IsOraclePPT (Operation := Unit) encBool) :=
  PseudorandomFunctionOver.cascade_cmacRpfWord_indistinguishable hF
    (ComputableInPolyTime.id'.unary_add' (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 2)
    (negligible_inv_two_pow_comp_of_le fun n => Nat.le_succ n)
/-! ### Concrete values -/

/-- With masks `01` and `10`, a full block uses the first mask and an empty message uses the
second mask after padding. A partial final block is padded while the earlier block is kept. -/
example : cmacRpfWord 2 [false, true, true, false] [true, false] = [true, true] ∧
    cmacRpfWord 2 [false, true, true, false] [] = [false, false] ∧
    cmacRpfWord 2 [false, true, true, false] [true, false, true] = [true, false, false, true] :=
  ⟨rfl, rfl, rfl⟩

/-- `+` on `BitString 2` is bitwise XOR: `01 + 11 = 10`. -/
example : (![false, true] + ![true, true] : BitString 2) = ![true, false] := by decide

/-- The book's first output line on `n = 2`: `|m| = 2` is a positive multiple of `n`, so `m` is one
block and `k₁` is added to it. (`List.modifyLast` does not reduce by `decide`, so the unkeyed part
is computed by `decide` and the last block by `List.modifyLast_concat`.) -/
example (k₁ k₂ : BitString 2) : cmacRpf 2 (k₁, k₂) [true, false] = [![true, false] + k₁] := by
  rw [cmacRpf, show cmacCore 2 [true, false] = (true, [] ++ [![true, false]]) by decide,
    List.modifyLast_concat]
  rfl

/-- The book's second output line on `n = 2`: `|m| = 3`, so `u = 1`, the blocks are `a₁ = 10` and
`a₂ = 1`, and the last block is `(a₂ ‖ 1 ‖ 0^(n-u-1)) ⊕ k₂ = 11 ⊕ k₂`. -/
example (k₁ k₂ : BitString 2) :
    cmacRpf 2 (k₁, k₂) [true, false, true] = [![true, false], ![true, true] + k₂] := by
  rw [cmacRpf, show cmacCore 2 [true, false, true] = (false, [![true, false]] ++ [![true, true]])
    by decide, List.modifyLast_concat]
  rfl

/-! ### Counterexamples for the added hypotheses -/

/-- On all lists, including `[]`, the one-key encoding is not `ε`-prefix-free for any `ε < 1`:
`[]` is a prefix of the encoding of `[0]` for every key. -/
example (X : Type*) [Fintype X] [Nonempty X] [AddGroup X] {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsRandPrefixFreeEncoding (PMF.uniformOfFintype X)
      (fun k (m : List X) => m.modifyLast (· + k)) ε := by
  intro h
  have hprob := h.prob_le (m₀ := []) (m₁ := [0]) (by simp)
  have hall : {k : X | PrefixCompatible (([] : List X).modifyLast (· + k))
      ([0].modifyLast (· + k))} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Or.inl (List.nil_prefix)
  rw [hall, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (by simp)] at hprob
  exact hprob.not_gt hε

/-- With `n = 0`, CMAC's encoding of `[]` is empty, so it is not randomized prefix-free. -/
example {ε : ℝ≥0∞} :
    ¬ IsRandPrefixFreeEncoding (PMF.uniformOfFintype (BitString 0 × BitString 0)) (cmacRpf 0) ε :=
  fun h => h.ne_nil (0, 0) [] (by decide)

/-- With `ℓ = 0`, the empty message has at most `n * 0` bits but one block. -/
example : ([] : List Bool).length ≤ 2 * 0 ∧ ¬ (cmacRpf 2 (0, 0) []).length ≤ 0 := by
  rw [cmacRpf, List.length_modifyLast]
  decide

/-- With one key `k₁ = k₂ = k`, the empty message and `1 ‖ 0^(n-1)` have the same encoding for
every `k` (`10` under XOR with `k` on 2-bit blocks). -/
private theorem cmacRpf_nil_eq_single_key {n : ℕ} (hn : 0 < n) (k : BitString n) :
    cmacRpf n (k, k) [] = cmacRpf n (k, k) (true :: List.replicate (n - 1) false) := by
  have hpad : BitString.pad10star n [] = true :: List.replicate (n - 1) false :=
    BitString.pad10star_of_dvd hn (dvd_zero n)
  have hlen : (true :: List.replicate (n - 1) false).length = n := by simp; omega
  simp [cmacRpf, cmacCore, hpad, hlen, hn]

/-- Hence CMAC with a single key is not `ε`-prefix-free for any `ε < 1`. -/
example {n : ℕ} (hn : 0 < n) {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsRandPrefixFreeEncoding (PMF.uniformOfFintype (BitString n))
      (fun k m => cmacRpf n (k, k) m) ε := by
  intro h
  have hprob := h.prob_le (m₀ := []) (m₁ := true :: List.replicate (n - 1) false) (by simp)
  have hall : {k : BitString n | PrefixCompatible (cmacRpf n (k, k) [])
      (cmacRpf n (k, k) (true :: List.replicate (n - 1) false))} = Set.univ :=
    Set.eq_univ_of_forall fun k => Or.inl (by rw [cmacRpf_nil_eq_single_key hn])
  rw [hall, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (by simp)] at hprob
  exact hprob.not_gt hε

private def queryRepeatedEncoding : OracleDistinguisher := fun _ _ => do
  let first ← ProbOracleComp.query ((), [true])
  let malformed ← ProbOracleComp.query ((), [])
  let second ← ProbOracleComp.query ((), [true])
  return (first == [true, false]) && (first == second) && malformed.isEmpty

/-- The real game reuses both sampled keys for a repeated valid query and gives the empty reply
to a malformed query. The valid response reveals the two sampled bits in order. -/
example :
    ProbComp.eval (randomizedPrecompositionRealGame BitString.sampleList
      (fun _ word => word == [true]) (fun _ key _ => key) (· ++ ·) queryRepeatedEncoding 1) =
      (BitString.uniformList 1).bind (fun k =>
        (BitString.uniformList 1).map (fun key => k ++ key == [true, false])) := by
  simp [randomizedPrecompositionRealGame, queryRepeatedEncoding, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, PMF.map, Function.comp_def]

/-! ### External-`module` transparency for `cmacSingleMaskCollisionAdv` -/

/-- Through a plain `import`, an external `module` can unfold `cmacSingleMaskCollisionAdv`
definitionally and inspect its two queries `[]` and `true :: List.replicate (n - 1) false`. -/
example (n : ℕ) (aux : List Bool) :
    cmacSingleMaskCollisionAdv n aux = (do
      let t₀ ← List.take n <$> ProbOracleComp.query ((), [])
      let t₁ ← List.take n <$> ProbOracleComp.query ((), true :: List.replicate (n - 1) false)
      return t₀ == t₁) :=
  rfl

/-- Through a plain `import`, an external `module` recovers the real (`1`) and ideal (`2 ^ (-n)`)
acceptance probabilities of `cmacSingleMaskCollisionAdv`, both in the positive regime (`n = 2`)
and at the `n = 0` boundary. -/
example :
    ProbComp.eval (randomizedPrecompositionRealGame BitString.sampleList
      (boundedBitWordValid id (fun _ => 1)) cmacSingleMaskWord
      (cbcMacFamily fun _ m => m) cmacSingleMaskCollisionAdv 2) true = 1 ∧
    ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 1)) id
      cmacSingleMaskCollisionAdv 2) true = ((2 : ℝ≥0∞) ^ 2)⁻¹ ∧
    ProbComp.eval (randomizedPrecompositionRealGame BitString.sampleList
      (boundedBitWordValid id (fun _ => 1)) cmacSingleMaskWord
      (cbcMacFamily fun _ m => m) cmacSingleMaskCollisionAdv 0) true = 1 ∧
    ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 1)) id
      cmacSingleMaskCollisionAdv 0) true = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [eval_cmacSingleMaskRealGame_collisionAdv (fun _ => 1) le_rfl]
  · exact eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true (fun _ => 1) le_rfl
  · simp [eval_cmacSingleMaskRealGame_collisionAdv (fun _ => 1) le_rfl]
  · simp [eval_prfIdealGameOn_cmacSingleMaskCollisionAdv_true (fun _ => 1) le_rfl]

end Cslib.Tests.RandPrefixFreeEncoding
