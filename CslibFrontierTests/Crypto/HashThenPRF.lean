/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Computational.PseudorandomFunction.Encrypted
import CslibFrontier.Crypto.Computational.PseudorandomFunction.EncryptedCBC
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.HashFamily.Polynomial
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for `PRF(UHF)` composition

Checks the finite and word PRF composition APIs as a `module` client:
- instantiating `PRF.advantage_hashThenPRF_le` with `coeffPolyHash`;
- equation `(6.17)` (§6.5, p. 231) on `hashThenPRF`;
- `UHF.multiQueryExperiment` on constant hashes, repeated lists, two-query lists, and
  `collisionDistinguisher`;
- tightness/necessity on constant hashes, counterexample when `m₀ = m₁` (`Z = Bool`), comparison
  with `(Q ^ 2 / 2 : ℕ) * ε`, and the query-bound hypothesis probe;
- the word reduction forwards valid queries and gives an empty reply to malformed queries;
- the real composition keeps both keys fixed across repeated queries and rejects bad words;
- the ideal collector stores a repeated valid query once and skips a rejected query of the same
  length;
- the ideal games have zero advantage when only one word is valid;
- encrypted CBC uses independent keys, accepts the empty word, and rejects an over-cap word;
- extendability preserves collisions after a common extension and can fail for a real collision;
- the generic encrypted-PRF theorem applies to CBC with n-bit blocks, including level zero.
-/

namespace Cslib.Crypto.PRF.Tests

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

private def readFirstReply (msg : List Bool) : OracleDistinguisher := fun _ _ =>
  (fun reply => reply.headD false) <$> ProbOracleComp.query ((), msg)

private def oneBitHash (_ : ℕ) (_ msg : List Bool) : List Bool :=
  [msg.headD false, false]

private def oneBitReply (_ query : List Bool) : List Bool :=
  if query[1]? = some false then query.take 1 else [true, true]

example : (oneBitReply [false] [false, true]).length = 2 := rfl

/-- The reply cap is one bit on the hash image. A two-bit input outside that image can
receive a longer reply. The reduction accepts one-bit messages and rejects other lengths. -/
example (msg : List Bool) :
    ProbComp.eval (prfRealGame (fun _ => 2) oneBitReply
      (hashThenPRFWordReduction (fun _ => 2) (fun _ => 1)
        (fun _ word => word.length == 1) oneBitHash (readFirstReply msg)) 1) =
      PMF.pure (msg.length == 1 && msg.headD false) := by
  rw [eval_prfRealGame_hashThenPRFWordReduction (keyLen := fun _ => 2)
    (inLen := fun _ => 2) (outLen := fun _ => 1)
    (fun _ word => word.length == 1) oneBitHash oneBitReply
    1 (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => by simp [oneBitReply, oneBitHash])
    (readFirstReply msg)]
  simp only [hashThenPRFWordRealGame, readFirstReply, ProbOracleComp.run_map,
    ProbOracleComp.run_query,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, hashThenPRF]
  by_cases h : msg.length = 1
  · simp [oneBitReply, oneBitHash, h]
  · simp [beq_eq_false_iff_ne.mpr h]

example :
    (hashThenPRFWordReduction (fun _ => 2) (fun _ => 1) (fun _ _ => true)
      (fun _ key _ => key) (readFirstReply [true]) 1 []).QueriesSatisfy
        (fun q => q.2.length = 2) :=
  queriesSatisfy_hashThenPRFWordReduction _ _ _ _ _ _ _
    (P := fun word => word.length = 2) (fun _ _ hkey _ => hkey)

private def checkRepeatedReply : OracleDistinguisher := fun _ _ => do
  let first ← ProbOracleComp.query ((), [true])
  let malformed ← ProbOracleComp.query ((), [])
  let second ← ProbOracleComp.query ((), [true])
  return (first == second) && malformed.isEmpty

example :
    ProbComp.eval (hashThenPRFWordRealGame (fun _ => 2) (fun _ word => word == [true])
      (fun _ key _ => [key.headD false]) (fun key digest => [key.headD false ^^ digest.headD false])
      checkRepeatedReply 1) = PMF.pure true := by
  have h : (BitString.uniformList 1).map (fun _ => true) = PMF.pure true := PMF.map_const _ _
  simp [hashThenPRFWordRealGame, checkRepeatedReply, hashThenPRF, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, h]

private def repeatedWordQueries : OracleDistinguisher := fun _ _ => do
  let _ ← ProbOracleComp.query ((), [true])
  let _ ← ProbOracleComp.query ((), [false])
  let _ ← ProbOracleComp.query ((), [true])
  return true

example :
    ProbComp.eval (hashThenPRFWordIdealQueries (fun _ => 0)
      (fun _ word => word == [true]) repeatedWordQueries (1, [])) = PMF.pure [[true]] := by
  simp only [hashThenPRFWordIdealQueries, hashThenPRFWordIdealRun, repeatedWordQueries,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_pure]
  simp [StateT.run, cachedRandomFunctionOracle, cachedSamplerOracle, memoize, ProbComp.eval_map]

example (A : OracleDistinguisher) :
    let valid := fun (_ : ℕ) (word : List Bool) => word == [true]
    let H := fun (_ : ℕ) (_ _ : List Bool) => [false]
    Game.advantage (ProbComp.eval (prfIdealGame (fun _ => 1) (fun _ => 1)
      (hashThenPRFWordReduction (fun _ => 2) (fun _ => 1) valid H A) 1))
      ((ProbComp.eval (hashThenPRFWordIdealRun (fun _ => 1) valid A (1, []))).map Prod.fst) =
      0 := by
  intro valid H
  have hbound := advantage_prfIdealGame_hashThenPRFWordReduction_le
    (keyLen := fun _ => 2) (inLen := fun _ => 1) (outLen := fun _ => 1)
    valid H 1 (fun _ _ _ _ => rfl) A
  have hnoCollision (ms : List (List Bool)) (k : BitString 2) :
      ¬ ∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ valid 1 m = true ∧ valid 1 m' = true ∧
        BitString.ofList 1 (H 1 (List.ofFn k) m) = BitString.ofList 1 (H 1 (List.ofFn k) m') := by
    rintro ⟨m, _, m', _, hne, hm, hm', _⟩
    exact hne ((beq_iff_eq.mp hm).trans (beq_iff_eq.mp hm').symm)
  simp only [UHF.multiQueryGame, hashThenPRFWordHash, ProbComp.eval_pure,
    Game.withSetup_pure, ProbComp.eval_bind,
    hnoCollision, decide_false, PMF.bind_const, PMF.pure_apply_of_ne _ _ Bool.false_ne_true.symm]
    at hbound
  exact le_antisymm (by exact_mod_cast hbound) bot_le

/-! ### Instantiation with `coeffPolyHash` and equation (6.17) (§6.5, p. 231) -/

example {K₂ F Z : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype K₂] [Nonempty K₂]
    [Fintype Z] [Nonempty Z] [DecidableEq Z] (n : ℕ) (f : K₂ → F → Z)
    {A : Adversary (Fin n → F) Z} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (advantage (hashThenPRF (fun k (x : Fin n → F) => coeffPolyHash k x) f) A : ℝ≥0∞) ≤
      advantage f (hashReduction (fun k (x : Fin n → F) => coeffPolyHash k x) A) +
        (Q.choose 2 : ℕ) * ((↑(n - 1) : ℝ≥0∞) / Fintype.card F) :=
  advantage_hashThenPRF_le (isUniversalHash_coeffPolyHash n) f hQ

example {K₁ K₂ M Y Z : Type} (H : K₁ → M → Y) (F : K₂ → Y → Z) (k : K₁ × K₂) (m : M) :
    hashThenPRF H F k m = F k.2 (H k.1 m) := rfl

/-! ### Multi-query UHF game checks -/

/-- A constant hash wins Attack Game 7.2 on any two distinct messages. -/
private theorem eval_multiQueryExperiment_const_pair {K₁ M Y : Type} [Fintype K₁] [Nonempty K₁]
    [DecidableEq M] [DecidableEq Y] (y₀ : Y) {m₀ m₁ : M} (hm : m₀ ≠ m₁) :
    ProbComp.eval (UHF.multiQueryExperiment (fun (_ : K₁) (_ : M) => y₀) (pure [m₀, m₁])) true =
      1 := by
  have hcol : decide (∃ m ∈ [m₀, m₁], ∃ m' ∈ [m₀, m₁], m ≠ m' ∧ True) = true :=
    decide_eq_true ⟨m₀, by simp, m₁, by simp, hm, trivial⟩
  simp only [UHF.multiQueryExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind, hcol, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

example {K₁ M Y : Type} [Fintype K₁] [Nonempty K₁] [DecidableEq M] [DecidableEq Y]
    (H : K₁ → M → Y) (m : M) :
    ProbComp.eval (UHF.multiQueryExperiment H (pure [m, m])) true = 0 := by
  have hno : ∀ k : K₁,
      decide (∃ x ∈ [m, m], ∃ x' ∈ [m, m], x ≠ x' ∧ H k x = H k x') = false := fun k => by
    apply decide_eq_false
    rintro ⟨x, hx, x', hx', hne, -⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> exact hne rfl
  simp only [UHF.multiQueryExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind, hno, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
    ↓reduceIte]

example {K₁ M Y : Type} [Fintype K₁] [Nonempty K₁] [DecidableEq M] [DecidableEq Y]
    {H : K₁ → M → Y} {ε : ℝ≥0∞} (hH : IsUniversalHash (PMF.uniformOfFintype K₁) H ε)
    (m₀ m₁ : M) :
    ProbComp.eval (UHF.multiQueryExperiment H (pure [m₀, m₁])) true ≤ ε := by
  have hle := UHF.eval_multiQueryExperiment_le (B := pure [m₀, m₁]) (Q := 2) hH fun ms hms => by
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hms
    subst hms
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, le_refl]
  simpa only [Nat.choose_self, Nat.cast_one, one_mul] using hle

example {M Z : Type} [DecidableEq Z] (m₀ m₁ : M) :
    (collisionDistinguisher (Z := Z) m₀ m₁).IsQueryBounded 2 :=
  isQueryBounded_collisionDistinguisher m₀ m₁

/-! ### Necessity, failure probe when `m₀ = m₁`, book comparison, and query-bound probe -/

example {K₁ K₂ M Y Z : Type} [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂] [Fintype M]
    [DecidableEq M] [Fintype Z] [Nonempty Z] [DecidableEq Z] (y₀ : Y) (F : K₂ → Y → Z)
    {m₀ m₁ : M} (hm : m₀ ≠ m₁) :
    (1 : ℝ≥0∞) ≤
      advantage (hashThenPRF (fun (_ : K₁) (_ : M) => y₀) F) (collisionDistinguisher m₀ m₁) +
        (Fintype.card Z : ℝ≥0∞)⁻¹ := by
  have h := toOuterMeasure_collision_le_advantage_collisionDistinguisher
    (fun (_ : K₁) (_ : M) => y₀) F hm
  have huniv : (PMF.uniformOfFintype K₁).toOuterMeasure {k | y₀ = y₀} = 1 := by
    simp only [PMF.toOuterMeasure_apply, Set.mem_ofPred_eq, Set.indicator_of_mem,
      PMF.uniformOfFintype_apply, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  exact huniv ▸ h

private theorem advantage_collisionDistinguisher_self {K₁ K₂ M Y Z : Type} [Fintype K₁]
    [Nonempty K₁] [Fintype K₂] [Nonempty K₂] [Fintype M] [DecidableEq M] [Fintype Z]
    [Nonempty Z] [DecidableEq Z] (H : K₁ → M → Y) (F : K₂ → Y → Z) (m₀ : M) :
    advantage (hashThenPRF H F) (collisionDistinguisher m₀ m₀) = 0 := by
  have hreal :
      ProbComp.eval (realExperiment (hashThenPRF H F) (collisionDistinguisher m₀ m₀)) =
        PMF.pure true := by
    rw [eval_realExperiment_collisionDistinguisher]
    simp only [decide_true, PMF.bind_const]
  have hideal :
      ProbComp.eval (idealExperiment (collisionDistinguisher (Z := Z) m₀ m₀)) = PMF.pure true := by
    rw [eval_idealExperiment_collisionDistinguisher]
    simp only [decide_true, PMF.bind_const]
  rw [advantage, hreal, hideal, Game.advantage_self]

example :
    ¬ ((1 : ℝ≥0∞) ≤
      (advantage (hashThenPRF (fun (_ : Unit) (_ : Unit) => ()) (fun (_ : Unit) (_ : Unit) => true))
        (collisionDistinguisher () ()) : ℝ≥0∞) + (Fintype.card Bool : ℝ≥0∞)⁻¹) := by
  rw [advantage_collisionDistinguisher_self]
  norm_num

example {K₁ K₂ M Y Z : Type} [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂] [Fintype M]
    [DecidableEq M] [Fintype Y] [DecidableEq Y] [Fintype Z] [Nonempty Z]
    {H : K₁ → M → Y} {ε : ℝ≥0∞} (hH : IsUniversalHash (PMF.uniformOfFintype K₁) H ε)
    (F : K₂ → Y → Z) {A : Adversary M Z} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (advantage (hashThenPRF H F) A : ℝ≥0∞) ≤
      advantage F (hashReduction H A) + ((Q ^ 2 / 2 : ℕ) : ℝ≥0∞) * ε := by
  refine (advantage_hashThenPRF_le hH F hQ).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) bot_le)
  rw [Nat.choose_two_right, sq]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left Q (Nat.sub_le Q 1))

example : Nat.choose 2 2 < 2 ^ 2 / 2 := by decide

example {K₁ M Y : Type} [Fintype K₁] [Nonempty K₁] [DecidableEq M] [DecidableEq Y]
    (y₀ : Y) {m₀ m₁ : M} (hm : m₀ ≠ m₁) :
    ¬ ([m₀, m₁].length ≤ 1) ∧
      ProbComp.eval (UHF.multiQueryExperiment (fun (_ : K₁) (_ : M) => y₀) (pure [m₀, m₁])) true =
        1 :=
  ⟨by simp, eval_multiQueryExperiment_const_pair y₀ hm⟩

/-- Concrete law agreement between `hashThenPRFWordReduction` and finite `hashReduction`. -/
example (T : BitString 1 → BitString 1) (msg : List Bool) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle
          (fun req : Unit × List Bool => PMF.pure (randomFunctionOracle 1 T req.2)))
        (hashThenPRFWordReduction (fun _ => 2) (fun _ => 1)
          (fun _ word => word.length == 1) (fun _ _ word => word) (readFirstReply msg) 1 []) =
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun y => PMF.pure (T y))
        (hashReduction (hashThenPRFWordHash (fun _ => 2) (fun _ => 1) (fun _ _ word => word) 1 1)
          (ProbOracleComp.simulate (fun req : Unit × List Bool =>
            if req.2.length == 1 then List.ofFn <$> ProbOracleComp.query req.2 else pure [])
            (readFirstReply msg 1 []))) :=
  interpret_hashThenPRFWordReduction_eq_hashReduction (keyLen := fun _ => 2)
    (inLen := fun _ => 1) (outLen := fun _ => 1) (valid := fun _ word => word.length == 1)
    (H := fun _ _ word => word) 1 (fun _ _ _ hv => beq_iff_eq.mp hv) T (readFirstReply msg)

private def ecbcKeyCheck : OracleDistinguisher := fun _ _ => do
  let empty ← ProbOracleComp.query ((), [])
  let block ← ProbOracleComp.query ((), [true])
  let overCap ← ProbOracleComp.query ((), [true, true])
  return (empty == [true]) && (block == [false]) && overCap.isEmpty

/-- With the toy evaluator `F(k, x) = k XOR x`, the empty reply is the outer key, and the reply
to `[true]` is the XOR of both keys and `[true]`. The observed pair has probability `1/4` with
independent one-bit keys and would be impossible with a reused key. -/
example :
    ProbComp.eval (hashThenPRFWordRealGame id (boundedBlockWordValid id (fun _ => 1))
      (fun _ => cbcMacFamily (List.zipWith xor)) (List.zipWith xor) ecbcKeyCheck 1) true =
      1 / 4 := by
  simp only [hashThenPRFWordRealGame, ecbcKeyCheck, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
    ProbComp.eval_pure, id_eq, BitString.eval_sampleList, BitString.uniformList_succ,
    BitString.uniformList_zero, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def]
  norm_num [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype,
    Fintype.sum_bool, hashThenPRF, boundedBlockWordValid, id_eq, cbcMacFamily, cbcMacWord,
    BitString.listRows, BitString.listRow, BitString.ofFn_ofList_eq_take, ← ENNReal.mul_inv]

/-- A constant digest preserves a collision, even when the valid inputs differ. -/
example : IsBlockExtendableOn (fun _ => 1) (boundedBlockWordValid (fun _ => 1) (fun _ => 1))
    (fun _ _ => [false]) := by
  intro key left right block hl hr hb he
  rfl

private def firstBitAfterExtension (_ : List Bool) (word : List Bool) : List Bool :=
  [decide (1 < word.length) && word.headD false]

/-- The two different one-block inputs collide, but appending the same block separates them. -/
example : ¬ IsBlockExtendableOn (fun _ => 1) (boundedBlockWordValid (fun _ => 1) (fun _ => 1))
    firstBitAfterExtension := by
  intro h
  unfold IsBlockExtendableOn at h
  have he := h (key := []) (left := [false]) (right := [true]) (block := [false])
    (by decide) (by decide) (by decide) (by decide)
  exact (by decide :
    firstBitAfterExtension [] [false, false] ≠ firstBitAfterExtension [] [true, false]) he

/-- The inner CBC hypothesis needs security only on nonempty queries, even though the composition
accepts the empty message. The block width is the identity schedule. -/
example {F : List Bool → List Bool → List Bool} (hF : PseudorandomFunction F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (hashThenPRFWordRealGame id
        (boundedBlockWordValid id (fun _ => 1)) (fun _ => cbcMacFamily F) F A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun id
        (boundedBlockWordValid id (fun _ => 1)) A (n, []))).map Prod.fst)
      (IsOraclePPT encBool) := by
  have hExtend :
      IsBlockExtendableOn id (boundedBlockWordValid id (fun _ => 1)) (cbcMacFamily F) := by
    intro key left right block hl hr hb hEq
    rcases Nat.eq_zero_or_pos key.length with hn | hn
    · have hbEmpty : block = [] := List.length_eq_zero_iff.mp (hb.trans hn)
      simpa only [hbEmpty, List.append_nil] using hEq
    · simp only [cbcMacFamily] at hEq ⊢
      rw [cbcMacWord_append_block F hn key (boundedBlockWordValid_spec.mp hl).1 hb,
        cbcMacWord_append_block F hn key (boundedBlockWordValid_spec.mp hr).1 hb, hEq]
  refine PrefixFreePseudorandomFunctionOn.encrypted_indistinguishable
    (width := id) (ℓ := fun _ => 1) ?_ (fun key => length_cbcMacFamily hF.length_eq key [])
    hF .id' (.const 1) hExtend negligible_inv_two_pow
  exact hF.prefixFreePRF_cbcMac (.const 2)

end Cslib.Crypto.PRF.Tests
