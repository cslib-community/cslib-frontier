/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition.Concrete
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree
public import CslibFrontier.Crypto.Game.Concrete
public import Mathlib.Basic.NNReal.Basic

/-!
# Concrete security for randomized prefix-free PRF precomposition

This file provides concrete finite-security (`Game.IndistinguishableWithin`) bounds,
concrete-to-asymptotic recovery, and concrete collision/extension breaks for randomized prefix-free
precomposition ([BonehShoup2023], Sections 6.7–6.10; [KatzLindell2020], Section 4.4).

## Main results

* `Cslib.Crypto.PRF.cachedIdealPrefixConflict_pow_two_prob_le`: finite query-bounded outer-measure
  prefix-collision bound `(Q.choose 2 : ℝ≥0∞) / 2 ^ r` for randomized prefix-free encodings.
* `Cslib.Crypto.PRF.randomizedPrecomposition_indistinguishableWithin_of_map`,
  `Cslib.Crypto.PRF.randomizedPrecomposition_indistinguishableWithin`,
  `Cslib.Crypto.PRF.randomizedPrecomposition_indistinguishableWithin_pow_two`,
  `Cslib.Crypto.PRF.randomizedBlockPrecomposition_indistinguishableWithin_of_map`,
  `Cslib.Crypto.PRF.randomizedBlockPrecomposition_indistinguishableWithin`: concrete
  `Game.IndistinguishableWithin` transfer bounds with explicit `2 * δ + (q.choose 2) * ε` loss
  over arbitrary resource predicates `{Within}`.
* `Cslib.Crypto.PRF.randomizedPrecomposition_indistinguishable_of_concrete`,
  `Cslib.Crypto.PRF.randomizedPrecomposition_indistinguishable_of_concrete_only`: concrete-to-
  asymptotic recovery from `WithinPrefixFreeQueries` and `WithinPrefixFreeOnlyQueries`.
* `Cslib.Crypto.PRF.not_randomizedPrecomposition_indistinguishableWithin_of_extension`,
  `Cslib.Crypto.PRF.not_randomizedPrecomposition_indistinguishableWithin_of_collision`,
  `Cslib.Crypto.PRF.not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb`:
  concrete `1 - 2 ^ (-outLen n)` and `p - 2 ^ (-outLen n)` collision/extension breaks (including
  zero-randomness or small-seed collisions) refuting `Game.IndistinguishableWithin` over any
  resource class `{Within}` containing `twoQueryRelationDistinguisher`.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM Cslib.Crypto
open Cslib.Encoding (encProd)
open scoped ENNReal NNReal

private theorem isRandPrefixFreeEncoding_flatMap_block
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {blockWidth maxBlocks : ℕ → ℕ}
    (hwidth : ∀ n q, valid n q = true → 0 < blockWidth n)
    {rpf : ∀ n, List Bool → {w : List Bool // valid n w = true} →
      {blocks : List (BitString (blockWidth n)) // blocks.length ≤ maxBlocks n}}
    {encode : ℕ → List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0}
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key msg => (rpf n key msg).val) (ε n : ℝ≥0∞))
    (hencode : ∀ n key msg, encode n key msg.val = (rpf n key msg).val.flatMap List.ofFn)
    (n : ℕ) :
    IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (msg : {w : List Bool // valid n w = true}) => encode n key msg.val)
      (ε n : ℝ≥0∞) := by
  by_cases hn : 0 < blockWidth n
  · simpa only [hencode] using (hrpf n).flatMap_ofFn hn
  · exact ⟨fun _ msg => (hn (hwidth n msg.val msg.property)).elim,
      fun {msg _} _ => (hn (hwidth n msg.val msg.property)).elim⟩

private theorem targetValid_flatMap_block
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {blockWidth maxBlocks : ℕ → ℕ}
    (hwidth : ∀ n q, valid n q = true → 0 < blockWidth n)
    {rpf : ∀ n, List Bool → {w : List Bool // valid n w = true} →
      {blocks : List (BitString (blockWidth n)) // blocks.length ≤ maxBlocks n}}
    {encode : ℕ → List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0}
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key msg => (rpf n key msg).val) (ε n : ℝ≥0∞))
    (hencode : ∀ n key msg, encode n key msg.val = (rpf n key msg).val.flatMap List.ofFn)
    (n : ℕ) (key : List Bool) (_ : key ∈ (ProbComp.eval (seed n)).support)
    (msg : List Bool) (hmsg : valid n msg = true) :
    (decide (0 < (encode n key msg).length) &&
      boundedBlockWordValid blockWidth maxBlocks n (encode n key msg)) = true := by
  have hflat := isRandPrefixFreeEncoding_flatMap_block hwidth hrpf hencode n
  have hlen := List.length_pos_iff.mpr (hflat.ne_nil key ⟨msg, hmsg⟩)
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hlen, ?_⟩
  rw [show encode n key msg = _ from hencode n key ⟨msg, hmsg⟩]
  simpa [boundedBlockWordValid, List.length_flatMap] using
    Nat.mul_le_mul_right (blockWidth n) (rpf n key ⟨msg, hmsg⟩).property

/-! ### Finite cached-query prefix-collision bounds -/

/-- **Explicit `2 ^ (-r)` finite prefix-collision bound** for randomized prefix-free encodings
with `r`-bit birthday slack `ε = ((2 : ℝ≥0∞) ^ r)⁻¹`. -/
theorem cachedIdealPrefixConflict_pow_two_prob_le {K X : Type*} {α : Type} {seed : PMF K} (r : ℕ)
    (valid : List Bool → Bool) {rpf : K → {w : List Bool // valid w = true} → List X}
    (h : IsRandPrefixFreeEncoding seed rpf ((2 : ℝ≥0∞) ^ r)⁻¹) (outLen : ℕ)
    {program : WordOracleComp Unit α} {Q : ℕ} (hQ : program.IsQueryBounded Q) :
    let queries := (ProbComp.eval ((program.runState fun req =>
      cachedRandomFunctionOracle valid outLen req.2).run [])).map
      (fun result => (result.2.map Prod.fst).toFinset.subtype (fun w => valid w = true))
    (queries.bind fun s => seed.map (s, ·)).toOuterMeasure
      {outcome | ∃ a ∈ outcome.1, ∃ b ∈ outcome.1, a ≠ b ∧
        PrefixCompatible (rpf outcome.2 a) (rpf outcome.2 b)} ≤
      (Q.choose 2 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ r := by
  simpa only [div_eq_mul_inv] using
    toOuterMeasure_prefixCompatible_cachedIdealQueries_le valid h outLen hQ

/-! ### Concrete `{Within}` transfers -/

/-- **General concrete transfer for randomized prefix-free precomposition** over arbitrary
resource predicates `WithinSrc` and `WithinPfx` ([BonehShoup2023], Sections 6.7–6.10).

Any source distinguisher in `WithinSrc n r` that makes at most `qBound n r` queries and is
uniformly `IsOraclePPT` transfers to two prefix-free `qBound n r`-query distinguishers in
`WithinPfx n (mapRes n r)`, incurring total distinguishing loss
`2 * δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n`. -/
theorem randomizedPrecomposition_indistinguishableWithin_of_map
    {Resource TargetResource : Type*}
    {WithinSrc : ℕ → Resource → OracleDistinguisher → Prop}
    {WithinPfx : ℕ → TargetResource → OracleDistinguisher → Prop}
    {mapRes : ℕ → Resource → TargetResource} {qBound : ℕ → Resource → ℕ}
    {seed : ℕ → ProbComp (List Bool)} {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0}
    {δ : ℕ → TargetResource → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) (ε n : ℝ≥0∞))
    (htarget : ∀ n key, key ∈ (ProbComp.eval (seed n)).support →
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hlen : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length)
    (hPPT : ∀ n r A, WithinSrc n r A → IsOraclePPT (Operation := Unit) encBool A)
    (hQuery : ∀ n r A, WithinSrc n r A → (A n []).IsQueryBounded (qBound n r))
    (hMap : ∀ n r B, IsPrefixFreeOraclePPT targetValid outLen B →
      (B n []).IsQueryBounded (qBound n r) → WithinPfx n (mapRes n r) B)
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n)) WithinPfx δ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinSrc (fun n r => 2 * δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n) := by
  intro n r A hw
  obtain ⟨B, C, hB_pfx, hC_pfx, hred⟩ :=
    exists_prefixFreeReductions_randomizedPrecomposition hseed hvalid heval houtLen hrpf
      htarget hlen (hPPT n r A hw)
  obtain ⟨hBQ, hCQ, hadv⟩ := hred n (qBound n r) (hQuery n r A hw)
  have hB_le := hPfx n (mapRes n r) B (hMap n r B hB_pfx hBQ)
  have hC_le := hPfx n (mapRes n r) C (hMap n r C hC_pfx hCQ)
  calc Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
        (ProbComp.eval (prfIdealGameOn valid outLen A n))
      ≤ Game.advantage (ProbComp.eval (prfRealGameOn targetValid F B n))
          (ProbComp.eval (prfIdealGameOn targetValid outLen B n)) +
        Game.advantage (ProbComp.eval (prfRealGameOn targetValid F C n))
          (ProbComp.eval (prfIdealGameOn targetValid outLen C n)) +
        ((qBound n r).choose 2 : ℝ≥0) * ε n := hadv
    _ ≤ δ n (mapRes n r) + δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n :=
        add_le_add (add_le_add hB_le hC_le) le_rfl
    _ = 2 * δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n := by ring

/-- **Query-bounded concrete transfer for randomized prefix-free precomposition**: if `F` is
`δ n q`-indistinguishable against `q`-query prefix-free PPT distinguishers
(`WithinPrefixFreeQueries targetValid outLen`), then `randomizedPrecompositionRealGame` is
`(2 * δ n q + (q.choose 2 : ℝ≥0) * ε n)`-indistinguishable against `q`-query PPT
distinguishers (`WithinOraclePPTQueries`). -/
theorem randomizedPrecomposition_indistinguishableWithin
    {seed : ℕ → ProbComp (List Bool)} {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0} {δ : ℕ → ℕ → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) (ε n : ℝ≥0∞))
    (htarget : ∀ n key, key ∈ (ProbComp.eval (seed n)).support →
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hlen : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length)
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n))
      (WithinPrefixFreeQueries targetValid outLen) δ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinOraclePPTQueries (fun n q => 2 * δ n q + (q.choose 2 : ℝ≥0) * ε n) :=
  randomizedPrecomposition_indistinguishableWithin_of_map
    (mapRes := fun _ q => q) (qBound := fun _ q => q)
    hseed hvalid heval houtLen hrpf htarget hlen
    (fun _ _ _ h => h.1) (fun _ _ _ h => h.2) (fun _ _ _ hp hq => ⟨hp, hq⟩) hPfx

/-- **Birthday-parameterized (`2 ^ (-r n)`) concrete transfer** for randomized prefix-free
precomposition, exposing the explicit `2 * δ n q + (q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ r n`
concrete advantage bound ([BonehShoup2023], Theorem 6.13 / Section 6.7). -/
theorem randomizedPrecomposition_indistinguishableWithin_pow_two
    {seed : ℕ → ProbComp (List Bool)} {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen r : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {δ : ℕ → ℕ → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val)
      (((2 : ℝ≥0) ^ r n : ℝ≥0∞)⁻¹))
    (htarget : ∀ n key, key ∈ (ProbComp.eval (seed n)).support →
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hlen : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length)
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n))
      (WithinPrefixFreeQueries targetValid outLen) δ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinOraclePPTQueries (fun n q => 2 * δ n q + (q.choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ r n) := by
  have hrpf' (n : ℕ) : IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val)
      ((((2 : ℝ≥0) ^ r n)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_inv (pow_ne_zero (r n) two_ne_zero), ENNReal.coe_pow,
      ENNReal.coe_ofNat] using hrpf n
  simpa only [div_eq_mul_inv] using randomizedPrecomposition_indistinguishableWithin
    hseed hvalid heval houtLen hrpf' htarget hlen hPfx

/-- **General concrete block-encoding transfer** for randomized prefix-free precomposition over
arbitrary resource predicates `WithinSrc` and `WithinPfx`. -/
theorem randomizedBlockPrecomposition_indistinguishableWithin_of_map
    {Resource TargetResource : Type*}
    {WithinSrc : ℕ → Resource → OracleDistinguisher → Prop}
    {WithinPfx : ℕ → TargetResource → OracleDistinguisher → Prop}
    {mapRes : ℕ → Resource → TargetResource} {qBound : ℕ → Resource → ℕ}
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {blockWidth maxBlocks outLen : ℕ → ℕ}
    (hwidth : ∀ n q, valid n q = true → 0 < blockWidth n)
    {rpf : ∀ n, List Bool → {w : List Bool // valid n w = true} →
      {blocks : List (BitString (blockWidth n)) // blocks.length ≤ maxBlocks n}}
    {encode : ℕ → List Bool → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0} {δ : ℕ → TargetResource → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key msg => (rpf n key msg).val) (ε n : ℝ≥0∞))
    (hencode : ∀ n key msg, encode n key msg.val = (rpf n key msg).val.flatMap List.ofFn)
    (hlen : ∀ k q, (decide (0 < q.length) &&
        boundedBlockWordValid blockWidth maxBlocks k.length q) = true →
      (F k q).length = outLen k.length)
    (hPPT : ∀ n r A, WithinSrc n r A → IsOraclePPT (Operation := Unit) encBool A)
    (hQuery : ∀ n r A, WithinSrc n r A → (A n []).IsQueryBounded (qBound n r))
    (hMap : ∀ n r B,
      IsPrefixFreeOraclePPT (fun n word =>
        decide (0 < word.length) && boundedBlockWordValid blockWidth maxBlocks n word) outLen B →
      (B n []).IsQueryBounded (qBound n r) → WithinPfx n (mapRes n r) B)
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn (fun n word =>
        decide (0 < word.length) && boundedBlockWordValid blockWidth maxBlocks n word) F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn (fun n word =>
        decide (0 < word.length) && boundedBlockWordValid blockWidth maxBlocks n word) outLen B n))
      WithinPfx δ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinSrc (fun n r => 2 * δ n (mapRes n r) + ((qBound n r).choose 2 : ℝ≥0) * ε n) :=
  randomizedPrecomposition_indistinguishableWithin_of_map
    hseed hvalid heval houtLen (isRandPrefixFreeEncoding_flatMap_block hwidth hrpf hencode)
    (targetValid_flatMap_block hwidth hrpf hencode) hlen hPPT hQuery hMap hPfx

/-- **Query-bounded concrete block-encoding transfer** for randomized prefix-free
precomposition (`WithinOraclePPTQueries` from `WithinPrefixFreeQueries`). -/
theorem randomizedBlockPrecomposition_indistinguishableWithin
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {blockWidth maxBlocks outLen : ℕ → ℕ}
    (hwidth : ∀ n q, valid n q = true → 0 < blockWidth n)
    {rpf : ∀ n, List Bool → {w : List Bool // valid n w = true} →
      {blocks : List (BitString (blockWidth n)) // blocks.length ≤ maxBlocks n}}
    {encode : ℕ → List Bool → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0} {δ : ℕ → ℕ → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key msg => (rpf n key msg).val) (ε n : ℝ≥0∞))
    (hencode : ∀ n key msg, encode n key msg.val = (rpf n key msg).val.flatMap List.ofFn)
    (hlen : ∀ k q, (decide (0 < q.length) &&
        boundedBlockWordValid blockWidth maxBlocks k.length q) = true →
      (F k q).length = outLen k.length)
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn (fun n word =>
        decide (0 < word.length) && boundedBlockWordValid blockWidth maxBlocks n word) F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn (fun n word =>
        decide (0 < word.length) && boundedBlockWordValid blockWidth maxBlocks n word) outLen B n))
      (WithinPrefixFreeQueries (fun n word =>
        decide (0 < word.length) && boundedBlockWordValid blockWidth maxBlocks n word) outLen) δ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      WithinOraclePPTQueries (fun n q => 2 * δ n q + (q.choose 2 : ℝ≥0) * ε n) :=
  randomizedBlockPrecomposition_indistinguishableWithin_of_map hwidth
    (mapRes := fun _ q => q) (qBound := fun _ q => q)
    hseed hvalid heval houtLen hrpf hencode hlen
    (fun _ _ _ h => h.1) (fun _ _ _ h => h.2) (fun _ _ _ hp hq => ⟨hp, hq⟩) hPfx

/-! ### Concrete-to-asymptotic recovery -/

/-- **Concrete-to-asymptotic recovery for randomized prefix-free precomposition** from
`WithinPrefixFreeQueries`: polynomially query-negligible prefix-free `δ` together with negligible
prefix-collision error `ε` yields asymptotic `IsOraclePPT` indistinguishability. -/
theorem randomizedPrecomposition_indistinguishable_of_concrete
    {seed : ℕ → ProbComp (List Bool)} {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0} {δ : ℕ → ℕ → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) (ε n : ℝ≥0∞))
    (htarget : ∀ n key, key ∈ (ProbComp.eval (seed n)).support →
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hlen : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length)
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n))
      (WithinPrefixFreeQueries targetValid outLen) δ)
    (hδ : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => δ n (Q n)))
    (hε : Negligible ε) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  have hconc := randomizedPrecomposition_indistinguishableWithin
    hseed hvalid heval houtLen hrpf htarget hlen hPfx
  intro A hA
  obtain ⟨Q, _, hQpoly, hQbounds⟩ := hA.exists_computable_queryBound
  have hbound (n : ℕ) :
      Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
        (ProbComp.eval (prfIdealGameOn valid outLen A n)) ≤
      2 * δ n (Q n) + ((Q n).choose 2 : ℝ≥0) * ε n :=
    hconc n (Q n) A ⟨hA, by simpa using (hQbounds n []).1⟩
  have hchoose_poly : PolynomiallyBounded fun n => (Q n).choose 2 := by
    obtain ⟨d, hd⟩ := hQpoly
    refine ⟨2 * d, hd.mono fun n hn => ?_⟩
    calc (Q n).choose 2 ≤ Q n * Q n := by
          rw [Nat.choose_two_right]
          exact Nat.div_le_self _ _ |>.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ ≤ n ^ d * n ^ d := Nat.mul_le_mul hn hn
      _ = n ^ (2 * d) := by ring
  have hadd : Negligible fun n => δ n (Q n) + δ n (Q n) := (hδ Q hQpoly).add (hδ Q hQpoly)
  have hneg : Negligible fun n => 2 * δ n (Q n) + ((Q n).choose 2 : ℝ≥0) * ε n :=
    (show Negligible fun n => 2 * δ n (Q n) by simpa only [two_mul] using hadd).add
      (hε.polynomiallyBounded_mul hchoose_poly)
  exact negligible_of_le hneg hbound

/-- **Concrete-to-asymptotic recovery from `WithinPrefixFreeOnlyQueries`**: if a prefix-free PRF
is concretely `δ n q`-indistinguishable across all non-uniform `IsPrefixFreeOn` `q`-query
distinguishers with polynomially query-negligible `δ` and negligible `ε`, then randomized
prefix-free precomposition is asymptotically `IsOraclePPT`-indistinguishable. -/
theorem randomizedPrecomposition_indistinguishable_of_concrete_only
    {seed : ℕ → ProbComp (List Bool)} {valid targetValid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → ℝ≥0} {δ : ℕ → ℕ → ℝ≥0}
    (hseed : IsPPTOn encUnary encBits seed)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encProd encUnary encBits) encBool)
    (heval : ComputableInPolyTime (fun p => encode p.1 p.2.1 p.2.2) (encKeyedInput encBits) encBits)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hrpf : ∀ n, IsRandPrefixFreeEncoding (ProbComp.eval (seed n))
      (fun key (q : {w : List Bool // valid n w = true}) => encode n key q.val) (ε n : ℝ≥0∞))
    (htarget : ∀ n key, key ∈ (ProbComp.eval (seed n)).support →
      ∀ q, valid n q = true → targetValid n (encode n key q) = true)
    (hlen : ∀ k q, targetValid k.length q = true → (F k q).length = outLen k.length)
    (hPfx : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n))
      (WithinPrefixFreeOnlyQueries targetValid outLen) δ)
    (hδ : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => δ n (Q n)))
    (hε : Negligible ε) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      (IsOraclePPT (Operation := Unit) encBool) :=
  randomizedPrecomposition_indistinguishable_of_concrete
    hseed hvalid heval houtLen hrpf htarget hlen
    (fun n q B hB => hPfx n q B ⟨hB.1.2 n, hB.2⟩) hδ hε

/-! ### Concrete collision and prefix-extension breaks -/

private theorem eval_randomizedPrecomposition_twoQueryRelation_eq
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {x₀ x₁ : ℕ → List Bool}
    {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) :
    ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F
        (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true =
      ∑' (k : List Bool), BitString.uniformList n k *
        ∑' (key : List Bool), ProbComp.eval (seed n) key *
          (if (F k (encode n key (x₁ n))).take (outLen n) ==
              ext n ((F k (encode n key (x₀ n))).take (outLen n))
            then 1 else 0) := by
  simp only [randomizedPrecompositionRealGame, twoQueryRelationDistinguisher, ProbComp.eval_bind,
    ProbOracleComp.eval_run, BitString.eval_sampleList, OracleComp.interpret_bind,
    OracleComp.interpret_map, OracleComp.interpret_pure, ProbOracleComp.interpret_query, hv₀, hv₁,
    ↓reduceIte, ProbComp.eval_pure, PMF.bind_apply]
  refine tsum_congr fun k => congrArg _ <| tsum_congr fun key => congrArg _ ?_
  by_cases h : (F k (encode n key (x₁ n))).take (outLen n) =
      ext n ((F k (encode n key (x₀ n))).take (outLen n)) <;> simp [h]

/-- **Extension/prefix break for randomized precomposition**: if on all supported seeds `key` and
keys `k` of length `n` the outputs at distinct valid inputs `(x₀ n, x₁ n)` satisfy
`F k (encode n key (x₁ n)) = ext n (F k (encode n key (x₀ n)))`, then
`twoQueryRelationDistinguisher` achieves advantage at least `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹`,
refuting `Game.IndistinguishableWithin` over any `{Within}` containing it. -/
theorem not_randomizedPrecomposition_indistinguishableWithin_of_extension
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → Resource → ℝ≥0}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool} {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hlen : ∀ key ∈ (ProbComp.eval (seed n)).support, ∀ k, k.length = n →
      (F k (encode n key (x₀ n))).length ≤ outLen n ∧
      (F k (encode n key (x₁ n))).length ≤ outLen n)
    (hext : ∀ key ∈ (ProbComp.eval (seed n)).support, ∀ k, k.length = n →
      F k (encode n key (x₁ n)) = ext n (F k (encode n key (x₀ n))))
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ ext))
    (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε := by
  intro hind
  have hreal : (1 : ℝ≥0∞) ≤ ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F
      (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true := by
    rw [eval_randomizedPrecomposition_twoQueryRelation_eq hv₀ hv₁]
    refine le_of_eq (Eq.symm ?_)
    calc ∑' k, BitString.uniformList n k * ∑' key, ProbComp.eval (seed n) key * _
        = ∑' k, BitString.uniformList n k * ∑' key, ProbComp.eval (seed n) key * 1 := by
          refine tsum_congr fun k => ?_
          by_cases hk : k ∈ (BitString.uniformList n).support
          · refine congrArg _ <| tsum_congr fun key => ?_
            by_cases hkey : key ∈ (ProbComp.eval (seed n)).support
            · have hklen := BitString.length_of_mem_support_uniformList hk
              have ⟨hl₀, hl₁⟩ := hlen key hkey k hklen
              have hrel := hext key hkey k hklen
              rw [List.take_of_length_le hl₀, List.take_of_length_le hl₁, hrel]
              simp
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hkey, zero_mul, zero_mul]
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hk, zero_mul, zero_mul]
      _ = 1 := by simp only [mul_one, PMF.tsum_coe]
  have hge := twoQueryRelation_advantage_ge_of_eval_ge (valid := valid) (outLen := outLen)
    (realGame := randomizedPrecompositionRealGame seed valid encode F)
    (x₀ := x₀) (x₁ := x₁) (ext := ext) (p := 1) hv₀ hv₁ hne hreal
  exact not_lt_of_ge (hge.trans (hind n r _ hw)) hlt

/-- **Deterministic / zero-randomness collision break** (`encode n key (x₀ n) = encode n key (x₁ n)`
across all supported seeds, e.g. `r = 0` or degenerate `seed n`): refutes
`Game.IndistinguishableWithin` over any `{Within}` containing `twoQueryRelationDistinguisher`
whenever `ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹`. -/
theorem not_randomizedPrecomposition_indistinguishableWithin_of_collision
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → Resource → ℝ≥0}
    {x₀ x₁ : ℕ → List Bool} {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hcoll : ∀ key ∈ (ProbComp.eval (seed n)).support, encode n key (x₀ n) = encode n key (x₁ n))
    (hlen : ∀ key ∈ (ProbComp.eval (seed n)).support, ∀ k, k.length = n →
      (F k (encode n key (x₀ n))).length ≤ outLen n)
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)))
    (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε :=
  not_randomizedPrecomposition_indistinguishableWithin_of_extension
    (ext := fun _ y => y) hv₀ hv₁ hne
    (fun key hkey k hk => ⟨hlen key hkey k hk, hcoll key hkey ▸ hlen key hkey k hk⟩)
    (fun key hkey _ _ => by rw [hcoll key hkey]) hw hlt

/-- **Probabilistic seed-collision break**: when `encode n key (x₀ n) = encode n key (x₁ n)` occurs
under `seed n` with probability at least `p` (for instance `p = 2 ^ (-r)` for `r`-bit seeds, or
`p = 1` when `r = 0`), `twoQueryRelationDistinguisher` achieves advantage at least
`p - ((2 : ℝ≥0) ^ outLen n)⁻¹`, refuting `Game.IndistinguishableWithin` over any `{Within}`
containing it whenever `ε n r < p - ((2 : ℝ≥0) ^ outLen n)⁻¹`. -/
theorem not_randomizedPrecomposition_indistinguishableWithin_of_seedCollisionProb
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {seed : ℕ → ProbComp (List Bool)} {valid : ℕ → List Bool → Bool}
    {encode : ℕ → List Bool → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {ε : ℕ → Resource → ℝ≥0}
    {x₀ x₁ : ℕ → List Bool} {p : ℝ≥0} {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hprob : (p : ℝ≥0∞) ≤ ((ProbComp.eval (seed n)).map fun key =>
      decide (encode n key (x₀ n) = encode n key (x₁ n))) true)
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)))
    (hlt : ε n r < p - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε := by
  intro hind
  have hreal_ge : (p : ℝ≥0∞) ≤ ProbComp.eval (randomizedPrecompositionRealGame seed valid encode F
      (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n) true := by
    refine hprob.trans ?_
    rw [eval_randomizedPrecomposition_twoQueryRelation_eq hv₀ hv₁]
    calc ((ProbComp.eval (seed n)).map fun key =>
            decide (encode n key (x₀ n) = encode n key (x₁ n))) true
        = ∑' key, ProbComp.eval (seed n) key *
            (if encode n key (x₀ n) = encode n key (x₁ n) then 1 else 0) := by
          rw [PMF.map_apply]
          refine tsum_congr fun key => ?_
          by_cases h : encode n key (x₀ n) = encode n key (x₁ n) <;> simp [h]
      _ = ∑' k, BitString.uniformList n k * ∑' key, ProbComp.eval (seed n) key *
            (if encode n key (x₀ n) = encode n key (x₁ n) then 1 else 0) := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ∑' k, BitString.uniformList n k * ∑' key, ProbComp.eval (seed n) key * _ := by
          refine tsum_le_tsum fun k => ?_
          by_cases hk : k ∈ (BitString.uniformList n).support
          · refine mul_le_mul_right (tsum_le_tsum fun key => ?_) _
            by_cases hkey : key ∈ (ProbComp.eval (seed n)).support
            · refine mul_le_mul_right ?_ _
              by_cases hc : encode n key (x₀ n) = encode n key (x₁ n) <;> simp [hc]
            · rw [(PMF.apply_eq_zero_iff _ _).mpr hkey, zero_mul, zero_mul]
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hk, zero_mul, zero_mul]
  have hge := twoQueryRelation_advantage_ge_of_eval_ge (valid := valid) (outLen := outLen)
    (realGame := randomizedPrecompositionRealGame seed valid encode F)
    (x₀ := x₀) (x₁ := x₁) (ext := fun _ y => y) (p := p) hv₀ hv₁ hne hreal_ge
  exact not_lt_of_ge (hge.trans (hind n r _ hw)) hlt

end Cslib.Crypto.PRF
