/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.AdjacentPRF
public import CslibFrontier.Crypto.Primitives.UHF.PrefixFreePRF
import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Cascade as a multi-query universal hash

Appending a common delimiter to each candidate hash input gives a prefix-free batch
and preserves every collision. The cascade reduction then compares that batch against
the base PRF. The loss is the query budget times the extended block cap, plus the
ideal birthday term.

## Main definitions

* `Cslib.Crypto.UHF.cascadeMultiQueryReduction`: the composed uniform base-PRF distinguisher.

## Main results

* `Cslib.Crypto.PseudorandomFunctionOver.isComputationalUHF_cascade` proves single-pair
  cascade universality for every eventually positive block width.
* `Cslib.Crypto.PseudorandomFunctionOver.isMultiQueryUHF_cascade` proves the asymptotic
  large-alphabet multi-query cascade case of Corollary 7.5.
* `Cslib.Crypto.UHF.isQueryBounded_cascadeMultiQueryReduction` and
  `Cslib.Crypto.UHF.isOraclePPT_cascadeMultiQueryReduction`: query and strict oracle-PPT
  certificates for the composed reduction.
* `Cslib.Crypto.UHF.succProbability_multiQueryGame_cascade_le` proves the uniform concrete
  cascade bound (7.11) with the fair-coin dyadic sampling factor and exact unordered-pair
  birthday term.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

private theorem cascade_collision_extend
    {width : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (family key block).length = key.length)
    {key left right block : List Bool}
    (hLeft : width key.length ∣ left.length) (hRight : width key.length ∣ right.length)
    (hEq : cascadeFamily width family key left = cascadeFamily width family key right) :
    cascadeFamily width family key (left ++ block) = cascadeFamily width family key
      (right ++ block) := by
  rw [cascadeFamily_append hLen key hLeft, cascadeFamily_append hLen key hRight, hEq]

private abbrev cascadeOracleValid (width hops : ℕ → ℕ) : ℕ → List Bool → Bool :=
  PRF.boundedBlockWordValid width (fun n => hops n + 1)

private theorem prefixFree_cascade_extended
    {width hops : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id family)
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hHops : ComputableInPolyTime hops encUnary encUnary)
    (hWidth : ∀ᶠ n in Filter.atTop, 0 < width n) :
    PrefixFreePseudorandomFunctionOn (cascadeOracleValid width hops) id
      (cascadeFamily width family) :=
  hF.prefixFree_cascade
    (PRF.computableInPolyTime_boundedBlockWordValid hIn (hHops.unary_add' (.const 1))) hIn
    (hHops.unary_add' (.const 1)) hWidth (fun _ _ h => (PRF.boundedBlockWordValid_spec.mp h).1)
    (fun _ _ h => (PRF.boundedBlockWordValid_spec.mp h).2)

private theorem cascade_isBlockExtendableOn
    {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool} {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id family)
    (hAligned : ∀ n word, valid n word = true → width n ∣ word.length) :
    PRF.IsBlockExtendableOn width valid (cascadeFamily width family) :=
  fun _ _ _ _ hl hr _ heq =>
    cascade_collision_extend hF.length_eq (hAligned _ _ hl) (hAligned _ _ hr) heq

/-- The single-pair cascade case of [BonehShoup2023], v0.6, Corollary 7.5 (printed p. 260),
via Theorem 7.3 (printed pp. 258–259). A secure base PRF maps whole bit blocks to `n`-bit keys.
The hash domain consists of polynomial-time recognizable aligned words up to a unary
polynomial-time block cap. Eventual positive block width gives an alphabet with at least two
symbols. The certified reduction uses the cascade on the domain extended by one block. -/
theorem PseudorandomFunctionOver.isComputationalUHF_cascade
    {width hops : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id family)
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hHops : ComputableInPolyTime hops encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hAligned : ∀ n word, valid n word = true → width n ∣ word.length)
    (hBlocks : ∀ n word, valid n word = true → word.length ≤ hops n * width n)
    (hWidth : ∀ᶠ n in Filter.atTop, 0 < width n) :
    UHF.IsComputationalUHF encUnary encBits pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => cascadeFamily width family (List.ofFn key)) := by
  have hSecure := UHF.isComputationalUHF_of_extendable_prefixFreePRF
    (prefixFree_cascade_extended hF hIn hHops hWidth) hIn
    (PRF.computableInPolyTime_positiveBlockDomain hIn hValid)
    (fun n word hw => ⟨(PRF.positiveBlockDomain_spec hw).1,
      hAligned n word (PRF.positiveBlockDomain_spec hw).2⟩)
    (fun hw hb => PRF.boundedBlockWordValid_append
      (hAligned _ _ (PRF.positiveBlockDomain_spec hw).2)
      (hBlocks _ _ (PRF.positiveBlockDomain_spec hw).2) hb)
    (cascade_isBlockExtendableOn hF (fun n word hw =>
      hAligned n word (PRF.positiveBlockDomain_spec hw).2)) negligible_inv_two_pow
  apply Game.Indistinguishable.of_negligible_succProbability
  intro guess hGuess
  apply negligible_of_eventually_le (hSecure.negligible_succProbability guess hGuess)
  filter_upwards [hWidth] with n hn
  simp [UHF.collisionGame, PRF.positiveBlockDomain, hn]

/-- Multi-query cascade universality via the large-alphabet route to [BonehShoup2023],
v0.6, Corollary 7.5 (printed p. 260). The hash domain contains aligned words of
at most `hops n` blocks. The uniform reduction uses the internally defined PRF
domain with one extra block. The reciprocal of the block alphabet size is negligible,
so the block width is eventually positive. Keys and digests are `n` bits. -/
theorem PseudorandomFunctionOver.isMultiQueryUHF_cascade
    {width hops : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id family)
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hHops : ComputableInPolyTime hops encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hAligned : ∀ n word, valid n word = true → width n ∣ word.length)
    (hBlocks : ∀ n word, valid n word = true → word.length ≤ hops n * width n)
    (hAlphabet : Negligible (fun n => ((2 : ℝ≥0) ^ width n)⁻¹)) :
    UHF.IsMultiQueryUHF encUnary encBits pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => cascadeFamily width family (List.ofFn key)) := by
  have hWidth : ∀ᶠ n in Filter.atTop, 0 < width n := by
    filter_upwards [(hAlphabet 0).eventually_lt_const zero_lt_one] with n hn
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  have hPRF := prefixFree_cascade_extended hF hIn hHops hWidth
  have hProbe : ∀ᶠ n in Filter.atTop,
      cascadeOracleValid width hops n (List.replicate (width n) false) = true :=
    Filter.Eventually.of_forall fun n =>
      PRF.boundedBlockWordValid_append (word := []) (Nat.dvd_zero _) (Nat.zero_le _)
        (List.length_replicate (a := false))
  exact UHF.isMultiQueryUHF_of_extendable_prefixFreePRF hPRF hIn hValid hAligned
    (fun hw hb => PRF.boundedBlockWordValid_append (hAligned _ _ hw) (hBlocks _ _ hw) hb)
    hProbe (cascade_isBlockExtendableOn hF hAligned) hAlphabet negligible_inv_two_pow

namespace UHF

/-- Compose the prefix-free batch collision wrapper with the uniform cascade-to-PRF reduction
on the domain with one extra block. -/
@[expose]
noncomputable def cascadeMultiQueryReduction (width ℓ Q : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (family : List Bool → List Bool → List Bool)
    (guessBatch : ℕ × ℕ → ProbComp (List (List Bool))) : OracleDistinguisher :=
  cascadeDistinguisher (PRF.boundedBlockWordValid width (fun n => ℓ n + 1)) width
    (fun n => ℓ n + 1) Q family (prefixFreeBatchReduction width id Q valid guessBatch)

/-- The composed cascade collision reduction makes at most `Q n` external PRF queries at
parameter `n`. -/
theorem isQueryBounded_cascadeMultiQueryReduction (width ℓ Q : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (family : List Bool → List Bool → List Bool)
    (guessBatch : ℕ × ℕ → ProbComp (List (List Bool))) (n : ℕ) (aux : List Bool) :
    (cascadeMultiQueryReduction width ℓ Q valid family guessBatch n aux).IsQueryBounded (Q n) :=
  isQueryBounded_cascadeDistinguisher
    (isQueryBounded_prefixFreeBatchReduction width id Q valid guessBatch n aux)

/-- The composed cascade distinguisher is strict oracle PPT whenever the guesser is strict
PPT, the base family is polynomial-time and width-preserving, and the domain predicate and
unary schedules are polynomial-time computable. -/
theorem isOraclePPT_cascadeMultiQueryReduction {width ℓ Q : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {family : List Bool → List Bool → List Bool}
    {guessBatch : ℕ × ℕ → ProbComp (List (List Bool))}
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hLen : ∀ key block, block.length = width key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hGuess : IsPPTOn (encProd encUnary encUnary) (encList encBits) guessBatch) :
    IsOraclePPT encBool (cascadeMultiQueryReduction width ℓ Q valid family guessBatch) :=
  isOraclePPT_cascadeDistinguisher
    (PRF.computableInPolyTime_boundedBlockWordValid hIn (hℓ.unary_add' (.const 1)))
    hIn (hℓ.unary_add' (.const 1)) hQ hLen hEval
    (isOraclePPT_prefixFreeBatchReduction hIn .id' hQ hValid hGuess)

/-- The uniform concrete cascade bound of [BonehShoup2023], v0.6, Corollary 7.5, equation
(7.11) (printed p. 260), using the explicit reduction `cascadeMultiQueryReduction` across all
security parameters. The hash domain consists of aligned bit words up to `ℓ n` blocks and the
reduction gives its oracle one extra block. Fair-coin dyadic sampling of the depth and channel
in `cascadeDistinguisher` gives the factor `dyadicSize (ℓ n + 1) * dyadicSize (Q n)` (at most
`4 * (ℓ n + 1) * Q n` for positive caps), matching `advantage_cascade_eq_dyadic`. For positive
width and block cap, the refined delimiter search needs an alphabet at least as large as `Q n`;
if either is zero, only the empty word can be valid so the left-hand side is zero. The birthday
term counts the unordered pairs `(Q n).choose 2`. -/
theorem succProbability_multiQueryGame_cascade_le
    {width ℓ Q : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {family : List Bool → List Bool → List Bool}
    (guessBatch : ℕ × ℕ → ProbComp (List (List Bool))) (n : ℕ)
    (hLen : ∀ key block, block.length = width key.length → (family key block).length = key.length)
    (hAligned : ∀ word, valid n word = true → width n ∣ word.length)
    (hBlocks : ∀ word, valid n word = true → word.length ≤ ℓ n * width n)
    (hAlphabet : 0 < width n → 0 < ℓ n → Q n ≤ 2 ^ width n)
    (hBudget : ∀ guesses ∈ (ProbComp.eval (guessBatch (n, n))).support, guesses.length ≤ Q n) :
    let reduction := cascadeMultiQueryReduction width ℓ Q valid family guessBatch
    Game.succProbability (multiQueryGame pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => cascadeFamily width family (List.ofFn key)) guessBatch n) ≤
    (dyadicSize (ℓ n + 1) * dyadicSize (Q n) : ℕ) * Game.advantage
      (ProbComp.eval (prfRealGame width family reduction n))
      (ProbComp.eval (prfIdealGame width id reduction n)) + (Q n).choose 2 / (2 : ℝ≥0) ^ n := by
  dsimp only
  rcases Nat.eq_zero_or_pos (ℓ n * width n) with hz | hPos
  · rw [multiQueryGame_eq_pure_false_of_zero_width
      (fun word h => Nat.zero_dvd.mpr (Nat.le_zero.mp (hz ▸ hBlocks word h)))]
    simp [Game.succProbability]
  have hCap := Nat.pos_of_mul_pos_right hPos
  have hWidth := Nat.pos_of_mul_pos_left hPos
  have hExtend {key left right block : List Bool} (hk : key.length = n)
      (hl : valid n left = true) (hr : valid n right = true) (_hb : block.length = width n)
      (heq : cascadeFamily width family key left = cascadeFamily width family key right) :
      cascadeFamily width family key (left ++ block) =
        cascadeFamily width family key (right ++ block) := by
    have hal : width key.length ∣ left.length := by simpa only [hk] using hAligned left hl
    have har : width key.length ∣ right.length := by simpa only [hk] using hAligned right hr
    exact cascade_collision_extend hLen hal har heq
  let batch := prefixFreeBatchReduction width id Q valid guessBatch
  have hCollision := succProbability_multiQueryGame_le_prefixFreeBatchReduction
    (width := width) (outLen := id) (Q := Q) (valid := valid)
    (oracleValid := PRF.boundedBlockWordValid width (fun k => ℓ k + 1))
    (cascadeFamily width family) guessBatch n hBudget (hAlphabet hWidth hCap)
    (fun hw hb => PRF.boundedBlockWordValid_append (hAligned _ hw) (hBlocks _ hw) hb) hExtend
  have hCascade := advantage_cascade_eq_dyadic
    (valid := PRF.boundedBlockWordValid width (fun k => ℓ k + 1))
    (inLen := width) (hops := fun k => ℓ k + 1) (count := Q)
    (family := family) (adversary := batch) n hWidth
    (fun _ h => (PRF.boundedBlockWordValid_spec.mp h).1)
    (fun _ h => (PRF.boundedBlockWordValid_spec.mp h).2) hLen
    (isPrefixFreeOn_prefixFreeBatchReduction guessBatch n n hAligned)
    (isQueryBounded_prefixFreeBatchReduction width id Q valid guessBatch n [])
  exact hCollision.trans (add_le_add hCascade.le le_rfl)

end UHF

end Cslib.Crypto
