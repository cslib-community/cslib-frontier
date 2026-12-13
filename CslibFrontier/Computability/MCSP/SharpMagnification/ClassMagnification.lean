/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Padding
public import CslibFrontier.Computability.MCSP.SharpMagnification
public import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogSharpHash
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime

/-!
# Complexity-Class Magnification Bridges (CLY22 Theorems 1.2 & 1.3)

This module connects sharp probabilistic `B₂` lower bounds and `B₂` almost-universal hash families
(`SharpMagnification.lean`, `PolylogSharpHash.lean`) to separations (`NEXP ⊄ P/poly`,
`P ≠ NEXP`, and fixed-polynomial `NP ⊄ SIZE(n^k)`) following Chen, Li, and Yang (CCC 2022):

1. **Circuit hardwiring with prefix and suffix (`complexity_slice_hardwire_le`,
   `complexity_slice_hardwire_delimit_le`):**
   Fixing a hash seed / prefix `u` and padding suffix `w` inside a language slice adds at most `+ 2`
   De Morgan gates (for constants `true` and `false` via `Boolean.complexity_substitute_le`).
2. **Uniform sharp-hash bridge (`UniformSharpHashSystem`):**
   Under an **explicit polynomial-time verifier uniformity hypothesis** (`paddedLang ∈ NP encBits`
   computing the padded hashed slices for exponentially bounded padding `2 ^ padExp m`), the
   unpadded language lies in `NEXP encBits` via `Complexity.preimage_pad_mem_NEXP`.
   Hardness of `f n` against `ProbabilisticB2Circuit`s then implies:
   * `not_NEXP_subset_PPoly_of_uniformSharpHash_hard` (`NEXP ⊄ P/poly`, CLY22 Theorem 1.2 bridge),
   * `P_ne_NEXP_of_uniformSharpHash_hard` (`P ≠ NEXP`),
   * `not_NP_subset_SIZE_pow_of_uniformSharpHash_hard` (`NP ⊄ SIZE(C(m+1)^k)`, Theorem 1.3).
3. **Unconditional polylog-seed sharp magnification (`exists_hard_hashedImage_polylogSeed_sharp`,
   `exists_hard_hashedObstruction_polylogSeed_sharp`):**
   Combining `exists_polylogSharpHashB2_logSq` directly with `SharpMagnification.lean` yields
   unconditional slice-hardness corollaries (no uniformity hypothesis needed) with `B₂` overhead
   `2n + n / (32 * log log n) + 1`, error `5 * exp(-ℓ / 20480)`, and seed cardinality `≤ 2^(4 L^7)`.
-/

@[expose] public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.MCSP.Restrictions Cslib.BitString Turing.MultiTapeTM
open scoped NNReal

private def infixWiring (u w : List Bool) (ℓ : ℕ) (j : Fin (u.length + ℓ + w.length)) :
    Fin ℓ ⊕ Bool :=
  if h₁ : (j : ℕ) < u.length then .inr u[j]
  else if h₂ : (j : ℕ) < u.length + ℓ then .inl ⟨(j : ℕ) - u.length, by omega⟩
  else .inr w[(j : ℕ) - (u.length + ℓ)]

private theorem ofFn_substitute_infixWiring (u w : List Bool) (ℓ : ℕ) (y : BitString ℓ) :
    List.ofFn (Boolean.substitute (infixWiring u w ℓ) y) = u ++ List.ofFn y ++ w := by
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  rw [List.getElem_ofFn]
  by_cases hlu : j < u.length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hlu]
    simp [Boolean.substitute, infixWiring, hlu]
  · by_cases hly : j < u.length + ℓ
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
        List.getElem_ofFn]
      simp [Boolean.substitute, infixWiring, hlu, hly]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [Boolean.substitute, infixWiring, hlu, hly]

/-- Hardwiring a fixed prefix `u` and suffix `w` around `ℓ` input bits adds at most two De Morgan
gates compared to the language slice at length `u.length + ℓ + w.length`. -/
theorem complexity_slice_hardwire_le (L : Language Bool) (u w : List Bool) {ℓ : ℕ}
    {g : BitString ℓ → Bool}
    (hg : ∀ y : BitString ℓ, g y = true ↔ u ++ List.ofFn y ++ w ∈ L) :
    complexity Boolean.interpretation (single g) ≤
      complexity Boolean.interpretation (single (L.slice (u.length + ℓ + w.length))) + 2 := by
  have heq : g = fun y => L.slice (u.length + ℓ + w.length)
      (Boolean.substitute (infixWiring u w ℓ) y) := by
    funext y
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, ofFn_substitute_infixWiring, hg]
  rw [heq]
  exact Boolean.complexity_substitute_le _ _

private def delimitInfixWiring (u w : List Bool) (ℓ : ℕ)
    (j : Fin (2 * (u.length + ℓ) + 1 + w.length)) : Fin ℓ ⊕ Bool :=
  if h₁ : (j : ℕ) < 2 * (u.length + ℓ) then
    if (j : ℕ) % 2 = 0 then .inr true
    else if h₂ : (j : ℕ) / 2 < u.length then .inr u[(j : ℕ) / 2]
    else .inl ⟨(j : ℕ) / 2 - u.length, by omega⟩
  else if h₃ : (j : ℕ) = 2 * (u.length + ℓ) then .inr false
  else .inr w[(j : ℕ) - (2 * (u.length + ℓ) + 1)]

private theorem ofFn_substitute_delimitInfixWiring (u w : List Bool) (ℓ : ℕ) (y : BitString ℓ) :
    List.ofFn (Boolean.substitute (delimitInfixWiring u w ℓ) y) =
      Cslib.Encoding.delimit (u ++ List.ofFn y) ++ w := by
  refine List.ext_getElem (by simp [length_delimit]) fun j h₁ h₂ => ?_
  simp only [List.length_ofFn] at h₁
  rw [List.getElem_ofFn]
  by_cases hj : j < 2 * (u.length + ℓ) + 1
  · rw [List.getElem_append_left (by simp [length_delimit]; omega),
      getElem_delimit (u ++ List.ofFn y) j (by simp [length_delimit]; omega)]
    simp only [List.length_append, List.length_ofFn, Boolean.substitute, delimitInfixWiring]
    by_cases h₁ : j < 2 * (u.length + ℓ)
    · simp only [h₁, dite_true]
      split_ifs with hmod hdiv
      · simp
      · simp [List.getElem_append_left hdiv]
      · simp [List.getElem_append_right (Nat.not_lt.mp hdiv)]
    · obtain rfl : j = 2 * (u.length + ℓ) := by omega
      simp
  · rw [List.getElem_append_right (by simp [length_delimit]; omega)]
    simp [Boolean.substitute, delimitInfixWiring, show ¬j < 2 * (u.length + ℓ) by omega,
      show j ≠ 2 * (u.length + ℓ) by omega, length_delimit]

/-- Hardwiring a framed prefix `u` and suffix `w` around `ℓ` input bits (`delimit (u ++ y) ++ w`)
adds at most two De Morgan gates compared to the slice at length
`2 * (u.length + ℓ) + 1 + w.length`. -/
theorem complexity_slice_hardwire_delimit_le (L : Language Bool) (u w : List Bool) {ℓ : ℕ}
    {g : BitString ℓ → Bool}
    (hg : ∀ y : BitString ℓ, g y = true ↔ Cslib.Encoding.delimit (u ++ List.ofFn y) ++ w ∈ L) :
    complexity Boolean.interpretation (single g) ≤
      complexity Boolean.interpretation (single (L.slice (2 * (u.length + ℓ) + 1 + w.length))) +
        2 := by
  have heq : g = fun y => L.slice (2 * (u.length + ℓ) + 1 + w.length)
      (Boolean.substitute (delimitInfixWiring u w ℓ) y) := by
    funext y
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, ofFn_substitute_delimitInfixWiring, hg]
  rw [heq]
  exact Boolean.complexity_substitute_le _ _

/-- Pullback of a padded `NP` bitstring language along `a ↦ delimit a ++ true ^ (2 ^ padExp |a|)`.
-/
def unpadHashedLang (B : Set (List Bool)) (padExp : ℕ → ℕ) : Set (List Bool) :=
  (fun a : List Bool =>
    Cslib.Encoding.delimit a ++ List.replicate (2 ^ padExp a.length) true) ⁻¹' B

/-- Any `NP` language pulled back along `a ↦ delimit a ++ 1^(2 ^ padExp |a|)`
lies in `NEXP` (`Complexity.preimage_pad_mem_NEXP`). -/
theorem unpadHashedLang_mem_NEXP {B : Set (List Bool)}
    (hB : B ∈ Complexity.NP Turing.MultiTapeTM.encBits) {padExp : ℕ → ℕ}
    (hpad : Turing.MultiTapeTM.ComputableInPolyTime padExp
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
    (hle : ∀ m, m ≤ padExp m) :
    unpadHashedLang B padExp ∈ Complexity.NEXP Turing.MultiTapeTM.encBits :=
  Complexity.preimage_pad_mem_NEXP hB hpad hle

/-- A uniform sharp-hash system pairing an almost-universal `B₂` hash family and target `f n` with
an **explicit** polynomial-time verifier (`paddedLang ∈ NP encBits`) whose padded instances decide
the hashed slices `hashedImage (f n) (H n) v`.

Unlike `PolylogSharpHash.lean` and `exists_hard_hashedImage_polylogSeed_sharp`, which are
100% unconditional, this structure makes the polynomial-time verifier uniformity hypothesis explicit
so that complexity-class separations (`NEXP ⊄ P/poly`, `P ≠ NEXP`, `NP ⊄ SIZE(C(m+1)^k)`) follow
cleanly from probabilistic `B₂` lower bounds for `f n`. -/
structure UniformSharpHashSystem where
  /-- Input length of the hard Boolean function `f n`. -/
  N : ℕ → ℕ
  /-- Output length (compressed slice length) of the hash family `H n`. -/
  ℓ : ℕ → ℕ
  /-- Prefix bit-length representing hash seed `v : (H n).seed`. -/
  p : ℕ → ℕ
  /-- `B₂` circuit size bound for each hash function in `H n`. -/
  sizeH : ℕ → ℕ
  /-- Sparsity upper bound `|acceptingTables (f n)| ≤ S n`. -/
  S : ℕ → ℕ
  /-- Collision probability bound for `H n`. -/
  err : ℕ → ℝ≥0
  /-- Almost-universal `B₂` hash family at input length `N n` and output length `ℓ n`. -/
  H : ∀ n, AlmostUniversalHashB2 (N n) (ℓ n) (sizeH n) (err n)
  /-- Target Boolean function at index `n`. -/
  f : ∀ n, BitString (N n) → Bool
  /-- Sparsity witness for `f n`. -/
  sparse : ∀ n, (acceptingTables (f n)).card ≤ S n
  /-- Word encoding hash seed `v : (H n).seed` as a length-`p n` prefix. -/
  prefixWord : ∀ n, (H n).seed → List Bool
  /-- Every encoded seed prefix has length `p n`. -/
  prefixWord_length : ∀ n v, (prefixWord n v).length = p n
  /-- Explicit polynomial-time-verified (`NP`) padded language deciding hashed slices. -/
  paddedLang : Set (List Bool)
  /-- Polynomial-time computable padding exponent `padExp m ≥ m`. -/
  padExp : ℕ → ℕ
  /-- Explicit `NP` membership of the padded hashed-slice language. -/
  paddedLang_mem_NP : paddedLang ∈ Complexity.NP Turing.MultiTapeTM.encBits
  /-- Explicit polynomial-time computability of `padExp` in unary. -/
  padExp_polyTime : Turing.MultiTapeTM.ComputableInPolyTime padExp
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  /-- Exponential padding is at least `2 ^ m`. -/
  padExp_ge : ∀ m, m ≤ padExp m
  /-- Agreement between hashed slices of `f n` and padded instances in `paddedLang`. -/
  agrees : ∀ n (v : (H n).seed) (y : BitString (ℓ n)),
    hashedImage (f n) (H n) v y = true ↔
      Cslib.Encoding.delimit (prefixWord n v ++ List.ofFn y) ++
        List.replicate (2 ^ padExp (p n + ℓ n)) true ∈ paddedLang

/-- The unpadded language in `NEXP` associated with a `UniformSharpHashSystem`. -/
def UniformSharpHashSystem.unpaddedLang (sys : UniformSharpHashSystem) : Set (List Bool) :=
  unpadHashedLang sys.paddedLang sys.padExp

/-- The unpadded language of a `UniformSharpHashSystem` belongs to `NEXP`. -/
theorem UniformSharpHashSystem.unpaddedLang_mem_NEXP (sys : UniformSharpHashSystem) :
    sys.unpaddedLang ∈ Complexity.NEXP Turing.MultiTapeTM.encBits :=
  unpadHashedLang_mem_NEXP sys.paddedLang_mem_NP sys.padExp_polyTime sys.padExp_ge

/-- On slice inputs `prefixWord n v ++ y`, `sys.unpaddedLang` agrees with `hashedImage`. -/
theorem UniformSharpHashSystem.unpaddedLang_agrees (sys : UniformSharpHashSystem) (n : ℕ)
    (v : (sys.H n).seed) (y : BitString (sys.ℓ n)) :
    hashedImage (sys.f n) (sys.H n) v y = true ↔
      sys.prefixWord n v ++ List.ofFn y ∈ sys.unpaddedLang := by
  have hlen : (sys.prefixWord n v ++ List.ofFn y).length = sys.p n + sys.ℓ n := by
    simp [sys.prefixWord_length n v]
  simpa [UniformSharpHashSystem.unpaddedLang, unpadHashedLang, Set.mem_preimage, hlen] using
    sys.agrees n v y

/-- **CLY22 Theorem 1.2 magnification bridge (`NEXP ⊄ P/poly`):**
given a `UniformSharpHashSystem`, if `sys.f n` resists `ProbabilisticB2Circuit`s of size
`sys.sizeH n + (c * (sys.p n + sys.ℓ n + 1) ^ c + 2)` within error `sys.S n * sys.err n` for
every polynomial parameter `c`, then `NEXP ⊄ P/poly`. -/
theorem not_NEXP_subset_PPoly_of_uniformSharpHash_hard (sys : UniformSharpHashSystem)
    (hHard : ∀ c : ℕ, ∃ n : ℕ,
      ∀ P : ProbabilisticB2Circuit (sys.N n)
          (sys.sizeH n + (c * (sys.p n + sys.ℓ n + 1) ^ c + 2)),
        ¬ ComputesWithOneSidedError P (sys.f n) ((sys.S n : ℝ) * (sys.err n : ℝ))) :
    ¬ (Complexity.NEXP Turing.MultiTapeTM.encBits ⊆
      Boolean.PPolyOn Turing.MultiTapeTM.encBits) := by
  intro hSub
  have hPPoly : (sys.unpaddedLang : Language Bool) ∈ Boolean.PPoly :=
    Boolean.mem_PPolyOn_encBits_iff.mp (hSub sys.unpaddedLang_mem_NEXP)
  obtain ⟨c, hSize⟩ := Boolean.mem_PPoly_iff_exists_mem_SIZE.mp hPPoly
  obtain ⟨n, hnHard⟩ := hHard c
  obtain ⟨v, hvGt⟩ :=
    exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 (sys.H n) (sys.sparse n) hnHard
  have hUpper := complexity_slice_hardwire_le (sys.unpaddedLang : Language Bool)
    (sys.prefixWord n v) [] (g := hashedImage (sys.f n) (sys.H n) v)
    fun y => by rw [List.append_nil]; exact sys.unpaddedLang_agrees n v y
  have hlen : (sys.prefixWord n v).length + sys.ℓ n + ([] : List Bool).length =
      sys.p n + sys.ℓ n := by
    simp [sys.prefixWord_length n v]
  have hSlice := hSize (sys.p n + sys.ℓ n)
  dsimp only at hSlice
  rw [hlen] at hUpper
  omega

/-- **`P ≠ NEXP` magnification corollary:** under the hypotheses of
`not_NEXP_subset_PPoly_of_uniformSharpHash_hard`, `P ≠ NEXP`. -/
theorem P_ne_NEXP_of_uniformSharpHash_hard (sys : UniformSharpHashSystem)
    (hHard : ∀ c : ℕ, ∃ n : ℕ,
      ∀ P : ProbabilisticB2Circuit (sys.N n)
          (sys.sizeH n + (c * (sys.p n + sys.ℓ n + 1) ^ c + 2)),
        ¬ ComputesWithOneSidedError P (sys.f n) ((sys.S n : ℝ) * (sys.err n : ℝ))) :
    Complexity.P Turing.MultiTapeTM.encBits ≠ Complexity.NEXP Turing.MultiTapeTM.encBits := by
  intro hEq
  exact not_NEXP_subset_PPoly_of_uniformSharpHash_hard sys hHard
    (hEq ▸ Boolean.P_subset_PPolyOn)

/-- **CLY22 Theorem 1.3 magnification bridge (`NP ⊄ SIZE(C(m+1)^k)`):**
for fixed polynomial parameters `C k : ℕ`, if `sys.f n` resists `ProbabilisticB2Circuit`s of
size `sys.sizeH n + (C * (M n + 1) ^ k + 2)` at some index `n`, where
`M n = 2 * (sys.p n + sys.ℓ n) + 1 + 2 ^ sys.padExp (sys.p n + sys.ℓ n)`, then `sys.paddedLang ∈ NP`
lacks De Morgan circuits of size `C * (m + 1) ^ k`. -/
theorem not_NP_subset_SIZE_pow_of_uniformSharpHash_hard (sys : UniformSharpHashSystem)
    (C k : ℕ)
    (hHard :
      let M : ℕ → ℕ := fun n => 2 * (sys.p n + sys.ℓ n) + 1 + 2 ^ sys.padExp (sys.p n + sys.ℓ n)
      ∃ n : ℕ, ∀ P : ProbabilisticB2Circuit (sys.N n) (sys.sizeH n + (C * (M n + 1) ^ k + 2)),
        ¬ ComputesWithOneSidedError P (sys.f n) ((sys.S n : ℝ) * (sys.err n : ℝ))) :
    ¬ ∀ A ∈ Complexity.NP Turing.MultiTapeTM.encBits,
      (A : Language Bool) ∈ Boolean.SIZE (fun m => C * (m + 1) ^ k) := by
  intro hAll
  have hSize := hAll sys.paddedLang sys.paddedLang_mem_NP
  let M : ℕ → ℕ := fun n => 2 * (sys.p n + sys.ℓ n) + 1 + 2 ^ sys.padExp (sys.p n + sys.ℓ n)
  obtain ⟨n, hnHard⟩ := hHard
  obtain ⟨v, hvGt⟩ :=
    exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 (sys.H n) (sys.sparse n) hnHard
  let pad := List.replicate (2 ^ sys.padExp (sys.p n + sys.ℓ n)) true
  have hUpper := complexity_slice_hardwire_delimit_le (sys.paddedLang : Language Bool)
    (sys.prefixWord n v) pad fun y => sys.agrees n v y
  have hlen : 2 * ((sys.prefixWord n v).length + sys.ℓ n) + 1 + pad.length = M n := by
    simp [pad, M, sys.prefixWord_length n v]
  have hSlice := hSize (M n)
  rw [hlen] at hUpper
  dsimp only [M] at hUpper hSlice hvGt
  omega

/-- **Unconditional polylogarithmic-seed sharp magnification (for sparse functions, fixed `n`):**
for any `n ≥ 2 ^ 128`, any `S`-sparse function `f` that resists `ProbabilisticB2Circuit`s of size
`2 * n + n / (32 * LL) + 1 + sizeD` within error `S * (5 * exp(-ℓ / 20480))` produces a compressed
slice `hashedImage f H v` on `ℓ = L^2 / (1280 * LL)` bits requiring De Morgan circuit size
strictly greater than `sizeD`, with seed cardinality at most `2 ^ (4 * L ^ 7)` (not yet proved
explicit/uniform in `n`). Callers must ensure `S * (5 * exp(-ℓ / 20480)) < 1` so `hHard` is
non-vacuous (for `S = 1`, `ℓ > 20480 * log 5`, e.g., `L ≥ 25000`). -/
theorem exists_hard_hashedImage_polylogSeed_sharp {n S sizeD : ℕ} (hn : 2 ^ 128 ≤ n)
    {f : BitString n → Bool} (hSparse : (acceptingTables f).card ≤ S)
    (hHard :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := L ^ 2 / (1280 * LL)
      ∀ P : ProbabilisticB2Circuit n (2 * n + n / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (5 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (1280 * LL)
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩),
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) ∧
      ∃ v : H.seed, sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  intro L LL ℓ
  obtain ⟨H, hSeed⟩ := exists_polylogSharpHashB2_logSq hn
  exact ⟨H, hSeed, exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hSparse hHard⟩

/-- **Unconditional polylogarithmic-seed sharp obstruction magnification:**
for `n ≥ 2 ^ 128`, an explicit obstruction `IsB2Obstruction (2 * n + n / (32 * LL) + 1 + sizeD) S
target` with `|S| * (|S| - 1) * 5 * exp(-ℓ / 20480) < 1` forces a slice
`hashedObstructionTarget S target H v` on `ℓ` bits to require `B₂` and De Morgan circuit size
strictly greater than `sizeD`, with seed cardinality at most `2 ^ (4 * L ^ 7)`. -/
theorem exists_hard_hashedObstruction_polylogSeed_sharp {n sizeD : ℕ} (hn : 2 ^ 128 ≤ n)
    {S : Finset (BitString n)} {target : BitString n → Bool}
    (hObs :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      IsB2Obstruction (2 * n + n / (32 * LL) + 1 + sizeD) S target)
    (hEps :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := L ^ 2 / (1280 * LL)
      ((S.card * (S.card - 1) : ℕ) : ℝ) * (5 * Real.exp (-(ℓ : ℝ) / 20480)) < 1) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (1280 * LL)
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩),
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) ∧
      ∃ v : H.seed,
        sizeD < complexity (fullInterpretation (k := 2))
            (single (hashedObstructionTarget S target H v)) ∧
        sizeD < complexity Boolean.interpretation
            (single (hashedObstructionTarget S target H v)) := by
  intro L LL ℓ
  obtain ⟨H, hSeed⟩ := exists_polylogSharpHashB2_logSq hn
  exact ⟨H, hSeed, exists_seed_hashedObstruction_hard H hObs hEps⟩

end Cslib.MCSP.SharpMagnification
