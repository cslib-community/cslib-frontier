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
public import CslibFrontier.Computability.MCSP.SharpMagnification
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogSharpHash
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Tactic.EncLen

/-!
# Conditional complexity consequences of sharp hashes

A step after CLY22 (not that theorem). The class implications require a verifier
for the hashed slices and a probabilistic circuit lower bound. The fixed-length
construction supplies neither hypothesis. The explicit endpoints remain open (#14011).

Exponential padding occurs only in the pullback to NEXP. For a fixed polynomial
bound the NP argument uses the actual length of an arbitrary suffix, possibly empty.
The last two results use the fixed-length polylogarithmic-seed construction directly.
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.MCSP.Restrictions Cslib.BitString Turing.MultiTapeTM
open scoped NNReal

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
  · rw [List.getElem_append_left (by enc_len [List.length_ofFn]),
      getElem_delimit (u ++ List.ofFn y) j (by enc_len [List.length_ofFn])]
    simp only [List.length_append, List.length_ofFn, Boolean.substitute, delimitInfixWiring]
    by_cases h₁ : j < 2 * (u.length + ℓ)
    · simp only [h₁, dite_true]
      split_ifs with hmod hdiv
      · simp
      · simp [List.getElem_append_left hdiv]
      · simp [List.getElem_append_right (Nat.not_lt.mp hdiv)]
    · obtain rfl : j = 2 * (u.length + ℓ) := by omega
      simp
  · rw [List.getElem_append_right (by enc_len [List.length_ofFn])]
    simp [Boolean.substitute, delimitInfixWiring, show ¬j < 2 * (u.length + ℓ) by omega,
      show j ≠ 2 * (u.length + ℓ) by omega, length_delimit]

/-- Hardwiring a framed prefix `u` and suffix `w` around `ℓ` input bits (`delimit (u ++ y) ++ w`)
adds at most two De Morgan gates compared to the slice at length
`2 * (u.length + ℓ) + 1 + w.length`. -/
private theorem complexity_slice_hardwire_delimit_le (L : Language Bool) (u w : List Bool) {ℓ : ℕ}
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


section ExponentialPadding

variable {B : Set (List Bool)} (hB : B ∈ Complexity.NP encBits)
    {padExp : ℕ → ℕ} (hpad : ComputableInPolyTime padExp encUnary encUnary)
    (hle : ∀ m, m ≤ padExp m)
    (hard : ∀ c : ℕ, ∃ (n ℓ sizeH S p : ℕ) (ε : ℝ≥0)
      (H : AlmostUniversalHashB2 n ℓ sizeH ε) (f : BitString n → Bool)
      (pre : H.seed → List Bool),
      (acceptingTables f).card ≤ S ∧
      (∀ v, (pre v).length = p) ∧
      (∀ v (y : BitString ℓ), hashedImage f H v y = true ↔
        Encoding.delimit (pre v ++ List.ofFn y) ++
          List.replicate (2 ^ padExp (p + ℓ)) true ∈ B) ∧
      ∀ P : ProbabilisticB2Circuit n (sizeH + (c * (p + ℓ + 1) ^ c + 2)),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (ε : ℝ)))

include hB hpad hle hard in
/-- A step after CLY22 (not that theorem). If a single padded NP language realizes
hashed images with the indicated hardness for every polynomial, then NEXP has no
polynomial circuit bound. The required uniform realization remains open (#14011). -/
theorem not_NEXP_subset_PPoly_of_uniformSharpHash_hard :
    ¬ (Complexity.NEXP encBits ⊆ Boolean.PPolyOn encBits) := by
  intro hSub
  let A := (fun a : List Bool =>
    Encoding.delimit a ++ List.replicate (2 ^ padExp a.length) true) ⁻¹' B
  have ha : A ∈ Complexity.NEXP encBits :=
    Complexity.preimage_pad_mem_NEXP (enc := encBits) hB hpad hle
  obtain ⟨c, hSize⟩ := Boolean.mem_PPoly_iff_exists_mem_SIZE.mp
    (Boolean.mem_PPolyOn_encBits_iff.mp (hSub ha))
  obtain ⟨n, ℓ, sizeH, S, p, ε, H, f, pre, hs, hp, agrees, hhard⟩ := hard c
  obtain ⟨v, hgt⟩ := exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hs hhard
  have hUpper := Boolean.complexity_le_of_append_take (A : Language Bool) (pre v)
    (le_refl ℓ) (f := hashedImage f H v) fun y => by
      rw [List.take_of_length_le (by simp)]
      change _ ↔ Encoding.delimit (pre v ++ List.ofFn y) ++
        List.replicate (2 ^ padExp (pre v ++ List.ofFn y).length) true ∈ B
      rw [List.length_append, List.length_ofFn, hp]
      exact agrees v y
  rw [hp] at hUpper
  exact hgt.not_ge (hUpper.trans (Nat.add_le_add_right (hSize (p + ℓ)) 2))

include hB hpad hle hard in
/-- A step after CLY22 (not that theorem). The same verifier and hardness hypotheses
separate P from NEXP. Their realization remains open (#14011). -/
theorem P_ne_NEXP_of_uniformSharpHash_hard :
    Complexity.P encBits ≠ Complexity.NEXP encBits := by
  intro hEq
  exact not_NEXP_subset_PPoly_of_uniformSharpHash_hard hB hpad hle hard
    (hEq ▸ Boolean.P_subset_PPolyOn)

end ExponentialPadding

/-- A step after CLY22 (not that theorem). For an NP language realizing the hashed
slices with a fixed suffix, hardness at the actual framed input length rules out
the stated size bound. There is no lower bound on the padding length. The explicit
family and the verifier are still needed for the asymptotic result (#14011). -/
theorem not_NP_subset_SIZE_pow_of_uniformSharpHash_hard {n ℓ sizeH S p : ℕ} {ε : ℝ≥0}
    (H : AlmostUniversalHashB2 n ℓ sizeH ε) {f : BitString n → Bool}
    (hs : (acceptingTables f).card ≤ S) (pre : H.seed → List Bool)
    (hp : ∀ v, (pre v).length = p) (suffix : List Bool)
    {B : Set (List Bool)} (hB : B ∈ Complexity.NP encBits)
    (agrees : ∀ v (y : BitString ℓ), hashedImage f H v y = true ↔
      Encoding.delimit (pre v ++ List.ofFn y) ++ suffix ∈ B)
    (C k : ℕ) (hHard :
      let M := 2 * (p + ℓ) + 1 + suffix.length
      ∀ P : ProbabilisticB2Circuit n (sizeH + (C * (M + 1) ^ k + 2)),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (ε : ℝ))) :
    ¬ ∀ A ∈ Complexity.NP encBits,
      (A : Language Bool) ∈ Boolean.SIZE (fun m => C * (m + 1) ^ k) := by
  intro hAll
  obtain ⟨v, hgt⟩ := exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hs hHard
  have hUpper := complexity_slice_hardwire_delimit_le (B : Language Bool) (pre v) suffix (agrees v)
  rw [hp] at hUpper
  exact hgt.not_ge (hUpper.trans (Nat.add_le_add_right (hAll B hB _) 2))

/-- A step after CLY22 (not that theorem). At one length, assuming one-sided hardness,
a sparse function yields a hard hashed image with a short seed. The explicit uniform
construction remains open (#14011). -/
theorem exists_hard_hashedImage_polylogSeed_sharp {n S sizeD : ℕ} (hn : 32768 ≤ Nat.log 2 n)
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
    5 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩),
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) ∧
      ∃ v : H.seed, sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  intro L LL ℓ
  obtain ⟨herr, H, hSeed⟩ := exists_polylogSharpHashB2_logSq hn
  exact ⟨herr, H, hSeed, exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hSparse hHard⟩


/-- A step after CLY22 (not that theorem). A fixed-length obstruction with sufficiently
small collision error gives a hard hashed target. Uniformity remains open (#14011). -/
theorem exists_hard_hashedObstruction_polylogSeed_sharp {n sizeD : ℕ} (hn : 32768 ≤ Nat.log 2 n)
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
    5 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩),
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) ∧
      ∃ v : H.seed,
        sizeD < complexity (fullInterpretation (k := 2))
            (single (hashedObstructionTarget S target H v)) ∧
        sizeD < complexity Boolean.interpretation
            (single (hashedObstructionTarget S target H v)) := by
  intro L LL ℓ
  obtain ⟨herr, H, hSeed⟩ := exists_polylogSharpHashB2_logSq hn
  exact ⟨herr, H, hSeed, exists_seed_hashedObstruction_hard H hObs hEps⟩

end Cslib.MCSP.SharpMagnification
