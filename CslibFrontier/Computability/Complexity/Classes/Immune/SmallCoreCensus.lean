/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Immune.CoreSize
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith

/-!
# Complete languages with small polynomial complexity cores

For any real `ε > 0`, each of `NP`, `E`, and `EXP` contains a polynomial-time many-one complete
binary language all of whose polynomial complexity cores have census strictly below `2^(n^ε)`
for all sufficiently large `n`. The threshold can depend on the core.

The proof uses the exact image of a certified polynomial padding map, not all sufficiently long
words. Outside its range one can reject in polynomial time, so that only finitely many points of
any core lie there. Within the range, unpadding injects words of length at most `n` into words
of length at most the integer `k`th root of `n`, where `k` is the padding degree.

The witness uses the library's framed encoding with `(|x| + 1)^k` padding bits rather than the
paper's suffix convention. The paper's `E₂` is `EXP`. Its cores quantify over consistent partial
machines; for the decidable witnesses the clocked same-answer sets in `P` give the equivalent
total-decider formulation `IsPolyTimeCore` in the native multitape model.

## Main results

* `exists_npComplete_census_lt`, `exists_polyTimeComplete_E_census_lt`,
  `exists_polyTimeComplete_EXP_census_lt`: the three complete-language witnesses.

## References

* [D. W. Juedes and J. H. Lutz, *The complexity and distribution of hard problems*][JuedesLutz1995],
  Theorem 4.11, p. 14 of the [author typescript](https://jacklutz.com/=PAPERS/cdhp.pdf#page=14).
-/

public section

namespace Cslib.Complexity

open Cslib.Encoding (delimit undelimit)
open Cslib.Logic.PL Filter Turing.MultiTapeTM

private def censusPad (k : ℕ) (x : List Bool) : List Bool :=
  delimit x ++ List.replicate ((x.length + 1) ^ k) true

private theorem undelimit_censusPad (k : ℕ) (x : List Bool) :
    undelimit (censusPad k x) = x :=
  Cslib.Encoding.undelimit_delimit_append _ _

private theorem mem_censusPad_image_iff {k : ℕ} {A : Set (List Bool)} {w : List Bool} :
    w ∈ censusPad k '' A ↔ censusPad k (undelimit w) = w ∧ undelimit w ∈ A := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [undelimit_censusPad]
    exact ⟨rfl, hx⟩
  · rintro ⟨hw, hA⟩
    exact ⟨undelimit w, hA, hw⟩

private def censusPadGuard (k : ℕ) (w : List Bool) : Bool :=
  decide (censusPad k (undelimit w) = w)

private theorem computableInPolyTime_censusPad {k : ℕ} (hk : 1 ≤ k) :
    ComputableInPolyTime (censusPad k) encBits encBits :=
  (computableInO_polynomialPadding hk).computableInPolyTime
    ⟨fun n => (n + 1) ^ (2 * k), by fun_prop, fun _ => le_rfl⟩
    ⟨fun n => (n + 1) ^ k, by fun_prop, fun _ => le_rfl⟩

private theorem computableInPolyTime_censusUnpad :
    ComputableInPolyTime undelimit encBits encBits :=
  ComputableInOWithOutput.undelimit.computableInPolyTime
    ⟨id, by fun_prop, fun _ => le_rfl⟩ ⟨id, by fun_prop, fun _ => le_rfl⟩

private theorem computableInPolyTime_censusPadGuard {k : ℕ} (hk : 1 ≤ k) :
    ComputableInPolyTime (censusPadGuard k) encBits encBool :=
  ComputableInDegree.eqWords.computableInPolyTime.comp
    (((computableInPolyTime_censusPad hk).comp computableInPolyTime_censusUnpad).prod
      ComputableInPolyTime.id')

private theorem range_censusPad_mem_P {k : ℕ} (hk : 1 ≤ k) :
    Set.range (censusPad k) ∈ P encBits := by
  refine ⟨censusPadGuard k, computableInPolyTime_censusPadGuard hk, fun w => ?_⟩
  rw [censusPadGuard, decide_eq_true_eq]
  constructor
  · rintro ⟨x, rfl⟩
    rw [undelimit_censusPad]
  · exact fun hw => ⟨undelimit w, hw⟩

example : censusPad 2 [] = [false, true] ∧ censusPadGuard 2 [false, true] = true := by
  decide

example : decide (((undelimit [true]).length + 1) ^ 2 ≤ [true].length) = true ∧
    censusPadGuard 2 [true] = false ∧ censusPadGuard 2 [false, false] = false ∧
    censusPadGuard 2 [false, true, true] = false := by
  decide

private theorem polyTimeReducible_censusPad_image {k : ℕ} (hk : 1 ≤ k) (A : Set (List Bool)) :
    PolyTimeReducible encBits encBits A (censusPad k '' A) := by
  refine ⟨censusPad k, computableInPolyTime_censusPad hk, fun x => ?_⟩
  rw [mem_censusPad_image_iff, undelimit_censusPad]
  simp

private theorem censusPad_image_mem_NP {A : Set (List Bool)} {k : ℕ} (hk : 1 ≤ k)
    (hA : A ∈ NP encBits) : censusPad k '' A ∈ NP encBits := by
  have hpre : undelimit ⁻¹' A ∈ NP encBits :=
    PolyTimeReducible.mem_NP ⟨undelimit, computableInPolyTime_censusUnpad, fun _ => Iff.rfl⟩ hA
  refine mem_NP_of_guard (computableInPolyTime_censusPadGuard hk) hpre fun w => ?_
  rw [mem_censusPad_image_iff, censusPadGuard, decide_eq_true_eq, Set.mem_preimage]

private theorem censusPad_image_mem_E {A : Set (List Bool)} {k : ℕ} (hk : 1 ≤ k)
    (hA : A ∈ E encBits) : censusPad k '' A ∈ E encBits := by
  classical
  obtain ⟨c, hA⟩ := mem_E_iff.mp hA
  obtain ⟨T, _, hT, _, hguard⟩ := (computableInPolyTime_censusPadGuard hk).exists_computableInO
  obtain ⟨a, d, had⟩ := hT.exists_le
  have hp : PolynomiallyBounded (fun n : ℕ => a * (n + 1) ^ d + n) := by fun_prop
  obtain ⟨C, hC⟩ := hp.exists_le_mul_two_pow
  let m := max c 1
  have hdec := hguard.ite
    ((computableInO_indicator_of_mem_DTIME hA).comp ComputableInOWithOutput.undelimit)
    (ComputableInOWithOutput.const (encIn := encBits) (encMid := encBool) false)
  have hset : censusPad k '' A =
      {w | (if censusPadGuard k w then indicator A (undelimit w) else false) = true} := by
    ext w
    rw [mem_censusPad_image_iff]
    by_cases hw : censusPad k (undelimit w) = w <;> simp [censusPadGuard, hw, indicator]
  rw [hset]
  refine mem_E_iff.mpr ⟨m, DTIME_mono_of_le_mul_add (C := C + 1) (fun _ => Nat.le_add_right _ _)
    (setOf_mem_DTIME_of_computableInO (t := fun n => (C + 1) * 2 ^ (m * n)) hdec ?_)⟩
  intro w
  have hpoly : a * (w.length + 1) ^ d + w.length ≤ C * 2 ^ (m * w.length) :=
    (hC w.length).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
        simpa only [one_mul] using Nat.mul_le_mul_right w.length (le_max_right c 1))))
  have hexp : 2 ^ (c * (undelimit w).length) ≤ 2 ^ (m * w.length) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (le_max_left c 1) (length_undelimit_le w))
  have htime := had w
  simp only [encBits_apply, Nat.add_mul, Nat.one_mul] at htime ⊢
  have hbase := (Nat.add_le_add_right htime w.length).trans hpoly
  split
  · simpa only [Nat.add_assoc] using Nat.add_le_add hbase hexp
  · exact hbase.trans (Nat.le_add_right _ _)

private theorem census_range_censusPad_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    census encBits (Set.range (censusPad k)) n ≤ 2 ^ (Nat.nthRoot k n + 1) := by
  calc
    _ ≤ census encBits Set.univ (Nat.nthRoot k n) := by
      rw [← Nat.cast_le (α := ℕ∞), census_eq_encard, census_eq_encard]
      refine Set.encard_le_encard_of_injOn (f := undelimit) ?_ ?_
      · intro w hw
        obtain ⟨x, rfl⟩ := hw.1
        refine ⟨Set.mem_univ _, ?_⟩
        rw [encBits_apply, undelimit_censusPad]
        apply (Nat.le_succ x.length).trans ((Nat.le_nthRoot_iff (by omega : k ≠ 0)).2 ?_)
        have hlength : (censusPad k x).length ≤ n := hw.2
        simp only [censusPad, List.length_append, List.length_replicate] at hlength
        exact (Nat.le_add_left ((x.length + 1) ^ k) (delimit x).length).trans hlength
      · intro w hw z hz heq
        obtain ⟨x, rfl⟩ := hw.1
        obtain ⟨y, rfl⟩ := hz.1
        simpa only [undelimit_censusPad] using congrArg (censusPad k) heq
    _ ≤ _ := by rw [census_univ_encBits]; exact Nat.sub_le _ _

private theorem census_lt_of_isPolyTimeCore_censusPad {A K : Set (List Bool)} {k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hdegree : (k : ℝ)⁻¹ < ε)
    (hdec : IsDecidable (censusPad k '' A) encBits)
    (hK : IsPolyTimeCore encBits (censusPad k '' A) K) :
    ∀ᶠ n : ℕ in atTop, (census encBits K n : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  let R := Set.range (censusPad k)
  let F := K \ R
  have hR : Rᶜ ∈ P encBits := compl_mem_P (range_censusPad_mem_P hk)
  have hsub : Rᶜ ⊆ (censusPad k '' A)ᶜ := by
    rintro w hw ⟨x, _, rfl⟩
    exact hw ⟨x, rfl⟩
  have hF : F.Finite :=
    ((isComplexityCore_iff.mp (hK.isComplexityCore hdec)) Rᶜ hR (.inr hsub)).subset
      (fun _ hw => ⟨hw.2, hw.1⟩)
  have hcover : K ⊆ R ∪ F := by
    intro w hw
    by_cases hr : w ∈ R
    · exact Or.inl hr
    · exact Or.inr ⟨hw, hr⟩
  have hgrowth := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.eventually_mul_rpow_add_le_rpow hdegree hε 1 3)
  filter_upwards [eventually_ge_atTop (F.ncard ^ k), hgrowth] with n hn hg
  let r := Nat.nthRoot k n
  have hk0 : k ≠ 0 := by omega
  have hFr : F.ncard ≤ r := (Nat.le_nthRoot_iff hk0).2 hn
  have hcountF : census encBits F n ≤ F.ncard := by
    rw [← Nat.cast_le (α := ℕ∞), census_eq_encard, hF.cast_ncard_eq]
    exact Set.encard_le_encard (fun _ hw => hw.1)
  have hFsmall : census encBits F n ≤ 2 ^ (r + 1) :=
    hcountF.trans (hFr.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))))
  have hKsmall : census encBits K n ≤ 2 ^ (r + 2) := calc
    _ ≤ census encBits R n + census encBits F n :=
      (census_subset hcover n).trans (census_union_le R F n)
    _ ≤ 2 ^ (r + 1) + 2 ^ (r + 1) := Nat.add_le_add (census_range_censusPad_le hk n) hFsmall
    _ = _ := by
      rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ (2 : ℕ) (r + 1), Nat.mul_two]
  have hlt : (r : ℝ) + 2 < (n : ℝ) ^ ε := by
    have hr := Nat.cast_nthRoot_le_rpow k n hk0
    change (r : ℝ) ≤ (n : ℝ) ^ ((k : ℝ)⁻¹) at hr
    change 1 * (n : ℝ) ^ ((k : ℝ)⁻¹) + 3 ≤ (n : ℝ) ^ ε at hg
    linarith
  calc
    _ ≤ (2 : ℝ) ^ (r + 2 : ℕ) := by exact_mod_cast hKsmall
    _ = (2 : ℝ) ^ ((r : ℝ) + 2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using (Real.rpow_natCast (2 : ℝ) (r + 2)).symm
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt

private theorem exists_censusPad_degree {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ)⁻¹ < ε := by
  let k := ⌈2 / ε⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : (2 : ℝ) / ε ≤ k := Nat.le_ceil _
  have hmul := (div_le_iff₀ hε).mp hle
  refine ⟨k, hk, ?_⟩
  rw [← one_div, div_lt_iff₀ hkR]
  nlinarith

/-- **NP witness for Juedes–Lutz, Theorem 4.11:** for each positive `ε`, some `NP`-complete
binary language has every polynomial complexity core of census strictly below `2^(n^ε)` for all
sufficiently large `n`. -/
theorem exists_npComplete_census_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set (List Bool), NPComplete encBits B ∧
      ∀ K, IsPolyTimeCore encBits B K →
        ∀ᶠ n : ℕ in atTop, (census encBits K n : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  obtain ⟨k, hk, hdegree⟩ := exists_censusPad_degree hε
  let D : Decoder encCNF := .list (.list (.pair .nat .bool))
  let A := D.decode ⁻¹' SAT
  have hA : NPComplete encBits A := CookLevin.SAT_npComplete.preimage_decode D
  have hB := censusPad_image_mem_NP hk hA.1
  refine ⟨censusPad k '' A, ⟨hB, hA.2.trans (polyTimeReducible_censusPad_image hk A)⟩,
    fun _ hK => ?_⟩
  exact census_lt_of_isPolyTimeCore_censusPad hk hε hdegree
    (isDecidable_of_mem_EXP (NP_subset_EXP hB)) hK

/-- **E witness for Juedes–Lutz, Theorem 4.11:** for each positive `ε`, some `E`-complete
binary language has every polynomial complexity core of census strictly below `2^(n^ε)` for all
sufficiently large `n`. -/
theorem exists_polyTimeComplete_E_census_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set (List Bool), PolyTimeComplete @E encBits B ∧
      ∀ K, IsPolyTimeCore encBits B K →
        ∀ᶠ n : ℕ in atTop, (census encBits K n : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  obtain ⟨k, hk, hdegree⟩ := exists_censusPad_degree hε
  have hB := censusPad_image_mem_E hk BoundedHalting.mem_E
  refine ⟨censusPad k '' BoundedHalting, ⟨hB, BoundedHalting.polyTimeHard_E.trans
    (polyTimeReducible_censusPad_image hk BoundedHalting)⟩, fun _ hK => ?_⟩
  exact census_lt_of_isPolyTimeCore_censusPad hk hε hdegree (isDecidable_of_mem_E hB) hK

/-- **EXP witness for Juedes–Lutz, Theorem 4.11:** for each positive `ε`, some `EXP`-complete
binary language has every polynomial complexity core of census strictly below `2^(n^ε)` for all
sufficiently large `n`. -/
theorem exists_polyTimeComplete_EXP_census_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Set (List Bool), PolyTimeComplete @EXP encBits B ∧
      ∀ K, IsPolyTimeCore encBits B K →
        ∀ᶠ n : ℕ in atTop, (census encBits K n : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  obtain ⟨k, hk, hdegree⟩ := exists_censusPad_degree hε
  have hB := censusPad_image_mem_E hk BoundedHalting.mem_E
  refine ⟨censusPad k '' BoundedHalting, ⟨E_subset_EXP hB, BoundedHalting.polyTimeHard_EXP.trans
    (polyTimeReducible_censusPad_image hk BoundedHalting)⟩, fun _ hK => ?_⟩
  exact census_lt_of_isPolyTimeCore_censusPad hk hε hdegree (isDecidable_of_mem_E hB) hK

end Cslib.Complexity
