/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.GaussRabin
import CslibFrontier.Foundations.Data.Code.CodeEnsemble
import Mathlib.FieldTheory.Finite.Basic

/-!
# The ensemble of shortened cyclic codes

For each monic irreducible polynomial `f` of degree `m` over `F = GF(q)`, the words of length `n`
whose polynomial is a multiple of `f` form a linear code of dimension `n - m`. This is
`Cslib.Code.BerlekampMasseyBCHForney.cyclicCodeOfGen n f`, whose generator matrix is
`cyclicGeneratorMatrix n f`; the polynomial `f` does not have to divide `X ^ n - 1`. Unless `f = X`
the code is a shortened cyclic code. Distinct `f` give distinct codes when `m < n`, there are about
`q ^ m / m` of them, and a nonzero word lies in at most `(n - 1) / m`, because its polynomial has
degree less than `n` and distinct monic irreducible divisors are coprime. The ensemble therefore
contains codes that attain the Gilbert–Varshamov bound.

## Main results

* `Cslib.Code.rate_cyclicCodeOfGen`: every code in the ensemble has rate `1 - m / n`.
* `Cslib.Code.exists_cyclicCodeOfGen_eq_shortenLinear`: the codes are shortened cyclic codes.
* `Cslib.Code.injOn_cyclicCodeOfGen`: distinct polynomials give distinct codes.
* `Cslib.Code.card_filter_mem_cyclicCodeOfGen_le`: a nonzero word is in at most `(n - 1) / m`
  codes.
* `Cslib.Code.exists_card_filter_mem_cyclicCodeOfGen_eq`: that bound is attained whenever the
  ensemble has enough members.
* `Cslib.Code.exists_le_minDist_cyclicCodeOfGen`: the Gilbert–Varshamov argument for the ensemble.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 12.10, pp. 388–389][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial BerlekampMasseyBCHForney
open Cslib.FieldTheory.OreStickelberger

variable {F : Type*} [Field F] {n m : ℕ}

section Word

/-- A polynomial of degree less than `n` is the polynomial of some word of length `n`. -/
private theorem exists_wordToPolyF_eq {p : F[X]} (hp : p = 0 ∨ p.natDegree < n) :
    ∃ w : Fin n → F, wordToPolyF w = p :=
  ⟨_, wordToPolyF_polyToWordF_eq_self hp⟩

private theorem wordToPolyF_ne_zero {w : Fin n → F} (hw : w ≠ 0) : wordToPolyF w ≠ 0 := fun h =>
  hw (wordToPolyF_injective (h.trans (by simp [wordToPolyF])))

private theorem wordToPolyF_extend_castLEEmb {N : ℕ} (hN : n ≤ N) (c : Fin n → F) :
    wordToPolyF (extend (Fin.castLEEmb hN) c) = wordToPolyF c := by
  ext k
  rw [wordToPolyF_coeff, wordToPolyF_coeff]
  by_cases hk : k < n
  · rw [dite_eq_left (hk.trans_le hN), dite_eq_left hk]
    exact extend_emb (Fin.castLEEmb hN) c ⟨k, hk⟩
  · rw [dite_eq_right hk]
    split_ifs with hkN
    · refine extend_of_notMem _ _ ?_
      intro i hi
      exact hk ((congrArg Fin.val hi).symm.trans_lt i.isLt)
    · rfl

end Word

/-- [Roth2006], Problem 12.10(1), p. 388: the code of multiples of a polynomial of degree
`m ≤ n`, `f ≠ 0`, has rate `1 - m / n`. -/
theorem rate_cyclicCodeOfGen [Fintype F] {f : F[X]} (hf : f ≠ 0) (hn : 0 < n)
    (hfn : f.natDegree ≤ n) :
    rate (cyclicCodeOfGen n f : Set (Fin n → F)) = 1 - (f.natDegree : ℝ) / n := by
  rw [rate_linearCode_eq_finrank_div_card (by rwa [Fintype.card_fin]),
    finrank_cyclicCodeOfGen n f hf, Fintype.card_fin, Nat.cast_sub hfn, sub_div,
    div_self (by exact_mod_cast hn.ne')]

/-- [Roth2006], Problem 12.10(2), p. 388: for an irreducible polynomial `f` other than a multiple
of `X`, the code of multiples of `f` is obtained by shortening a cyclic code with the same
generator polynomial `f`, which divides `X ^ N - 1`. -/
theorem exists_cyclicCodeOfGen_eq_shortenLinear [Finite F] {f : F[X]} (hf : Irreducible f)
    (hX : ¬ f ∣ X) (n : ℕ) :
    ∃ N, ∃ hN : n ≤ N, 0 < N ∧ f ∣ X ^ N - 1 ∧
      cyclicCodeOfGen n f = shortenLinear (cyclicCodeOfGen N f) (Fin.castLEEmb hN) := by
  have : Fact (Irreducible f) := ⟨hf⟩
  have : Module.Finite F (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite F
  have := Fintype.ofFinite (AdjoinRoot f)
  have hroot : AdjoinRoot.root f ≠ 0 := by
    rw [← AdjoinRoot.mk_X, Ne, AdjoinRoot.mk_eq_zero]
    exact hX
  set e := Fintype.card (AdjoinRoot f) - 1
  have he : 0 < e := Nat.sub_pos_of_lt Fintype.one_lt_card
  refine ⟨e * (n + 1), (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ he), by positivity, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, AdjoinRoot.mk_X, pow_mul,
      FiniteField.pow_card_sub_one_eq_one _ hroot, one_pow, sub_self]
  · ext c
    rw [mem_shortenLinear, mem_cyclicCodeOfGen_iff, mem_cyclicCodeOfGen_iff,
      wordToPolyF_extend_castLEEmb]

variable [Fintype F] [DecidableEq F]

/-- [Roth2006], Problem 12.10(3), p. 388: distinct monic irreducible polynomials of degree
`m < n` give distinct codes of length `n`. -/
theorem injOn_cyclicCodeOfGen (hm : m < n) :
    Set.InjOn (cyclicCodeOfGen n : F[X] → _) (monicIrredOfDeg F m) := by
  intro f hf g hg h
  obtain ⟨hfm, hfd, hfi⟩ := (mem_monicIrredOfDeg_iff F m f).mp hf
  obtain ⟨hgm, -, hgi⟩ := (mem_monicIrredOfDeg_iff F m g).mp hg
  obtain ⟨w, hw⟩ := exists_wordToPolyF_eq (p := f) (.inr (hfd.trans_lt hm))
  have hmem : w ∈ cyclicCodeOfGen n g := h ▸ (mem_cyclicCodeOfGen_iff f w).mpr hw.symm.dvd
  by_contra hne
  refine hgi.not_isUnit ((isCoprime_of_monic_irreducible_ne hfm hfi hgm hgi hne).isUnit_of_dvd' ?_
    dvd_rfl)
  exact hw ▸ (mem_cyclicCodeOfGen_iff g w).mp hmem

open Classical in
/-- [Roth2006], Problem 12.10(5), p. 388: a nonzero word of length `n` lies in at most
`(n - 1) / m` codes of the ensemble. -/
theorem card_filter_mem_cyclicCodeOfGen_le (hm : 0 < m) {w : Fin n → F} (hw : w ≠ 0) :
    #{f ∈ monicIrredOfDeg F m | w ∈ cyclicCodeOfGen n f} ≤ (n - 1) / m := by
  simp only [mem_cyclicCodeOfGen_iff]
  rw [Nat.le_div_iff_mul_le hm]
  refine (card_filter_monicIrredOfDeg_dvd_mul_le F (wordToPolyF_ne_zero hw) m).trans ?_
  exact Nat.le_sub_one_of_lt
    ((natDegree_lt_iff_degree_lt (wordToPolyF_ne_zero hw)).mpr (wordToPolyF_degree_lt w))

open Classical in
/-- [Roth2006], Problem 12.10(5), p. 388: some nonzero word lies in `(n - 1) / m` codes of the
ensemble, or in every code if the ensemble has fewer members than that. Its polynomial is the
product of that many distinct members. -/
theorem exists_card_filter_mem_cyclicCodeOfGen_eq (hm : 0 < m) (hn : 0 < n) :
    ∃ w : Fin n → F, w ≠ 0 ∧ #{f ∈ monicIrredOfDeg F m | w ∈ cyclicCodeOfGen n f} =
      min #(monicIrredOfDeg F m) ((n - 1) / m) := by
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := monicIrredOfDeg F m)
    (n := min #(monicIrredOfDeg F m) ((n - 1) / m)) (min_le_left _ _)
  have hmem {f : F[X]} (hf : f ∈ T) := (mem_monicIrredOfDeg_iff F m f).mp (hT hf)
  have hmonic : (∏ f ∈ T, f).Monic := monic_prod_of_monic _ _ fun f hf => (hmem hf).1
  have hdeg : (∏ f ∈ T, f).natDegree < n := by
    rw [natDegree_prod_of_monic _ _ fun f hf => (hmem hf).1,
      sum_congr rfl fun f hf => (hmem hf).2.1, sum_const, smul_eq_mul, hTc]
    have := (Nat.mul_le_mul_right m (min_le_right #(monicIrredOfDeg F m) ((n - 1) / m))).trans
      (Nat.div_mul_le_self (n - 1) m)
    omega
  obtain ⟨w, hw⟩ := exists_wordToPolyF_eq (.inr hdeg)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hmonic.ne_zero (hw.symm.trans (by simp [wordToPolyF]))
  refine ⟨w, hw0, le_antisymm
    (le_min (card_filter_le _ _) (card_filter_mem_cyclicCodeOfGen_le hm hw0)) ?_⟩
  rw [← hTc]
  refine card_le_card fun f hf => mem_filter.mpr ⟨hT hf, ?_⟩
  rw [mem_cyclicCodeOfGen_iff, hw]
  exact dvd_prod_of_mem _ hf

/-- [Roth2006], Problem 12.10(6), pp. 388–389: if `(n - 1) * (V - 1) ≤ q ^ m - m * q ^ (m / 2)`,
where `V` is the volume of the Hamming ball of radius `d - 1`, then some code in the ensemble has
minimum distance at least `d`. The exponent `m / 2` is rounded down, so this hypothesis is implied
by the one with a real exponent. All codes have redundancy `m`, so up to the factor `n - 1` and a
lower-order term this is the condition of the Gilbert–Varshamov bound. -/
theorem exists_le_minDist_cyclicCodeOfGen (hm : 0 < m) {d : ℕ}
    (hd : (n - 1) * (#{w : Fin n → F | hammingNorm w ≤ d - 1} - 1) +
      m * Fintype.card F ^ (m / 2) ≤ Fintype.card F ^ m) :
    ∃ f ∈ monicIrredOfDeg F m, (d : ℕ∞) ≤ minDist (cyclicCodeOfGen n f : Set (Fin n → F)) := by
  classical
  exact exists_le_minDist_of_multiplicity_le
    (fun w hw => card_filter_mem_cyclicCodeOfGen_le hm hw)
    (div_mul_lt_card_monicIrredOfDeg F hm hd)

end Cslib.Code
