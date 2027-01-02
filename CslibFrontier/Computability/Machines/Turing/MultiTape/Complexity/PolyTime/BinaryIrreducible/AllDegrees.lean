/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AffineDisperser.Li.Berlekamp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Computability.Complexity.AffineDisperser.Li.ShoupPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinaryIrreducible.Coprime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BinaryIrreducible.PowerOfTwo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Binary irreducibles of any positive degree

Find the maximal prime powers dividing the requested degree, construct a modulus for
each, then combine the moduli of coprime degrees. The partial degree is the product
of the prime powers consumed so far, so it never exceeds the requested degree.

## Main definitions

* `Cslib.allDegreeModulus`: a normalized coefficient list for the requested degree.

## Main results

* `Cslib.allDegreeModulus_spec`: positive requested degrees give irreducible moduli.
* `Cslib.exists_allDegreeModulus_eq_append_true`: the leading bit follows a word
  of the requested length, including at degree zero.
* `Cslib.computableInPolyTime_allDegreeModulus`: deterministic multitape evaluation
  polynomial in the unary requested degree.

## References

The assembly follows §2 of [Shoup1990] in characteristic two, using the Meyn
iteration described in [Ugolini2012] for the power of two. It does not assert
the general finite-field construction or Shoup's operation count.
-/

public section

namespace Cslib

open AffineDisperser.Li Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def subdegreeExponent (p d : ℕ) : ℕ :=
  Nat.findGreatest (fun e => p ^ e ∣ d) d

private theorem subdegreeExponent_eq {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    subdegreeExponent p d = d.factorization p := by
  apply le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hd).mp
      (Nat.findGreatest_spec (P := fun e => p ^ e ∣ d) (m := 0) (Nat.zero_le d) (by simp))
  · exact Nat.le_findGreatest (Nat.factorization_lt p hd).le
      ((hp.pow_dvd_iff_le_factorization hd).mpr le_rfl)

private def boundedSubdegree (p d : ℕ) : ℕ :=
  min d (p ^ subdegreeExponent p d)

private theorem boundedSubdegree_eq {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) :
    boundedSubdegree p d = p ^ d.factorization p := by
  simpa only [boundedSubdegree, subdegreeExponent_eq hp hd] using
    min_eq_right (Nat.ordProj_le p hd)

private theorem polyTime_subdegreeExponent :
    ComputableInPolyTime (fun q : ℕ × ℕ => subdegreeExponent q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  unfold subdegreeExponent
  refine findGreatest (snd encUnary encUnary) ?_
  let base := fst (encProd encUnary encUnary) encUnary
  have hp := unary_to_binary.comp ((fst encUnary encUnary).comp base)
  have hd := unary_to_binary.comp ((snd encUnary encUnary).comp base)
  have hpow := binary_pow' hp (snd (encProd encUnary encUnary) encUnary)
  have hmod := binary_mod' hd hpow
  simpa only [Function.comp_def, ← _root_.decide_not, Nat.not_lt, Nat.le_zero,
    Nat.dvd_iff_mod_eq_zero] using bool_not.comp (binary_pos.comp hmod)

private theorem polyTime_boundedSubdegree :
    ComputableInPolyTime (fun q : ℕ × ℕ => boundedSubdegree q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  unfold boundedSubdegree
  exact binary_min_unary' (snd encUnary encUnary) <|
    binary_pow' (unary_to_binary.comp (fst encUnary encUnary)) polyTime_subdegreeExponent

private def subdegreeBases (d : ℕ) : List ℕ :=
  (List.range (d + 1)).filter (fun p => decide (p.Prime ∧ p ∣ d))

private theorem subdegreeBases_toFinset {d : ℕ} (hd : d ≠ 0) :
    (subdegreeBases d).toFinset = d.primeFactors := by
  ext p
  simp only [subdegreeBases, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Nat.mem_primeFactors_of_ne_zero hd]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) h.2), h⟩⟩

private theorem mem_subdegreeBases {p d : ℕ} (hd : d ≠ 0) :
    p ∈ subdegreeBases d ↔ p ∈ d.primeFactors := by
  rw [← List.mem_toFinset, subdegreeBases_toFinset hd]

private theorem boundedSubdegrees_prod {d : ℕ} (hd : d ≠ 0) :
    ((subdegreeBases d).map (fun p => boundedSubdegree p d)).prod = d := by
  have hn : (subdegreeBases d).Nodup := List.nodup_range.filter _
  calc
    _ = ((subdegreeBases d).map (fun p => p ^ d.factorization p)).prod := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro p hp
      exact boundedSubdegree_eq (Nat.prime_of_mem_primeFactors ((mem_subdegreeBases hd).mp hp)) hd
    _ = d := by
      rw [← List.prod_toFinset _ hn, subdegreeBases_toFinset hd,
        ← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hd]

private theorem boundedSubdegrees_pairwise {d : ℕ} (hd : d ≠ 0) :
    ((subdegreeBases d).map (fun p => boundedSubdegree p d)).Pairwise Nat.Coprime := by
  have hn : (subdegreeBases d).Nodup := List.nodup_range.filter _
  apply List.pairwise_map.mpr
  refine hn.imp_of_mem fun {p q} hp hq hpq => ?_
  have hpp := Nat.prime_of_mem_primeFactors ((mem_subdegreeBases hd).mp hp)
  have hqq := Nat.prime_of_mem_primeFactors ((mem_subdegreeBases hd).mp hq)
  rw [boundedSubdegree_eq hpp hd, boundedSubdegree_eq hqq hd]
  exact Nat.coprime_pow_primes _ _ hpp hqq hpq

private theorem polyTime_subdegreeBases :
    ComputableInPolyTime subdegreeBases encUnary (encList encUnary) := by
  unfold subdegreeBases
  refine filterWithInput (range.comp (unary_add' id' (const 1))) ?_
  have hp := snd encUnary encUnary
  have hd := fst encUnary encUnary
  simpa only [Nat.dvd_iff_mod_eq_zero] using
    decide_and (unary_decide_prime.comp hp) ((unary_mod' hd hp).decide_eq' (const 0))

private def lowerModulus (f : List Bool) : List Bool :=
  (polyTrim f).dropLast

private theorem lowerModulus_spec {f : List Bool} (hf : polyOfBits f ≠ 0) :
    polyOfBits (lowerModulus f ++ [true]) = polyOfBits f ∧
      (lowerModulus f).length = (polyOfBits f).natDegree := by
  obtain hnil | ⟨l, hl⟩ := polyTrim_eq_nil_or_append_true f
  · exact (hf ((polyTrim_eq_nil_iff f).mp hnil)).elim
  have hlower : lowerModulus f = l := by simp [lowerModulus, hl]
  refine ⟨?_, ?_⟩
  · rw [hlower, ← hl, polyOfBits_polyTrim]
  · rw [← polyOfBits_polyTrim f, hl, natDegree_polyOfBits_append_true, hlower]

private theorem polyTime_lowerModulus : ComputableInPolyTime lowerModulus encBits encBits := by
  have h := computableInPolyTime_polyTrim
  exact (bitsTakeWithInput h (unary_sub' (length_bits.comp h) (const 1))).of_enc_eq
    fun f => congrArg encBits (List.dropLast_eq_take (l := polyTrim f))

private def IsLowerModulus (f : List Bool) : Prop :=
  Irreducible (polyOfBits (f ++ [true]))

private theorem foldLowerModuli
    (inputs : ℕ → List (List Bool)) (combine : List Bool → List Bool → List Bool)
    (hinputs : ComputableInPolyTime inputs encUnary (encList encBits))
    (hcombine : ComputableInPolyTime (fun p : List Bool × List Bool => combine p.1 p.2)
      (encProd encBits encBits) encBits)
    (hspec : ∀ {f g}, IsLowerModulus f → IsLowerModulus g → Nat.Coprime f.length g.length →
      IsLowerModulus (combine f g) ∧ (combine f g).length = f.length * g.length)
    (hirr : ∀ d f, f ∈ inputs d → IsLowerModulus f)
    (hcop : ∀ d, (inputs d).Pairwise (fun f g => Nat.Coprime f.length g.length))
    (hprod : ∀ d, ((inputs d).map List.length).prod = max 1 d) :
    ComputableInPolyTime (fun d => (inputs d).foldl combine [true]) encUnary encBits ∧
      ∀ d, IsLowerModulus ((inputs d).foldl combine [true]) ∧
        ((inputs d).foldl combine [true]).length = max 1 d := by
  have hsize : PolyBounded (fun d : ℕ => (encUnary d).length) (fun d => d + 1) :=
    polyBounded (unary_add' id' (const 1))
  let inv (_ : ℕ) (used : List (List Bool)) (f : List Bool) : Prop :=
    IsLowerModulus f ∧ f.length = (used.map List.length).prod
  have hbase (d : ℕ) : inv d [] [true] :=
    ⟨Polynomial.irreducible_of_natDegree_eq_one (natDegree_polyOfBits_append_true [true]), rfl⟩
  have hstep d used f g (hpref : used ++ [g] <+: inputs d) (hinv : inv d used f) :
      inv d (used ++ [g]) (combine f g) := by
    have hcross := (List.pairwise_append.mp ((hcop d).sublist hpref.sublist)).2.2
    have hc : Nat.Coprime f.length g.length := by
      rw [hinv.2, Nat.coprime_list_prod_left_iff]
      intro w hw
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      exact hcross a ha g (by simp)
    obtain ⟨hi, hl⟩ := hspec hinv.1 (hirr d g (hpref.subset (by simp))) hc
    refine ⟨hi, ?_⟩
    simpa only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← hinv.2] using hl
  have hbound d used f (hpref : used <+: inputs d) (hinv : inv d used f) :
      (encBits f).length ≤ d + 1 := by
    obtain ⟨rest, hrest⟩ := hpref
    have hmul : (used.map List.length).prod * (rest.map List.length).prod = max 1 d := by
      rw [← List.prod_append, ← List.map_append, hrest, hprod]
    have hpos : 0 < (rest.map List.length).prod := List.prod_pos fun w hw => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      have hi : Irreducible (polyOfBits (a ++ [true])) :=
        hirr d a (hrest ▸ List.mem_append_right _ ha)
      exact natDegree_polyOfBits_append_true a ▸ hi.natDegree_pos
    rw [encBits_apply, hinv.2]
    exact (Nat.le_mul_of_pos_right _ hpos).trans (hmul.le.trans (max_le (by omega) (by omega)))
  obtain ⟨htime, hfinal⟩ := foldl_spec hinputs (const [true]) hcombine inv hbase hstep hsize hbound
  exact ⟨htime, fun d => ⟨(hfinal d).1, (hfinal d).2.trans (hprod d)⟩⟩

private def rawSubdegreeModulus (d p : ℕ) : List Bool :=
  let w := boundedSubdegree p d
  if p = 2 then binaryPowerOfTwoIrreducibleBits w else shoupPrimePowerIrreducibleBits p w

private def subdegreeModuli (d : ℕ) : List (List Bool) :=
  (subdegreeBases d).map (fun p => lowerModulus (rawSubdegreeModulus d p))

private theorem rawSubdegreeModulus_spec {d p : ℕ} (hd : d ≠ 0) (hp : p ∈ subdegreeBases d) :
    Irreducible (polyOfBits (rawSubdegreeModulus d p)) ∧
      (polyOfBits (rawSubdegreeModulus d p)).natDegree = boundedSubdegree p d := by
  have hmem := (mem_subdegreeBases hd).mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hwidth := boundedSubdegree_eq hprime hd
  by_cases hp2 : p = 2
  · subst p
    rw [rawSubdegreeModulus, ite_eq_left rfl, hwidth]
    obtain ⟨_, hdeg, hirr⟩ := binaryPowerOfTwoIrreducibleBits_spec (d.factorization 2)
    exact ⟨hirr, hdeg⟩
  · have hp3 : 3 ≤ p := by
      have := hprime.two_le
      omega
    have hpos := (hprime.dvd_iff_one_le_factorization hd).mp (Nat.dvd_of_mem_primeFactors hmem)
    let e := d.factorization p - 1
    have he : e + 1 = d.factorization p := by
      dsimp only [e]
      omega
    obtain ⟨hirr, hdeg, _, _⟩ := shoupPrimePowerIrreducibleBits_spec (e := e) hprime hp3
    rw [rawSubdegreeModulus, ite_eq_right hp2, hwidth, ← he]
    exact ⟨hirr, hdeg⟩

private theorem lowerSubdegreeModulus_spec {d p : ℕ} (hd : d ≠ 0) (hp : p ∈ subdegreeBases d) :
    IsLowerModulus (lowerModulus (rawSubdegreeModulus d p)) ∧
      (lowerModulus (rawSubdegreeModulus d p)).length = boundedSubdegree p d := by
  obtain ⟨hi, hdeg⟩ := rawSubdegreeModulus_spec hd hp
  obtain ⟨hpoly, hlen⟩ := lowerModulus_spec hi.ne_zero
  exact ⟨by simpa only [IsLowerModulus, hpoly] using hi, hlen.trans hdeg⟩

private theorem subdegreeModuli_lengths {d : ℕ} (hd : d ≠ 0) :
    (subdegreeModuli d).map List.length =
      (subdegreeBases d).map (fun p => boundedSubdegree p d) := by
  rw [subdegreeModuli, List.map_map]
  exact List.map_congr_left fun _ hp => (lowerSubdegreeModulus_spec hd hp).2

private theorem polyTime_subdegreeModuli :
    ComputableInPolyTime subdegreeModuli encUnary (encList encBits) := by
  unfold subdegreeModuli
  refine mapWithInput polyTime_subdegreeBases (polyTime_lowerModulus.comp ?_)
  let hd := fst encUnary encUnary
  let hp := snd encUnary encUnary
  let hw := polyTime_boundedSubdegree.comp (hp.prod hd)
  exact ite_decide (hp.decide_eq' (const 2))
    (computableInPolyTime_binaryPowerOfTwoIrreducibleBits.comp hw)
    (computableInPolyTime_shoupPrimePowerIrreducibleBits.comp (hp.prod hw))

private def combineLowerModuli (f g : List Bool) : List Bool :=
  lowerModulus (binaryCoprimeIrreducibleBits f g)

private theorem combineLowerModuli_spec {f g : List Bool}
    (hf : IsLowerModulus f) (hg : IsLowerModulus g) (hc : Nat.Coprime f.length g.length) :
    IsLowerModulus (combineLowerModuli f g) ∧
      (combineLowerModuli f g).length = f.length * g.length := by
  obtain ⟨hi, hdeg, _, _⟩ := binaryCoprimeIrreducibleBits_spec hf hg hc
  obtain ⟨hpoly, hlen⟩ := lowerModulus_spec hi.ne_zero
  exact ⟨by simpa only [combineLowerModuli, IsLowerModulus, hpoly] using hi, hlen.trans hdeg⟩

private theorem subdegreeModuli_fold :
    ComputableInPolyTime (fun d => (subdegreeModuli d).foldl combineLowerModuli [true])
      encUnary encBits ∧
    ∀ d, IsLowerModulus ((subdegreeModuli d).foldl combineLowerModuli [true]) ∧
      ((subdegreeModuli d).foldl combineLowerModuli [true]).length = max 1 d := by
  have hzero : subdegreeBases 0 = [] := by decide
  refine foldLowerModuli subdegreeModuli combineLowerModuli polyTime_subdegreeModuli
    (polyTime_lowerModulus.comp computableInPolyTime_binaryCoprimeIrreducibleBits)
    combineLowerModuli_spec ?_ ?_ ?_
  · intro d f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    have hd : d ≠ 0 := by
      rintro rfl
      simp only [hzero, List.not_mem_nil] at hp
    exact (lowerSubdegreeModulus_spec hd hp).1
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [subdegreeModuli, hzero]
    exact List.pairwise_map.mp
      (show ((subdegreeModuli d).map List.length).Pairwise Nat.Coprime by
        rw [subdegreeModuli_lengths hd.ne']
        exact boundedSubdegrees_pairwise hd.ne')
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [subdegreeModuli, hzero]
    rw [subdegreeModuli_lengths hd.ne', boundedSubdegrees_prod hd.ne', max_eq_right hd]

/-- Compute the coefficients of a monic binary modulus, constant coefficient first.
At degree zero, the program returns the unit polynomial. -/
def allDegreeModulus (d : ℕ) : List Bool :=
  if d = 0 then [true] else (subdegreeModuli d).foldl combineLowerModuli [true] ++ [true]

/-- The monic output consists of exactly `d` lower coefficients and a leading one. -/
theorem exists_allDegreeModulus_eq_append_true (d : ℕ) :
    ∃ l : List Bool, l.length = d ∧ allDegreeModulus d = l ++ [true] := by
  by_cases hd : d = 0
  · subst d
    exact ⟨[], rfl, rfl⟩
  rw [allDegreeModulus, ite_eq_right hd]
  exact ⟨_, (subdegreeModuli_fold.2 d).2.trans (max_eq_right (Nat.pos_of_ne_zero hd)), rfl⟩

/-- The returned bits are normalized and encode a polynomial of the requested degree.
That polynomial is irreducible at every positive degree. -/
theorem allDegreeModulus_spec (d : ℕ) :
    (d ≠ 0 → Irreducible (polyOfBits (allDegreeModulus d))) ∧
      (polyOfBits (allDegreeModulus d)).natDegree = d ∧
      polyTrim (allDegreeModulus d) = allDegreeModulus d ∧ (allDegreeModulus d).length = d + 1 := by
  have hirr (hd : d ≠ 0) : Irreducible (polyOfBits (allDegreeModulus d)) := by
    rw [allDegreeModulus, ite_eq_right hd]
    exact (subdegreeModuli_fold.2 d).1
  obtain ⟨l, hl, he⟩ := exists_allDegreeModulus_eq_append_true d
  refine ⟨hirr, ?_⟩
  rw [he]
  exact ⟨(natDegree_polyOfBits_append_true l).trans hl, polyTrim_append_true l, by simp [hl]⟩

/-- A deterministic multitape machine computes the modulus in time polynomial in the
unary degree, including the prime-power search and all field setup. -/
@[fun_prop]
theorem computableInPolyTime_allDegreeModulus :
    ComputableInPolyTime allDegreeModulus encUnary encBits :=
  ite_decide (id'.decide_eq' (const 0)) (const [true])
    (bitsAppend subdegreeModuli_fold.1 (const [true]))

end Cslib
