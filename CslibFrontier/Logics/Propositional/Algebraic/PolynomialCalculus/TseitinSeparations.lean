/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Tseitin
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Space
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinCharTwoSize
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Nullstellensatz
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SizeDegree
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential PC, PCR, and NS Tseitin size bounds and characteristic-2 separations

Combines the linear Tseitin degree lower bounds over fields of characteristic other than `2`
(`Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree` and
`Cslib.Logic.PL.Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree`, after
[BussGrigorievImpagliazzoPitassi2001]), the polynomial calculus size–degree tradeoff
(`Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size`, after [ImpagliazzoPudlakSgall1999]), the
characteristic-2 `NS` and `PCR` polynomial-size upper bounds
(`CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Tseitin`,
`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.TseitinCharTwoSize`, on the
twin-variable `PCR` encoding of [AlekhnovichBenSassonRazborovWigderson2002]), and the `Ω(√n)` `PCR`
distinct-monomial space lower bound
(`CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SpaceWidth`, after
[GalesiKolodziejczykThapen2025] and [BenSassonWigderson2001]) to obtain:

1. **Graph-level exponential `PC` and `PCR` size lower bounds (`char ≠ 2`)**:
   `Cslib.Logic.PL.Tseitin.exp_le_of_pc_refutableInSize` and
   `Cslib.Logic.PL.Tseitin.exp_le_of_pcr_refutableInSize`, bounding monomial size exponentially in
   `Multigraph.minBalancedCut`.
2. **Quadratic-size `PC` refutations (`char = 2`)**:
   `Cslib.Logic.PL.CNF.pc_refutableInSize_tseitinFormula_of_charP_two`, giving `O(|V|²)` monomial
   size without Boolean axioms over every commutative ring of characteristic `2`.
3. **Quantitative exponential characteristic separations (`char = 2` vs. `char ≠ 2`)**:
   on constant-degree Tseitin expanders (`n ≥ 8784000`), `PC`, `PCR`, and `NS` admit polynomial
   (`O(n²)` / `O(n)`) refutations over every commutative ring of characteristic `2` while requiring
   exponential (`exp(Ω(n))`) size over every field with `2 ≠ 0`
   (`Cslib.Logic.PL.CNF.exists_tseitin_pc_charTwo_vs_ne_two_exp_separation`,
   `Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_vs_ne_two_exp_separation`,
   `Cslib.Logic.PL.CNF.exists_tseitin_ns_charTwo_vs_ne_two_exp_separation`).
4. **No polynomial simulation across characteristics**:
   `PC(char ≠ 2)`, `PCR(char ≠ 2)`, and `NS(char ≠ 2)` do not polynomially simulate their
   characteristic-`2` counterparts on constant-width CNFs
   (`Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_pc_ne_two_of_charTwo`,
   `Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_pcr_ne_two_of_charTwo`,
   `Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_ns_ne_two_of_charTwo`).
5. **Small `PCR` size versus large `PCR` space in characteristic `2`**:
   `Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_small_size_large_space`, exhibiting constant-width
   Tseitin expanders (`n ≥ 4392000`) with `O(n²)` `PCR` refutation size in characteristic `2` and
   `Ω(√n)` distinct-monomial space over every nontrivial commutative ring.

## Main results

* `Cslib.Logic.PL.Tseitin.exp_le_of_pc_refutableInSize`,
  `Cslib.Logic.PL.Tseitin.exp_le_of_pcr_refutableInSize`: graph-level exponential `PC` and `PCR`
  size lower bounds over fields with `2 ≠ 0`.
* `Cslib.Logic.PL.CNF.pc_refutableInSize_tseitinFormula_of_charP_two`: quadratic `PC` refutation
  size for odd-charged Tseitin formulas in characteristic `2`.
* `Cslib.Logic.PL.CNF.exists_tseitin_pc_charTwo_vs_ne_two_exp_separation`,
  `Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_vs_ne_two_exp_separation`,
  `Cslib.Logic.PL.CNF.exists_tseitin_ns_charTwo_vs_ne_two_exp_separation`: quantitative exponential
  `char = 2` vs. `char ≠ 2` separations for `PC`, `PCR`, and `NS`.
* `Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_pc_ne_two_of_charTwo`,
  `Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_pcr_ne_two_of_charTwo`,
  `Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_ns_ne_two_of_charTwo`: non-simulation theorems
  across characteristics for `PC`, `PCR`, and `NS`.
* `Cslib.Logic.PL.CNF.exists_tseitin_pcr_charTwo_small_size_large_space`: simultaneous `O(n²)` `PCR`
  size in characteristic `2` and `Ω(√n)` `PCR` space over every nontrivial commutative ring.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space complexity in propositional
  calculus*][AlekhnovichBenSassonRazborovWigderson2002]
* [E. Ben-Sasson, A. Wigderson, *Short proofs are narrow — resolution made
  simple*][BenSassonWigderson2001]
* [S. Buss, D. Grigoriev, R. Impagliazzo, T. Pitassi, *Linear gaps between degrees for the
  polynomial calculus modulo distinct primes*][BussGrigorievImpagliazzoPitassi2001]
* [N. Galesi, L. A. Kołodziejczyk, N. Thapen, *Polynomial calculus space and resolution
  width*][GalesiKolodziejczykThapen2025]
* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
-/

namespace Cslib.Logic.PL

universe u v

open Finset MvPolynomial Cslib Cslib.Logic.PL.Algebraic

private theorem minBalancedCut_le_card {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hV : 2 ≤ Fintype.card V) :
    Multigraph.minBalancedCut ends ≤ Fintype.card E := by
  obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends hV
  exact hS ▸ Nat.cast_le.2 (Finset.card_le_univ _)

private theorem exp_div_mul_le {a : ℝ} {c M N : ℕ} (hc : 0 < c) (hM : 0 < M) (hMN : M ≤ N) :
    Real.exp (a ^ 2 / (c * N)) ≤ Real.exp (a ^ 2 / (c * M)) := by
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
  gcongr

namespace Tseitin

/-- Over any field with `2 ≠ 0`, a Tseitin formula on a connected multigraph with at least two
vertices, at most `N` edges, maximum vertex incidence `≤ k`, and balanced cut lower bound
`(b : ℕ∞) ≤ minBalancedCut ends` with `max k 2 + 2 ≤ (b + 1) / 2` requires `PC` refutations (with
Boolean axioms) of monomial size at least
`exp ((((b + 1) / 2 : ℕ) - (max k 2 : ℕ) - 2)² / (4 N))`.

This is a library corollary combining `PC.IsProof.exp_sq_div_le_size`
([ImpagliazzoPudlakSgall1999]) with `Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree`
([BussGrigorievImpagliazzoPitassi2001]). -/
public theorem exp_le_of_pc_refutableInSize {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Field K] (h2 : (2 : K) ≠ 0) {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) {χ : V → Bool}
    {k N b s : ℕ} (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ k) (hN : Fintype.card E ≤ N)
    (hb : (b : ℕ∞) ≤ Multigraph.minBalancedCut ends) (hcut : max k 2 + 2 ≤ (b + 1) / 2)
    (hs : PC.RefutableInSize ((CNF.tseitinFormula ends χ).toBoolPolys K ++ boolAxioms E K) s) :
    Real.exp (((((b + 1) / 2 : ℕ) : ℝ) - (max k 2 : ℕ) - 2) ^ 2 / (4 * N)) ≤ s := by
  obtain ⟨ls, hls, h1, hlen⟩ := hs
  have hF : ∀ f ∈ (CNF.tseitinFormula ends χ).toBoolPolys K ++ boolAxioms E K,
      f.totalDegree ≤ max k 2 := by
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      exact ((Clause.totalDegree_toBoolPoly_le c).trans
        (CNF.length_le_of_mem_tseitinFormula hdeg hc)).trans (le_max_left _ _)
    · obtain ⟨v, rfl⟩ := mem_boolAxioms.1 hf
      exact (totalDegree_boolAxiom_le v).trans (le_max_right _ _)
  have hD : ∀ e, PC.RefutableInDegree
      ((CNF.tseitinFormula ends χ).toBoolPolys K ++ boolAxioms E K) e →
      (b + 1) / 2 ≤ e := fun e he => by
    have hle : (b : ℕ∞) ≤ ((2 * e : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        hb.trans (minBalancedCut_le_two_mul_of_pc_refutableInDegree h2 hG hV he)
    have hnat : b ≤ 2 * e := Nat.cast_le.1 hle
    omega
  have hlb := (hls.exp_sq_div_le_size h1
    (fun v => List.mem_append_right _ (boolAxiom_mem_boolAxioms v)) hF hD hcut).trans
    (Nat.cast_le.2 hlen)
  have hEpos : 0 < Fintype.card E := by
    have : b ≤ Fintype.card E := Nat.cast_le.1 (hb.trans (minBalancedCut_le_card ends hV))
    omega
  exact (exp_div_mul_le (c := 4) (by decide) hEpos hN).trans hlb

/-- Over any field with `2 ≠ 0`, a Tseitin formula on a connected multigraph with at least two
vertices, at most `N` edges, maximum vertex incidence `≤ k`, and balanced cut lower bound
`(b : ℕ∞) ≤ minBalancedCut ends` with `max k 2 + 2 ≤ (b + 1) / 2` requires `PCR` refutations of
monomial size at least `exp ((((b + 1) / 2 : ℕ) - (max k 2 : ℕ) - 2)² / (8 N))`.

This is a library corollary combining `PC.IsProof.exp_sq_div_le_size`
([ImpagliazzoPudlakSgall1999]) with `Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree`
([BussGrigorievImpagliazzoPitassi2001], [AlekhnovichBenSassonRazborovWigderson2002]). -/
public theorem exp_le_of_pcr_refutableInSize {V E K : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Field K] (h2 : (2 : K) ≠ 0) {ends : E → Sym2 V}
    (hG : (Multigraph.toSimpleGraph ends).Connected) (hV : 2 ≤ Fintype.card V) {χ : V → Bool}
    {k N b s : ℕ} (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ k) (hN : Fintype.card E ≤ N)
    (hb : (b : ℕ∞) ≤ Multigraph.minBalancedCut ends) (hcut : max k 2 + 2 ≤ (b + 1) / 2)
    (hs : PC.RefutableInSize ((CNF.tseitinFormula ends χ).toPCRPolys K) s) :
    Real.exp (((((b + 1) / 2 : ℕ) : ℝ) - (max k 2 : ℕ) - 2) ^ 2 / (8 * N)) ≤ s := by
  obtain ⟨ls, hls, h1, hlen⟩ := hs
  have hF : ∀ f ∈ (CNF.tseitinFormula ends χ).toPCRPolys K, f.totalDegree ≤ max k 2 := by
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      exact (c.totalDegree_toPCRPoly_le.trans
        ((List.toFinset_card_le c).trans
          (CNF.length_le_of_mem_tseitinFormula hdeg hc))).trans (le_max_left _ _)
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
      exact (PCR.totalDegree_complementAxiom_le v).trans (one_le_two.trans (le_max_right _ _))
    · obtain ⟨l, rfl⟩ := mem_boolAxioms.1 hf
      exact (totalDegree_boolAxiom_le l).trans (le_max_right _ _)
  have hD : ∀ e, PC.RefutableInDegree ((CNF.tseitinFormula ends χ).toPCRPolys K) e →
      (b + 1) / 2 ≤ e := fun e he => by
    have hle : (b : ℕ∞) ≤ ((2 * e : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        hb.trans (minBalancedCut_le_two_mul_of_pcr_refutableInDegree h2 hG hV he)
    have hnat : b ≤ 2 * e := Nat.cast_le.1 hle
    omega
  have hlb := (hls.exp_sq_div_le_size h1
    (fun l => (CNF.tseitinFormula ends χ).axioms_subset_toPCRPolys (PCR.boolAxiom_mem_axioms l))
    hF hD hcut).trans (Nat.cast_le.2 hlen)
  have hcard : (4 : ℝ) * Fintype.card (Literal E) = 8 * Fintype.card E := by
    rw [Fintype.card_prod, Fintype.card_bool]
    push_cast
    ring
  rw [hcard] at hlb
  have hEpos : 0 < Fintype.card E := by
    have : b ≤ Fintype.card E := Nat.cast_le.1 (hb.trans (minBalancedCut_le_card ends hV))
    omega
  exact (exp_div_mul_le (c := 8) (by decide) hEpos hN).trans hlb

end Tseitin

namespace CNF

/-- In characteristic `2`, a Tseitin formula with odd total charge and maximum vertex incidence `k`
has a `PC` refutation—without Boolean axioms and without connectivity—of quadratic monomial size
`O(|V|²)`. -/
public theorem pc_refutableInSize_tseitinFormula_of_charP_two {V E R : Type*} [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [CommRing R] [CharP R 2]
    {ends : E → Sym2 V} {χ : V → Bool} {k : ℕ}
    (hk : ∀ v, #(Multigraph.incidence ends v) ≤ k) (h : parityOn univ χ = true) :
    PC.RefutableInSize ((tseitinFormula ends χ).toBoolPolys R)
      ((2 ^ (2 * k) * Fintype.card V) ^ 2 + (k + 1) * (2 ^ (2 * k) * Fintype.card V)) := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (by decide)
  obtain ⟨P, hP, hPs, hPd⟩ := exists_ns_refutation_tseitinFormula_of_charP_two (R := R) hk h
  obtain ⟨ls, hls, h1, hsz, -⟩ := PC.exists_refutation_of_ns hP hPs hPd
  exact ⟨ls, hls, h1, hsz⟩

private theorem odd_charge_of_not_satisfiable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool}
    (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hunsat : ¬ (tseitinFormula ends χ).Satisfiable) : parityOn univ χ = true := by
  cases h : parityOn univ χ
  · exact absurd ((satisfiable_tseitinFormula_iff hG).2 h) hunsat
  · rfl

private theorem expander_cut_gap {n b : ℕ}
    (hn : 8784000 ≤ n) (he : n ≤ 18000 * b) :
    max 120 2 + 2 ≤ (b + 1) / 2 ∧
      ((n : ℝ) / 72000) ^ 2 ≤ ((((b + 1) / 2 : ℕ) : ℝ) - (max 120 2 : ℕ) - 2) ^ 2 := by
  have hn' : (8784000 : ℝ) ≤ n := by exact_mod_cast hn
  have hDreal : (n : ℝ) / 36000 ≤ ((b + 1) / 2 : ℕ) := by
    have hnat : n ≤ 36000 * ((b + 1) / 2) := by omega
    have hcast : (n : ℝ) ≤ 36000 * ((b + 1) / 2 : ℕ) := by exact_mod_cast hnat
    linarith
  have hcut : max 120 2 + 2 ≤ (b + 1) / 2 := by omega
  have hgap : (n : ℝ) / 72000 ≤ (((b + 1) / 2 : ℕ) : ℝ) - (max 120 2 : ℕ) - 2 := by
    have hmax : ((max 120 2 : ℕ) : ℝ) = 120 := by norm_num
    rw [hmax]
    linarith
  exact ⟨hcut, pow_le_pow_left₀ (by positivity) hgap 2⟩

private theorem exp_div_mul_le_of_cut_gap {n b c d : ℕ}
    (hc : 0 < c) (hcd : c * 120 = d) (hn : 8784000 ≤ n) (he : n ≤ 18000 * b) :
    Real.exp ((n : ℝ) / (d * 72000 ^ 2)) ≤
      Real.exp (((((b + 1) / 2 : ℕ) : ℝ) - (max 120 2 : ℕ) - 2) ^ 2 / (c * (120 * n : ℕ))) := by
  subst hcd
  obtain ⟨-, hsq⟩ := expander_cut_gap hn he
  refine Real.exp_le_exp.2 ?_
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.2 hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

private theorem exists_expander_cut_gap {n m : ℕ} {ends : Fin m → Sym2 (Fin n)}
    (hn : 8784000 ≤ n) (he : (n : ℕ∞) ≤ 18000 * Multigraph.minBalancedCut ends) :
    ∃ b : ℕ, (b : ℕ∞) ≤ Multigraph.minBalancedCut ends ∧
      max 120 2 + 2 ≤ (b + 1) / 2 ∧ n ≤ 18000 * b := by
  obtain ⟨S, -, -, hS⟩ := Multigraph.exists_card_edgeCut_eq_minBalancedCut ends
    (by simpa using (by omega : 2 ≤ n))
  have henat : n ≤ 18000 * #(Multigraph.edgeCut ends S) := by
    rw [← hS] at he
    exact_mod_cast he
  exact ⟨#(Multigraph.edgeCut ends S), hS.le, (expander_cut_gap hn henat).1, henat⟩

private theorem exp_div_le_of_pc_refutableInSize {n m s : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {ends : Fin m → Sym2 (Fin n)} {χ : Fin n → Bool}
    (hn : 8784000 ≤ n) (hm : m ≤ 120 * n) (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ 120)
    (he : (n : ℕ∞) ≤ 18000 * Multigraph.minBalancedCut ends)
    (hs : PC.RefutableInSize ((tseitinFormula ends χ).toBoolPolys K ++ boolAxioms (Fin m) K) s) :
    Real.exp ((n : ℝ) / (480 * 72000 ^ 2)) ≤ s := by
  obtain ⟨b, hb, hcut, henat⟩ := exists_expander_cut_gap hn he
  exact (exp_div_mul_le_of_cut_gap (c := 4) (d := 480) (by decide) rfl hn henat).trans
    (Tseitin.exp_le_of_pc_refutableInSize h2 hG (by simpa using (by omega : 2 ≤ n)) hdeg
      (by simpa using hm) hb hcut hs)

private theorem exp_div_le_of_pcr_refutableInSize {n m s : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) {ends : Fin m → Sym2 (Fin n)} {χ : Fin n → Bool}
    (hn : 8784000 ≤ n) (hm : m ≤ 120 * n) (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ 120)
    (he : (n : ℕ∞) ≤ 18000 * Multigraph.minBalancedCut ends)
    (hs : PC.RefutableInSize ((tseitinFormula ends χ).toPCRPolys K) s) :
    Real.exp ((n : ℝ) / (960 * 72000 ^ 2)) ≤ s := by
  obtain ⟨b, hb, hcut, henat⟩ := exists_expander_cut_gap hn he
  exact (exp_div_mul_le_of_cut_gap (c := 8) (d := 960) (by decide) rfl hn henat).trans
    (Tseitin.exp_le_of_pcr_refutableInSize h2 hG (by simpa using (by omega : 2 ≤ n)) hdeg
      (by simpa using hm) hb hcut hs)

/-- **Quantitative exponential separation between `PC` in characteristic `2` and `PC` in
characteristic `≠ 2`**: for every `n ≥ 8784000`, there is an unsatisfiable CNF `φ` on at most
`120 * n` variables with at most `2 ^ 120 * n` clauses of length at most `120` that has a
quadratic-size `PC` refutation over every commutative ring of characteristic `2`, whereas every `PC`
refutation of `φ` over any field `K` with `(2 : K) ≠ 0` has monomial size at least
`exp (n / (480 * 72000²))`.

This is a library corollary combining `pc_refutableInSize_tseitinFormula_of_charP_two`,
`PC.IsProof.exp_sq_div_le_size` ([ImpagliazzoPudlakSgall1999]), and
`Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree`
([BussGrigorievImpagliazzoPitassi2001]). -/
public theorem exists_tseitin_pc_charTwo_vs_ne_two_exp_separation :
    ∀ n ≥ 8784000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      (∀ (R : Type u) [CommRing R] [CharP R 2],
        PC.RefutableInSize (φ.toBoolPolys R ++ boolAxioms (Fin m) R)
          ((2 ^ 240 * n) ^ 2 + 121 * (2 ^ 240 * n))) ∧
      (∀ (K : Type v) [Field K], (2 : K) ≠ 0 → ∀ s,
        PC.RefutableInSize (φ.toBoolPolys K ++ boolAxioms (Fin m) K) s →
          Real.exp ((n : ℝ) / (480 * 72000 ^ 2)) ≤ s) := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, hcl, -, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hodd := odd_charge_of_not_satisfiable hG hunsat
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hcl, hunsat, fun R _ _ => ?_,
    fun K _ h2 s hs => exp_div_le_of_pc_refutableInSize h2 hn hm hG hdeg he hs⟩
  obtain ⟨ls, hls, h1, hsz⟩ := pc_refutableInSize_tseitinFormula_of_charP_two (R := R) hdeg hodd
  refine ⟨ls, hls.mono (List.subset_append_left _ _), h1, ?_⟩
  simpa [Fintype.card_fin] using hsz

/-- **Quantitative exponential separation between `PCR` in characteristic `2` and `PCR` in
characteristic `≠ 2`**: for every `n ≥ 8784000`, there is an unsatisfiable CNF `φ` on at most
`120 * n` variables with at most `2 ^ 120 * n` clauses of width at most `120` that has a
quadratic-size `PCR` refutation over every commutative ring of characteristic `2`, whereas every
`PCR` refutation of `φ` over any field `K` with `(2 : K) ≠ 0` has monomial size at least
`exp (n / (960 * 72000²))`.

This is a library corollary combining `pcr_refutableInSize_tseitinFormula_of_charP_two`
([AlekhnovichBenSassonRazborovWigderson2002]), `PC.IsProof.exp_sq_div_le_size`
([ImpagliazzoPudlakSgall1999]), and `Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree`
([BussGrigorievImpagliazzoPitassi2001]). -/
public theorem exists_tseitin_pcr_charTwo_vs_ne_two_exp_separation :
    ∀ n ≥ 8784000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      (∀ (R : Type u) [CommRing R] [CharP R 2],
        PC.RefutableInSize (φ.toPCRPolys R)
          ((361 * 2 ^ 240 * n) ^ 2 + 121 * (361 * 2 ^ 240 * n))) ∧
      (∀ (K : Type v) [Field K], (2 : K) ≠ 0 → ∀ s,
        PC.RefutableInSize (φ.toPCRPolys K) s →
          Real.exp ((n : ℝ) / (960 * 72000 ^ 2)) ≤ s) := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hcw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hodd := odd_charge_of_not_satisfiable hG hunsat
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hcw, hunsat, fun R _ _ => ?_,
    fun K _ h2 s hs => exp_div_le_of_pcr_refutableInSize h2 hn hm hG hdeg he hs⟩
  simpa [Fintype.card_fin] using pcr_refutableInSize_tseitinFormula_of_charP_two (R := R) hdeg hodd

/-- **Quantitative exponential separation between `NS` in characteristic `2` and `NS` in
characteristic `≠ 2`**: for every `n ≥ 8784000`, there is an unsatisfiable CNF `φ` on at most
`120 * n` variables with at most `2 ^ 120 * n` clauses of length at most `120` that has a
linear-size `NS` refutation (`2 ^ 240 * n`) over every commutative ring of characteristic `2`,
whereas every `NS` refutation of `φ` of size `s` over any field `K` with `(2 : K) ≠ 0` satisfies
`exp (n / (480 * 72000²)) ≤ 121 * s² + s`.

This is a library corollary combining `ns_refutableInSize_tseitinFormula_of_charP_two`,
`PC.RefutableInSize.of_ns`, `PC.IsProof.exp_sq_div_le_size` ([ImpagliazzoPudlakSgall1999]), and
`Tseitin.minBalancedCut_le_two_mul_of_pc_refutableInDegree`
([BussGrigorievImpagliazzoPitassi2001]). -/
public theorem exists_tseitin_ns_charTwo_vs_ne_two_exp_separation :
    ∀ n ≥ 8784000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      (∀ (R : Type u) [CommRing R] [CharP R 2],
        NS.RefutableInSize (φ.toBoolPolys R ++ boolAxioms (Fin m) R) (2 ^ 240 * n)) ∧
      (∀ (K : Type v) [Field K], (2 : K) ≠ 0 → ∀ s,
        NS.RefutableInSize (φ.toBoolPolys K ++ boolAxioms (Fin m) K) s →
          Real.exp ((n : ℝ) / (480 * 72000 ^ 2)) ≤ 121 * (s : ℝ) ^ 2 + s) := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, hcl, -, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hodd := odd_charge_of_not_satisfiable hG hunsat
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hcl, hunsat, fun R _ _ => ?_, fun K _ h2 s hs => ?_⟩
  · simpa [Fintype.card_fin] using
      ns_refutableInSize_tseitinFormula_of_charP_two (R := R) hdeg hodd
  · have hd₀ : ∀ f ∈ (tseitinFormula ends χ).toBoolPolys K ++ boolAxioms (Fin m) K,
        f.totalDegree ≤ 120 := fun f hf => by
      rcases List.mem_append.1 hf with hf | hf
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
        exact (Clause.totalDegree_toBoolPoly_le c).trans (hcl c hc)
      · obtain ⟨v, rfl⟩ := mem_boolAxioms.1 hf
        exact (totalDegree_boolAxiom_le v).trans (by decide)
    exact_mod_cast exp_div_le_of_pc_refutableInSize h2 hn hm hG hdeg he
      (PC.RefutableInSize.of_ns hd₀ hs)

private theorem not_polynomiallyBounded_of_exp_div_le {g : ℕ → ℕ} {n₀ C : ℕ} (hC : 0 < C)
    (hg : PolynomiallyBounded g) (hexp : ∀ n ≥ n₀, Real.exp ((n : ℝ) / C) ≤ g n) : False := by
  have hgc : PolynomiallyBounded fun k => g (C * k) := hg.comp (by fun_prop)
  obtain ⟨k, hlt, hk⟩ :=
    (hgc.eventually_lt_two_pow.and (Filter.eventually_ge_atTop (max n₀ 1))).exists
  have hCk : n₀ ≤ C * k := by nlinarith [le_max_left n₀ 1, le_max_right n₀ 1]
  have hlow := hexp (C * k) hCk
  have hdiv : ((C * k : ℕ) : ℝ) / C = (k : ℝ) := by
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hC.ne')]
  rw [hdiv] at hlow
  have h2e : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := Real.two_pow_le_exp k
  exact absurd (Nat.cast_lt (α := ℝ).2 hlt) (not_lt_of_ge (by simpa using h2e.trans hlow))

/-- **`PC` over characteristic `≠ 2` does not polynomially simulate `PC` in characteristic `2`**:
for any commutative ring `R` of characteristic `2` and any field `K` with `(2 : K) ≠ 0`, no
polynomially bounded `f : ℕ → ℕ` turns every `PC` refutation of size `s` of a constant-length
(`≤ 120`) CNF `φ` over `R` into a `PC` refutation of size `f s` over `K`.

Library corollary of `exists_tseitin_pc_charTwo_vs_ne_two_exp_separation`
([BussGrigorievImpagliazzoPitassi2001], [ImpagliazzoPudlakSgall1999]). -/
public theorem not_exists_polynomiallyBounded_pc_ne_two_of_charTwo
    (R : Type u) [CommRing R] [CharP R 2] (K : Type v) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ (m s : ℕ) (φ : CNF (Fin m)),
      (∀ c ∈ φ, c.length ≤ 120) →
      PC.RefutableInSize (φ.toBoolPolys R ++ boolAxioms (Fin m) R) s →
        PC.RefutableInSize (φ.toBoolPolys K ++ boolAxioms (Fin m) K) (f s) := by
  rintro ⟨f, hf, hsim⟩
  refine not_polynomiallyBounded_of_exp_div_le (n₀ := 8784000) (C := 480 * 72000 ^ 2)
    (by positivity) (g := fun n => f ((2 ^ 240 * n) ^ 2 + 121 * (2 ^ 240 * n)))
    (hf.comp (by fun_prop)) fun n hn => ?_
  obtain ⟨m, -, φ, -, hcl, -, h2r, hne2⟩ :=
    exists_tseitin_pc_charTwo_vs_ne_two_exp_separation.{u, v} n hn
  exact_mod_cast hne2 K h2 _ (hsim m _ φ hcl (h2r R))

/-- **`PCR` over characteristic `≠ 2` does not polynomially simulate `PCR` in characteristic `2`**:
for any commutative ring `R` of characteristic `2` and any field `K` with `(2 : K) ≠ 0`, no
polynomially bounded `f : ℕ → ℕ` turns every `PCR` refutation of size `s` of a constant-width
(`≤ 120`) CNF `φ` over `R` into a `PCR` refutation of size `f s` over `K`.

Library corollary of `exists_tseitin_pcr_charTwo_vs_ne_two_exp_separation`
([BussGrigorievImpagliazzoPitassi2001], [ImpagliazzoPudlakSgall1999],
[AlekhnovichBenSassonRazborovWigderson2002]). -/
public theorem not_exists_polynomiallyBounded_pcr_ne_two_of_charTwo
    (R : Type u) [CommRing R] [CharP R 2] (K : Type v) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ (m s : ℕ) (φ : CNF (Fin m)),
      (∀ c ∈ φ, c.width ≤ 120) →
      PC.RefutableInSize (φ.toPCRPolys R) s →
        PC.RefutableInSize (φ.toPCRPolys K) (f s) := by
  rintro ⟨f, hf, hsim⟩
  refine not_polynomiallyBounded_of_exp_div_le (n₀ := 8784000) (C := 960 * 72000 ^ 2)
    (by positivity) (g := fun n => f ((361 * 2 ^ 240 * n) ^ 2 + 121 * (361 * 2 ^ 240 * n)))
    (hf.comp (by fun_prop)) fun n hn => ?_
  obtain ⟨m, -, φ, -, hcw, -, h2r, hne2⟩ :=
    exists_tseitin_pcr_charTwo_vs_ne_two_exp_separation.{u, v} n hn
  exact_mod_cast hne2 K h2 _ (hsim m _ φ hcw (h2r R))

/-- **`NS` over characteristic `≠ 2` does not polynomially simulate `NS` in characteristic `2`**:
for any commutative ring `R` of characteristic `2` and any field `K` with `(2 : K) ≠ 0`, no
polynomially bounded `f : ℕ → ℕ` turns every `NS` refutation of size `s` of a constant-length
(`≤ 120`) CNF `φ` over `R` into an `NS` refutation of size `f s` over `K`.

Library corollary of `exists_tseitin_ns_charTwo_vs_ne_two_exp_separation`
([BussGrigorievImpagliazzoPitassi2001], [ImpagliazzoPudlakSgall1999]). -/
public theorem not_exists_polynomiallyBounded_ns_ne_two_of_charTwo
    (R : Type u) [CommRing R] [CharP R 2] (K : Type v) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ (m s : ℕ) (φ : CNF (Fin m)),
      (∀ c ∈ φ, c.length ≤ 120) →
      NS.RefutableInSize (φ.toBoolPolys R ++ boolAxioms (Fin m) R) s →
        NS.RefutableInSize (φ.toBoolPolys K ++ boolAxioms (Fin m) K) (f s) := by
  rintro ⟨f, hf, hsim⟩
  have hg : PolynomiallyBounded fun n => 121 * f (2 ^ 240 * n) ^ 2 + f (2 ^ 240 * n) := by
    have hf' : PolynomiallyBounded fun n => f (2 ^ 240 * n) := hf.comp (by fun_prop)
    fun_prop
  refine not_polynomiallyBounded_of_exp_div_le (n₀ := 8784000) (C := 480 * 72000 ^ 2)
    (by positivity) hg fun n hn => ?_
  obtain ⟨m, -, φ, -, hcl, -, h2r, hne2⟩ :=
    exists_tseitin_ns_charTwo_vs_ne_two_exp_separation.{u, v} n hn
  exact_mod_cast hne2 K h2 _ (hsim m _ φ hcl (h2r R))

/-- **Quadratic `PCR` size versus `Ω(√n)` `PCR` monomial space in characteristic `2`**: for every
`n ≥ 4392000`, there is an unsatisfiable `120`-CNF on at most `120 * n` variables with at most
`2 ^ 120 * n` clauses that simultaneously admits `O(n²)`-size `PCR` refutations over every
commutative ring of characteristic `2` and requires `Ω(√n)` distinct-monomial space
(`n ≤ 108000 * s ^ 2`) over every nontrivial commutative ring (including characteristic `2`).

Library corollary combining `pcr_refutableInSize_tseitinFormula_of_charP_two`
([AlekhnovichBenSassonRazborovWigderson2002]) with
`Tseitin.minBalancedCut_le_of_pcr_refutableInSpace` ([GalesiKolodziejczykThapen2025],
[BenSassonWigderson2001]). -/
public theorem exists_tseitin_pcr_charTwo_small_size_large_space :
    ∀ n ≥ 4392000, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      (∀ (R : Type u) [CommRing R] [CharP R 2],
        PC.RefutableInSize (φ.toPCRPolys R)
          ((361 * 2 ^ 240 * n) ^ 2 + 121 * (361 * 2 ^ 240 * n))) ∧
      (∀ (R' : Type v) [CommRing R'] [Nontrivial R'] (s : ℕ),
        PC.RefutableInSpace (φ.toPCRPolys R') s → n ≤ 108000 * s ^ 2) := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hcw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n (by omega)
  have hodd := odd_charge_of_not_satisfiable hG hunsat
  refine ⟨m, hm, tseitinFormula ends χ, hlen, hcw, hunsat, fun R _ _ => ?_, fun R' _ _ s hs => ?_⟩
  · simpa [Fintype.card_fin] using
      pcr_refutableInSize_tseitinFormula_of_charP_two (R := R) hdeg hodd
  · have hcut := Tseitin.minBalancedCut_le_of_pcr_refutableInSpace hG
      (by simpa using (by omega : 2 ≤ n)) hdeg hs
    have hs1 : 1 ≤ s := hs.one_le
    have hle : (n : ℕ∞) ≤ ((18000 * (s ^ 2 + 2 * s + 120 - 2) : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using he.trans (by gcongr)
    have hnat : n ≤ 18000 * (s ^ 2 + 2 * s + 120 - 2) := Nat.cast_le.1 hle
    have hsq : s ≤ s ^ 2 := by nlinarith
    omega

end CNF

end Cslib.Logic.PL
