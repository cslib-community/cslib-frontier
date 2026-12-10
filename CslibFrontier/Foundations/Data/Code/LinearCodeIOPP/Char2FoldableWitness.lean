/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Char2AdditiveFold
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Characteristic-2 Foldable-Code IOPP Witness Beyond Unique Decoding

Instantiates the abstract foldable-code IOPP framework (`FoldableCodeFamily`) constructively in
characteristic `2` over `F = GaloisField 2 m` for every depth `k ≥ 1` and extension degree
`m ≥ k + 5` (`nonVacuity_beyondUnique_foldable_family`, Theorem 12).

Using `exists_char2FoldChain` and canonical `Cslib.Code.reedSolomon` codes of exact rate `1 / 8`,
the construction certifies simultaneously:
1. Exact domain sizes `|Dom r| = 32 * 2^(k - r)` and exact MDS dimensions `4 * 2^(k - r)`.
2. Round-by-round forward folding completeness and probability-`1` honest-prover IOPP acceptance.
3. Exact MDS minimum distance `minDist (fam.code r) = 28 * 2^(k - r) + 1` attained by an explicit
   nonzero codeword at every folding level, strictly exceeding relative distance `7 / 8`.
4. Strict exceedance of the unique-decoding radius at `e = 15 * 2^k` (`2 * e > minDist (code 0)`)
   together with a strictly positive cubic proximity-gap margin `(1 - e / |Dom 0|)^3 > 1 - 7/8`.
5. An explicit far word `f₀(x) = x^(4 * 2^k)` at Hamming distance `> 15 * 2^k` from every codeword.

## Main results

* `Cslib.Code.LinearCodeIOPP.nonVacuity_beyondUnique_foldable_family`: constructive
  characteristic-2 additive-subspace Reed–Solomon foldable family of arbitrary depth `k ≥ 1`
  strictly beyond the unique-decoding radius.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev,
  *Fast Reed–Solomon Interactive Oracle Proofs of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code

/-- **Theorem 12 (Constructive Characteristic-2 Non-Vacuity Witness Beyond Unique Decoding).**
For every depth `k ≥ 1` and extension degree `m ≥ k + 5`, there exist an explicit `k`-round
`2`-foldable additive-subspace Reed–Solomon family `fam` over `F = GaloisField 2 m` of rate `1 / 8`
and a far word `f₀ : fam.Dom 0 → F` satisfying exact domain scaling, exact MDS dimension and
minimum distance `28 * 2^(k - r) + 1` (attained at every level, with strict relative distance
`> 7 / 8`), forward-folding and honest-prover completeness, strict exceedance of the
unique-decoding radius at `e = 15 * 2^k`, strictly positive cubic proximity-gap margin, and
`hammingDist f₀ c > 15 * 2^k` for every level-`0` codeword `c`. -/
theorem nonVacuity_beyondUnique_foldable_family
    {k m : ℕ} [DecidableEq (GaloisField 2 m)] (hk : 1 ≤ k) (hm : k + 5 ≤ m) :
    let F := GaloisField 2 m
    ∃ (fam : FoldableCodeFamily F 2 k) (f₀ : fam.Dom 0 → F),
      (∀ r : Fin (k + 1), Fintype.card (fam.Dom r) = 32 * 2 ^ (k - r.val)) ∧
      (∀ r : Fin (k + 1), Module.finrank F (fam.code r) = 4 * 2 ^ (k - r.val)) ∧
      (∀ (r : Fin k) (c : fam.Dom r.castSucc → F), c ∈ fam.code r.castSucc →
        ∀ β : F, foldWord fam r c β ∈ fam.code r.succ) ∧
      (∀ c ∈ fam.code 0, ∃ prover : AdaptiveFoldProver fam,
        ∀ (t : ℕ) (α : Fin k → F) (q : Fin t → fam.Dom 0),
          foldableVerifierAccepts fam c prover α q) ∧
      (∀ r : Fin (k + 1),
        minDist (fam.code r : Set (fam.Dom r → F)) = (28 * 2 ^ (k - r.val) + 1 : ℕ) ∧
        (∃ c ∈ fam.code r, c ≠ 0 ∧ hammingDist c 0 = 28 * 2 ^ (k - r.val) + 1) ∧
        (7 : ℝ) / 8 < ((28 * 2 ^ (k - r.val) + 1 : ℕ) : ℝ) / (Fintype.card (fam.Dom r) : ℝ)) ∧
      (∃ c₀ ∈ fam.code 0, c₀ ≠ 0 ∧ hammingDist c₀ 0 = 28 * 2 ^ k + 1 ∧
        2 * (15 * 2 ^ k) > hammingDist c₀ 0) ∧
      (0 < (1 - ((15 * 2 ^ k : ℕ) : ℝ) / Fintype.card (fam.Dom 0)) ^ 3 - (1 - (7 : ℝ) / 8)) ∧
      (∀ c ∈ fam.code 0, 15 * 2 ^ k < hammingDist f₀ c) := by
  classical
  intro F
  have : Fintype F := Fintype.ofFinite F
  have hm0 : m ≠ 0 := by omega
  have hfinF : Module.finrank (ZMod 2) F = m := GaloisField.finrank 2 hm0
  have hex_V0 : ∃ V₀ : Submodule (ZMod 2) F, Module.finrank (ZMod 2) V₀ = k + 5 := by
    let b := Module.finBasis (ZMod 2) F
    let S : Set F := Set.range (fun i : Fin (k + 5) => b ⟨i.val, by rw [hfinF]; omega⟩)
    refine ⟨Submodule.span (ZMod 2) S, ?_⟩
    have hlin : LinearIndependent (ZMod 2)
        (fun i : Fin (k + 5) => b ⟨i.val, by rw [hfinF]; omega⟩) :=
      b.linearIndependent.comp
        (fun i : Fin (k + 5) => (⟨i.val, by rw [hfinF]; omega⟩ : Fin (Module.finrank (ZMod 2) F)))
        (fun _ _ hij => Fin.ext (Fin.mk.inj hij))
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  rcases hex_V0 with ⟨V₀, hV₀_fin⟩
  obtain ⟨ch, _⟩ := exists_char2FoldChain k V₀ hV₀_fin
  let fam : FoldableCodeFamily F 2 k :=
    { Dom := fun r => ch.V r
      fintypeDom := fun _ => inferInstance
      decEqDom := fun _ => inferInstance
      fiberEquiv := ch.feq
      butterfly := ch.bfly
      code := fun r => reedSolomon (fun x : ch.V r => x.val) (4 * 2 ^ (k - r.val))
      unfold_mem := fun r v hv => ch.hunfold r v hv }
  have hcard_r : ∀ r : Fin (k + 1), Fintype.card (fam.Dom r) = 32 * 2 ^ (k - r.val) := by
    intro r
    have hcardV : Fintype.card (ch.V r) =
        (Fintype.card (ZMod 2)) ^ (Module.finrank (ZMod 2) (ch.V r)) :=
      Module.card_eq_pow_finrank (K := ZMod 2) (V := ch.V r)
    rw [show Fintype.card (fam.Dom r) = Fintype.card (ch.V r) from rfl, hcardV, ZMod.card,
      ch.hfin r, pow_add]
    ring
  have hc0 : Fintype.card (fam.Dom 0) = 32 * 2 ^ k := by
    simpa only [Fin.val_zero, Nat.sub_zero] using hcard_r 0
  have hfold_fam : ∀ (r : Fin k) (c : fam.Dom r.castSucc → F), c ∈ fam.code r.castSucc →
      ∀ β : F, foldWord fam r c β ∈ fam.code r.succ := by
    intro r c hc β
    have h0 : fiberDecomp fam r c 0 ∈ fam.code r.succ := ch.hfold r c hc 0
    have h1 : fiberDecomp fam r c 1 ∈ fam.code r.succ := ch.hfold r c hc 1
    have hfold_eq : foldWord fam r c β = fiberDecomp fam r c 0 + β • fiberDecomp fam r c 1 := by
      ext y
      simp only [foldWord, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_mul,
        Fin.val_one, pow_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfold_eq]
    exact (fam.code r.succ).add_mem h0 ((fam.code r.succ).smul_mem β h1)
  have hmd_all : ∀ r : Fin (k + 1),
      minDist (fam.code r : Set (fam.Dom r → F)) = (28 * 2 ^ (k - r.val) + 1 : ℕ) ∧
      (∃ c ∈ fam.code r, c ≠ 0 ∧ hammingDist c 0 = 28 * 2 ^ (k - r.val) + 1) ∧
      (7 : ℝ) / 8 < ((28 * 2 ^ (k - r.val) + 1 : ℕ) : ℝ) / (Fintype.card (fam.Dom r) : ℝ) := by
    intro r
    have hpow_ge1 : 1 ≤ 2 ^ (k - r.val) := Nat.one_le_two_pow
    have hcardV : Fintype.card (ch.V r) = 32 * 2 ^ (k - r.val) := hcard_r r
    have hmd : minDist (fam.code r : Set (fam.Dom r → F)) = (28 * 2 ^ (k - r.val) + 1 : ℕ) := by
      have h := minDist_reedSolomon (α := fun x : ch.V r => x.val) (k := 4 * 2 ^ (k - r.val))
        Subtype.val_injective (by omega) (by rw [hcardV]; omega)
      have hd_eq : Fintype.card (ch.V r) - 4 * 2 ^ (k - r.val) + 1 = 28 * 2 ^ (k - r.val) + 1 := by
        rw [hcardV]; omega
      rw [hd_eq] at h
      exact h
    have hwit : ∃ c ∈ fam.code r, c ≠ 0 ∧ hammingDist c 0 = 28 * 2 ^ (k - r.val) + 1 := by
      have hnt : (fam.code r : Set (fam.Dom r → F)).Nontrivial := by
        have hdom_pos : 0 < Fintype.card (fam.Dom r) := by rw [hcard_r r]; omega
        obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hdom_pos
        refine ⟨0, (fam.code r).zero_mem, fun _ => 1, ?_,
          fun h01 => one_ne_zero (congr_fun h01 x₀).symm⟩
        have h1mem : (fun x : ch.V r => (1 : Polynomial F).eval x.val) ∈
            reedSolomon (fun x : ch.V r => x.val) (4 * 2 ^ (k - r.val)) :=
          eval_mem_reedSolomon _ (by
            rw [Polynomial.degree_one]
            exact_mod_cast (by omega : 0 < 4 * 2 ^ (k - r.val)))
        exact SetLike.mem_coe.mpr (by simpa only [Polynomial.eval_one] using h1mem)
      obtain ⟨x, hx, y, hy, hxy, hdist_xy⟩ := exists_hammingDist_eq_minDist hnt
      refine ⟨-x + y, (fam.code r).add_mem ((fam.code r).neg_mem hx) hy,
        fun h0 => hxy (neg_add_eq_zero.mp h0), ?_⟩
      rw [hammingDist_zero_right, ← hammingDist_eq_hammingNorm]
      rw [hmd] at hdist_xy
      exact ENat.natCast_inj.mp hdist_xy
    refine ⟨hmd, hwit, ?_⟩
    rw [hcard_r r, div_lt_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (by omega))]
    push_cast
    linarith
  let f₀ : fam.Dom 0 → F := fun x => x.val ^ (4 * 2 ^ k)
  refine ⟨fam, f₀, hcard_r, ?_, hfold_fam, ?_, hmd_all, ?_, ?_, ?_⟩
  · intro r
    have hpow_ge1 : 1 ≤ 2 ^ (k - r.val) := Nat.one_le_two_pow
    exact finrank_reedSolomon (α := fun x : ch.V r => x.val) Subtype.val_injective
      (by rw [show Fintype.card (ch.V r) = 32 * 2 ^ (k - r.val) from hcard_r r]; omega)
  · intro c hc
    exact honestProver_accepts_of_forwardFold fam hfold_fam hc
  · obtain ⟨c₀, hc₀_mem, hc₀_ne, hc₀_wt⟩ := (hmd_all 0).right.left
    have hwt_eq : hammingDist c₀ 0 = 28 * 2 ^ k + 1 := by
      simpa only [Fin.val_zero, Nat.sub_zero] using hc₀_wt
    have hpow_ge2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    exact ⟨c₀, hc₀_mem, hc₀_ne, hwt_eq, by omega⟩
  · rw [hc0]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hfrac : ((15 * 2 ^ k : ℕ) : ℝ) / ((32 * 2 ^ k : ℕ) : ℝ) = (15 : ℝ) / 32 := by
      push_cast
      field_simp [hpow_pos.ne']
    rw [hfrac]
    norm_num
  · intro c hc
    obtain ⟨p, hpdeg, hpc⟩ := mem_reedSolomon.mp hc
    let Q : Polynomial F := Polynomial.X ^ (4 * 2 ^ k) - p
    have hXdeg : (Polynomial.X ^ (4 * 2 ^ k) : Polynomial F).degree = (4 * 2 ^ k : ℕ) :=
      Polynomial.degree_X_pow _
    have hp_lt : p.degree < (Polynomial.X ^ (4 * 2 ^ k) : Polynomial F).degree := by
      rw [hXdeg]
      simpa only [Fin.val_zero, Nat.sub_zero] using hpdeg
    have hQ_d : Q.degree = (4 * 2 ^ k : ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hp_lt, hXdeg]
    have hQne : Q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hQ_d
      exact WithBot.bot_ne_coe hQ_d
    have hQ_deg : Q.natDegree = 4 * 2 ^ k := by
      rw [Polynomial.degree_eq_natDegree hQne] at hQ_d
      exact WithBot.coe_injective hQ_d
    have hagr_eq : Finset.univ.filter (fun x : fam.Dom 0 => f₀ x = c x) =
        Finset.univ.filter (fun x : ch.V 0 => Q.eval x.val = 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, f₀, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, ← congr_fun hpc x]
    have hagr_le : (Finset.univ.filter (fun x : fam.Dom 0 => f₀ x = c x)).card ≤ 4 * 2 ^ k := by
      rw [hagr_eq, ← hQ_deg]
      exact card_filter_eval_eq_zero_le (α := fun x : ch.V 0 => x.val) Subtype.val_injective hQne
    have hcompl := card_filter_eq_add_hammingDist f₀ c
    rw [hc0] at hcompl
    have hpow_pos : 0 < 2 ^ k := Nat.one_le_two_pow
    omega

end Cslib.Code.LinearCodeIOPP
