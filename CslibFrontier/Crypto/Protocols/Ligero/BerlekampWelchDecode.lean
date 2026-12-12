/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Ligero.ComposedIOP
public import CslibFrontier.Crypto.Protocols.Ligero.IOP
public import CslibFrontier.Foundations.Data.Code.BerlekampWelch.Compute
import Mathlib.FieldTheory.Finite.Basic

/-!
# Constructive Berlekamp–Welch UDR Extractor for Ligero

Wires the executable Berlekamp–Welch codeword decoder `Cslib.Code.berlekampWelchEval` from
`CslibFrontier.Foundations.Data.Code.BerlekampWelch.Compute` directly into Ligero Round-0 tables
and composed `(μ + 3)`-round Sumcheck+Ligero IOPs, replacing the noncomputable `Classical.choose`
in `ligeroExtractFromTable` on every unique-decoding-radius (UDR) table.

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.bwExtractFromTable`: constructive straight-line UDR witness
  extractor on Round-0 Ligero tables (`zero Classical.choose`).
* `Cslib.Crypto.Protocols.Ligero.bwComposedIopExtract`: constructive straight-line UDR witness
  extractor for `composedSumcheckLigeroIOP`.

## Main results

* `Cslib.Crypto.Protocols.Ligero.bwExtractFromTable_mem_reedSolomon`: every row emitted by
  `bwExtractFromTable` unconditionally belongs to `reedSolomon α k`.
* `Cslib.Crypto.Protocols.Ligero.bwExtractFromTable_eq_of_agreement`: unique UDR recovery from
  column agreement on `D'` with `n - e ≤ D'.card` and `2 * e + k ≤ n`.
* `Cslib.Crypto.Protocols.Ligero.bwExtractFromTable_eq_ligeroExtractFromTable_of_near`,
  `Cslib.Crypto.Protocols.Ligero.bwComposedIopExtract_eq_composedIopExtract_of_near`: exact
  agreement with `ligeroExtractFromTable` and `composedIopExtract` on every UDR-decodable table.

## References

* [S. Ames, C. Hazay, Y. Ishai, and M. Venkitasubramaniam, *Ligero: Lightweight Sublinear
  Arguments Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017
  (locator not verified).
* [L. R. Welch and E. R. Berlekamp, *Error correction for algebraic block
  codes*][WelchBerlekamp1986], US Patent 4,633,470, 1986 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib.Code Cslib.Crypto.Protocols.BCS

/-- Constructive straight-line UDR witness extractor operating on Round-0 table `π₀` via
`Cslib.Code.berlekampWelchEval` (zero `Classical.choose`). -/
@[expose] def bwExtractFromTable {F : Type} [Field F] [DecidableEq F]
    {m n d rRep : ℕ} (α : Fin n → F) (k : ℕ) (hnd : n ≤ 2 ^ d) (e : ℕ)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) : Fin m → Fin n → F :=
  fun row => (berlekampWelchEval α e k (witOfTable hnd π₀ row)).getD (fun _ => 0)

/-- Constructive straight-line witness extractor for the composed `(μ + 3)`-round
`composedSumcheckLigeroIOP`. -/
@[expose] def bwComposedIopExtract {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d) (e : ℕ)
    (_x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (oracles : Fin (μ + 3) → OracleTable d (ComposedOracleSym F dSc m n rRep)) :
    Fin m → Fin n → F :=
  bwExtractFromTable α k hnd e (projLigeroTable (oracles ⟨0, by omega⟩))

/-- Every row extracted by `bwExtractFromTable` unconditionally belongs to `reedSolomon α k`. -/
theorem bwExtractFromTable_mem_reedSolomon {F : Type} [Field F] [DecidableEq F]
    {m n d rRep : ℕ} (α : Fin n → F) (k : ℕ) (hnd : n ≤ 2 ^ d) (e : ℕ)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep)) (j : Fin m) :
    bwExtractFromTable α k hnd e π₀ j ∈ reedSolomon α k := by
  dsimp only [bwExtractFromTable]
  cases h : berlekampWelchEval α e k (witOfTable hnd π₀ j) with
  | none => exact Submodule.zero_mem _
  | some c => exact (berlekampWelchEval_mem_reedSolomon h).1

/-- Unique decoding property of constructive `bwExtractFromTable`: recovers `V` whenever
`witOfTable hnd π₀` agrees with `reedSolomon α k` codewords `V` on `D'`
(`n - e ≤ D'.card`, `2 * e + k ≤ n`). -/
theorem bwExtractFromTable_eq_of_agreement {F : Type} [Field F] [DecidableEq F]
    {m n k d rRep e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    {V : Fin m → Fin n → F} {D' : Finset (Fin n)}
    (hD' : n - e ≤ D'.card) (hV : ∀ j, V j ∈ reedSolomon α k)
    (hagree : ∀ i ∈ D', ∀ j, witOfTable hnd π₀ j i = V j i) :
    bwExtractFromTable α k hnd e π₀ = V := by
  funext j
  have hdist : hammingDist (witOfTable hnd π₀ j) (V j) ≤ e := by
    have hsum := card_filter_eq_add_hammingDist (witOfTable hnd π₀ j) (V j)
    rw [Fintype.card_fin] at hsum
    have hle := Finset.card_le_card (show D' ⊆ Finset.univ.filter
        fun i => witOfTable hnd π₀ j i = V j i from
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hagree i hi j⟩)
    omega
  dsimp only [bwExtractFromTable]
  rw [berlekampWelchEval_eq_some_of_mem_reedSolomon hα he (hV j) hdist, Option.getD_some]

/-- Exact equivalence between constructive `bwExtractFromTable` and existential
`ligeroExtractFromTable` on every near Round-0 table (`2 * e + k ≤ n`). -/
theorem bwExtractFromTable_eq_ligeroExtractFromTable_of_near {F : Type} [Field F] [DecidableEq F]
    {m n k d rRep e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (π₀ : OracleTable d (LigeroOracleSym F m n rRep))
    {V : Fin m → Fin n → F} {D' : Finset (Fin n)}
    (hD' : n - e ≤ D'.card) (hV : ∀ j, V j ∈ reedSolomon α k)
    (hagree : ∀ i ∈ D', ∀ j, witOfTable hnd π₀ j i = V j i) :
    bwExtractFromTable α k hnd e π₀ = ligeroExtractFromTable α k hnd e π₀ := by
  rw [bwExtractFromTable_eq_of_agreement hα he hnd π₀ hD' hV hagree,
    ligeroExtractFromTable_eq_of_agreement hα he hnd π₀ hD' hV hagree]

/-- Exact equivalence between constructive `bwComposedIopExtract` and existential
`composedIopExtract` on every near Round-0 table (`2 * e + k ≤ n`). -/
theorem bwComposedIopExtract_eq_composedIopExtract_of_near {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep e : ℕ} {α : Fin n → F} (hα : Function.Injective α)
    (he : 2 * e + k ≤ n) (hnd : n ≤ 2 ^ d)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (oracles : Fin (μ + 3) → OracleTable d (ComposedOracleSym F dSc m n rRep))
    {V : Fin m → Fin n → F} {D' : Finset (Fin n)}
    (hD' : n - e ≤ D'.card) (hV : ∀ j, V j ∈ reedSolomon α k)
    (hagree : ∀ i ∈ D', ∀ j,
      witOfTable hnd (projLigeroTable (oracles ⟨0, by omega⟩)) j i = V j i) :
    bwComposedIopExtract hnd e x oracles = composedIopExtract hnd e x oracles :=
  bwExtractFromTable_eq_ligeroExtractFromTable_of_near hα he hnd
    (projLigeroTable (oracles ⟨0, by omega⟩)) hD' hV hagree

-- Concrete cross-module witness over `ZMod 5` (`n = 4`, `k = 2`, `e = 1`): corrupting coordinate
-- `2` of the `2 X + 3` Reed–Solomon codeword by `+ 1` yields a distinct received word `w ≠ c` at
-- Hamming distance `≤ 1` that `berlekampWelchCoeffs` and `berlekampWelchEval` decode back to
-- `2 X + 3` and `c`.
private example :
    ∃ h : Fact (Nat.Prime 5),
      letI := h
      let α : Fin 4 → ZMod 5 := fun i => (i.val : ZMod 5)
      let c : Fin 4 → ZMod 5 := fun i => (Polynomial.C (2 : ZMod 5) * Polynomial.X +
        Polynomial.C 3).eval (α i)
      let w : Fin 4 → ZMod 5 := Function.update c 2 (c 2 + 1)
      w ≠ c ∧
        (berlekampWelchCoeffs α 1 2 w).map BerlekampWelch.polyOfBE =
          some (Polynomial.C 2 * Polynomial.X + Polynomial.C 3) ∧
        berlekampWelchEval α 1 2 w = some c := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨h5, ?_⟩
  intro α c w
  have hinj : Function.Injective α := fun i j h => Fin.ext <| by
    have hv := congrArg ZMod.val h
    simp only [α, ZMod.val_natCast, Nat.mod_eq_of_lt (show i.val < 5 by omega),
      Nat.mod_eq_of_lt (show j.val < 5 by omega)] at hv
    exact hv
  have hne : w ≠ c := fun h => by
    have h2' := congrFun h 2
    simp only [w, Function.update_self, add_eq_left] at h2'
    exact one_ne_zero h2'
  have hpdeg : (Polynomial.C (2 : ZMod 5) * Polynomial.X + Polynomial.C 3).degree <
      ((2 : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt
      (max_lt ?_ (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))))
    rw [← pow_one (Polynomial.X : Polynomial (ZMod 5)), Polynomial.degree_C_mul_X_pow 1 h2]
    exact WithBot.coe_lt_coe.mpr (by omega)
  have hdist : hammingDist c w ≤ 1 := by
    refine (Finset.card_le_card (t := {(2 : Fin 4)}) fun i hi => ?_).trans (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
    by_contra hne2
    exact hi (by simp [w, Function.update_of_ne hne2])
  obtain ⟨q, hq, hqp⟩ := berlekampWelchCoeffs_eq_some hinj (by omega) hpdeg hdist
  refine ⟨hne, by rw [hq, Option.map_some, hqp], ?_⟩
  have hc : c ∈ reedSolomon α 2 := mem_reedSolomon.mpr ⟨_, hpdeg, rfl⟩
  rw [hammingDist_comm] at hdist
  exact berlekampWelchEval_eq_some_of_mem_reedSolomon hinj (by omega) hc hdist

end Cslib.Crypto.Protocols.Ligero
