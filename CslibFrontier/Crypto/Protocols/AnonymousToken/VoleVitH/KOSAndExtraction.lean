/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.KOSExtractor
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 5-Key KOS Interpolation, Binary Small-VOLE Extraction, and Bitness Counterexample

Formalizes the KOS affine-line extraction and binary small-VOLE extraction layers for FAEST v3
VOLE-in-the-Head (VitH) proofs (following Jonathan Katz's December 2026 MOLE security definitions
and proofs draft, IETF MOLE work with comments from Chris Patton, and Flamini et al.,
`eprint.iacr.org/2026/870`, building on [BaumEtAl2026FAEST]), together with a kernel-verified
counterexample establishing that explicit bitness constraints are necessary for binary small-VOLE
extraction:

1. **5-Key KOS Linear Hash & Exact `eta` Bound**:
   * `VithKosKey`, `vithKosHashLinear`: `F(Y)_j = Phi_{k_{j+1}}(Y) + lam_j * Phi_{k_0}(Y)` for
     `j < 4`, with `lam_0..lam_3, k_0..k_3 ∈ F` and a 64-bit key `k_4 ∈ K64` injected via
     `emb64 : K64 ↪ F`.
   * `vithBracket`, `vithBracket_eq_kosAffineDefect`: proves exact equality between the 3-point
     collinearity bracket `[B] = (z_2 + z_3) B_1 + (z_3 + z_1) B_2 + (z_1 + z_2) B_3` and
     `VOLE.kosAffineDefect` over characteristic 2, plus mask cancellation
     (`vithKosHash_bracket_eq`).
   * `vithKosEta`, `toOuterMeasure_vithKosHash_eq_le_eta`, `toOuterMeasure_vithHasBadTriple_le`:
     proves `Pr[F([Y]) = [T]] ≤ N⁻⁴ + ((m - 1) / N)⁴ * min(1, (m - 1) / |K64|)` and the exact
     `(openings.length.choose 3) * eta` union bound over triples, yielding a unique affine line
     `Y_delta = V* + W(delta) U*` for all accepted openings
     (`exists_unique_kosLine_of_not_vithHasBadTriple`).
2. **Straight-Line Binary Small-VOLE Extraction under Explicit Bitness Constraints**:
   * `HasBitnessConstraints`: explicit hypothesis `C_1(w) = ... = C_M(w) = 0 → w ∈ {0, 1}^n`, plus
     `hasBitnessConstraints_of_bitPolys` (discharged when each wire has `w_r (w_r + 1) = 0`).
   * `vithCandidateWitness`, `extract_binary_smallVole_of_bitness`: proves straight-line binary
     extraction (`∃ i : Fin τ, w* = d + u^(i) + corr_i`) directly from `HasBitnessConstraints` and
     two distinct challenges `δ ≠ δ'`, without rewinding.
3. **Concrete Bitness-Necessity Counterexample on `FAEST-EM-128f`**:
   * Constructs 17 kernel-verified pairwise-coprime monic binary polynomials of degrees
     `(8, 7, ..., 7)` partitioned into `I_0 = {0..7}` (`deg P_0 = 57`) and `I_1 = {8..16}`
     (`deg P_1 = 63`) inside `BinaryField 128`.
   * Proves `s = W(P_0) / (W(P_0) + W(P_1)) ∉ {0, 1}` defines a `57`-dimensional `F_2`-subspace
     `S` of raw challenges (`Module.finrank (ZMod 2) S = 57`) on which a cheating prover
     (`u^(i) = 0` on `I_0`, `1` on `I_1`, `corr_i = 0`, `d = 0`) passes BOTH KOS and QuickSilver
     for `C(w) = w_0 + s`, while EVERY binary extractor candidate `w^(i)` (`i : Fin 17`) fails
     `C(w^(i)) = 0` with probability 1.

## Main definitions

* `VithKosKey`, `vithKosHashLinear`, `vithBracket`, `vithKosEta`, `VithKosOpening`,
  `VithHasBadTriple`: 5-key KOS hash, 3-point bracket, `eta` bound, opening record, and
  bad-triple predicate.
* `zmod2ToField`, `HasBitnessConstraints`, `vithCandidateWitness`: binary embedding, explicit
  bitness-constraint predicate, and straight-line candidate witness.
* `em128fCrtModCodes`, `em128fCrtModPoly`, `em128fP0Poly`, `em128fP1Poly`, `em128fW`,
  `em128fCounterSlope`, `vecToPoly`, `Em128fRawChal`, `em128fCounterMap`,
  `em128fCounterSubspace`: concrete 17-modulus `FAEST-EM-128f` bitness-necessity counterexample.

## Main results

* `vithBracket_eq_kosAffineDefect`, `vithKosHash_bracket_eq`: char-2 equivalence with
  `VOLE.kosAffineDefect` and mask cancellation.
* `toOuterMeasure_vithKosHash_eq_le_eta`, `toOuterMeasure_vithHasBadTriple_le`,
  `exists_unique_kosLine_of_not_vithHasBadTriple`: exact 5-key `eta` bound, `choose 3` union bound,
  and affine-line extraction.
* `hasBitnessConstraints_of_bitPolys`, `extract_binary_smallVole_of_bitness`: straight-line binary
  extraction under `HasBitnessConstraints`.
* `em128fCrtModPoly_pairwise_coprime`, `em128fCounterSlope_not_binary`,
  `em128fCounterSubspace_finrank`, `em128f_bitness_counterexample`: non-vacuous `57`-dimensional
  `FAEST-EM-128f` refutation of binary extraction when `HasBitnessConstraints` is omitted.
-/

public section

namespace Cslib.Crypto.AnonymousToken.VoleVitH

open Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.VOLE
open scoped BigOperators ENNReal Polynomial

/-! ### 1. 5-Key KOS Linear Hash, 3-Point Bracket, and Exact `eta` Bound -/

section VithKOS

/-- Five-key KOS challenge `(lam_0..lam_3, k_0, k_1..k_3, k_4)`: four multipliers
`lam : Fin 4 → F`, primary key `k0 : F`, three full-field secondary keys `kMain : Fin 3 → F`,
and one 64-bit secondary key `k4 : K64` embedded into `F`. -/
@[ext]
structure VithKosKey (F K64 : Type) where
  /-- Independent multipliers `lam_0, lam_1, lam_2, lam_3 ∈ F`. -/
  lam : Fin 4 → F
  /-- Shared primary polynomial-hash key `k_0 ∈ F`. -/
  k0 : F
  /-- Full-field secondary polynomial-hash keys `k_1, k_2, k_3 ∈ F`. -/
  kMain : Fin 3 → F
  /-- Zero-extended 64-bit secondary polynomial-hash key `k_4 ∈ K64`. -/
  k4 : K64
  deriving DecidableEq

/-- Canonical product equivalence for `VithKosKey F K64`. -/
@[expose] def vithKosKeyEquiv (F K64 : Type) :
    VithKosKey F K64 ≃ (Fin 4 → F) × (F × (Fin 3 → F) × K64) where
  toFun k := (k.lam, (k.k0, k.kMain, k.k4))
  invFun := fun (lam, k0, kMain, k4) => ⟨lam, k0, kMain, k4⟩
  left_inv k := by
    cases k
    rfl
  right_inv := fun (_, _, _, _) => rfl

instance instFintypeVithKosKey (F K64 : Type) [Fintype F] [Fintype K64] :
    Fintype (VithKosKey F K64) :=
  Fintype.ofEquiv _ (vithKosKeyEquiv F K64).symm

instance instNonemptyVithKosKey (F K64 : Type) [Nonempty F] [Nonempty K64] :
    Nonempty (VithKosKey F K64) :=
  ⟨⟨fun _ => Classical.arbitrary F, Classical.arbitrary F, fun _ => Classical.arbitrary F,
    Classical.arbitrary K64⟩⟩

private theorem card_vithKosKey (F K64 : Type) [Fintype F] [Fintype K64] :
    Fintype.card (VithKosKey F K64) = Fintype.card F ^ 8 * Fintype.card K64 := by
  rw [Fintype.card_congr (vithKosKeyEquiv F K64)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  ring

/-- Secondary evaluation point `k_{j+1}` (`k_1, k_2, k_3` for `j < 3` and `emb64 k_4` for
`j = 3`). -/
@[expose] def VithKosKey.kSec {F K64 : Type} (emb64 : K64 ↪ F)
    (key : VithKosKey F K64) (j : Fin 4) : F :=
  if hj : j.val < 3 then key.kMain ⟨j.val, hj⟩ else emb64 key.k4

/-- Five-key KOS linear map `F : F^m →ₗ[F] F^4`, defined by
`F(Y)_j = Phi_{k_{j+1}}(Y) + lam_j * Phi_{k_0}(Y)`. -/
@[expose] def vithKosHashLinear {F K64 : Type} [Field F] (emb64 : K64 ↪ F)
    (key : VithKosKey F K64) (m : ℕ) : (Fin m → F) →ₗ[F] (Fin 4 → F) where
  toFun Y j := coeffPolyHash (key.kSec emb64 j) Y + key.lam j * coeffPolyHash key.k0 Y
  map_add' X Y := funext fun j => by
    simp only [Pi.add_apply, coeffPolyHash_add]
    ring
  map_smul' c Y := funext fun j => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, coeffPolyHash_smul]
    ring

/-- Coordinate formula for `vithKosHashLinear`. -/
@[simp] theorem vithKosHashLinear_apply {F K64 : Type} [Field F]
    (emb64 : K64 ↪ F) (key : VithKosKey F K64) (m : ℕ) (Y : Fin m → F) (j : Fin 4) :
    vithKosHashLinear emb64 key m Y j =
      coeffPolyHash (key.kSec emb64 j) Y + key.lam j * coeffPolyHash key.k0 Y := rfl

/-- Three-point collinearity bracket
`[B] = (z_2 + z_3) • B_1 + (z_3 + z_1) • B_2 + (z_1 + z_2) • B_3`. -/
@[expose] def vithBracket {F V : Type*} [Add F] [Add V] [SMul F V]
    (z₁ z₂ z₃ : F) (B₁ B₂ B₃ : V) : V :=
  (z₂ + z₃) • B₁ + (z₃ + z₁) • B₂ + (z₁ + z₂) • B₃

/-- Over any characteristic-2 field, `vithBracket` equals `VOLE.kosAffineDefect` identically. -/
theorem vithBracket_eq_kosAffineDefect {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (z₁ z₂ z₃ : F) (B₁ B₂ B₃ : V) :
    vithBracket z₁ z₂ z₃ B₁ B₂ B₃ = kosAffineDefect (z₁, B₁) (z₂, B₂) (z₃, B₃) := by
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
  have h2V : ∀ v : V, (2 : F) • v = 0 := fun v => by rw [h2F, zero_smul]
  have hdiff : vithBracket z₁ z₂ z₃ B₁ B₂ B₃ - kosAffineDefect (z₁, B₁) (z₂, B₂) (z₃, B₃) =
      (2 : F) • (z₂ • B₁ + z₃ • B₂ + z₁ • B₃) := by
    simp only [vithBracket, kosAffineDefect]
    module
  rw [h2V] at hdiff
  exact sub_eq_zero.mp hdiff

/-- **Mask cancellation under the 3-point bracket**: if three openings satisfy
`T_r + Flin Y_r = Vtilde + z_r • Utilde` over characteristic 2, then `Flin [Y] = [T]`. -/
theorem vithKosHash_bracket_eq {F V W : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (Flin : V →ₗ[F] W) (Utilde Vtilde : W)
    {z₁ z₂ z₃ : F} {Y₁ Y₂ Y₃ : V} {T₁ T₂ T₃ : W}
    (h₁ : T₁ + Flin Y₁ = Vtilde + z₁ • Utilde)
    (h₂ : T₂ + Flin Y₂ = Vtilde + z₂ • Utilde)
    (h₃ : T₃ + Flin Y₃ = Vtilde + z₃ • Utilde) :
    Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃) = vithBracket z₁ z₂ z₃ T₁ T₂ T₃ := by
  have h2W : ∀ w : W, (2 : F) • w = 0 := fun w => by rw [CharTwo.two_eq_zero, zero_smul]
  have hsum : vithBracket z₁ z₂ z₃ T₁ T₂ T₃ + Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃) = 0 := by
    have hlin : vithBracket z₁ z₂ z₃ T₁ T₂ T₃ + Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃) =
        (z₂ + z₃) • (T₁ + Flin Y₁) + (z₃ + z₁) • (T₂ + Flin Y₂) +
        (z₁ + z₂) • (T₃ + Flin Y₃) := by
      simp only [vithBracket, map_add, map_smul]
      module
    rw [hlin, h₁, h₂, h₃]
    have hcomb :
        (z₂ + z₃) • (Vtilde + z₁ • Utilde) + (z₃ + z₁) • (Vtilde + z₂ • Utilde) +
        (z₁ + z₂) • (Vtilde + z₃ • Utilde) =
        (2 : F) • ((z₁ + z₂ + z₃) • Vtilde + (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) • Utilde) := by
      module
    rw [hcomb, h2W]
  have h2add : ∀ w : W, w + w = 0 := fun w => by
    have := h2W w
    rwa [two_smul] at this
  calc Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃)
      = (vithBracket z₁ z₂ z₃ T₁ T₂ T₃ + vithBracket z₁ z₂ z₃ T₁ T₂ T₃) +
          Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃) := by rw [h2add, zero_add]
    _ = vithBracket z₁ z₂ z₃ T₁ T₂ T₃ +
          (vithBracket z₁ z₂ z₃ T₁ T₂ T₃ + Flin (vithBracket z₁ z₂ z₃ Y₁ Y₂ Y₃)) := by abel
    _ = vithBracket z₁ z₂ z₃ T₁ T₂ T₃ := by rw [hsum, add_zero]

/-- Five-key KOS collision bound `eta`:
`eta(N, m, K64card) = N⁻⁴ + ((m - 1) / N)⁴ * min(1, (m - 1) / K64card)`. -/
@[expose] noncomputable def vithKosEta (N m K64card : ℕ) : ℝ :=
  ((N : ℝ) ^ 4)⁻¹ +
    (((m - 1 : ℕ) : ℝ) / (N : ℝ)) ^ 4 *
      min 1 (((m - 1 : ℕ) : ℝ) / (K64card : ℝ))

private def deltaLast {F : Type*} [Zero F] (m' : ℕ) (c : F) : Fin (m' + 1) → F :=
  fun i => if i.val = m' then c else 0

private theorem coeffPolyHash_deltaLast {F : Type*} [Field F] (k : F) (m' : ℕ) (c : F) :
    coeffPolyHash k (deltaLast m' c) = c := by
  rw [coeffPolyHash_eq_polynomialHash_rev, polynomialHash,
    Finset.sum_eq_single (0 : Fin (m' + 1))]
  · simp [deltaLast]
  · intro j _ hj0
    have hj : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
    have hne : m' - j.val ≠ m' := by omega
    simp [deltaLast, Fin.val_rev, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem card_filter_coeffPolyHash_eq_le {F S : Type*} [Field F] [Fintype S] [Nonempty S]
    [DecidableEq F] (emb : S ↪ F) {m' : ℕ} {Y : Fin (m' + 1) → F}
    (hnonconst : ∃ i : Fin (m' + 1), i.val < m' ∧ Y i ≠ 0) (c : F) :
    (Finset.univ.filter fun s : S => coeffPolyHash (emb s) Y = c).card ≤ m' := by
  let Y' : Fin (m' + 1) → F := Y - deltaLast m' c
  have hY'ne : Y' ≠ 0 := by
    obtain ⟨i, hi, hYi⟩ := hnonconst
    intro h0
    have := congrFun h0 i
    simp [Y', deltaLast, Nat.ne_of_lt hi, hYi] at this
  have hU := isUniversalHash_coeffPolyHash_of_embedding emb (m' + 1) Y' 0 hY'ne
  rw [PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv, Nat.add_sub_cancel,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    ENNReal.div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)] at hU
  have hfilt : (Finset.univ.filter fun s : S => coeffPolyHash (emb s) Y = c) =
      Finset.univ.filter fun s : S =>
        coeffPolyHash (emb s) Y' = coeffPolyHash (emb s) (0 : Fin (m' + 1) → F) := by
    ext s
    have hlin : coeffPolyHash (emb s) Y' = coeffPolyHash (emb s) Y - c := by
      have h := (coeffPolyHashLinear (emb s) (m' + 1)).map_sub Y (deltaLast m' c)
      simpa [coeffPolyHashLinear_apply, coeffPolyHash_deltaLast] using h
    simp [hlin, sub_eq_zero]
  rw [hfilt]
  exact_mod_cast hU

/-- **Exact 5-key KOS collision bound (`eta`)**: for any nonzero vector `Y : Fin m → F` and any
target `t : Fin 4 → F`, a uniform 5-key challenge `key ← VithKosKey F K64` satisfies `F(Y) = t`
with probability at most `vithKosEta |F| m |K64|`. -/
theorem toOuterMeasure_vithKosHash_eq_le_eta {F K64 : Type} [Field F] [Fintype F]
    [Fintype K64] [Nonempty K64] (emb64 : K64 ↪ F) {m : ℕ}
    {Y : Fin m → F} (hY : Y ≠ 0) (t : Fin 4 → F) :
    ((PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure
        {key | vithKosHashLinear emb64 key m Y = t}).toReal ≤
      vithKosEta (Fintype.card F) m (Fintype.card K64) := by
  classical
  cases m with
  | zero => exact absurd (funext fun i => i.elim0) hY
  | succ m' =>
    set N := Fintype.card F
    set K := Fintype.card K64
    let A := Finset.univ.filter fun key : VithKosKey F K64 =>
      vithKosHashLinear emb64 key (m' + 1) Y = t ∧ coeffPolyHash key.k0 Y ≠ 0
    let B := Finset.univ.filter fun key : VithKosKey F K64 =>
      vithKosHashLinear emb64 key (m' + 1) Y = t ∧ coeffPolyHash key.k0 Y = 0
    have hsplit : (Finset.univ.filter fun key : VithKosKey F K64 =>
        vithKosHashLinear emb64 key (m' + 1) Y = t).card ≤ A.card + B.card := by
      refine (Finset.card_le_card fun key hk => ?_).trans (Finset.card_union_le A B)
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hk ⊢
      tauto
    have hA_le : A.card ≤ N ^ 4 * K := by
      refine (Finset.card_le_card_of_injOn (fun key : VithKosKey F K64 =>
          (key.k0, key.kMain, key.k4)) (fun _ _ => Finset.mem_univ _) ?_).trans_eq ?_
      · rintro ⟨l₁, k0₁, kM₁, k4₁⟩ h₁ ⟨l₂, k0₂, kM₂, k4₂⟩ h₂ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have ⟨h1e, h1n⟩ := (Finset.mem_filter.mp h₁).2
        have h2e := (Finset.mem_filter.mp h₂).2.1
        refine VithKosKey.ext (funext fun j => ?_) rfl rfl rfl
        have he := (congrFun h1e j).trans (congrFun h2e j).symm
        simp only [vithKosHashLinear_apply] at he
        exact mul_right_cancel₀ h1n (add_left_cancel he)
      · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, N, K]
        ring
    have hB_le : B.card ≤ N ^ 4 * m' ^ 4 * min K m' := by
      by_cases hnc : ∃ i : Fin (m' + 1), i.val < m' ∧ Y i ≠ 0
      · let S0 := Finset.univ.filter fun k0 : F => coeffPolyHash k0 Y = 0
        let Sj : Fin 3 → Finset F := fun j =>
          Finset.univ.filter fun k : F => coeffPolyHash k Y = t j.castSucc
        let S4 := Finset.univ.filter fun k4 : K64 => coeffPolyHash (emb64 k4) Y = t 3
        calc B.card ≤ ((Finset.univ : Finset (Fin 4 → F)) ×ˢ
                (S0 ×ˢ (Fintype.piFinset Sj ×ˢ S4))).card := by
              refine Finset.card_le_card_of_injOn (vithKosKeyEquiv F K64) ?_
                (fun _ _ _ _ h => (vithKosKeyEquiv F K64).injective h)
              intro key hkey
              have ⟨h1, h0⟩ := (Finset.mem_filter.mp hkey).2
              simp only [Finset.mem_coe, vithKosKeyEquiv, Equiv.coe_fn_mk, Finset.mem_product,
                Finset.mem_univ, true_and, Fintype.mem_piFinset, S0, Sj, S4, Finset.mem_filter]
              refine ⟨h0, fun j => ?_, ?_⟩
              · simpa [vithKosHashLinear_apply, h0, VithKosKey.kSec, j.isLt] using
                  congrFun h1 j.castSucc
              · simpa [vithKosHashLinear_apply, h0, VithKosKey.kSec] using congrFun h1 3
          _ = N ^ 4 * (S0.card * ((∏ j : Fin 3, (Sj j).card) * S4.card)) := by
              simp [Finset.card_product, Fintype.card_piFinset, N]
          _ ≤ N ^ 4 * (m' * ((∏ _j : Fin 3, m') * min K m')) := by
              gcongr
              · exact card_filter_coeffPolyHash_eq_le (Function.Embedding.refl F) hnc 0
              · exact card_filter_coeffPolyHash_eq_le (Function.Embedding.refl F) hnc _
              · exact le_min ((Finset.card_filter_le _ _).trans_eq (by simp [K]))
                  (card_filter_coeffPolyHash_eq_le emb64 hnc (t 3))
          _ = N ^ 4 * m' ^ 4 * min K m' := by
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              ring
      · push Not at hnc
        set c := Y ⟨m', Nat.lt_succ_self m'⟩
        have hYeq : Y = deltaLast m' c := funext fun i => by
          by_cases hi : i.val = m'
          · simpa [deltaLast, hi, c] using congrArg Y (Fin.ext hi)
          · simp [deltaLast, hi, hnc i (by omega)]
        have hcne : c ≠ 0 := fun hc0 => hY (funext fun i => by
          rw [hYeq, hc0]
          simp [deltaLast])
        have hBempty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun key hk => by
          have h0 := (Finset.mem_filter.mp hk).2.2
          rw [hYeq, coeffPolyHash_deltaLast] at h0
          exact hcne h0
        simp [hBempty]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr Fintype.card_pos
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal, card_vithKosKey, Nat.cast_mul, Nat.cast_pow,
      div_le_iff₀ (by positivity)]
    refine (show ((Finset.univ.filter fun key : VithKosKey F K64 =>
        vithKosHashLinear emb64 key (m' + 1) Y = t).card : ℝ) ≤
        ((N ^ 4 * K + N ^ 4 * m' ^ 4 * min K m' : ℕ) : ℝ) by
      exact_mod_cast hsplit.trans (Nat.add_le_add hA_le hB_le)).trans_eq ?_
    change ((N ^ 4 * K + N ^ 4 * m' ^ 4 * min K m' : ℕ) : ℝ) =
      vithKosEta N (m' + 1) K * ((N : ℝ) ^ 8 * K)
    unfold vithKosEta
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.mono_cast.map_min,
      add_mul, div_eq_mul_inv, mul_pow, inv_pow]
    have hN4 : ((N : ℝ) ^ 4)⁻¹ * (N : ℝ) ^ 8 = (N : ℝ) ^ 4 := by
      rw [show (N : ℝ) ^ 8 = (N : ℝ) ^ 4 * (N : ℝ) ^ 4 by ring, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 4 hNpos.ne'), one_mul]
    have hKmin : min (1 : ℝ) ((m' : ℝ) * (K : ℝ)⁻¹) * K = min (K : ℝ) m' := by
      rw [min_mul_of_nonneg _ _ hKpos.le, one_mul, mul_assoc, inv_mul_cancel₀ hKpos.ne', mul_one]
    rw [← mul_assoc, hN4,
      show (m' : ℝ) ^ 4 * ((N : ℝ) ^ 4)⁻¹ * min 1 ((m' : ℝ) * (K : ℝ)⁻¹) * ((N : ℝ) ^ 8 * K) =
        (((N : ℝ) ^ 4)⁻¹ * (N : ℝ) ^ 8) * (m' : ℝ) ^ 4 *
          (min 1 ((m' : ℝ) * (K : ℝ)⁻¹) * K) by ring,
      hN4, hKmin]

/-- An opening triple `(chal, resp, tag)` recorded for a 5-key KOS consistency check. -/
@[ext]
structure VithKosOpening (F : Type) (m : ℕ) where
  /-- Field challenge `z ∈ F`. -/
  chal : F
  /-- Response vector `Y ∈ F^m`. -/
  resp : Fin m → F
  /-- Consistency tag `T ∈ F^4`. -/
  tag : Fin 4 → F

/-- Bad-triple predicate for the KOS consistency check
(`T_delta + F(Y_delta) = Vtilde + z • Utilde`): three openings at pairwise distinct challenges
have `[Y] ≠ 0` and `F([Y]) = [T]`. -/
@[expose] def VithHasBadTriple {F : Type} [Field F] {m : ℕ}
    (Flin : (Fin m → F) →ₗ[F] (Fin 4 → F))
    (openings : List (VithKosOpening F m)) : Prop :=
  ∃ p₀ ∈ openings, ∃ p₁ ∈ openings, ∃ p₂ ∈ openings,
    p₀.chal ≠ p₁.chal ∧ p₀.chal ≠ p₂.chal ∧ p₁.chal ≠ p₂.chal ∧
    vithBracket p₀.chal p₁.chal p₂.chal p₀.resp p₁.resp p₂.resp ≠ 0 ∧
    Flin (vithBracket p₀.chal p₁.chal p₂.chal p₀.resp p₁.resp p₂.resp) =
      vithBracket p₀.chal p₁.chal p₂.chal p₀.tag p₁.tag p₂.tag

private theorem vithBracket_perm_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {α : Type*} [DecidableEq α] (f : α → F) (g : α → V)
    {i₀ i₁ i₂ j₀ j₁ j₂ : α}
    (hi₀ : i₀ ∈ ({j₀, j₁, j₂} : Finset α)) (hi₁ : i₁ ∈ ({j₀, j₁, j₂} : Finset α))
    (hi₂ : i₂ ∈ ({j₀, j₁, j₂} : Finset α))
    (h₀₁ : i₀ ≠ i₁) (h₀₂ : i₀ ≠ i₂) (h₁₂ : i₁ ≠ i₂) :
    vithBracket (f i₀) (f i₁) (f i₂) (g i₀) (g i₁) (g i₂) =
      vithBracket (f j₀) (f j₁) (f j₂) (g j₀) (g j₁) (g j₂) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀ hi₁ hi₂
  rcases hi₀ with rfl | rfl | rfl <;>
    rcases hi₁ with rfl | rfl | rfl <;>
    rcases hi₂ with rfl | rfl | rfl
  all_goals try contradiction
  all_goals simp only [vithBracket]
  all_goals module

/-- **KOS triple union bound**: over a uniform 5-key challenge `key ← VithKosKey F K64`,
`VithHasBadTriple` holds on `openings` (of length `R_0`) with probability at most
`(openings.length.choose 3) * vithKosEta |F| m |K64|`. -/
theorem toOuterMeasure_vithHasBadTriple_le {F K64 : Type} [Field F] [Fintype F]
    [Fintype K64] [Nonempty K64] (emb64 : K64 ↪ F) {m : ℕ}
    (openings : List (VithKosOpening F m)) :
    ((PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure
        {key | VithHasBadTriple (vithKosHashLinear emb64 key m) openings}).toReal ≤
      (openings.length.choose 3 : ℝ) * vithKosEta (Fintype.card F) m (Fintype.card K64) := by
  classical
  let triples := (Finset.univ : Finset (Fin openings.length)).powersetCard 3
  let badSet (T : Finset (Fin openings.length)) : Set (VithKosKey F K64) :=
    {key | ∃ i₀ ∈ T, ∃ i₁ ∈ T, ∃ i₂ ∈ T, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
      let p₀ := openings.get i₀
      let p₁ := openings.get i₁
      let p₂ := openings.get i₂
      vithBracket p₀.chal p₁.chal p₂.chal p₀.resp p₁.resp p₂.resp ≠ 0 ∧
      vithKosHashLinear emb64 key m
          (vithBracket p₀.chal p₁.chal p₂.chal p₀.resp p₁.resp p₂.resp) =
        vithBracket p₀.chal p₁.chal p₂.chal p₀.tag p₁.tag p₂.tag}
  have hbi : (PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure
      {key | VithHasBadTriple (vithKosHashLinear emb64 key m) openings} ≤
      ∑ T ∈ triples, (PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure (badSet T) := by
    refine (MeasureTheory.measure_mono (t := ⋃ T ∈ triples, badSet T) ?_).trans
      (MeasureTheory.measure_biUnion_finset_le triples badSet)
    rintro key ⟨_, hp₀, _, hp₁, _, hp₂, hne₀₁, hne₀₂, hne₁₂, hbr, hEq⟩
    obtain ⟨i₀, rfl⟩ := List.mem_iff_get.mp hp₀
    obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp hp₁
    obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp hp₂
    have hi₀₁ : i₀ ≠ i₁ := fun h => hne₀₁ (by rw [h])
    have hi₀₂ : i₀ ≠ i₂ := fun h => hne₀₂ (by rw [h])
    have hi₁₂ : i₁ ≠ i₂ := fun h => hne₁₂ (by rw [h])
    refine Set.mem_iUnion₂.mpr ⟨{i₀, i₁, i₂}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_eq_three.mpr ⟨i₀, i₁, i₂, hi₀₁, hi₀₂, hi₁₂, rfl⟩⟩,
      i₀, by simp, i₁, by simp, i₂, by simp, hi₀₁, hi₀₂, hi₁₂, hbr, hEq⟩
  ennreal_to_real at hbi
  refine hbi.trans ((Finset.sum_le_sum
    (g := fun _ => vithKosEta (Fintype.card F) m (Fintype.card K64)) fun T hT => ?_).trans_eq
      (by simp [triples, Finset.card_powersetCard]))
  obtain ⟨j₀, j₁, j₂, _, _, _, rfl⟩ :=
    Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hT).2
  let p₀ := openings.get j₀
  let p₁ := openings.get j₁
  let p₂ := openings.get j₂
  set bY := vithBracket p₀.chal p₁.chal p₂.chal p₀.resp p₁.resp p₂.resp
  set bT := vithBracket p₀.chal p₁.chal p₂.chal p₀.tag p₁.tag p₂.tag
  have hsub : badSet {j₀, j₁, j₂} ⊆
      {key | bY ≠ 0 ∧ vithKosHashLinear emb64 key m bY = bT} := by
    rintro key ⟨i₀, hi₀, i₁, hi₁, i₂, hi₂, h₀₁, h₀₂, h₁₂, hbr, hEq⟩
    have heqY := vithBracket_perm_eq (fun i => (openings.get i).chal)
      (fun i => (openings.get i).resp) hi₀ hi₁ hi₂ h₀₁ h₀₂ h₁₂
    have heqT := vithBracket_perm_eq (fun i => (openings.get i).chal)
      (fun i => (openings.get i).tag) hi₀ hi₁ hi₂ h₀₁ h₀₂ h₁₂
    dsimp only [bY, bT, p₀, p₁, p₂]
    exact ⟨heqY ▸ hbr, by rwa [← heqY, ← heqT]⟩
  by_cases h0 : bY = 0
  · rw [Set.eq_empty_of_subset_empty (hsub.trans (by simp [h0])), MeasureTheory.measure_empty,
      ENNReal.toReal_zero]
    unfold vithKosEta
    have hmin : (0 : ℝ) ≤ min 1 (((m - 1 : ℕ) : ℝ) / (Fintype.card K64 : ℝ)) :=
      le_min zero_le_one (by positivity)
    positivity
  · have hmono : (PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure (badSet {j₀, j₁, j₂}) ≤
        (PMF.uniformOfFintype (VithKosKey F K64)).toOuterMeasure
          {key | vithKosHashLinear emb64 key m bY = bT} :=
      MeasureTheory.measure_mono fun key hk => (hsub hk).2
    ennreal_to_real at hmono
    exact hmono.trans (toOuterMeasure_vithKosHash_eq_le_eta emb64 h0 bT)

/-- **Affine-line interpolation outside `VithHasBadTriple`**: when `openings` has a unique response
per challenge and `¬ VithHasBadTriple Flin openings`, for any `(Utilde, Vtilde)` with at least two
accepted openings `p₀, p₁` (`p₀.chal ≠ p₁.chal`), there exists a unique `line : KOSLine (Fin m → F)`
matching every accepted opening in `openings`. -/
theorem exists_unique_kosLine_of_not_vithHasBadTriple {F : Type} [Field F] [CharP F 2] {m : ℕ}
    (Flin : (Fin m → F) →ₗ[F] (Fin 4 → F))
    {openings : List (VithKosOpening F m)}
    (hgraph : ∀ p ∈ openings, ∀ q ∈ openings, p.chal = q.chal → p.resp = q.resp)
    (hnobad : ¬ VithHasBadTriple Flin openings)
    (Utilde Vtilde : Fin 4 → F)
    {p₀ p₁ : VithKosOpening F m}
    (hp₀ : p₀ ∈ openings) (hp₁ : p₁ ∈ openings) (hne : p₀.chal ≠ p₁.chal)
    (hacc₀ : p₀.tag + Flin p₀.resp = Vtilde + p₀.chal • Utilde)
    (hacc₁ : p₁.tag + Flin p₁.resp = Vtilde + p₁.chal • Utilde) :
    ∃! line : KOSLine (Fin m → F),
      ∀ p ∈ openings, p.tag + Flin p.resp = Vtilde + p.chal • Utilde →
        line.eval p.chal = p.resp := by
  have hd : p₁.chal - p₀.chal ≠ 0 := sub_ne_zero.mpr hne.symm
  let Ustar : Fin m → F := (p₁.chal - p₀.chal)⁻¹ • (p₁.resp - p₀.resp)
  let Vstar : Fin m → F := p₀.resp - p₀.chal • Ustar
  let line : KOSLine (Fin m → F) := ⟨Ustar, Vstar⟩
  have hdiff (p : VithKosOpening F m) : line.eval p.chal - p.resp =
      -(p₁.chal - p₀.chal)⁻¹ • kosAffineDefect (p₀.chal, p₀.resp) (p₁.chal, p₁.resp)
        (p.chal, p.resp) := by
    simp only [KOSLine.eval, line, Vstar, Ustar, kosAffineDefect, smul_sub, smul_smul,
      neg_mul, inv_mul_cancel₀ hd, neg_smul, one_smul]
    module
  have heval0 : line.eval p₀.chal = p₀.resp := by
    simp [line, KOSLine.eval, Vstar]
  have heval1 : line.eval p₁.chal = p₁.resp := by
    have h := hdiff p₁
    simp only [kosAffineDefect, sub_self, smul_zero] at h
    exact sub_eq_zero.mp h
  refine ⟨line, fun p hp hacc => ?_, fun line' hline' =>
    KOSLine.eq_of_eval_eq hne
      ((hline' p₀ hp₀ hacc₀).trans heval0.symm)
      ((hline' p₁ hp₁ hacc₁).trans heval1.symm)⟩
  by_cases h0 : p.chal = p₀.chal
  · rw [h0, heval0, hgraph p hp p₀ hp₀ h0]
  · by_cases h1 : p.chal = p₁.chal
    · rw [h1, heval1, hgraph p hp p₁ hp₁ h1]
    · have hbr0 : vithBracket p₀.chal p₁.chal p.chal p₀.resp p₁.resp p.resp = 0 := by
        by_contra hbrne
        exact hnobad ⟨p₀, hp₀, p₁, hp₁, p, hp, hne, Ne.symm h0, Ne.symm h1, hbrne,
          vithKosHash_bracket_eq Flin Utilde Vtilde hacc₀ hacc₁ hacc⟩
      rw [vithBracket_eq_kosAffineDefect] at hbr0
      have h := hdiff p
      rw [hbr0, smul_zero] at h
      exact sub_eq_zero.mp h

end VithKOS

/-! ### 2. Straight-Line Binary Small-VOLE Extraction under Explicit Bitness Constraints -/

section BinarySmallVOLE

/-- Canonical bit embedding `ZMod 2 →+* F` into any characteristic-2 field `F`. -/
@[expose] def zmod2ToField {F : Type*} [Field F] [CharP F 2] : ZMod 2 →+* F :=
  ZMod.castHom dvd_rfl F

/-- `zmod2ToField` maps `0` to `0`. -/
@[simp] theorem zmod2ToField_zero {F : Type*} [Field F] [CharP F 2] :
    zmod2ToField (F := F) 0 = 0 := map_zero _

/-- `zmod2ToField` maps `1` to `1`. -/
@[simp] theorem zmod2ToField_one {F : Type*} [Field F] [CharP F 2] :
    zmod2ToField (F := F) 1 = 1 := map_one _

/-- Every image of `zmod2ToField` is binary (`0` or `1`). -/
theorem zmod2ToField_eq_zero_or_one {F : Type*} [Field F] [CharP F 2] (b : ZMod 2) :
    zmod2ToField (F := F) b = 0 ∨ zmod2ToField (F := F) b = 1 := by
  fin_cases b
  · exact Or.inl zmod2ToField_zero
  · exact Or.inr zmod2ToField_one

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Explicit Bitness-Constraint Hypothesis**: every field assignment `w : Fin n → F`
simultaneously annihilating all constraint polynomials `C_0, ..., C_{M-1}` must be binary
(`w j ∈ {0, 1}` for all `j : Fin n`). Required for straight-line binary small-VOLE extraction. -/
@[expose] def HasBitnessConstraints {F : Type*} [CommSemiring F] {n M : ℕ}
    (C : Fin M → MvPolynomial (Fin n) F) : Prop :=
  ∀ w : Fin n → F, (∀ r : Fin M, MvPolynomial.eval w (C r) = 0) →
    ∀ j : Fin n, w j = 0 ∨ w j = 1

/-- Including the degree-2 bitness polynomials `w_j * (w_j + 1) = 0` for every witness wire `j`
discharges `HasBitnessConstraints` over any characteristic-2 field. -/
theorem hasBitnessConstraints_of_bitPolys {F : Type*} [Field F] [CharP F 2] {n M : ℕ}
    (C : Fin M → MvPolynomial (Fin n) F)
    (hbits : ∀ j : Fin n, ∃ r : Fin M,
      C r = MvPolynomial.X j * (MvPolynomial.X j + 1)) :
    HasBitnessConstraints C := by
  intro w hzero j
  obtain ⟨r, hr⟩ := hbits j
  have hev := hzero r
  rw [hr, map_mul, map_add, MvPolynomial.eval_X, map_one, mul_eq_zero] at hev
  rcases hev with h0 | h1
  · exact Or.inl h0
  · right
    have h2 := CharTwo.add_self_eq_zero (1 : F)
    calc w j = (w j + 1) + 1 := by rw [add_assoc, h2, add_zero]
      _ = 1 := by rw [h1, zero_add]

/-- Candidate witness `w^(i) = d + u^(i) + corr_i ∈ {0, 1}^n` for repetition `i : Fin τ`. -/
@[expose] def vithCandidateWitness {τ n : ℕ}
    (d : Fin n → ZMod 2) (u corr : Fin τ → Fin n → ZMod 2) (i : Fin τ) : Fin n → ZMod 2 :=
  fun j => d j + u i j + corr i j

/-- **Straight-Line Binary Small-VOLE Extraction under `HasBitnessConstraints`**:
suppose the extracted affine slope `s : Fin n → F` satisfies:
1. `w* = s + d` vanishes on all constraints `C_0, ..., C_{M-1}`,
2. `HasBitnessConstraints C`,
3. there exist two distinct raw challenges `δ ≠ δ'` at which the small-VOLE reconstruction
   difference `W((u^(i)_j + corr_{i,j}) • (δ_i + δ'_i))` equals `s_j * W(δ + δ')`, where `W` is an
   injective `F_2`-linear map into `F`.

Then there exists a single repetition index `i₀ : Fin τ` (working simultaneously for all
`j : Fin n`) such that `w* = zmod2ToField ∘ vithCandidateWitness d u corr i₀`. No rewinding and no
enumeration of the accepted challenge set are needed. -/
theorem extract_binary_smallVole_of_bitness {F : Type} [Field F] [CharP F 2] [Algebra (ZMod 2) F]
    {τ n M : ℕ} {BlockChal : Fin τ → Type}
    [∀ i, AddCommGroup (BlockChal i)] [∀ i, Module (ZMod 2) (BlockChal i)]
    (W : (∀ i : Fin τ, BlockChal i) →ₗ[ZMod 2] F) (hWinj : Function.Injective W)
    (C : Fin M → MvPolynomial (Fin n) F)
    (hbit : HasBitnessConstraints C)
    (d : Fin n → ZMod 2) (u corr : Fin τ → Fin n → ZMod 2)
    (s : Fin n → F)
    (hsat : ∀ r : Fin M, MvPolynomial.eval (fun j => s j + zmod2ToField (d j)) (C r) = 0)
    (δ δ' : ∀ i : Fin τ, BlockChal i) (hne : δ ≠ δ')
    (hsmall : ∀ j : Fin n,
      s j * W (δ + δ') = W (fun i => (u i j + corr i j) • (δ i + δ' i))) :
    ∃ i₀ : Fin τ, ∀ j : Fin n,
      s j + zmod2ToField (d j) = zmod2ToField (vithCandidateWitness d u corr i₀ j) := by
  have h2F : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  have hsum_ne : δ + δ' ≠ 0 := by
    intro h0
    apply hne
    funext i
    have hi := congrFun h0 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    have h2b : ∀ x : BlockChal i, x + x = 0 := fun x => by
      have : ((1 : ZMod 2) + 1) • x = 0 := by
        rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
      rwa [add_smul, one_smul] at this
    calc δ i = δ i + (δ' i + δ' i) := by rw [h2b, add_zero]
      _ = (δ i + δ' i) + δ' i := by abel
      _ = δ' i := by rw [hi, zero_add]
  have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin τ, (δ + δ') i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum_ne (funext hall)
  refine ⟨i₀, fun j => ?_⟩
  have hwbin : s j + zmod2ToField (d j) = 0 ∨ s j + zmod2ToField (d j) = 1 := hbit _ hsat j
  have hsbin : ∃ sb : ZMod 2, s j = zmod2ToField sb := by
    rcases hwbin with h0 | h1
    · refine ⟨d j, ?_⟩
      calc s j = (s j + zmod2ToField (d j)) + zmod2ToField (d j) := by
              rw [add_assoc, h2F, add_zero]
        _ = zmod2ToField (d j) := by rw [h0, zero_add]
    · refine ⟨d j + 1, ?_⟩
      rw [map_add, zmod2ToField_one]
      calc s j = (s j + zmod2ToField (d j)) + zmod2ToField (d j) := by
              rw [add_assoc, h2F, add_zero]
        _ = 1 + zmod2ToField (d j) := by rw [h1]
        _ = zmod2ToField (d j) + 1 := add_comm _ _
  obtain ⟨sb, hsb⟩ := hsbin
  have hsmul : s j * W (δ + δ') = W (sb • (δ + δ')) := by
    rw [hsb, map_smul]
    rcases zmod2_eq_zero_or_one sb with rfl | rfl <;> simp
  have hvec : sb • (δ + δ') = fun i => (u i j + corr i j) • (δ i + δ' i) :=
    hWinj (hsmul.symm.trans (hsmall j))
  have hcoord := congrFun hvec i₀
  simp only [Pi.smul_apply, Pi.add_apply] at hcoord
  have hsb_eq : sb = u i₀ j + corr i₀ j := by
    by_contra hneq
    have hdiff : sb + (u i₀ j + corr i₀ j) = 1 := by
      generalize hb : u i₀ j + corr i₀ j = b at hneq ⊢
      rcases zmod2_eq_zero_or_one sb with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp_all
    have hzero : (sb + (u i₀ j + corr i₀ j)) • (δ i₀ + δ' i₀) = 0 := by
      rw [add_smul, hcoord]
      have : ((1 : ZMod 2) + 1) • ((u i₀ j + corr i₀ j) • (δ i₀ + δ' i₀)) = 0 := by
        rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
      rwa [add_smul, one_smul] at this
    rw [hdiff, one_smul] at hzero
    exact hi₀ hzero
  simp only [hsb, hsb_eq, vithCandidateWitness, map_add]
  abel

end BinarySmallVOLE

/-! ### 3. Concrete Bitness-Necessity Counterexample on `FAEST-EM-128f` (`57`-Dim Subspace) -/

section BitnessCounterexample

/-- Concrete 17 pairwise-coprime monic binary polynomial codes of degrees `(8, 7, ..., 7)`
matching `FAEST-EM-128f`'s CRT block sizes (`8 + 16 * 7 = 120`, `I_0 = {0..7}` sum `57`,
`I_1 = {8..16}` sum `63`). -/
@[expose] def em128fCrtModCodes : Fin 17 → ℕ :=
  ![283, 131, 137, 143, 145, 157, 167, 171,
    185, 191, 193, 203, 211, 213, 229, 239, 241]

/-- Monic `(ZMod 2)[X]` polynomial `M_i` for `i : Fin 17`. -/
@[expose] noncomputable def em128fCrtModPoly (i : Fin 17) : (ZMod 2)[X] :=
  polyOfCode (em128fCrtModCodes i)

private def divModCodeAux : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, q, r, _ => (q, r)
  | fuel + 1, q, r, b =>
    if r < 2 ^ b.log2 then (q, r)
    else
      let s := r.log2 - b.log2
      divModCodeAux fuel (q ^^^ (1 <<< s)) (r ^^^ (b <<< s)) b

private def egcdCodeAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, u0, _, v0, _ => (u0, v0)
  | fuel + 1, r0, r1, u0, u1, v0, v1 =>
    if r1 = 0 then (u0, v0)
    else
      let (q, r2) := divModCodeAux (r0.log2 + 1) 0 r0 r1
      egcdCodeAux fuel r1 r2 u1 (u0 ^^^ mulCode q u1) v1 (v0 ^^^ mulCode q v1)

private def checkPairCoprime (a b : ℕ) : Bool :=
  let (u, v) := egcdCodeAux 16 a b 1 0 0 1
  (mulCode u a ^^^ mulCode v b) == 1

private theorem isCoprime_of_checkPairCoprime {a b : ℕ} (h : checkPairCoprime a b = true) :
    IsCoprime (polyOfCode a) (polyOfCode b) := by
  unfold checkPairCoprime at h
  simp only [beq_iff_eq] at h
  refine ⟨polyOfCode (egcdCodeAux 16 a b 1 0 0 1).1,
    polyOfCode (egcdCodeAux 16 a b 1 0 0 1).2, ?_⟩
  have hpoly := congrArg polyOfCode h
  rwa [polyOfCode_xor, polyOfCode_mulCode, polyOfCode_mulCode, polyOfCode_one] at hpoly

private theorem em128fCrtModCodes_all_coprime :
    ∀ i j : Fin 17, i ≠ j →
      checkPairCoprime (em128fCrtModCodes i) (em128fCrtModCodes j) = true := by
  decide +kernel

/-- All 17 `FAEST-EM-128f` counterexample CRT moduli are pairwise coprime in `(ZMod 2)[X]`. -/
theorem em128fCrtModPoly_pairwise_coprime :
    ∀ i j : Fin 17, i ≠ j → IsCoprime (em128fCrtModPoly i) (em128fCrtModPoly j) :=
  fun i j hij => isCoprime_of_checkPairCoprime (em128fCrtModCodes_all_coprime i j hij)

private theorem em128fCrtModPoly_natDegree (i : Fin 17) :
    (em128fCrtModPoly i).natDegree = if i.val = 0 then 8 else 7 := by
  have hne : em128fCrtModCodes i ≠ 0 := by fin_cases i <;> decide
  rw [em128fCrtModPoly, natDegree_polyOfCode hne]
  fin_cases i <;> decide

/-- Product `P_0 = ∏_{i ∈ I_0} M_i` (`I_0 = {0..7}`) of degree `57`. -/
@[expose] noncomputable def em128fP0Poly : (ZMod 2)[X] :=
  ∏ i : Fin 8, em128fCrtModPoly ⟨i.val, by omega⟩

/-- Product `P_1 = ∏_{i ∈ I_1} M_i` (`I_1 = {8..16}`) of degree `63`. -/
@[expose] noncomputable def em128fP1Poly : (ZMod 2)[X] :=
  ∏ i : Fin 9, em128fCrtModPoly ⟨i.val + 8, by omega⟩

private theorem em128fP0Poly_monic_and_natDegree :
    em128fP0Poly.Monic ∧ em128fP0Poly.natDegree = 57 := by
  have hmon : ∀ i : Fin 8, (em128fCrtModPoly ⟨i.val, by omega⟩).Monic := fun i => by
    have hne : em128fCrtModCodes ⟨i.val, by omega⟩ ≠ 0 := by fin_cases i <;> decide
    exact monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hne).1
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => hmon i, ?_⟩
  rw [em128fP0Poly, Polynomial.natDegree_prod_of_monic _ _ fun i _ => hmon i]
  simp_rw [em128fCrtModPoly_natDegree]
  decide

private theorem em128fP1Poly_monic_and_natDegree :
    em128fP1Poly.Monic ∧ em128fP1Poly.natDegree = 63 := by
  have hmon : ∀ i : Fin 9, (em128fCrtModPoly ⟨i.val + 8, by omega⟩).Monic := fun i => by
    have hne : em128fCrtModCodes ⟨i.val + 8, by omega⟩ ≠ 0 := by fin_cases i <;> decide
    exact monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hne).1
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ => hmon i, ?_⟩
  rw [em128fP1Poly, Polynomial.natDegree_prod_of_monic _ _ fun i _ => hmon i]
  simp_rw [em128fCrtModPoly_natDegree]
  decide

private theorem em128fP0_isCoprime_P1 : IsCoprime em128fP0Poly em128fP1Poly := by
  unfold em128fP0Poly em128fP1Poly
  refine IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => ?_
  refine em128fCrtModPoly_pairwise_coprime ⟨i.val, by omega⟩ ⟨j.val + 8, by omega⟩ fun h => ?_
  have hv := congrArg Fin.val h
  dsimp at hv
  omega

private theorem em128fP0_add_P1_natDegree : (em128fP0Poly + em128fP1Poly).natDegree = 63 := by
  have hlt : em128fP0Poly.natDegree < em128fP1Poly.natDegree := by
    rw [em128fP0Poly_monic_and_natDegree.2, em128fP1Poly_monic_and_natDegree.2]
    decide
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, em128fP1Poly_monic_and_natDegree.2]

/-- Canonical `F_2`-linear CRT evaluation map `W : (ZMod 2)[X] → BinaryField 128` via reduction
modulo `leastIrreducible 128`. -/
@[expose] noncomputable def em128fW : (ZMod 2)[X] →+* BinaryField 128 :=
  AdjoinRoot.mk (leastIrreducible 128)

private theorem em128fW_ne_zero_of_natDegree_lt {p : (ZMod 2)[X]} (hp0 : p ≠ 0)
    (hdeg : p.natDegree < 128) : em128fW p ≠ 0 := by
  intro h0
  have hdvd : leastIrreducible 128 ∣ p := AdjoinRoot.mk_eq_zero.mp h0
  have hle : (leastIrreducible 128).natDegree ≤ p.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hp0
  rw [natDegree_leastIrreducible (by decide : (128 : ℕ) ≠ 0)] at hle
  omega

private theorem em128fP0_add_P1_ne_zero : em128fP0Poly + em128fP1Poly ≠ 0 := by
  intro h0
  have hdeg := em128fP0_add_P1_natDegree
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

private theorem em128fW_P0_add_P1_ne_zero :
    em128fW em128fP0Poly + em128fW em128fP1Poly ≠ 0 := by
  rw [← map_add]
  refine em128fW_ne_zero_of_natDegree_lt em128fP0_add_P1_ne_zero ?_
  rw [em128fP0_add_P1_natDegree]
  decide

/-- Non-binary slope `s = W(P_0) / (W(P_0) + W(P_1)) ∈ BinaryField 128`. -/
@[expose] noncomputable def em128fCounterSlope : BinaryField 128 :=
  em128fW em128fP0Poly * (em128fW em128fP0Poly + em128fW em128fP1Poly)⁻¹

/-- `em128fCounterSlope` is strictly non-binary (`s ≠ 0` and `s ≠ 1` in `BinaryField 128`). -/
theorem em128fCounterSlope_not_binary :
    em128fCounterSlope ≠ 0 ∧ em128fCounterSlope ≠ 1 := by
  have hp0_ne : em128fW em128fP0Poly ≠ 0 := by
    refine em128fW_ne_zero_of_natDegree_lt em128fP0Poly_monic_and_natDegree.1.ne_zero ?_
    rw [em128fP0Poly_monic_and_natDegree.2]
    decide
  have hp1_ne : em128fW em128fP1Poly ≠ 0 := by
    refine em128fW_ne_zero_of_natDegree_lt em128fP1Poly_monic_and_natDegree.1.ne_zero ?_
    rw [em128fP1Poly_monic_and_natDegree.2]
    decide
  have hsum_ne := em128fW_P0_add_P1_ne_zero
  refine ⟨mul_ne_zero hp0_ne (inv_ne_zero hsum_ne), ?_⟩
  intro h1
  have heq : em128fW em128fP0Poly = em128fW em128fP0Poly + em128fW em128fP1Poly := by
    have := congrArg (· * (em128fW em128fP0Poly + em128fW em128fP1Poly)) h1
    simpa [em128fCounterSlope, mul_assoc, inv_mul_cancel₀ hsum_ne] using this
  exact hp1_ne (add_left_cancel (heq.symm.trans (add_zero _).symm))

/-- Polynomial of degree `< n` built from a coefficient vector `v : Fin n → ZMod 2`. -/
@[expose] noncomputable def vecToPoly {n : ℕ} : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2)[X] where
  toFun v := ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.val
  map_add' v w := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, mul_assoc,
      Finset.mul_sum, Polynomial.smul_eq_C_mul]

private theorem coeff_vecToPoly {n : ℕ} (v : Fin n → ZMod 2) (k : ℕ) :
    (vecToPoly v).coeff k = if hk : k < n then v ⟨k, hk⟩ else 0 := by
  simp only [vecToPoly, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro i _ hne
      have : k ≠ i.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : k ≠ i.val := fun h => hk (h ▸ i.isLt)
    simp [this]

private theorem vecToPoly_injective {n : ℕ} : Function.Injective (vecToPoly (n := n)) := by
  intro v w h
  funext i
  have hi := congrArg (fun p : (ZMod 2)[X] => p.coeff i.val) h
  simpa [coeff_vecToPoly, i.isLt] using hi

private theorem natDegree_vecToPoly_lt {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 2) :
    (vecToPoly v).natDegree < n := by
  have hle : (vecToPoly v).natDegree ≤ n - 1 := by
    unfold vecToPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    calc (Polynomial.C (v i) * Polynomial.X ^ i.val).natDegree
        ≤ (Polynomial.X ^ i.val : (ZMod 2)[X]).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ i.val := Polynomial.natDegree_X_pow_le _
      _ ≤ n - 1 := by omega
  omega

/-- Raw `120`-bit challenge space (`deg r < 120`, matching `FAEST-EM-128f`'s non-grinding
challenge width). -/
abbrev Em128fRawChal : Type := Fin 120 → ZMod 2

/-- Linear embedding `q ↦ (P_0 + P_1) * vecToPoly q` mapping `Fin 57 → ZMod 2` into
`Em128fRawChal`. Its image is the `57`-dimensional `F_2`-subspace of raw challenges whose
`I_1`-projection `r_1` (`P_0 ∣ r_1`, `P_1 ∣ r_1 - r`, `deg r_1 < 120`) satisfies
`em128fCounterSlope * W(r) = W(r_1)`. -/
@[expose] noncomputable def em128fCounterMap :
    (Fin 57 → ZMod 2) →ₗ[ZMod 2] Em128fRawChal where
  toFun q := fun k => ((em128fP0Poly + em128fP1Poly) * vecToPoly q).coeff k.val
  map_add' q₁ q₂ := funext fun k => by simp [mul_add]
  map_smul' c q := funext fun k => by
    simp only [map_smul, Polynomial.smul_eq_C_mul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_left_comm, Polynomial.coeff_C_mul]

private theorem vecToPoly_em128fCounterMap (q : Fin 57 → ZMod 2) :
    vecToPoly (em128fCounterMap q) = (em128fP0Poly + em128fP1Poly) * vecToPoly q := by
  ext k
  rw [coeff_vecToPoly]
  split_ifs with hk
  · rfl
  · symm
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    by_cases hq : vecToPoly q = 0
    · simp only [hq, mul_zero, Polynomial.natDegree_zero]
      omega
    · have hd1 := em128fP0_add_P1_natDegree
      have hd2 := natDegree_vecToPoly_lt (by decide : 0 < 57) q
      have hmul := Polynomial.natDegree_mul em128fP0_add_P1_ne_zero hq
      omega

private theorem em128fCounterMap_injective : Function.Injective em128fCounterMap := by
  intro q₁ q₂ heq
  have hp := congrArg vecToPoly heq
  rw [vecToPoly_em128fCounterMap, vecToPoly_em128fCounterMap] at hp
  exact vecToPoly_injective (mul_left_cancel₀ em128fP0_add_P1_ne_zero hp)

/-- The `57`-dimensional `F_2`-subspace `S` inside `Em128fRawChal` witnessing the necessity of
`HasBitnessConstraints`. -/
@[expose] noncomputable def em128fCounterSubspace : Submodule (ZMod 2) Em128fRawChal :=
  LinearMap.range em128fCounterMap

/-- Exact `F_2`-dimension of `em128fCounterSubspace` is `57`. -/
theorem em128fCounterSubspace_finrank :
    Module.finrank (ZMod 2) em128fCounterSubspace = 57 := by
  rw [em128fCounterSubspace,
    ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective em128fCounterMap
      em128fCounterMap_injective),
    Module.finrank_fin_fun]

/-- **Concrete `FAEST-EM-128f` Counterexample Proving `HasBitnessConstraints` Is Necessary**:
without `HasBitnessConstraints`, consider the single degree-1 constraint `C_0(w) = w_0 + s` over
`BinaryField 128` (`n = 1`, `M = 1`, `s = em128fCounterSlope ∉ {0, 1}`), with `d = 0`,
`u^(i) = 0` on `I_0 = {0..7}`, `u^(i) = 1` on `I_1 = {8..16}`, `corr_i = 0`.
Then:
1. `P_0` and `P_1` are coprime, and `em128fCounterSubspace` has `F_2`-dimension `57`
   (`2 ^ 57` raw challenges `δ`);
2. for every `δ ∈ em128fCounterSubspace`, its `I_1`-restriction `r_1` (`P_0 ∣ r_1`,
   `P_1 ∣ r_1 - r`, `deg r_1 < 120`) satisfies `W(r_1) = s * W(r)`, so the small-VOLE
   reconstruction lies on the affine line `Y_δ = v* + s * W(r)` and passes both KOS and
   QuickSilver (`MvPolynomial.eval (fun _ => s) C_0 = 0`);
3. yet every binary candidate witness `w^(i) = d + u^(i) + corr_i` (`i : Fin 17`) fails `C_0`
   (`MvPolynomial.eval (zmod2ToField ∘ w^(i)) C_0 ≠ 0`) with probability 1. -/
theorem em128f_bitness_counterexample
    (Flin : (Fin 1 → BinaryField 128) →ₗ[BinaryField 128] (Fin 4 → BinaryField 128))
    (R S_mask : Fin 4 → BinaryField 128) (vStar : Fin 1 → BinaryField 128) :
    let C₀ : MvPolynomial (Fin 1) (BinaryField 128) :=
      MvPolynomial.X 0 + MvPolynomial.C em128fCounterSlope
    let d : Fin 1 → ZMod 2 := fun _ => 0
    let u : Fin 17 → Fin 1 → ZMod 2 := fun i _ => if i.val < 8 then 0 else 1
    let corr : Fin 17 → Fin 1 → ZMod 2 := fun _ _ => 0
    let Utilde : Fin 4 → BinaryField 128 := R + Flin (fun _ => em128fCounterSlope)
    let Vtilde : Fin 4 → BinaryField 128 := S_mask + Flin vStar
    IsCoprime em128fP0Poly em128fP1Poly ∧
    Module.finrank (ZMod 2) em128fCounterSubspace = 57 ∧
    (∀ δ ∈ em128fCounterSubspace,
      ∃ r₁ : (ZMod 2)[X],
        r₁.natDegree < 120 ∧
        em128fP0Poly ∣ r₁ ∧
        em128fP1Poly ∣ (r₁ - vecToPoly δ) ∧
        em128fW r₁ = em128fCounterSlope * em128fW (vecToPoly δ) ∧
        let Yδ : Fin 1 → BinaryField 128 := fun j => vStar j + em128fW r₁
        let Tδ : Fin 4 → BinaryField 128 := S_mask + em128fW (vecToPoly δ) • R
        Tδ + Flin Yδ = Vtilde + em128fW (vecToPoly δ) • Utilde) ∧
    MvPolynomial.eval (fun _ => em128fCounterSlope) C₀ = 0 ∧
    (∀ i : Fin 17,
      MvPolynomial.eval (fun j => zmod2ToField (vithCandidateWitness d u corr i j)) C₀ ≠ 0) := by
  intro C₀ d u corr Utilde Vtilde
  refine ⟨em128fP0_isCoprime_P1, em128fCounterSubspace_finrank, ?_, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨q, rfl⟩ := hδ
    have hWr : em128fW (em128fP0Poly * vecToPoly q) =
        em128fCounterSlope * em128fW (vecToPoly (em128fCounterMap q)) := by
      rw [vecToPoly_em128fCounterMap, map_mul, map_mul, map_add, em128fCounterSlope]
      calc em128fW em128fP0Poly * em128fW (vecToPoly q)
          = em128fW em128fP0Poly *
              ((em128fW em128fP0Poly + em128fW em128fP1Poly)⁻¹ *
                (em128fW em128fP0Poly + em128fW em128fP1Poly)) *
              em128fW (vecToPoly q) := by
              rw [inv_mul_cancel₀ em128fW_P0_add_P1_ne_zero, mul_one]
        _ = em128fW em128fP0Poly * (em128fW em128fP0Poly + em128fW em128fP1Poly)⁻¹ *
              ((em128fW em128fP0Poly + em128fW em128fP1Poly) * em128fW (vecToPoly q)) := by ring
    refine ⟨em128fP0Poly * vecToPoly q, ?_, dvd_mul_right _ _, ?_, hWr, ?_⟩
    · by_cases hq : vecToPoly q = 0
      · simp [hq]
      · rw [Polynomial.natDegree_mul em128fP0Poly_monic_and_natDegree.1.ne_zero hq,
          em128fP0Poly_monic_and_natDegree.2]
        have := natDegree_vecToPoly_lt (by decide : 0 < 57) q
        omega
    · rw [vecToPoly_em128fCounterMap]
      refine ⟨-vecToPoly q, ?_⟩
      ring
    · dsimp only
      have hYeq : (fun j : Fin 1 => vStar j + em128fW (em128fP0Poly * vecToPoly q)) =
          vStar + em128fW (vecToPoly (em128fCounterMap q)) • (fun _ => em128fCounterSlope) :=
        funext fun j => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWr, mul_comm]
      rw [hYeq, map_add, map_smul]
      dsimp only [Utilde, Vtilde]
      rw [smul_add]
      abel
  · simp only [C₀, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact CharTwo.add_self_eq_zero _
  · intro i hev
    simp only [C₀, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at hev
    have hbin := zmod2ToField_eq_zero_or_one (F := BinaryField 128)
      (vithCandidateWitness d u corr i 0)
    have ⟨hne0, hne1⟩ := em128fCounterSlope_not_binary
    rcases hbin with h0 | h1
    · rw [h0, zero_add] at hev
      exact hne0 hev
    · rw [h1] at hev
      have h2 := CharTwo.add_self_eq_zero (1 : BinaryField 128)
      apply hne1
      calc em128fCounterSlope = (1 + em128fCounterSlope) + 1 := by
              rw [add_comm 1, add_assoc, h2, add_zero]
        _ = 1 := by rw [hev, zero_add]

end BitnessCounterexample

end Cslib.Crypto.AnonymousToken.VoleVitH
