/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Primitives.PRG.Umans.QaryToBinary
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Foundations.FieldTheory.Finite.SubfieldBasis
public import Mathlib.RingTheory.AdjoinRoot

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Crypto.Protocols.McEliece.GF2LinAlg
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusFixedField
import CslibFrontier.Foundations.FieldTheory.Finite.FrobeniusPolynomial
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two -- shake: keep
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Tactic.Ring

/-!
# Polynomial-time evaluation of Umans's pseudorandom generator

Explicit, executable, polynomial-time Turing-machine evaluator for Umans's binary pseudorandom
generator [Umans2003, Theorem 14 / Section 6, pp. 14-15] over a concrete primitive-modulus binary
field `UmansField W`, proving exact bit-for-bit agreement with
`qaryToBinaryBits (umansQaryPRGBits ...) (rsHadamardPadListCode ...)`.

## Main definitions

* `Cslib.Crypto.PRG.Umans.umansD`, `Cslib.Crypto.PRG.Umans.umansW`: Bertrand-prime degree and
  ambient dimension `W = d * (b * c)`.
* `Cslib.Crypto.PRG.Umans.UmansField`, `Cslib.Crypto.PRG.Umans.umansFieldBasis`,
  `Cslib.Crypto.PRG.Umans.umansTower`, `Cslib.Crypto.PRG.Umans.umansKqBasis`,
  `Cslib.Crypto.PRG.Umans.umansProdBasis`, `Cslib.Crypto.PRG.Umans.umansBlockEquiv`: concrete
  primitive-modulus field, subfield tower, `𝔽₂`-bases, and coordinate block encoding.
* `Cslib.Crypto.PRG.Umans.umansCoordWord`, `Cslib.Crypto.PRG.Umans.umansKhWords`,
  `Cslib.Crypto.PRG.Umans.umansCoordEWords`, `Cslib.Crypto.PRG.Umans.umansLDEWord`,
  `Cslib.Crypto.PRG.Umans.umansAugLDEValWord`, `Cslib.Crypto.PRG.Umans.umansQaryBlockWord`,
  `Cslib.Crypto.PRG.Umans.umansQaryEvalWord`, `Cslib.Crypto.PRG.Umans.umansBinaryEvalWord`:
  executable word-level coordinate, LDE, and PRG evaluators.

## Main results

* `Cslib.Crypto.PRG.Umans.two_pow_lt_pow_umansD`,
  `Cslib.Crypto.PRG.Umans.two_pow_umansW_32_le`: interpolation capacity and polynomial field-size
  bound for `c = 32, d = umansD ℓ b`.
* `Cslib.Crypto.PRG.Umans.umansBinaryEvalWord_eq`: exact bit-for-bit algebraic agreement with
  `qaryToBinaryBits (umansQaryPRGBits ...) (rsHadamardPadListCode ...)`.
* `Cslib.Crypto.PRG.Umans.computableInPolyTime_umansBinaryEvalWord`,
  `Cslib.Crypto.PRG.Umans.computableInPolyTime_umansBinaryEvalWord_umans`,
  `Cslib.Crypto.PRG.Umans.computableInPolyTime_umansBinaryEvalWord_of_logBound`: uniform
  multi-tape Turing-machine polynomial-time certificates.

## References

* [C. Umans, *Pseudo-random generators for all hardnesses*][Umans2003], Sections 3-6 and Theorem
  14 (pp. 8-15) in author preprint `U02-final.ps`.
* Builds on in-repo infrastructure by Phillipp Schoppmann, Christian Reitwiessner, Erik Demaine,
  Brandon Weeks, Karn Seth, Jiahao Zhang, Edward Lockhart, Bolton Bailey, Renfei Zhou, OpenAI, and
  Samuel Schlesinger.
-/

public section

namespace Cslib.Crypto.PRG.Umans

open Finset Module Polynomial Cslib.BitString Cslib.BinaryField Cslib.FieldTheory.Finite
open Cslib.FieldTheory.OreStickelberger Cslib.Crypto.Protocols.McEliece
open Cslib.Kolmogorov.KtNonBlackBox Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### 1. Binary Umans parameters and tower size bounds -/

/-- Bertrand-selected odd prime extension degree `d = bertrandPrime (max 2 (ℓ / b + 1))`. -/
def umansD (ℓ b : ℕ) : ℕ := Cslib.bertrandPrime (max 2 (ℓ / b + 1))

/-- Defining equation of `umansD`. -/
theorem umansD_eq (ℓ b : ℕ) : umansD ℓ b = Cslib.bertrandPrime (max 2 (ℓ / b + 1)) := by rfl

/-- Ambient binary field extension degree `W = d * (b * c)`. -/
abbrev umansW (b c d : ℕ) : ℕ := d * (b * c)

/-- `umansD ℓ b` is always prime. -/
theorem umansD_prime (ℓ b : ℕ) : (umansD ℓ b).Prime :=
  (Cslib.bertrandPrime_spec (by omega : max 2 (ℓ / b + 1) ≠ 0)).1
/-- `umansD ℓ b` is always at least `3`. -/
theorem three_le_umansD (ℓ b : ℕ) : 3 ≤ umansD ℓ b := by
  have hlt : max 2 (ℓ / b + 1) < umansD ℓ b :=
    (Cslib.bertrandPrime_spec (by omega : max 2 (ℓ / b + 1) ≠ 0)).2.1
  omega
/-- `umansD ℓ b` is always positive. -/
theorem umansD_pos (ℓ b : ℕ) : 0 < umansD ℓ b :=
  lt_of_lt_of_le (by decide : 0 < 3) (three_le_umansD ℓ b)
/-- `umansD ℓ b` is always odd. -/
theorem odd_umansD (ℓ b : ℕ) : Odd (umansD ℓ b) :=
  (umansD_prime ℓ b).odd_of_ne_two (Nat.ne_of_gt (lt_of_lt_of_le (by decide) (three_le_umansD ℓ b)))
/-- `umansD ℓ b` is always coprime to `32 = 2 ^ 5`. -/
theorem coprime_32_umansD (ℓ b : ℕ) : Nat.Coprime 32 (umansD ℓ b) :=
  (Nat.coprime_two_left.mpr (odd_umansD ℓ b)).pow_left 5

/-- When `0 < b`, `ℓ < b * umansD ℓ b`. -/
theorem lt_mul_umansD {ℓ b : ℕ} (hb : 0 < b) : ℓ < b * umansD ℓ b := by
  have hlt : max 2 (ℓ / b + 1) < umansD ℓ b :=
    (Cslib.bertrandPrime_spec (by omega : max 2 (ℓ / b + 1) ≠ 0)).2.1
  have h2 : ℓ < b * (ℓ / b + 1) := by nlinarith [Nat.div_add_mod ℓ b, Nat.mod_lt ℓ hb]
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left b (by omega))

/-- Interpolation capacity: when `0 < b`, `2 ^ ℓ < (2 ^ b) ^ umansD ℓ b`. -/
theorem two_pow_lt_pow_umansD {ℓ b : ℕ} (hb : 0 < b) : 2 ^ ℓ < (2 ^ b) ^ umansD ℓ b :=
  (pow_mul 2 b (umansD ℓ b)).symm ▸ Nat.pow_lt_pow_right one_lt_two (lt_mul_umansD hb)

/-- Linear upper bound `b * umansD ℓ b ≤ 2 * ℓ + 4 * b`. -/
theorem mul_umansD_le (ℓ b : ℕ) : b * umansD ℓ b ≤ 2 * ℓ + 4 * b := by
  have hle : umansD ℓ b ≤ 2 * max 2 (ℓ / b + 1) :=
    (Cslib.bertrandPrime_spec (by omega : max 2 (ℓ / b + 1) ≠ 0)).2.2
  have hdiv : b * (ℓ / b) ≤ ℓ := Nat.mul_div_le ℓ b
  by_cases h : ℓ / b + 1 ≤ 2
  · exact (Nat.mul_le_mul_left b (by omega : umansD ℓ b ≤ 4)).trans (by omega)
  · have : b * umansD ℓ b ≤ b * (2 * (ℓ / b) + 2) := Nat.mul_le_mul_left b (by omega)
    nlinarith

/-- Positivity of `umansW b c d`. -/
theorem umansW_pos {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) : 0 < umansW b c d :=
  Nat.mul_pos hd (Nat.mul_pos hb hc)

/-- Linear upper bound `umansW b 32 (umansD ℓ b) ≤ 64 * ℓ + 128 * b`. -/
theorem umansW_32_le (ℓ b : ℕ) : umansW b 32 (umansD ℓ b) ≤ 64 * ℓ + 128 * b := by
  have := mul_umansD_le ℓ b
  dsimp [umansW]
  linarith

/-- Polynomial field-cardinality bound
`2 ^ umansW b 32 (umansD ℓ b) ≤ (2 ^ ℓ) ^ 64 * (2 ^ b) ^ 128`. -/
theorem two_pow_umansW_32_le (ℓ b : ℕ) :
    2 ^ umansW b 32 (umansD ℓ b) ≤ (2 ^ ℓ) ^ 64 * (2 ^ b) ^ 128 := by
  refine (Nat.pow_le_pow_right two_pos (umansW_32_le ℓ b)).trans_eq ?_
  rw [pow_add, ← pow_mul, ← pow_mul, mul_comm ℓ 64, mul_comm b 128]

/-- `umansD` is computable in polynomial time on unary inputs. -/
@[fun_prop]
theorem computableInPolyTime_umansD {α : Type} {enc : α ↪ List Bool} {ℓ b : α → ℕ}
    (hℓ : ComputableInPolyTime ℓ enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun a => umansD (ℓ a) (b a)) enc encUnary := by
  polytime [umansD]

/-! ### 2. Concrete primitive-modulus binary field and subfield tower -/

/-- Binary polynomial code of the primitive modulus of degree `W` (defaulting to `2` at `W = 0`). -/
def umansModCode (W : ℕ) : ℕ := (findPrimitiveCode (2 ^ W)).getD 2
/-- Defining equation of `umansModCode`. -/
theorem umansModCode_eq (W : ℕ) : umansModCode W = (findPrimitiveCode (2 ^ W)).getD 2 := by rfl
/-- Primitive binary modulus polynomial of degree `W` (`X` when `W = 0`). -/
noncomputable def umansModPoly (W : ℕ) : (ZMod 2)[X] := Cslib.polyOfCode (umansModCode W)
/-- Defining equation of `umansModPoly`. -/
theorem umansModPoly_eq (W : ℕ) : umansModPoly W = Cslib.polyOfCode (umansModCode W) := by rfl
private theorem findPrimitiveCode_one_eq_none : findPrimitiveCode 1 = none := by decide

private theorem umansModCode_spec {W : ℕ} (hW : W ≠ 0) :
    Irreducible (umansModPoly W) ∧ (umansModPoly W).natDegree = W ∧
      orderOf (AdjoinRoot.root (umansModPoly W)) + 1 = 2 ^ W := by
  obtain ⟨m, -, hfind, hirr, hdeg, hord⟩ := exists_findPrimitiveCode hW
  have hm : umansModCode W = m := by simp [umansModCode, hfind]
  rw [umansModPoly, hm]
  exact ⟨hirr, hdeg, hord⟩

/-- `umansModPoly W` is irreducible for every `W : ℕ`. -/
theorem irreducible_umansModPoly (W : ℕ) : Irreducible (umansModPoly W) := by
  rcases eq_or_ne W 0 with rfl | hW
  · simpa [umansModPoly, umansModCode, findPrimitiveCode_one_eq_none, Cslib.polyOfCode_two]
      using Polynomial.irreducible_X (R := ZMod 2)
  · exact (umansModCode_spec hW).1
/-- `umansModPoly W` is monic for every `W : ℕ`. -/
theorem monic_umansModPoly (W : ℕ) : (umansModPoly W).Monic :=
  Cslib.monic_of_ne_zero (irreducible_umansModPoly W).ne_zero
/-- `umansModCode W` is nonzero for every `W : ℕ`. -/
theorem umansModCode_ne_zero (W : ℕ) : umansModCode W ≠ 0 := fun h0 =>
  (irreducible_umansModPoly W).ne_zero (by rw [umansModPoly, h0, Cslib.polyOfCode_zero])
/-- For `W ≠ 0`, `umansModPoly W` has degree `W`. -/
@[simp, scoped grind =]
theorem natDegree_umansModPoly {W : ℕ} (hW : W ≠ 0) : (umansModPoly W).natDegree = W :=
  (umansModCode_spec hW).2.1
/-- For `W ≠ 0`, the quotient root of `umansModPoly W` has multiplicative order `2 ^ W - 1`. -/
@[simp, scoped grind =]
theorem orderOf_root_umansModPoly {W : ℕ} (hW : W ≠ 0) :
    orderOf (AdjoinRoot.root (umansModPoly W)) = 2 ^ W - 1 :=
  Nat.eq_sub_of_add_eq (umansModCode_spec hW).2.2

/-- Concrete primitive-modulus binary field `𝔽₂[X] / (umansModPoly W)` of order `2 ^ W`. -/
abbrev UmansField (W : ℕ) : Type := AdjoinRoot (umansModPoly W)
instance (W : ℕ) : Fact (Irreducible (umansModPoly W)) := ⟨irreducible_umansModPoly W⟩
noncomputable instance (W : ℕ) : Field (UmansField W) := AdjoinRoot.instField
noncomputable instance (W : ℕ) : Fintype (UmansField W) :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' (monic_umansModPoly W)).equivFun.toEquiv.symm
noncomputable instance (W : ℕ) : DecidableEq (UmansField W) := Classical.decEq _
instance (W : ℕ) : CharP (UmansField W) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (UmansField W)).injective 2

/-- Power basis `{1, α, ..., α ^ (W - 1)}` of `UmansField W` over `ZMod 2` for `W ≠ 0`. -/
noncomputable def umansFieldBasis {W : ℕ} (hW : W ≠ 0) :
    Module.Basis (Fin W) (ZMod 2) (UmansField W) :=
  (AdjoinRoot.powerBasisAux' (monic_umansModPoly W)).reindex (finCongr (natDegree_umansModPoly hW))
/-- Basis vector `i` of `umansFieldBasis hW` is `AdjoinRoot.root (umansModPoly W) ^ i`. -/
@[simp, scoped grind =]
theorem umansFieldBasis_apply {W : ℕ} (hW : W ≠ 0) (i : Fin W) :
    umansFieldBasis hW i = AdjoinRoot.root (umansModPoly W) ^ i.val :=
  (Module.Basis.reindex_apply _ _ i).trans
    ((AdjoinRoot.powerBasis' (monic_umansModPoly W)).basis_eq_pow _)

/-- Canonical bit-string seed equivalence `UmansField W ≃ BitString W` in `umansFieldBasis`. -/
noncomputable def umansSeedEquiv {W : ℕ} (hW : W ≠ 0) : UmansField W ≃ BitString W :=
  (basisEquivBits (umansFieldBasis hW)).toEquiv
/-- Defining equation of `umansSeedEquiv`. -/
theorem umansSeedEquiv_eq {W : ℕ} (hW : W ≠ 0) :
    umansSeedEquiv hW = (basisEquivBits (umansFieldBasis hW)).toEquiv := by rfl
/-- Decoding `List.ofFn (umansSeedEquiv hW y)` recovers `y`. -/
@[simp, scoped grind =]
theorem fieldOfBits_umansSeedEquiv {W : ℕ} (hW : W ≠ 0) (y : UmansField W) :
    fieldOfBits (umansFieldBasis hW) (List.ofFn (umansSeedEquiv hW y)) = y :=
  (fieldOfBits_ofFn_eq_basisEquivBits_symm (umansFieldBasis hW) _).trans
    ((basisEquivBits (umansFieldBasis hW)).symm_apply_apply y)
/-- `UmansField W` has cardinality `2 ^ W` for `W ≠ 0`. -/
@[simp]
theorem card_umansField {W : ℕ} (hW : W ≠ 0) : Fintype.card (UmansField W) = 2 ^ W :=
  (Fintype.card_congr (umansSeedEquiv hW)).trans BitString.card

private noncomputable def frobSubfield (W k : ℕ) : IntermediateField (ZMod 2) (UmansField W) :=
  (FiniteField.frobeniusAlgHom (ZMod 2) (UmansField W) ^ k).fieldEqualizer
    (AlgHom.id (ZMod 2) (UmansField W))
private theorem mem_frobSubfield_iff (W k : ℕ) (x : UmansField W) :
    x ∈ frobSubfield W k ↔ x ^ (2 ^ k) = x := by
  simp [frobSubfield, AlgHom.mem_fieldEqualizer, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom,
    pow_iterate, ZMod.card]
private theorem frobSubfield_le_of_dvd {W k₁ k₂ : ℕ} (hdvd : k₁ ∣ k₂) :
    frobSubfield W k₁ ≤ frobSubfield W k₂ := by
  obtain ⟨m, rfl⟩ := hdvd
  intro x hx
  rw [mem_frobSubfield_iff] at hx ⊢
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

private theorem natCard_frobSubfield {W k : ℕ} (hW : W ≠ 0) (hk : k ≠ 0) (hdvd : k ∣ W) :
    Nat.card (frobSubfield W k) = 2 ^ k := by
  obtain ⟨m, rfl⟩ := hdvd
  have hE_split : (X ^ 2 ^ (k * m) - X : (UmansField (k * m))[X]).Splits := by
    rw [← card_umansField hW, Cslib.ForMathlib.FiniteField.X_pow_card_sub_X_eq_prod]
    exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
  have hpoly_dvd : (X ^ 2 ^ k - X : (UmansField (k * m))[X]) ∣ (X ^ 2 ^ (k * m) - X) := by
    have hfac (r : ℕ) : (X ^ 2 ^ r - X : (UmansField (k * m))[X]) = X * (X ^ (2 ^ r - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
    obtain ⟨t, ht⟩ : 2 ^ k - 1 ∣ 2 ^ (k * m) - 1 :=
      pow_mul 2 k m ▸ Nat.sub_one_dvd_pow_sub_one (2 ^ k) m
    rw [hfac k, hfac (k * m), ht, pow_mul]
    exact mul_dvd_mul_left X
      (by simpa using sub_dvd_pow_sub_pow (X ^ (2 ^ k - 1)) (1 : (UmansField (k * m))[X]) t)
  obtain ⟨K, hK_mem, hK_rank⟩ := Cslib.exists_intermediateField_mem_iff_pow_card_pow_eq
    (F := ZMod 2) (L := UmansField (k * m)) hk
    (by simpa using hE_split.of_dvd (X_pow_sub_X_ne_zero (Nat.one_lt_pow hW (by decide))) hpoly_dvd)
  have hEq : frobSubfield (k * m) k = K := IntermediateField.ext fun x =>
    (mem_frobSubfield_iff _ _ x).trans (by rw [hK_mem, Nat.card_zmod])
  rw [hEq, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K), hK_rank, Nat.card_zmod]

/-- Concrete `SubfieldTower (UmansField (umansW b c d)) (2 ^ b) c d` built from Frobenius fixed
subfields and the primitive quotient root `AdjoinRoot.root (umansModPoly (umansW b c d))`. -/
noncomputable def umansTower {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) : SubfieldTower (UmansField (umansW b c d)) (2 ^ b) c d where
  Kh := (frobSubfield (umansW b c d) b).toSubfield
  Kq := { (frobSubfield (umansW b c d) (b * c)).toSubfield with
    algebraMap_mem' := fun a => frobSubfield_le_of_dvd (dvd_mul_right b c) a.property }
  Khd := { (frobSubfield (umansW b c d) (b * d)).toSubfield with
    algebraMap_mem' := fun a => frobSubfield_le_of_dvd (dvd_mul_right b d) a.property }
  coprime_c_d := hcop
  card_E := by
    rw [card_umansField (umansW_pos hb hc hd).ne', ← pow_mul, ← pow_mul]
    exact congrArg (2 ^ ·) (by ring)
  card_Kh := natCard_frobSubfield (umansW_pos hb hc hd).ne' hb.ne' ⟨d * c, by ring⟩
  card_Kq := (pow_mul 2 b c).symm ▸
    natCard_frobSubfield (umansW_pos hb hc hd).ne' (Nat.mul_pos hb hc).ne' (dvd_mul_left (b * c) d)
  card_Khd := (pow_mul 2 b d).symm ▸
    natCard_frobSubfield (umansW_pos hb hc hd).ne' (Nat.mul_pos hb hd).ne' ⟨c, by ring⟩
  alpha := AdjoinRoot.root (umansModPoly (umansW b c d))
  orderOf_alpha := by
    rw [orderOf_root_umansModPoly (umansW_pos hb hc hd).ne', ← pow_mul, ← pow_mul]
    exact congrArg (fun n => 2 ^ n - 1) (by ring)
/-- The primitive generator of `umansTower` is `AdjoinRoot.root (umansModPoly (umansW b c d))`. -/
@[simp, scoped grind =]
theorem umansTower_alpha {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) :
    (umansTower hb hc hd hcop).alpha = AdjoinRoot.root (umansModPoly (umansW b c d)) := by rfl

/-- Exponent `r = (2 ^ W - 1) / (2 ^ (b * d) - 1)` for `ω = α ^ r` generating `Khdˣ`. -/
abbrev umansOmegaExp (b c d : ℕ) : ℕ := (2 ^ umansW b c d - 1) / (2 ^ (b * d) - 1)
/-- Exponent `(2 ^ W - 1) / (2 ^ (b * c) - 1)` for `γ = α ^ e_γ` generating `Kqˣ`. -/
abbrev umansGammaExp (b c d : ℕ) : ℕ := (2 ^ umansW b c d - 1) / (2 ^ (b * c) - 1)
private abbrev umansMuExp (b c d : ℕ) : ℕ := (2 ^ umansW b c d - 1) / (2 ^ b - 1)

private theorem umansTower_r_eq {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) : (umansTower hb hc hd hcop).r = umansOmegaExp b c d := by
  rw [SubfieldTower.r_eq, ← pow_mul, ← pow_mul, ← pow_mul]
  exact congrArg (fun n => (2 ^ n - 1) / (2 ^ (b * d) - 1)) (by ring)

private theorem orderOf_alpha_pow_sub_div {W k : ℕ} (hW : W ≠ 0) (hdvd : k ∣ W) :
    let e := (2 ^ W - 1) / (2 ^ k - 1)
    orderOf (AdjoinRoot.root (umansModPoly W) ^ e) = 2 ^ k - 1 ∧
      AdjoinRoot.root (umansModPoly W) ^ e ∈ frobSubfield W k := by
  intro e
  obtain ⟨m, rfl⟩ := hdvd
  have he_mul : e * (2 ^ k - 1) = 2 ^ (k * m) - 1 :=
    Nat.div_mul_cancel (pow_mul 2 k m ▸ Nat.sub_one_dvd_pow_sub_one (2 ^ k) m)
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at he_mul
    have := Nat.one_lt_pow hW (by decide : 1 < 2)
    omega
  have hord : orderOf (AdjoinRoot.root (umansModPoly (k * m)) ^ e) = 2 ^ k - 1 := by
    rw [orderOf_pow_of_dvd he_pos.ne' ⟨2 ^ k - 1,
        (orderOf_root_umansModPoly hW).trans he_mul.symm⟩,
      orderOf_root_umansModPoly hW, ← he_mul, Nat.mul_div_cancel_left _ he_pos]
  refine ⟨hord, (mem_frobSubfield_iff _ _ _).mpr ?_⟩
  have h1 : (AdjoinRoot.root (umansModPoly (k * m)) ^ e) ^ (2 ^ k - 1) = 1 :=
    hord ▸ pow_orderOf_eq_one _
  rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := k)), pow_succ, h1, one_mul]

private theorem umansGamma_mem_Kq {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) :
    AdjoinRoot.root (umansModPoly (umansW b c d)) ^ umansGammaExp b c d ∈
      (umansTower hb hc hd hcop).Kq :=
  (orderOf_alpha_pow_sub_div (umansW_pos hb hc hd).ne' (dvd_mul_left (b * c) d)).2

private theorem natDegree_minpoly_umansGamma {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) :
    let γ : (umansTower hb hc hd hcop).Kq :=
      ⟨AdjoinRoot.root (umansModPoly (umansW b c d)) ^ umansGammaExp b c d,
        umansGamma_mem_Kq hb hc hd hcop⟩
    (minpoly (ZMod 2) γ).natDegree = b * c := by
  intro γ
  have hord : orderOf γ = 2 ^ (b * c) - 1 := by
    rw [← (orderOf_alpha_pow_sub_div (umansW_pos hb hc hd).ne' (dvd_mul_left (b * c) d)).1]
    exact (orderOf_injective (umansTower hb hc hd hcop).Kq.toSubfield.subtype.toMonoidHom
      Subtype.val_injective γ).symm
  have hint : IsIntegral (ZMod 2) γ := .of_finite (ZMod 2) γ
  set m := (minpoly (ZMod 2) γ).natDegree
  have hm_pos : 0 < m := minpoly.natDegree_pos hint
  let L := IntermediateField.adjoin (ZMod 2) ({γ} : Set (umansTower hb hc hd hcop).Kq)
  have hrankL : finrank (ZMod 2) L = m := IntermediateField.adjoin.finrank hint
  have hpow : γ ^ (2 ^ m) = γ := by
    let : Fintype L := Fintype.ofFinite L
    have hL := FiniteField.pow_card (⟨γ, IntermediateField.subset_adjoin (ZMod 2) _ rfl⟩ : L)
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := L),
      Nat.card_zmod, hrankL] at hL
    exact congrArg Subtype.val hL
  have h2bc := Nat.one_lt_pow (Nat.mul_pos hb hc).ne' (by decide : 1 < 2)
  have hγ0 : γ ≠ 0 := fun h0 => by
    rw [h0, orderOf_zero] at hord
    omega
  have hpow1 : γ ^ (2 ^ m - 1) = 1 :=
    mul_right_cancel₀ hγ0 (by rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hpow, one_mul])
  have hle_m : b * c ≤ m := (Nat.pow_le_pow_iff_right one_lt_two).mp <| by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hm_pos.ne' (by decide)))
      (hord ▸ orderOf_dvd_of_pow_eq_one hpow1)
    omega
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (umansTower hb hc hd hcop).Kq)
  rw [(umansTower hb hc hd hcop).card_Kq, ← pow_mul, Nat.card_zmod] at hcard
  have hm_le : m ≤ b * c :=
    (Nat.pow_right_injective le_rfl hcard).symm ▸ hrankL ▸ Submodule.finrank_le L.toSubmodule
  omega

private theorem linearIndependent_umansGamma {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) :
    let γ : (umansTower hb hc hd hcop).Kq :=
      ⟨AdjoinRoot.root (umansModPoly (umansW b c d)) ^ umansGammaExp b c d,
        umansGamma_mem_Kq hb hc hd hcop⟩
    LinearIndependent (ZMod 2) (fun u : Fin (b * c) => γ ^ u.val) := by
  intro γ
  have hdeg : (minpoly (ZMod 2) γ).natDegree = b * c := natDegree_minpoly_umansGamma hb hc hd hcop
  refine Fintype.linearIndependent_iff.mpr fun cvec hsum u => ?_
  have hg0 : coeffVecToPoly cvec = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd (minpoly.dvd (ZMod 2) γ
      (by simpa [coeffVecToPoly, map_sum, aeval_monomial, ← Algebra.smul_def] using hsum)) hne
    have hlt := coeffVecToPoly_natDegree_lt cvec hne
    omega
  simpa [coeff_coeffVecToPoly, u.isLt] using congrArg (fun p : (ZMod 2)[X] => p.coeff u.val) hg0

/-- `ZMod 2`-power basis `{1, γ, ..., γ ^ (b * c - 1)}` of `(umansTower hb hc hd hcop).Kq`. -/
noncomputable def umansKqBasis {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) : Module.Basis (Fin (b * c)) (ZMod 2) (umansTower hb hc hd hcop).Kq :=
  haveI : Nonempty (Fin (b * c)) := ⟨⟨0, Nat.mul_pos hb hc⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_umansGamma hb hc hd hcop) (by
    have hcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (umansTower hb hc hd hcop).Kq)
    rw [(umansTower hb hc hd hcop).card_Kq, ← pow_mul, Nat.card_zmod] at hcard
    exact (Fintype.card_fin _).trans (Nat.pow_right_injective le_rfl hcard))
/-- Basis vector `u` of `umansKqBasis` is `γ ^ u` inside `UmansField (umansW b c d)`. -/
@[simp, scoped grind =]
theorem coe_umansKqBasis_apply {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (u : Fin (b * c)) :
    (umansKqBasis hb hc hd hcop u : UmansField (umansW b c d)) =
      (AdjoinRoot.root (umansModPoly (umansW b c d)) ^ umansGammaExp b c d) ^ u.val := by
  simp [umansKqBasis]

/-- Product `ZMod 2`-basis `{γ ^ u * ω ^ j}` of `UmansField (umansW b c d)`, indexed via
`finProdFinEquiv : Fin d × Fin (b * c) ≃ Fin (d * (b * c))`. -/
noncomputable def umansProdBasis {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) :
    Module.Basis (Fin (umansW b c d)) (ZMod 2) (UmansField (umansW b c d)) :=
  ((umansKqBasis hb hc hd hcop).smulTower' (umansTower hb hc hd hcop).basisE).reindex
    finProdFinEquiv
/-- Basis vector `finProdFinEquiv (j, u)` of `umansProdBasis` is `γ ^ u * ω ^ j`. -/
@[simp, scoped grind =]
theorem umansProdBasis_apply {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (j : Fin d) (u : Fin (b * c)) :
    umansProdBasis hb hc hd hcop (finProdFinEquiv (j, u)) =
      (AdjoinRoot.root (umansModPoly (umansW b c d)) ^ umansGammaExp b c d) ^ u.val *
        (umansTower hb hc hd hcop).omega ^ j.val := by
  rw [umansProdBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.smulTower'_apply, Algebra.smul_def]
  change (umansKqBasis hb hc hd hcop u : UmansField (umansW b c d)) * _ = _
  rw [coe_umansKqBasis_apply, SubfieldTower.basisE_apply]

/-- Canonical `umansW b c d`-bit block encoding of `(Fin d → T.Kq)` in `umansKqBasis`. -/
noncomputable def umansBlockEquiv {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) :
    (Fin d → (umansTower hb hc hd hcop).Kq) ≃ BitString (umansW b c d) :=
  (Equiv.piCongrRight fun _ => (basisEquivBits (umansKqBasis hb hc hd hcop)).toEquiv).trans
    BitString.blocksEquiv.symm
/-- Defining equation of `umansBlockEquiv`. -/
theorem umansBlockEquiv_eq {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) : umansBlockEquiv hb hc hd hcop =
      (Equiv.piCongrRight fun _ => (basisEquivBits (umansKqBasis hb hc hd hcop)).toEquiv).trans
        BitString.blocksEquiv.symm := by rfl
/-- Applying `umansBlockEquiv` to `T.coord y` agrees with `basisEquivBits umansProdBasis y`. -/
@[simp, scoped grind =]
theorem umansBlockEquiv_coord {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (y : UmansField (umansW b c d)) :
    umansBlockEquiv hb hc hd hcop ((umansTower hb hc hd hcop).coord y) =
      basisEquivBits (umansProdBasis hb hc hd hcop) y := by
  funext p
  rw [← Equiv.apply_symm_apply finProdFinEquiv p, umansBlockEquiv, Equiv.trans_apply,
    ← block_apply (blocksEquiv.symm _), block_blocksEquiv_symm]
  change bitEquiv ((umansKqBasis hb hc hd hcop).repr _ _) =
    bitEquiv ((umansProdBasis hb hc hd hcop).repr y _)
  rw [umansProdBasis, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply,
    Module.Basis.smulTower'_repr, SubfieldTower.coord_eq]
  rfl

/-- Block `j` of `List.ofFn (umansBlockEquiv v)` is
`List.ofFn (basisEquivBits umansKqBasis (v j))`. -/
theorem listRow_ofFn_umansBlockEquiv {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (v : Fin d → (umansTower hb hc hd hcop).Kq) (j : Fin d) :
    listRow (b * c) j.val (List.ofFn (umansBlockEquiv hb hc hd hcop v)) =
      List.ofFn (basisEquivBits (umansKqBasis hb hc hd hcop) (v j)) := by
  refine List.ext_getElem (by simp) fun u hu _ => ?_
  simp only [length_listRow] at hu
  have hlt : j.val * (b * c) + u < d * (b * c) := by
    have := (finProdFinEquiv (j, (⟨u, hu⟩ : Fin (b * c)))).isLt
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at this
    nlinarith
  rw [getElem_listRow hu, List.getD_eq_getElem _ _ (List.length_ofFn.symm ▸ hlt),
    List.getElem_ofFn, List.getElem_ofFn,
    show (⟨j.val * (b * c) + u, hlt⟩ : Fin (d * (b * c))) =
      finProdFinEquiv (j, (⟨u, hu⟩ : Fin (b * c))) from Fin.ext (by
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
        ring),
    umansBlockEquiv, Equiv.trans_apply, ← block_apply (blocksEquiv.symm _), block_blocksEquiv_symm]
  rfl

/-! ### 3. Executable arithmetic, basis inversion, `K_h` enumeration, and Frobenius squaring -/

/-- Multiplication table of `umansFieldBasis` computed from `umansModCode W`. -/
def umansFieldTable (W : ℕ) : List (List (List Bool)) := powerMulTable (umansModCode W).bits
/-- Defining equation of `umansFieldTable`. -/
theorem umansFieldTable_eq (W : ℕ) :
    umansFieldTable W = powerMulTable (umansModCode W).bits := by rfl

/-- Coordinate word of the primitive root `α = AdjoinRoot.root (umansModPoly W)`. -/
def umansAlphaWord (W : ℕ) : List Bool := Cslib.modBits (umansModCode W).bits [false, true]
/-- Defining equation of `umansAlphaWord`. -/
theorem umansAlphaWord_eq (W : ℕ) :
    umansAlphaWord W = Cslib.modBits (umansModCode W).bits [false, true] := by rfl

private def squareIterWord (tab : List (List (List Bool))) (w : List Bool) (e : ℕ) : List Bool :=
  (fun z => fieldMul tab z z)^[e] w

private def umansProdBasisWords (b c d : ℕ) (tab : List (List (List Bool)))
    (alphaWord : List Bool) : List (List Bool) :=
  let W := umansW b c d
  let ωw := powerWordBinary tab alphaWord (umansOmegaExp b c d)
  let γw := powerWordBinary tab alphaWord (umansGammaExp b c d)
  (List.range d).flatMap fun j =>
    let wj := listRow W 0 (powerWord tab ωw j)
    (List.range (b * c)).map fun u => fieldMul tab (listRow W 0 (powerWord tab γw u)) wj
private def umansChangeOfBasisBits (b c d : ℕ) (tab : List (List (List Bool)))
    (alphaWord : List Bool) : List Bool :=
  let W := umansW b c d
  let cols := umansProdBasisWords b c d tab alphaWord
  (List.range W).flatMap fun i => (List.range W).map fun p => (cols.getD p []).getD i false
private def umansInvBasisBits (b c d : ℕ) (tab : List (List (List Bool)))
    (alphaWord : List Bool) : List Bool :=
  rightInverseBits (umansW b c d) (umansW b c d) (umansChangeOfBasisBits b c d tab alphaWord)

/-- Executable coordinate conversion mapping a `umansFieldBasis` word of `y` to its
`umansProdBasis` (`umansBlockEquiv (T.coord y)`) bit list when `(b, c, d)` forms a valid Umans
tower (`0 < b`, `0 < c`, `0 < d`, `Nat.Coprime c d`), and `[]` otherwise. -/
def umansCoordWord (b c d : ℕ) (yWord : List Bool) : List Bool :=
  if 0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime c d then
    let W := umansW b c d
    Cslib.BitString.LinearHash.wordHash W
      (umansInvBasisBits b c d (umansFieldTable W) (umansAlphaWord W)) (listRow W 0 yWord)
  else []
/-- Outside valid tower parameters, `umansCoordWord` returns `[]`. -/
theorem umansCoordWord_eq_nil {b c d : ℕ}
    (h : ¬ (0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime c d)) (yWord : List Bool) :
    umansCoordWord b c d yWord = [] := by simp [umansCoordWord, h]

/-- Length-`umansW b c d` coordinate words enumerating all `2 ^ b` elements of `T.Kh`. -/
def umansKhWords (b c d : ℕ) : List (List Bool) :=
  let W := umansW b c d
  let tab := umansFieldTable W
  let muWord := powerWordBinary tab (umansAlphaWord W) ((2 ^ W - 1) / (2 ^ b - 1))
  List.replicate W false ::
    (List.range (2 ^ b - 1)).map fun k => listRow W 0 (powerWord tab muWord k)
/-- Defining equation of `umansKhWords`. -/
theorem umansKhWords_def (b c d : ℕ) :
    umansKhWords b c d =
      let W := umansW b c d
      let tab := umansFieldTable W
      List.replicate W false :: (List.range (2 ^ b - 1)).map fun k => listRow W 0
        (powerWord tab (powerWordBinary tab (umansAlphaWord W) ((2 ^ W - 1) / (2 ^ b - 1))) k) := by
  rfl
/-- `umansKhWords b c d` always contains `2 ^ b` words. -/
@[simp, scoped grind =]
theorem length_umansKhWords (b c d : ℕ) : (umansKhWords b c d).length = 2 ^ b := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  simp only [umansKhWords, List.length_cons, List.length_map, List.length_range]
  omega

/-- `umansFieldTable W` is a valid multiplication table for `umansFieldBasis hW`. -/
theorem isMulTable_umansFieldTable {W : ℕ} (hW : W ≠ 0) :
    IsMulTable (umansFieldBasis hW) (umansFieldTable W) := by
  obtain ⟨hl, hp, hlen⟩ := Cslib.bits_dropLast_polyOfCode_spec (umansModCode_ne_zero W)
  rw [umansFieldTable, hl]
  exact isMulTable_powerMulTable (hlen.trans (natDegree_umansModPoly hW)) _
    (by rw [hp, ← umansModPoly_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (umansFieldBasis hW) (umansFieldBasis_apply hW)

/-- `[true]` decodes to `1` in `umansFieldBasis hW`. -/
@[simp, scoped grind =]
theorem fieldOfBits_umansFieldBasis_one {W : ℕ} (hW : W ≠ 0) :
    fieldOfBits (umansFieldBasis hW) [true] = 1 := by
  rw [fieldOfBits, BinaryField.ofBits, Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hW⟩]
  · simp [umansFieldBasis_apply]
  · intro j _ hj
    cases hv : j.val with
    | zero => exact absurd (Fin.ext hv) hj
    | succ k => simp [List.getD]
  · exact fun h => absurd (Finset.mem_univ _) h

@[local simp]
private theorem fieldOfBits_listRow_zero {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Module.Basis (Fin n) (ZMod 2) F) (w : List Bool) :
    fieldOfBits B (listRow n 0 w) = fieldOfBits B w := by
  rw [listRow_zero, fieldOfBits_ofFn_eq_basisEquivBits_symm, basisEquivBits_symm_apply]
  rfl

/-- `umansAlphaWord W` decodes to `AdjoinRoot.root (umansModPoly W)`. -/
@[simp, scoped grind =]
theorem fieldOfBits_umansAlphaWord {W : ℕ} (hW : W ≠ 0) :
    fieldOfBits (umansFieldBasis hW) (umansAlphaWord W) = AdjoinRoot.root (umansModPoly W) := by
  obtain ⟨hl, hp, hlen⟩ := Cslib.bits_dropLast_polyOfCode_spec (umansModCode_ne_zero W)
  rw [umansAlphaWord, hl, fieldOfBits_eq_aeval_of_powers _ _ (umansFieldBasis_apply hW)
      ((Cslib.length_modBits _ [false, true]).trans (hlen.trans (natDegree_umansModPoly hW))),
    AdjoinRoot.aeval_eq, Cslib.polyOfBits_modBits, hp, ← umansModPoly_eq,
    show Cslib.polyOfBits [false, true] = X from (Cslib.polyOfBits_bits 2).trans
      Cslib.polyOfCode_two, ← AdjoinRoot.mk_X]
  simpa [map_add, map_mul, AdjoinRoot.mk_self] using
    congrArg (AdjoinRoot.mk (umansModPoly W)) (Polynomial.modByMonic_add_div X (umansModPoly W))

private theorem fieldOfBits_zipWith_xor {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Module.Basis (Fin n) (ZMod 2) F) {u v : List Bool} (hu : u.length = n)
    (hv : v.length = n) :
    fieldOfBits B (u.zipWith xor v) = fieldOfBits B u + fieldOfBits B v :=
  B.repr.injective <| Finsupp.ext fun i => by
    have hiu : i.val < u.length := hu ▸ i.isLt
    have hiv : i.val < v.length := hv ▸ i.isLt
    simp only [map_add, add_apply, repr_fieldOfBits, List.getD_eq_getElem?_getD,
      List.getElem?_zipWith, List.getElem?_eq_getElem hiu, List.getElem?_eq_getElem hiv,
      Option.getD_some]
    cases u[i.val] <;> cases v[i.val] <;> rfl

@[local simp]
private theorem fieldOfBits_squareIterWord {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {B : Module.Basis (Fin n) (ZMod 2) F} {tab : List (List (List Bool))}
    (htab : IsMulTable B tab) (w : List Bool) (e : ℕ) :
    fieldOfBits B (squareIterWord tab w e) = (fieldOfBits B w) ^ (2 ^ e) := by
  induction e with
  | zero => simp [squareIterWord]
  | succ e ih =>
    rw [squareIterWord, Function.iterate_succ_apply', ← squareIterWord, fieldOfBits_fieldMul htab,
      ih, pow_succ, pow_mul, sq]

private theorem getD_umansProdBasisWords {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (j : Fin d) (u : Fin (b * c)) :
    let W := umansW b c d
    fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne')
      ((umansProdBasisWords b c d (umansFieldTable W) (umansAlphaWord W)).getD
        (finProdFinEquiv (j, u)).val []) =
      umansProdBasis hb hc hd hcop (finProdFinEquiv (j, u)) := by
  intro W
  have hW := (umansW_pos hb hc hd).ne'
  have htab := isMulTable_umansFieldTable hW
  have hone := fieldOfBits_umansFieldBasis_one hW
  have hidx : (finProdFinEquiv (j, u)).val = j.val * (b * c) + u.val := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    ring
  rw [hidx, umansProdBasisWords, List.flatMap_def,
    Cslib.ForMathlib.List.flatten_getD_of_length_eq _ (b * c)
      (fun r hr => by
        rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
        simp) j.val u.val u.isLt [],
    List.getD_map_range _ [] j.isLt, List.getD_map_range _ [] u.isLt,
    fieldOfBits_fieldMul htab, fieldOfBits_listRow_zero, fieldOfBits_listRow_zero,
    fieldOfBits_powerWord_of_isMulTable htab hone, fieldOfBits_powerWord_of_isMulTable htab hone,
    fieldOfBits_powerWordBinary_of_isMulTable htab hone,
    fieldOfBits_powerWordBinary_of_isMulTable htab hone, fieldOfBits_umansAlphaWord hW,
    umansProdBasis_apply, SubfieldTower.omega_eq, umansTower_alpha, umansTower_r_eq]

private theorem mulVec_matFromBits_umansChangeOfBasis {b c d : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hcop : Nat.Coprime c d) (v : Fin (umansW b c d) → ZMod 2) :
    let W := umansW b c d
    Matrix.mulVec (matFromBits W W (umansChangeOfBasisBits b c d (umansFieldTable W)
      (umansAlphaWord W))) v =
      (umansFieldBasis (umansW_pos hb hc hd).ne').repr
        ((umansProdBasis hb hc hd hcop).equivFun.symm v) := by
  intro W
  have hW := (umansW_pos hb hc hd).ne'
  set cols := umansProdBasisWords b c d (umansFieldTable W) (umansAlphaWord W)
  set Mbits := umansChangeOfBasisBits b c d (umansFieldTable W) (umansAlphaWord W)
  have hget (p i : Fin W) : Mbits.getD (i.val * W + p.val) false =
      (cols.getD p.val []).getD i.val false := by
    rw [← getD_listRow p.isLt, show listRow W i.val Mbits =
        (List.range W).map fun p' => (cols.getD p' []).getD i.val false by
      simpa [Mbits, umansChangeOfBasisBits, cols, W] using listRow_flatMap_append (α := ℕ)
        (width := W) (fun i' => (List.range W).map fun p' => (cols.getD p' []).getD i' false)
        (List.range W) (fun _ _ => by simp) [] i.val (by simp),
      List.getD_map_range _ false p.isLt]
  have hcol (p i : Fin W) :
      matFromBits W W Mbits i p = (umansFieldBasis hW).repr (umansProdBasis hb hc hd hcop p) i := by
    have hM_entry : matFromBits W W Mbits i p =
        bitEquiv.symm ((cols.getD p.val []).getD i.val false) := by
      rw [show matFromBits W W _ = Cslib.Matrix.ofBinary W W 1 _ from rfl,
        Cslib.Matrix.ofBinary_apply, Cslib.Matrix.binaryEntry,
        listRow_eq_ofFn 1 (⟨i.val * W + p.val, Nat.lt_succ_self _⟩ : Fin _), List.ofFn_succ,
        List.ofFn_zero]
      simp only [block, ofList, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_zero,
        zero_add, one_mul, List.foldr_cons, List.foldr_nil, hget]
      cases (cols.getD p.val []).getD i.val false <;> rfl
    rw [hM_entry, ← repr_fieldOfBits (umansFieldBasis hW) _ i,
      (Equiv.apply_symm_apply finProdFinEquiv p).symm, getD_umansProdBasisWords hb hc hd hcop]
  ext i
  rw [Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, map_sum]
  change ∑ p, _ = (FunLike.evalAddMonoidHom (F := Fin W →₀ ZMod 2) i) (∑ p, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul, mul_comm, hcol p i]

/-- Exact bit-for-bit algebraic characterization of `umansCoordWord`: for valid tower parameters,
it converts any `umansFieldBasis` word of `y` into `List.ofFn (umansBlockEquiv (T.coord y))`. -/
theorem umansCoordWord_eq {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (yWord : List Bool) :
    umansCoordWord b c d yWord =
      List.ofFn (umansBlockEquiv hb hc hd hcop
        ((umansTower hb hc hd hcop).coord
          (fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne') yWord))) := by
  set W := umansW b c d
  have hW : W ≠ 0 := (umansW_pos hb hc hd).ne'
  set M := matFromBits W W (umansChangeOfBasisBits b c d (umansFieldTable W) (umansAlphaWord W))
  have hmulVec : Matrix.mulVecLin M = ((umansProdBasis hb hc hd hcop).equivFun.symm.trans
      (umansFieldBasis hW).equivFun).toLinearMap :=
    LinearMap.ext fun v => funext fun i =>
      congrFun (mulVec_matFromBits_umansChangeOfBasis hb hc hd hcop v) i
  have hrank : M.rank = W := by
    rw [← Matrix.finrank_range_mulVecLin, hmulVec, LinearEquiv.range, finrank_top,
      Module.finrank_fin_fun]
  have hy_vec : bitsToZMod W (listRow W 0 yWord) = M.mulVec
      ((umansProdBasis hb hc hd hcop).equivFun (fieldOfBits (umansFieldBasis hW) yWord)) := by
    rw [mulVec_matFromBits_umansChangeOfBasis hb hc hd hcop, LinearEquiv.symm_apply_apply]
    exact funext fun i => by
      rw [← fieldOfBits_listRow_zero (umansFieldBasis hW) yWord, repr_fieldOfBits]
      rfl
  rw [umansCoordWord, ite_eq_left_iff.mpr fun h => absurd ⟨hb, hc, hd, hcop⟩ h]
  dsimp only [umansInvBasisBits]
  rw [wordHash_eq (length_listRow W 0 yWord), hy_vec, Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp (rightInverseBits_spec hrank), Matrix.one_mulVec, umansBlockEquiv_coord]
  rfl

/-- Length of `umansCoordWord`: `umansW b c d` for valid tower parameters, `0` otherwise. -/
@[simp, scoped grind =]
theorem length_umansCoordWord (b c d : ℕ) (yWord : List Bool) :
    (umansCoordWord b c d yWord).length =
      if 0 < b ∧ 0 < c ∧ 0 < d ∧ Nat.Coprime c d then umansW b c d else 0 := by
  split_ifs with h
  · rw [umansCoordWord_eq h.1 h.2.1 h.2.2.1 h.2.2.2, List.length_ofFn]
  · rw [umansCoordWord_eq_nil h, List.length_nil]

/-- `umansKhWords b c d` consists of `2 ^ b` distinct length-`W` words bijecting with `T.Kh` via
`fieldOfBits (umansFieldBasis hW)`. -/
theorem umansKhWords_spec {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) :
    let W := umansW b c d
    let hW := (umansW_pos hb hc hd).ne'
    let words := umansKhWords b c d
    (∀ w ∈ words, w.length = W) ∧
      (∀ w ∈ words, fieldOfBits (umansFieldBasis hW) w ∈ (umansTower hb hc hd hcop).Kh) ∧
      (words.map (fieldOfBits (umansFieldBasis hW))).Nodup ∧
      (∀ u : (umansTower hb hc hd hcop).Kh,
        ∃ w ∈ words, fieldOfBits (umansFieldBasis hW) w = (u : UmansField W)) := by
  intro W hW words
  let : Fintype (umansTower hb hc hd hcop).Kh := Fintype.ofFinite _
  set μ := AdjoinRoot.root (umansModPoly W) ^ umansMuExp b c d
  have htab := isMulTable_umansFieldTable hW
  have hone := fieldOfBits_umansFieldBasis_one hW
  have hμ := orderOf_alpha_pow_sub_div (k := b) hW ⟨d * c, by ring⟩
  have hμ_ord : orderOf μ = 2 ^ b - 1 := hμ.1
  have h2b := Nat.one_lt_pow hb.ne' (by decide : 1 < 2)
  have hdec (k : ℕ) : fieldOfBits (umansFieldBasis hW) (listRow W 0 (powerWord (umansFieldTable W)
      (powerWordBinary (umansFieldTable W) (umansAlphaWord W) (umansMuExp b c d)) k)) = μ ^ k := by
    rw [fieldOfBits_listRow_zero, fieldOfBits_powerWord_of_isMulTable htab hone,
      fieldOfBits_powerWordBinary_of_isMulTable htab hone, fieldOfBits_umansAlphaWord hW]
  have hzero : fieldOfBits (umansFieldBasis hW) (List.replicate W false) = 0 := by
    simp [fieldOfBits, BinaryField.ofBits]
  have hlen : ∀ w ∈ words, w.length = W := List.forall_mem_cons.mpr ⟨List.length_replicate,
    fun w hw => (List.mem_map.mp hw).elim fun _ h => h.2 ▸ length_listRow _ _ _⟩
  have hmem : ∀ w ∈ words, fieldOfBits (umansFieldBasis hW) w ∈ (umansTower hb hc hd hcop).Kh :=
    List.forall_mem_cons.mpr ⟨hzero ▸ zero_mem _, fun w hw =>
      (List.mem_map.mp hw).elim fun k h => h.2 ▸ hdec k ▸ pow_mem hμ.2 k⟩
  have hnodup : (words.map (fieldOfBits (umansFieldBasis hW))).Nodup := by
    rw [show words.map (fieldOfBits (umansFieldBasis hW)) =
        0 :: (List.range (2 ^ b - 1)).map (fun k => μ ^ k) by
      dsimp only [words]
      rw [umansKhWords_def, List.map_cons, List.map_map, hzero]
      exact congrArg (0 :: ·) (List.map_congr_left fun k _ => hdec k), List.nodup_cons]
    refine ⟨fun h0 => ?_, (List.nodup_map_iff_inj_on List.nodup_range).mpr
      fun k₁ hk₁ k₂ hk₂ heq => ?_⟩
    · rcases List.mem_map.mp h0 with ⟨k, _, hk⟩
      exact pow_ne_zero k (fun hμ0 => by
        rw [hμ0, orderOf_zero] at hμ_ord
        omega) hk
    · have hm := (orderOf_pos_iff.mp (hμ_ord ▸ Nat.sub_pos_of_lt h2b)).pow_inj_mod.mp heq
      rwa [hμ_ord, Nat.mod_eq_of_lt (List.mem_range.mp hk₁),
        Nat.mod_eq_of_lt (List.mem_range.mp hk₂)] at hm
  refine ⟨hlen, hmem, hnodup, fun u => List.mem_map.mp (List.mem_toFinset.mp ?_)⟩
  have hsub : (words.map (fieldOfBits (umansFieldBasis hW))).toFinset ⊆
      Finset.univ.image (Subtype.val : (umansTower hb hc hd hcop).Kh → _) := fun x hx =>
    (List.mem_map.mp (List.mem_toFinset.mp hx)).elim fun w h =>
      Finset.mem_image.mpr ⟨⟨_, hmem w h.1⟩, Finset.mem_univ _, h.2⟩
  have hcard : (Finset.univ.image (Subtype.val : (umansTower hb hc hd hcop).Kh → _)).card ≤
      (words.map (fieldOfBits (umansFieldBasis hW))).toFinset.card := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, (umansTower hb hc hd hcop).card_Kh,
      List.toFinset_card_of_nodup hnodup, List.length_map, length_umansKhWords]
  exact Finset.eq_of_subset_of_card_le hsub hcard ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩

section PolyTimeHelpers
variable {α : Type} {enc : α ↪ List Bool}
private theorem computableInPolyTime_two_pow_unary {k : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hsize : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ k a)) :
    ComputableInPolyTime (fun a => 2 ^ k a) enc encUnary := by
  simpa only [Function.comp_def, BitString.length_enumList] using
    (length_list encBits).comp (bitsEnumList_of_polyBounded hk hsize)
private theorem polyBounded_encProd_fst {f : α → ℕ}
    (hf : PolyBounded (fun a => (enc a).length) f) :
    PolyBounded (fun p : α × ℕ => (encProd enc encUnary p).length) (fun p => f p.1) := by
  have : ∀ p : α × ℕ, (enc p.1).length ≤ (encProd enc encUnary p).length :=
    length_le_encProd_left enc encUnary
  growth_poly [hf]
private theorem polyTime_subDivPow {W k : α → ℕ} {tab : α → List (List (List Bool))}
    {αw : α → List Bool} (hW : ComputableInPolyTime W enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (htab : ComputableInPolyTime tab enc encTable)
    (hα : ComputableInPolyTime αw enc encBits) :
    ComputableInPolyTime (fun a => powerWordBinary (tab a) (αw a)
      ((2 ^ W a - 1) / (2 ^ k a - 1))) enc encBits := by
  have h2W : ComputableInPolyTime (fun a => 2 ^ W a) enc encNat := binary_two_pow.comp hW
  have h2k : ComputableInPolyTime (fun a => 2 ^ k a) enc encNat := binary_two_pow.comp hk
  exact powerWordBinary_polyTime htab hα (by polytime)
private theorem computableInPolyTime_umansTable_alpha {W : α → ℕ}
    (hW : ComputableInPolyTime W enc encUnary)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ W a)) :
    ComputableInPolyTime (fun a => umansFieldTable (W a)) enc encTable ∧
      ComputableInPolyTime (fun a => umansAlphaWord (W a)) enc encBits := by
  have hpow := computableInPolyTime_two_pow_unary hW h2W
  have hmb : ComputableInPolyTime (fun a => (umansModCode (W a)).bits) enc encBits :=
    computableInPolyTime_bits_unary.comp (by polytime [umansModCode])
  exact ⟨computableInPolyTime_powerMulTable.comp hmb,
    computableInPolyTime_modBits.comp (hmb.prod (const [false, true]))⟩
private theorem computableInPolyTime_squareIterWord {tab : α → List (List (List Bool))}
    {w : α → List Bool} {e : α → ℕ} (htab : ComputableInPolyTime tab enc encTable)
    (hw : ComputableInPolyTime w enc encBits) (he : ComputableInPolyTime e enc encUnary) :
    ComputableInPolyTime (fun a => squareIterWord (tab a) (w a) (e a)) enc encBits :=
  iterateWithInput_of_bounded_growth he hw (by polytime)
    ⟨((length_list (encList encBits)).comp htab).polyBounded, fun _ _ => by simp [encBits_apply]⟩

/-- `umansCoordWord` is computable in polynomial time when `2 ^ umansW b c d` is poly-bounded. -/
theorem computableInPolyTime_umansCoordWord {b c d : α → ℕ} {yWord : α → List Bool}
    (hb : ComputableInPolyTime b enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hy : ComputableInPolyTime yWord enc encBits)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a))) :
    ComputableInPolyTime (fun a => umansCoordWord (b a) (c a) (d a) (yWord a)) enc encBits := by
  have hW : ComputableInPolyTime (fun a => umansW (b a) (c a) (d a)) enc encUnary := by polytime
  obtain ⟨htab, hα⟩ := computableInPolyTime_umansTable_alpha hW h2W
  have hω := polyTime_subDivPow hW (by polytime) htab hα
  have hγ := polyTime_subDivPow hW (by polytime) htab hα
  have hcols : ComputableInPolyTime (fun a => umansProdBasisWords (b a) (c a) (d a)
      (umansFieldTable (umansW (b a) (c a) (d a))) (umansAlphaWord (umansW (b a) (c a) (d a))))
      enc (encList encBits) := by polytime [umansProdBasisWords, umansOmegaExp, umansGammaExp]
  have hM : ComputableInPolyTime (fun a => umansChangeOfBasisBits (b a) (c a) (d a)
      (umansFieldTable (umansW (b a) (c a) (d a))) (umansAlphaWord (umansW (b a) (c a) (d a))))
      enc encBits :=
    flatMapToBitsWithInput (range.comp hW)
      (mapToBitsWithInput (range.comp (by polytime)) (by polytime))
  have hinv := computableInPolyTime_rightInverseBits hW hW hM
  have hgcd := binary_gcd' (unary_to_binary.comp hc) (unary_to_binary.comp hd)
  polytime [umansCoordWord, umansInvBasisBits, Nat.Coprime]

/-- `umansKhWords` is poly-time computable when `2 ^ umansW b c d` and `2 ^ b` are poly-bounded. -/
theorem computableInPolyTime_umansKhWords {b c d : α → ℕ}
    (hb : ComputableInPolyTime b enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a)))
    (h2b : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ b a)) :
    ComputableInPolyTime (fun a => umansKhWords (b a) (c a) (d a)) enc (encList encBits) := by
  have hW : ComputableInPolyTime (fun a => umansW (b a) (c a) (d a)) enc encUnary := by polytime
  obtain ⟨htab, hα⟩ := computableInPolyTime_umansTable_alpha hW h2W
  have hμ := polyTime_subDivPow hW hb htab hα
  have h2b_u := computableInPolyTime_two_pow_unary hb h2b
  polytime [umansKhWords]

end PolyTimeHelpers

attribute [local fun_prop] computableInPolyTime_squareIterWord

/-! ### 4. Division-free `umansLDE`, `umansAugLDEVal`, `q`-ary PRG, and binary PRG evaluators -/

/-- Length-`umansW b c d` ambient coordinate words of `(T.coord y j : UmansField W)`. -/
def umansCoordEWords (b c d : ℕ) (yWord : List Bool) : List (List Bool) :=
  let W := umansW b c d
  let tab := umansFieldTable W
  let γw := powerWordBinary tab (umansAlphaWord W) (umansGammaExp b c d)
  let γpows := (List.range (b * c)).map fun u => listRow W 0 (powerWord tab γw u)
  (List.range d).map fun j => listXorSelected W (listRow (b * c) j (umansCoordWord b c d yWord))
    γpows
/-- Defining equation of `umansCoordEWords`. -/
theorem umansCoordEWords_def (b c d : ℕ) (yWord : List Bool) :
    umansCoordEWords b c d yWord =
      let W := umansW b c d
      let tab := umansFieldTable W
      let γpows := (List.range (b * c)).map fun u =>
        listRow W 0 (powerWord tab (powerWordBinary tab (umansAlphaWord W) (umansGammaExp b c d)) u)
      (List.range d).map fun j =>
        listXorSelected W (listRow (b * c) j (umansCoordWord b c d yWord)) γpows := by rfl
/-- Length of `umansCoordEWords` is always `d`. -/
@[simp, scoped grind =]
theorem length_umansCoordEWords (b c d : ℕ) (yWord : List Bool) :
    (umansCoordEWords b c d yWord).length = d := by simp [umansCoordEWords]

private def umansLDEAxisWord (W : ℕ) (tab : List (List (List Bool))) (khWords : List (List Bool))
    (vWord aWord : List Bool) : List Bool :=
  khWords.foldl (fun acc u => if u == aWord then acc else fieldMul tab acc (vWord.zipWith xor u))
    (listRow W 0 [true])

private def umansLDETermWord (W d : ℕ) (tab : List (List (List Bool)))
    (khWords vWords aWords : List (List Bool)) : List Bool :=
  (List.range d).foldl (fun acc j =>
    fieldMul tab acc (umansLDEAxisWord W tab khWords (vWords.getD j []) (aWords.getD j [])))
    (listRow W 0 [true])

/-- Executable division-free evaluator for `umansLDE T x (T.coord y)` on `(b, c, d)`, truth table
`x`, and `umansFieldBasis` seed word `yWord`. -/
def umansLDEWord (b c d : ℕ) (x yWord : List Bool) : List Bool :=
  let W := umansW b c d
  let tab := umansFieldTable W
  let ωw := powerWordBinary tab (umansAlphaWord W) (umansOmegaExp b c d)
  let khWords := umansKhWords b c d
  let vWords := umansCoordEWords b c d yWord
  listXor W <| (List.range x.length).map fun i =>
    if x.getD i false then
      umansLDETermWord W d tab khWords vWords
        (umansCoordEWords b c d (listRow W 0 (powerWord tab ωw i)))
    else []
/-- Defining equation of `umansLDEWord`. -/
theorem umansLDEWord_def (b c d : ℕ) (x yWord : List Bool) :
    umansLDEWord b c d x yWord =
      let W := umansW b c d
      let tab := umansFieldTable W
      let ωw := powerWordBinary tab (umansAlphaWord W) (umansOmegaExp b c d)
      listXor W <| (List.range x.length).map fun i =>
        if x.getD i false then
          let aWords := umansCoordEWords b c d (listRow W 0 (powerWord tab ωw i))
          (List.range d).foldl (fun acc j => fieldMul tab acc <| (umansKhWords b c d).foldl
            (fun acc' uWord => if uWord == aWords.getD j [] then acc'
              else fieldMul tab acc' (((umansCoordEWords b c d yWord).getD j []).zipWith xor uWord))
            (listRow W 0 [true])) (listRow W 0 [true])
        else [] := by rfl
/-- Length of `umansLDEWord` is always `umansW b c d`. -/
@[simp, scoped grind =]
theorem length_umansLDEWord (b c d : ℕ) (x yWord : List Bool) :
    (umansLDEWord b c d x yWord).length = umansW b c d := by simp [umansLDEWord]

/-- Executable word-level evaluator for `umansAugLDEVal` on `(b, c, d)`, `x`, and `yWord`. -/
def umansAugLDEValWord (b c d : ℕ) (x yWord : List Bool) : List Bool :=
  let W := umansW b c d
  (List.range d).flatMap fun j =>
    let yjWord := listRow W 0 (squareIterWord (umansFieldTable W) yWord (b * c * ((d - j) % d)))
    listRow (b * c) 0 (umansCoordWord b c d (umansLDEWord b c d x yjWord))
/-- Defining equation of `umansAugLDEValWord`. -/
theorem umansAugLDEValWord_def (b c d : ℕ) (x yWord : List Bool) :
    umansAugLDEValWord b c d x yWord =
      let W := umansW b c d
      let tab := umansFieldTable W
      (List.range d).flatMap fun j =>
        let yjWord := listRow W 0 ((fun z => fieldMul tab z z)^[b * c * ((d - j) % d)] yWord)
        listRow (b * c) 0 (umansCoordWord b c d (umansLDEWord b c d x yjWord)) := by rfl
/-- Length of `umansAugLDEValWord` is always `umansW b c d`. -/
@[simp, scoped grind =]
theorem length_umansAugLDEValWord (b c d : ℕ) (x yWord : List Bool) :
    (umansAugLDEValWord b c d x yWord).length = umansW b c d := by
  simp [umansAugLDEValWord, umansW, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Executable word-level evaluator for the `k`-th `W`-bit output block of `umansQaryPRGBits`. -/
def umansQaryBlockWord (b c d : ℕ) (x yWord : List Bool) (k : ℕ) : List Bool :=
  let W := umansW b c d
  let tab := umansFieldTable W
  umansAugLDEValWord b c d x (fieldMul tab (powerWord tab (umansAlphaWord W) (k + 1)) yWord)
/-- Defining equation of `umansQaryBlockWord`. -/
theorem umansQaryBlockWord_def (b c d : ℕ) (x yWord : List Bool) (k : ℕ) :
    umansQaryBlockWord b c d x yWord k =
      let W := umansW b c d
      let tab := umansFieldTable W
      umansAugLDEValWord b c d x
        (fieldMul tab (powerWord tab (umansAlphaWord W) (k + 1)) yWord) := by rfl
/-- Length of `umansQaryBlockWord` is always `umansW b c d`. -/
@[simp, scoped grind =]
theorem length_umansQaryBlockWord (b c d : ℕ) (x yWord : List Bool) (k : ℕ) :
    (umansQaryBlockWord b c d x yWord k).length = umansW b c d :=
  length_umansAugLDEValWord _ _ _ _ _

/-- Executable word-level evaluator for all `m` `W`-bit output blocks of `umansQaryPRGBits`. -/
def umansQaryEvalWord (b c d : ℕ) (x : List Bool) (m : ℕ) (yWord : List Bool) : List (List Bool) :=
  (List.range m).map fun k => umansQaryBlockWord b c d x yWord k
/-- Defining equation of `umansQaryEvalWord`. -/
theorem umansQaryEvalWord_def (b c d : ℕ) (x : List Bool) (m : ℕ) (yWord : List Bool) :
    umansQaryEvalWord b c d x m yWord =
      (List.range m).map fun k => umansQaryBlockWord b c d x yWord k := by rfl
/-- Length of `umansQaryEvalWord` is always `m`. -/
@[simp, scoped grind =]
theorem length_umansQaryEvalWord (b c d : ℕ) (x : List Bool) (m : ℕ) (yWord : List Bool) :
    (umansQaryEvalWord b c d x m yWord).length = m := by simp [umansQaryEvalWord]

/-- Executable word-level evaluator for Umans's binary PRG composed with `rsHadamardPadListCode`. -/
def umansBinaryEvalWord (b c d r_tr k_rs : ℕ) (x : List Bool) (m : ℕ) (yWord jBits : List Bool) :
    List Bool :=
  (List.range m).map fun k =>
    rsHadamardEncodeWord r_tr k_rs (umansQaryBlockWord b c d x yWord k) jBits
/-- Defining equation of `umansBinaryEvalWord`. -/
theorem umansBinaryEvalWord_def (b c d r_tr k_rs : ℕ) (x : List Bool) (m : ℕ)
    (yWord jBits : List Bool) :
    umansBinaryEvalWord b c d r_tr k_rs x m yWord jBits =
      (List.range m).map fun k =>
        rsHadamardEncodeWord r_tr k_rs (umansQaryBlockWord b c d x yWord k) jBits := by rfl
/-- Length of `umansBinaryEvalWord` is always `m`. -/
@[simp, scoped grind =]
theorem length_umansBinaryEvalWord (b c d r_tr k_rs : ℕ) (x : List Bool) (m : ℕ)
    (yWord jBits : List Bool) :
    (umansBinaryEvalWord b c d r_tr k_rs x m yWord jBits).length = m := by
  simp [umansBinaryEvalWord]

/-- Entry `j` of `umansCoordEWords b c d yWord` has length `W` and decodes to
`(T.coord y j : UmansField W)`. -/
theorem umansCoordEWords_spec {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (yWord : List Bool) (j : Fin d) :
    let W := umansW b c d
    let w := (umansCoordEWords b c d yWord).getD j.val []
    w.length = W ∧ fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne') w =
      ((umansTower hb hc hd hcop).coord
        (fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne') yWord) j : UmansField W) := by
  intro W w
  have hW := (umansW_pos hb hc hd).ne'
  set tab := umansFieldTable W
  have htab := isMulTable_umansFieldTable hW
  have hone := fieldOfBits_umansFieldBasis_one hW
  set c_j := (umansTower hb hc hd hcop).coord (fieldOfBits (umansFieldBasis hW) yWord) j
  have hγ_ofFn : ((List.range (b * c)).map fun u => listRow W 0
        (powerWord tab (powerWordBinary tab (umansAlphaWord W) (umansGammaExp b c d)) u)) =
      List.ofFn fun u : Fin (b * c) => List.ofFn (basisEquivBits (umansFieldBasis hW)
        (umansKqBasis hb hc hd hcop u : UmansField W)) := by
    refine List.ext_getElem (by simp) fun u hu _ => ?_
    simp only [List.length_map, List.length_range] at hu
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [← fieldOfBits_eq_iff_of_length (umansFieldBasis hW) (length_listRow _ _ _) List.length_ofFn,
      fieldOfBits_listRow_zero, fieldOfBits_powerWord_of_isMulTable htab hone,
      fieldOfBits_powerWordBinary_of_isMulTable htab hone, fieldOfBits_umansAlphaWord hW,
      fieldOfBits_ofFn_eq_basisEquivBits_symm, (basisEquivBits _).symm_apply_apply]
    exact (coe_umansKqBasis_apply hb hc hd hcop ⟨u, hu⟩).symm
  have hsel : w = List.ofFn (basisEquivBits (umansFieldBasis hW) (c_j : UmansField W)) := by
    dsimp only [w]
    rw [umansCoordEWords, List.getD_map_range _ [] j.isLt, umansCoordWord_eq hb hc hd hcop,
      listRow_ofFn_umansBlockEquiv hb hc hd hcop, hγ_ofFn, listXorSelected_eq_ofFn_sum]
    congr 1
    have h1 := ((basisEquivBits (umansKqBasis hb hc hd hcop)).symm_apply_apply c_j).symm
    rw [basisEquivBits_symm_apply, BinaryField.ofBits] at h1
    conv_rhs =>
      rw [show (c_j : UmansField W) = (umansTower hb hc hd hcop).Kq.val c_j from rfl, h1,
        map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases basisEquivBits (umansKqBasis hb hc hd hcop) c_j u <;>
      simp [bitEquiv_symm_false, bitEquiv_symm_true, map_zero, one_smul]
  exact ⟨hsel ▸ List.length_ofFn, hsel ▸ (fieldOfBits_ofFn_eq_basisEquivBits_symm _ _).trans
    ((basisEquivBits _).symm_apply_apply _)⟩

private theorem fieldOfBits_umansLDEAxisWord {b c d : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) {vWord aWord : List Bool} (hv : vWord.length = umansW b c d)
    (ha : aWord.length = umansW b c d) (a : (umansTower hb hc hd hcop).Kh)
    (ha_dec : fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne') aWord =
      (a : UmansField (umansW b c d))) :
    let W := umansW b c d
    letI : Fintype (umansTower hb hc hd hcop).Kh := Fintype.ofFinite _
    fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne')
      (umansLDEAxisWord W (umansFieldTable W) (umansKhWords b c d) vWord aWord) =
      ∏ u ∈ Finset.univ.erase a,
        (fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne') vWord + (u : UmansField W)) := by
  intro W
  have hW := (umansW_pos hb hc hd).ne'
  set khWords := umansKhWords b c d
  let : Fintype (umansTower hb hc hd hcop).Kh := Fintype.ofFinite _
  obtain ⟨hlen_kh, hmem_kh, hnodup_kh, hsurj_kh⟩ := umansKhWords_spec hb hc hd hcop
  rw [umansLDEAxisWord, fieldOfBits_foldl_ite (isMulTable_umansFieldTable hW)
      (fun uWord : List Bool => uWord == aWord) (fun uWord => vWord.zipWith xor uWord) khWords
      (listRow W 0 [true]),
    fieldOfBits_listRow_zero, fieldOfBits_umansFieldBasis_one hW, one_mul]
  let filt := khWords.filter fun uWord => !decide (uWord == aWord)
  have hmap_eq : (filt.map fun uWord => fieldOfBits (umansFieldBasis hW) (vWord.zipWith xor uWord))
      = (filt.map (fieldOfBits (umansFieldBasis hW))).map
        (fun u => fieldOfBits (umansFieldBasis hW) vWord + u) :=
    (List.map_map).symm ▸ List.map_congr_left fun uWord hu =>
      fieldOfBits_zipWith_xor (umansFieldBasis hW) hv (hlen_kh uWord (List.mem_of_mem_filter hu))
  rw [hmap_eq, ← List.prod_toFinset _ (hnodup_kh.sublist (List.filter_sublist.map _))]
  refine Finset.prod_bij (fun x hx => ⟨x, by
      rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨w, hw, rfl⟩
      exact hmem_kh w (List.mem_of_mem_filter hw)⟩)
    (fun x hx => Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h) (fun u hu => ?_) (fun _ _ => rfl)
  · rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨w, hw, rfl⟩
    exact (by simpa using (List.mem_filter.mp hw).2 : w ≠ aWord)
      ((fieldOfBits_eq_iff_of_length _ (hlen_kh w (List.mem_of_mem_filter hw)) ha).mp
        ((congrArg Subtype.val heq).trans ha_dec.symm))
  · obtain ⟨w, hw, hdec⟩ := hsurj_kh u
    have hne : w ≠ aWord := fun h =>
      (Finset.mem_erase.mp hu).1 (Subtype.ext (hdec.symm.trans (h ▸ ha_dec)))
    exact ⟨(u : UmansField W), List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hne⟩, hdec⟩), Subtype.ext rfl⟩

/-- Exact algebraic correctness of `umansLDEWord`: it evaluates `umansLDE T x` at `T.coord y`. -/
theorem fieldOfBits_umansLDEWord {b c d n : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (x : Fin n → Bool) (yWord : List Bool) :
    fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne')
        (umansLDEWord b c d (List.ofFn x) yWord) =
      (MvPolynomial.eval ((umansTower hb hc hd hcop).coord
        (fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne') yWord))
        (umansLDE (umansTower hb hc hd hcop) x) : UmansField (umansW b c d)) := by
  set W := umansW b c d
  have hW := (umansW_pos hb hc hd).ne'
  set T := umansTower hb hc hd hcop
  let : Fintype T.Kh := Fintype.ofFinite T.Kh
  have htab := isMulTable_umansFieldTable hW
  have hone := fieldOfBits_umansFieldBasis_one hW
  rw [eval_umansLDE_of_charP_two]
  change _ = (T.Kq.val (∑ i : Fin n, _))
  rw [umansLDEWord, fieldOfBits_listXor, List.length_ofFn, List.map_map, Function.comp_def,
    List.sum_map_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (List.ofFn x).getD i.val false = x i by simp [List.getD_eq_getElem?_getD]]
  split_ifs with hxi
  · have hemb_dec : fieldOfBits (umansFieldBasis hW) (listRow W 0 (powerWord (umansFieldTable W)
        (powerWordBinary (umansFieldTable W) (umansAlphaWord W) (umansOmegaExp b c d)) i.val)) =
        T.embedNat i.val := by
      rw [fieldOfBits_listRow_zero, fieldOfBits_powerWord_of_isMulTable htab hone,
        fieldOfBits_powerWordBinary_of_isMulTable htab hone, fieldOfBits_umansAlphaWord hW,
        T.embedNat_eq_omega_pow, SubfieldTower.omega_eq, umansTower_alpha, umansTower_r_eq]
    rw [umansLDETermWord, fieldOfBits_foldl_fieldMul htab, fieldOfBits_listRow_zero, hone,
      one_mul, List.prod_map_range, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨hv_len, hv_dec⟩ := umansCoordEWords_spec hb hc hd hcop yWord j
    obtain ⟨ha_len, ha_dec⟩ := umansCoordEWords_spec hb hc hd hcop (listRow W 0 _) j
    refine (fieldOfBits_umansLDEAxisWord hb hc hd hcop hv_len ha_len _ (by
      rw [ha_dec, hemb_dec]
      exact congrArg Subtype.val
        (T.coord_coe_Khd ⟨T.embedNat i.val, T.embedNat_mem_Khd i.val⟩ j))).trans ?_
    rw [hv_dec, map_prod]
    exact Finset.prod_congr rfl fun _ _ => rfl
  · simp

private theorem slice_eq_listRow {d m : ℕ} {w : List Bool} (hw : w.length = d * m) (j : Fin d) :
    (w.drop (j.val * m)).take m = listRow m j.val w := by
  have hle : (j.val + 1) * m ≤ d * m := Nat.mul_le_mul_right m j.isLt
  rw [Nat.add_one_mul] at hle
  have hdrop : m ≤ (w.drop (j.val * m)).length := by
    rw [List.length_drop, hw]
    omega
  rw [listRow, List.take_append_of_le_length hdrop]

private theorem coord_coe_Kq_zero {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
    (T : SubfieldTower E h c d) (a : T.Kq) : T.coord (a : E) ⟨0, T.d_pos⟩ = a := by
  have h1 : (a : E) = T.coord.symm (Pi.single ⟨0, T.d_pos⟩ a) := by
    rw [T.coord_symm_apply, Finset.sum_eq_single ⟨0, T.d_pos⟩]
    · simp
    · exact fun k _ hk => by simp [Pi.single_eq_of_ne hk]
    · exact fun h => absurd (Finset.mem_univ _) h
  simpa using congrFun ((LinearEquiv.eq_symm_apply T.coord).mp h1) ⟨0, T.d_pos⟩

/-- Exact bit-for-bit algebraic correctness of `umansAugLDEValWord`. -/
theorem umansAugLDEValWord_eq {b c d n : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (x : Fin n → Bool) (yWord : List Bool) :
    umansAugLDEValWord b c d (List.ofFn x) yWord =
      List.ofFn (umansBlockEquiv hb hc hd hcop
        (umansAugLDEVal (umansTower hb hc hd hcop) x
          (fieldOfBits (umansFieldBasis (umansW_pos hb hc hd).ne') yWord))) := by
  set W := umansW b c d
  have hW : W ≠ 0 := (umansW_pos hb hc hd).ne'
  set T := umansTower hb hc hd hcop
  have hlen : (umansAugLDEValWord b c d (List.ofFn x) yWord).length = d * (b * c) :=
    length_umansAugLDEValWord b c d (List.ofFn x) yWord
  refine (List.sliceBlocks_iff_eq_flatten
      (fun j : Fin d => List.ofFn (basisEquivBits (umansKqBasis hb hc hd hcop)
        (umansAugLDEVal T x (fieldOfBits (umansFieldBasis hW) yWord) j)))
      (fun _ => List.length_ofFn) hlen).mp (fun j => ?_) |>.trans ?_
  · let yj := listRow W 0 (squareIterWord (umansFieldTable W) yWord (b * c * ((d - j.val) % d)))
    rw [slice_eq_listRow hlen j, show listRow (b * c) j.val
        (umansAugLDEValWord b c d (List.ofFn x) yWord) =
        listRow (b * c) 0 (umansCoordWord b c d (umansLDEWord b c d (List.ofFn x) yj)) by
      simpa [umansAugLDEValWord, W, yj] using listRow_flatMap_append (α := ℕ) (width := b * c)
        (fun j' => listRow (b * c) 0 (umansCoordWord b c d (umansLDEWord b c d (List.ofFn x)
          (listRow W 0 (squareIterWord (umansFieldTable W) yWord (b * c * ((d - j') % d)))))))
        (List.range d) (fun _ _ => length_listRow _ _ _) [] j.val (by simp),
      umansCoordWord_eq hb hc hd hcop, listRow_ofFn_umansBlockEquiv hb hc hd hcop _ ⟨0, hd⟩,
      fieldOfBits_umansLDEWord hb hc hd hcop x yj]
    have hsig : fieldOfBits (umansFieldBasis hW) yj =
        T.sigmaInvPow j (fieldOfBits (umansFieldBasis hW) yWord) := by
      rw [fieldOfBits_listRow_zero, fieldOfBits_squareIterWord (isMulTable_umansFieldTable hW),
        T.sigmaInvPow_apply, pow_mul, pow_mul]
    rw [hsig, ← eval_umansAugLDETuple, ← umansAugLDEVal_apply, coord_coe_Kq_zero]
  · exact ((List.sliceBlocks_iff_eq_flatten _ (fun _ => List.length_ofFn) List.length_ofFn).mp
      fun j => by rw [slice_eq_listRow List.length_ofFn j, listRow_ofFn_umansBlockEquiv]).symm

/-- Exact bit-for-bit algebraic correctness of `umansQaryBlockWord`. -/
theorem umansQaryBlockWord_eq {b c d n m : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (x : Fin n → Bool) (y : UmansField (umansW b c d)) (k : Fin m) :
    umansQaryBlockWord b c d (List.ofFn x)
        (List.ofFn (umansSeedEquiv (umansW_pos hb hc hd).ne' y)) k.val =
      List.ofFn (umansQaryPRGBits (umansTower hb hc hd hcop) (umansBlockEquiv hb hc hd hcop)
        x m y k) := by
  have hW := (umansW_pos hb hc hd).ne'
  have htab := isMulTable_umansFieldTable hW
  set w := fieldMul (umansFieldTable (umansW b c d))
    (powerWord (umansFieldTable (umansW b c d)) (umansAlphaWord (umansW b c d)) (k.val + 1))
    (List.ofFn (umansSeedEquiv hW y))
  have hyk : fieldOfBits (umansFieldBasis hW) w =
      (umansTower hb hc hd hcop).alpha ^ (k.val + 1) * y := by
    rw [fieldOfBits_fieldMul htab,
      fieldOfBits_powerWord_of_isMulTable htab (fieldOfBits_umansFieldBasis_one hW),
      fieldOfBits_umansAlphaWord hW, fieldOfBits_umansSeedEquiv hW, umansTower_alpha]
  simpa [umansQaryBlockWord, w, umansQaryPRGBits_apply, hyk] using
    umansAugLDEValWord_eq hb hc hd hcop x w

/-- Exact bit-for-bit algebraic correctness of `umansQaryEvalWord`. -/
theorem umansQaryEvalWord_eq {b c d n m : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (x : Fin n → Bool) (y : UmansField (umansW b c d)) :
    umansQaryEvalWord b c d (List.ofFn x) m
        (List.ofFn (umansSeedEquiv (umansW_pos hb hc hd).ne' y)) =
      List.ofFn fun k : Fin m =>
        List.ofFn (umansQaryPRGBits (umansTower hb hc hd hcop) (umansBlockEquiv hb hc hd hcop)
          x m y k) := by
  refine List.ext_getElem (by simp) fun k hkm _ => ?_
  simp only [umansQaryEvalWord, List.length_map, List.length_range] at hkm
  simp only [umansQaryEvalWord, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact umansQaryBlockWord_eq hb hc hd hcop x y ⟨k, hkm⟩

/-- Exact bit-for-bit algebraic correctness of `umansBinaryEvalWord`: it computes the exact
`m`-bit output of `qaryToBinaryBits` composed with `umansQaryPRGBits` and
`rsHadamardPadListCode`. -/
theorem umansBinaryEvalWord_eq {b c d t k_rs M n m : ℕ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (hk : umansW b c d ≤ k_rs * (2 * 3 ^ t)) (x : Fin n → Bool)
    (y : BitString (umansW b c d)) (j : BitString (2 * (2 * 3 ^ t))) :
    umansBinaryEvalWord b c d (3 ^ t) k_rs (List.ofFn x) m (List.ofFn y) (List.ofFn j) =
      List.ofFn (qaryToBinaryBits
        (fun s : BitString (umansW b c d) =>
          umansQaryPRGBits (umansTower hb hc hd hcop) (umansBlockEquiv hb hc hd hcop) x m
            ((umansSeedEquiv (umansW_pos hb hc hd).ne').symm s))
        (rsHadamardPadListCode t k_rs M (umansW b c d) hk) (Fin.append y j)) := by
  have hW := (umansW_pos hb hc hd).ne'
  unfold umansBinaryEvalWord
  refine List.ext_getElem (by simp) fun k hkm _ => ?_
  simp only [List.length_map, List.length_range] at hkm
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, qaryToBinaryBits_apply]
  have hy_eq : List.ofFn y = List.ofFn (umansSeedEquiv hW ((umansSeedEquiv hW).symm y)) := by simp
  rw [show (fun a => Fin.append y j (Fin.castAdd _ a)) = y from funext (Fin.append_left y j),
    show (fun b' => Fin.append y j (Fin.natAdd _ b')) = j from funext (Fin.append_right y j),
    hy_eq, umansQaryBlockWord_eq hb hc hd hcop x _ ⟨k, hkm⟩,
    ← rsHadamardPadListCode_encode_eq_word t k_rs M (umansW b c d) hk]

section PolyTimeEval

variable {α : Type} {enc : α ↪ List Bool}

/-- `umansCoordEWords` is poly-time computable when `2 ^ umansW b c d` is poly-bounded. -/
theorem computableInPolyTime_umansCoordEWords {b c d : α → ℕ} {yWord : α → List Bool}
    (hb : ComputableInPolyTime b enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hy : ComputableInPolyTime yWord enc encBits)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a))) :
    ComputableInPolyTime (fun a => umansCoordEWords (b a) (c a) (d a) (yWord a))
      enc (encList encBits) := by
  have hW : ComputableInPolyTime (fun a => umansW (b a) (c a) (d a)) enc encUnary := by polytime
  obtain ⟨htab, hα⟩ := computableInPolyTime_umansTable_alpha hW h2W
  have hγ := polyTime_subDivPow hW (by polytime) htab hα
  have hcoord := computableInPolyTime_umansCoordWord hb hc hd hy h2W
  polytime [umansCoordEWords, umansGammaExp]

private theorem computableInPolyTime_umansLDEAxisWord {W : α → ℕ}
    {tab : α → List (List (List Bool))} {khWords : α → List (List Bool)}
    {vWord aWord : α → List Bool} (hW : ComputableInPolyTime W enc encUnary)
    (htab : ComputableInPolyTime tab enc encTable)
    (hkh : ComputableInPolyTime khWords enc (encList encBits))
    (hv : ComputableInPolyTime vWord enc encBits) (ha : ComputableInPolyTime aWord enc encBits) :
    ComputableInPolyTime
      (fun a => umansLDEAxisWord (W a) (tab a) (khWords a) (vWord a) (aWord a)) enc encBits :=
  foldlWith_inv (encA := encBits) (encL := encList encBits) (encB := encBits)
    (encP := encProd encTable (encProd encBits encBits)) (par := fun a => (tab a, vWord a, aWord a))
    (list := khWords) (init := fun a => listRow (W a) 0 [true])
    (step := fun p acc u => if u == p.2.2 then acc else fieldMul p.1 acc (p.2.1.zipWith xor u))
    (size := fun a => W a + (tab a).length) (by polytime) hkh (by polytime) (by polytime)
    (fun a acc => acc.length ≤ W a + (tab a).length) (fun _ => by simp)
    (fun _ _ _ _ hacc => by split_ifs <;> simp [hacc]) (by growth_poly)
    (fun _ _ hacc => by simpa [encBits_apply] using hacc)

private theorem computableInPolyTime_umansLDETermWord {W d : α → ℕ}
    {tab : α → List (List (List Bool))} {khWords vWords aWords : α → List (List Bool)}
    (hW : ComputableInPolyTime W enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (htab : ComputableInPolyTime tab enc encTable)
    (hkh : ComputableInPolyTime khWords enc (encList encBits))
    (hv : ComputableInPolyTime vWords enc (encList encBits))
    (ha : ComputableInPolyTime aWords enc (encList encBits)) :
    ComputableInPolyTime
      (fun a => umansLDETermWord (W a) (d a) (tab a) (khWords a) (vWords a) (aWords a))
      enc encBits := by
  let encP := encProd (encProd encUnary encTable)
    (encProd (encList encBits) (encProd (encList encBits) (encList encBits)))
  have hax := computableInPolyTime_umansLDEAxisWord (enc := encProd (encProd encP encBits) encUnary)
    (W := fun q => q.1.1.1.1) (tab := fun q => q.1.1.1.2) (khWords := fun q => q.1.1.2.1)
    (vWord := fun q => q.1.1.2.2.1.getD q.2 []) (aWord := fun q => q.1.1.2.2.2.getD q.2 [])
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  exact foldlWith_inv (encA := encUnary) (encL := encList encUnary) (encB := encBits) (encP := encP)
    (par := fun a => ((W a, tab a), khWords a, vWords a, aWords a))
    (list := fun a => List.range (d a)) (init := fun a => listRow (W a) 0 [true])
    (size := fun a => W a + (tab a).length)
    (step := fun p acc j => fieldMul p.1.2 acc
      (umansLDEAxisWord p.1.1 p.1.2 p.2.1 (p.2.2.1.getD j []) (p.2.2.2.getD j [])))
    (by polytime) (by polytime) (by polytime) (by polytime)
    (fun a acc => acc.length ≤ W a + (tab a).length) (fun _ => by simp) (fun _ _ _ _ _ => by simp)
    (by growth_poly) (fun _ _ hacc => by simpa [encBits_apply] using hacc)

/-- `umansLDEWord` is computable in polynomial time when `2 ^ umansW b c d` is poly-bounded. -/
theorem computableInPolyTime_umansLDEWord {b c d : α → ℕ} {x yWord : α → List Bool}
    (hb : ComputableInPolyTime b enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime yWord enc encBits)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a))) :
    ComputableInPolyTime (fun a => umansLDEWord (b a) (c a) (d a) (x a) (yWord a)) enc encBits := by
  let b' : α → ℕ := fun a => if c a == 0 || d a == 0 then 0 else b a
  let W' : α → ℕ := fun a => umansW (b' a) (c a) (d a)
  have hb' : ComputableInPolyTime b' enc encUnary := by polytime [b']
  have hW_eq (a : α) : W' a = umansW (b a) (c a) (d a) := by
    dsimp only [W', b', umansW]
    split_ifs <;> grind
  have h2W' : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ W' a) := by
    simpa only [hW_eq] using h2W
  have h2b' : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ b' a) :=
    h2W.mono fun a => Nat.pow_le_pow_right two_pos (by
      dsimp only [b', umansW]
      split_ifs
      · exact Nat.zero_le _
      · nlinarith [Nat.mul_pos (by grind : 0 < d a) (by grind : 0 < c a)])
  have hW : ComputableInPolyTime W' enc encUnary := by polytime [W']
  obtain ⟨htab, hα⟩ := computableInPolyTime_umansTable_alpha hW h2W'
  have hω := polyTime_subDivPow hW (by polytime) htab hα
  have hkh := computableInPolyTime_umansKhWords hb' hc hd h2W' h2b'
  have hv := computableInPolyTime_umansCoordEWords hb' hc hd hy h2W'
  have ha := computableInPolyTime_umansCoordEWords (enc := encProd enc encUnary)
    (b := fun p => b' p.1) (c := fun p => c p.1) (d := fun p => d p.1)
    (yWord := fun p => listRow (W' p.1) 0 (powerWord (umansFieldTable (W' p.1))
      (powerWordBinary (umansFieldTable (W' p.1)) (umansAlphaWord (W' p.1))
        (umansOmegaExp (b' p.1) (c p.1) (d p.1))) p.2))
    (by polytime) (by polytime) (by polytime) (by polytime) (polyBounded_encProd_fst h2W')
  have hterm := computableInPolyTime_umansLDETermWord (enc := encProd enc encUnary)
    (W := fun p => W' p.1) (d := fun p => d p.1) (tab := fun p => umansFieldTable (W' p.1))
    (khWords := fun p => umansKhWords (b' p.1) (c p.1) (d p.1))
    (vWords := fun p => umansCoordEWords (b' p.1) (c p.1) (d p.1) (yWord p.1))
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) ha
  rw [show (fun a => umansLDEWord (b a) (c a) (d a) (x a) (yWord a)) =
      fun a => umansLDEWord (b' a) (c a) (d a) (x a) (yWord a) from funext fun a => by
    by_cases h : (c a == 0 || d a == 0) = true
    · have hW0 : umansW (b a) (c a) (d a) = 0 := by
        dsimp only [umansW]
        grind
      exact (List.eq_nil_of_length_eq_zero ((length_umansLDEWord _ _ _ _ _).trans hW0)).trans
        (List.eq_nil_of_length_eq_zero ((length_umansLDEWord _ _ _ _ _).trans
          ((hW_eq a).trans hW0))).symm
    · simp only [b', h, Bool.false_eq_true, ↓reduceIte]]
  polytime [umansLDEWord, umansOmegaExp]

/-- `umansAugLDEValWord` is poly-time computable when `2 ^ umansW b c d` is poly-bounded. -/
theorem computableInPolyTime_umansAugLDEValWord {b c d : α → ℕ} {x yWord : α → List Bool}
    (hb : ComputableInPolyTime b enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime yWord enc encBits)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a))) :
    ComputableInPolyTime (fun a => umansAugLDEValWord (b a) (c a) (d a) (x a) (yWord a))
      enc encBits := by
  let W : α → ℕ := fun a => umansW (b a) (c a) (d a)
  obtain ⟨htab, -⟩ := computableInPolyTime_umansTable_alpha (W := W) (by polytime [W]) h2W
  have hlde := computableInPolyTime_umansLDEWord (enc := encProd enc encUnary)
    (b := fun p => b p.1) (c := fun p => c p.1) (d := fun p => d p.1) (x := fun p => x p.1)
    (yWord := fun p => listRow (W p.1) 0 (squareIterWord (umansFieldTable (W p.1)) (yWord p.1)
      (b p.1 * c p.1 * ((d p.1 - p.2) % d p.1))))
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (polyBounded_encProd_fst h2W)
  have hcoord := computableInPolyTime_umansCoordWord (enc := encProd enc encUnary)
    (b := fun p => b p.1) (c := fun p => c p.1) (d := fun p => d p.1)
    (by polytime) (by polytime) (by polytime) hlde (polyBounded_encProd_fst h2W)
  exact flatMapToBitsWithInput (range.comp hd) (by polytime)

/-- `umansQaryBlockWord` is poly-time computable when `2 ^ umansW b c d` is poly-bounded. -/
theorem computableInPolyTime_umansQaryBlockWord {b c d k : α → ℕ} {x yWord : α → List Bool}
    (hb : ComputableInPolyTime b enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime yWord enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a))) :
    ComputableInPolyTime (fun a => umansQaryBlockWord (b a) (c a) (d a) (x a) (yWord a) (k a))
      enc encBits := by
  obtain ⟨htab, hα⟩ := computableInPolyTime_umansTable_alpha (by polytime) h2W
  exact computableInPolyTime_umansAugLDEValWord hb hc hd hx (by polytime) h2W

private theorem computableInPolyTime_umansQaryBlockWord_pair {b c d : α → ℕ}
    {x yWord : α → List Bool} (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime yWord enc encBits)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a))) :
    ComputableInPolyTime
      (fun p : α × ℕ => umansQaryBlockWord (b p.1) (c p.1) (d p.1) (x p.1) (yWord p.1) p.2)
      (encProd enc encUnary) encBits :=
  computableInPolyTime_umansQaryBlockWord (enc := encProd enc encUnary)
    (b := fun p => b p.1) (c := fun p => c p.1) (d := fun p => d p.1) (x := fun p => x p.1)
    (yWord := fun p => yWord p.1) (k := Prod.snd) (by polytime) (by polytime) (by polytime)
    (by polytime) (by polytime) (by polytime) (polyBounded_encProd_fst h2W)

/-- `umansQaryEvalWord` is computable in polynomial time when `2 ^ umansW b c d` is poly-bounded. -/
theorem computableInPolyTime_umansQaryEvalWord {b c d m : α → ℕ} {x yWord : α → List Bool}
    (hb : ComputableInPolyTime b enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hx : ComputableInPolyTime x enc encBits)
    (hm : ComputableInPolyTime m enc encUnary) (hy : ComputableInPolyTime yWord enc encBits)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a))) :
    ComputableInPolyTime (fun a => umansQaryEvalWord (b a) (c a) (d a) (x a) (m a) (yWord a))
      enc (encList encBits) := by
  have hblk := computableInPolyTime_umansQaryBlockWord_pair hb hc hd hx hy h2W
  polytime [umansQaryEvalWord]

/-- Generic polynomial-time evaluation of `umansBinaryEvalWord`. -/
theorem computableInPolyTime_umansBinaryEvalWord {b c d r_tr k_rs m : α → ℕ}
    {x yWord jBits : α → List Bool} (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hr : ComputableInPolyTime r_tr enc encUnary) (hk : ComputableInPolyTime k_rs enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) (hm : ComputableInPolyTime m enc encUnary)
    (hy : ComputableInPolyTime yWord enc encBits) (hj : ComputableInPolyTime jBits enc encBits)
    (h2W : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ umansW (b a) (c a) (d a))) :
    ComputableInPolyTime (fun a => umansBinaryEvalWord (b a) (c a) (d a) (r_tr a) (k_rs a) (x a)
      (m a) (yWord a) (jBits a)) enc encBits :=
  mapToBitsWithInput (range.comp hm) (computableInPolyTime_rsHadamardEncodeWord (by polytime)
    (by polytime) (computableInPolyTime_umansQaryBlockWord_pair hb hc hd hx hy h2W) (by polytime))

/-- **Umans binary-tower polynomial-time evaluation** (`c = 32`, `d = umansD ℓ b`). -/
theorem computableInPolyTime_umansBinaryEvalWord_umans {ℓ b r_tr k_rs m : α → ℕ}
    {x yWord jBits : α → List Bool} (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hr : ComputableInPolyTime r_tr enc encUnary)
    (hk : ComputableInPolyTime k_rs enc encUnary) (hx : ComputableInPolyTime x enc encBits)
    (hm : ComputableInPolyTime m enc encUnary) (hy : ComputableInPolyTime yWord enc encBits)
    (hj : ComputableInPolyTime jBits enc encBits)
    (h2ℓ : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ ℓ a))
    (h2b : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ b a)) :
    ComputableInPolyTime (fun a => umansBinaryEvalWord (b a) 32 (umansD (ℓ a) (b a)) (r_tr a)
      (k_rs a) (x a) (m a) (yWord a) (jBits a)) enc encBits :=
  computableInPolyTime_umansBinaryEvalWord hb (const 32) (computableInPolyTime_umansD hℓ hb)
    hr hk hx hm hy hj (by
      have hle := fun a => two_pow_umansW_32_le (ℓ a) (b a)
      growth_poly [hle])

/-- **Truth-table polynomial-time evaluation** (`ℓ = Nat.log 2 x.length`, logarithmic `b`). -/
theorem computableInPolyTime_umansBinaryEvalWord_of_logBound {b r_tr k_rs m : α → ℕ}
    {x yWord jBits : α → List Bool} {K : ℕ} (hb : ComputableInPolyTime b enc encUnary)
    (hr : ComputableInPolyTime r_tr enc encUnary) (hk : ComputableInPolyTime k_rs enc encUnary)
    (hx : ComputableInPolyTime x enc encBits) (hm : ComputableInPolyTime m enc encUnary)
    (hy : ComputableInPolyTime yWord enc encBits) (hj : ComputableInPolyTime jBits enc encBits)
    (hb_log : ∀ a, b a ≤ K * (Nat.log 2 (enc a).length + 1)) :
    ComputableInPolyTime (fun a => umansBinaryEvalWord (b a) 32
      (umansD (Nat.log 2 (x a).length) (b a)) (r_tr a) (k_rs a) (x a) (m a) (yWord a) (jBits a))
      enc encBits :=
  computableInPolyTime_umansBinaryEvalWord_umans (by polytime) hb hr hk hx hm hy hj
    (by
      have hle (a : α) : 2 ^ Nat.log 2 (x a).length ≤ (x a).length + 1 :=
        (Nat.eq_zero_or_pos _).elim (fun h0 => by simp [h0]) fun h =>
          (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ _)
      growth_poly [hle])
    (by
      have hle (a : α) : 2 ^ b a ≤ 2 ^ (K * (Nat.log 2 (enc a).length + 1)) :=
        Nat.pow_le_pow_right two_pos (hb_log a)
      have hpoly := Cslib.polynomiallyBounded_two_pow_mul_log K
      growth_poly [hle, hpoly])

end PolyTimeEval

/-! ### 5. Concrete non-vacuity and boundary witnesses -/

private example :
    (umansD 8 2).Prime ∧ 3 ≤ umansD 8 2 ∧ Nat.Coprime 32 (umansD 8 2) ∧
      2 ^ 8 < (2 ^ 2) ^ umansD 8 2 ∧
      2 ^ umansW 2 32 (umansD 8 2) ≤ (2 ^ 8) ^ 64 * (2 ^ 2) ^ 128 :=
  ⟨umansD_prime 8 2, three_le_umansD 8 2, coprime_32_umansD 8 2,
    two_pow_lt_pow_umansD (by decide), two_pow_umansW_32_le 8 2⟩

private example (x : Fin 2 → Bool) (y : BitString 6) (j : BitString 12) :
    umansBinaryEvalWord 1 2 3 3 1 (List.ofFn x) 2 (List.ofFn y) (List.ofFn j) =
      List.ofFn (qaryToBinaryBits
        (fun s : BitString 6 =>
          umansQaryPRGBits (umansTower (by decide : 0 < 1) (by decide : 0 < 2)
              (by decide : 0 < 3) (by decide))
            (umansBlockEquiv (by decide : 0 < 1) (by decide : 0 < 2)
              (by decide : 0 < 3) (by decide))
            x 2 ((umansSeedEquiv (by decide : umansW 1 2 3 ≠ 0)).symm s))
        (rsHadamardPadListCode 1 1 2 6 (by decide)) (Fin.append y j)) :=
  umansBinaryEvalWord_eq (b := 1) (c := 2) (d := 3) (t := 1) (k_rs := 1) (M := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) x y j

end Cslib.Crypto.PRG.Umans
