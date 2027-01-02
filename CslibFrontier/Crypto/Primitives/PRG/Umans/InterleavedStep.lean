/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FieldOps.BinaryExtListDecoding
public import CslibFrontier.Crypto.Primitives.PRG.Umans.ReferenceCurves
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Complexity

import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interleaved Reed-Solomon list-recovery step for Umans's PRG (Section 6.2)

Intermediate reconstruction infrastructure formalizing the interleaved Reed-Solomon list-recovery
step of [Umans2003, Section 6.2, Lemma 17, pp. 19-21] over `E = F_{2^{b c d}}`, consumed by
`CslibFrontier.Crypto.Primitives.PRG.Umans.DigitJumpReconstruction` in the `q^d`-ary PRG
reconstruction pipeline.

## Main definitions

* `Cslib.Crypto.PRG.Umans.GF2Field`, `Cslib.Crypto.PRG.Umans.gf2BitsOfElem`,
  `Cslib.Crypto.PRG.Umans.gf2ElemOfBits`, `Cslib.Crypto.PRG.Umans.gf2BitEquiv`: binary extension
  field `F_{2^r}` and bit-word / `gf2Ops` conversion layer.
* `Cslib.Crypto.PRG.Umans.coordEnc`, `Cslib.Crypto.PRG.Umans.polyBits`,
  `Cslib.Crypto.PRG.Umans.polyTupleBits`, `Cslib.Crypto.PRG.Umans.unpackPolyCoeffs`,
  `Cslib.Crypto.PRG.Umans.packPolyCoeffs`, `Cslib.Crypto.PRG.Umans.windowTupleBits`: fixed-width
  encodings of `T.Kq` coordinate vectors, univariate polynomials, `d`-tuples, and `(m - 1)`-windows.
* `Cslib.Crypto.PRG.Umans.StepAdvice`, `Cslib.Crypto.PRG.Umans.encStepAdvice`,
  `Cslib.Crypto.PRG.Umans.mkStepAdvice`, `Cslib.Crypto.PRG.Umans.evalPrefixWord`,
  `Cslib.Crypto.PRG.Umans.recoverCoordPts`, `Cslib.Crypto.PRG.Umans.recoverTupleWord`: executable
  polynomial-time Stage A (evaluation) and Stage C (Reed-Solomon list recovery and disambiguation).

## Main results

* `Cslib.Crypto.PRG.Umans.exists_poly_complexity_of_computableInPolyTime_advice`,
  `Cslib.Crypto.PRG.Umans.complexity_mapBlocks_le`: advice-parameterized circuit compilation and
  parallel block-wiring bounds.
* `Cslib.Crypto.PRG.Umans.evalPrefixWord_polyTime`, `Cslib.Crypto.PRG.Umans.evalPrefixWord_spec`,
  `Cslib.Crypto.PRG.Umans.recoverTupleWord_polyTime`,
  `Cslib.Crypto.PRG.Umans.recoverTupleWord_spec`: polynomial-time certificates and exact
  correctness specifications for Stage A and Stage C.
* `Cslib.Crypto.PRG.Umans.exists_singleStep_circuit`,
  `Cslib.Crypto.PRG.Umans.exists_interleavedStep_circuit`: single-curve and coupled two-curve
  interleaved step circuits advancing `(W₁(i, ℓ), W₂(i, ℓ))` [Umans2003, Section 6.2, Lemma 17].

## References

* [C. Umans, *Pseudo-random generators for all hardnesses*][Umans2003], Section 6.2, Lemma 17
  (pp. 19-21), [GuruswamiSudan1999], [RothRuckenstein2000].
* Reuses `CslibFrontier.Crypto.Primitives.PRG.Umans.ReferenceCurves`,
  `CslibFrontier.Computability.PolyTime.FieldOps.BinaryExtListDecoding`,
  `CslibFrontier.Computability.Circuit.Boolean.PolynomialTime`, and
  `CslibFrontier.Tactic.PolyTime` (Samuel Schlesinger),
  `CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable` (Samuel Schlesinger,
  Christian Reitwiessner), `CslibFrontier.Foundations.Data.List.Lookup` and
  `CslibFrontier.Tactic.EncLen` (Christian Reitwiessner, Samuel Schlesinger) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Crypto.PRG.Umans

open Finset Polynomial Cslib.BitString Cslib.BinaryField Cslib.FieldOps
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.FieldTheory.Finite
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

/-! ### 1. Multi-output circuit compilation for polytime functions with advice -/

section CircuitCompilation

/-- Multi-output De Morgan circuit compilation for polytime functions with fixed advice `a`,
yielding size `≤ C * ((encα a).length + nIn + nOut + 1) ^ deg`. -/
theorem exists_poly_complexity_of_computableInPolyTime_advice {α : Type} {encα : α ↪ List Bool}
    {f : α × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encα encBits) encBits) :
    ∃ C deg : ℕ, ∀ (a : α) (nIn nOut : ℕ),
      complexity interpretation
        (fun (x : BitString nIn) (j : Fin nOut) => (f (a, List.ofFn x)).getD j.val false) ≤
        C * ((encα a).length + nIn + nOut + 1) ^ deg := by
  have hg : ComputableInPolyTime
      (fun p : (α × ℕ) × List Bool => (f (p.1.1, p.2)).getD p.1.2 false)
      (encProd (encProd encα encUnary) encBits) encBool := by
    have _ : ComputableInPolyTime (fun p : (α × ℕ) × List Bool => f (p.1.1, p.2))
        (encProd (encProd encα encUnary) encBits) encBits :=
      hf.comp (by polytime)
    polytime
  obtain ⟨t, s, ht, -, htm⟩ := hg
  obtain ⟨L, C0, hL, hC0⟩ := exists_complexity_slice_le_of_computableInTime htm
  obtain ⟨c0, d0, hbd⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun N => C0 * (N + t N + 1) ^ 2 + 2)
  refine ⟨c0 * 4 ^ d0, d0 + 1, fun a nIn nOut =>
    (complexity_pi_le (I := interpretation) _).trans ?_⟩
  set M := (encα a).length + nIn + nOut + 1
  have hterm (j : Fin nOut) : complexity interpretation
      (single fun x : BitString nIn => (f (a, List.ofFn x)).getD j.val false) ≤
      c0 * 4 ^ d0 * M ^ d0 := by
    let u := delimit (encProd encα encUnary (a, j.val))
    have hslice := complexity_le_of_append_take L u (le_refl nIn)
      (f := fun x : BitString nIn => (f (a, List.ofFn x)).getD j.val false) fun x => by
        rw [List.take_of_length_le (by rw [List.length_ofFn])]
        simpa only [encProd_apply, encBits_apply, u] using hL ((a, j.val), List.ofFn x)
    have hN_le : u.length + nIn + 1 ≤ 4 * M := by
      have := j.isLt
      enc_len [u, M]
    exact hslice.trans <| (Nat.add_le_add_right (hC0 _) 2).trans <| (hbd _).trans <|
      (Nat.mul_le_mul_left c0 (Nat.pow_le_pow_left hN_le d0)).trans_eq
        (by rw [Nat.mul_pow, mul_assoc])
  exact (Finset.sum_le_sum fun j _ => hterm j).trans <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (by omega : nOut ≤ M)).trans_eq (by ring)

/-- Applying `g` in parallel to `q` blocks costs at most `q * complexity interpretation g`. -/
theorem complexity_mapBlocks_le : ∀ (q : ℕ) {a b : ℕ} (g : BitString a → BitString b),
    complexity interpretation
      (fun x : BitString (q * a) => blocksEquiv.symm fun u : Fin q => g (block x u)) ≤
      q * complexity interpretation g
  | 0, a, b, g =>
    (congrArg (complexity interpretation) (funext fun _ => funext fun p =>
      (Fin.cast (Nat.zero_mul b) p).elim0 :
      (fun x : BitString (0 * a) => blocksEquiv.symm fun u : Fin 0 => g (block x u)) =
      fun x => x ∘ fun p => Fin.elim0 (Fin.cast (Nat.zero_mul b) p))).trans_le <|
      (complexity_wiring _).trans_le (Nat.zero_le _)
  | q + 1, a, b, g => by
    let first (x : BitString ((q + 1) * a)) : BitString (q * b) := blocksEquiv.symm fun u : Fin q =>
      g (block (x ∘ Fin.castLE (Nat.mul_le_mul_right a q.le_succ)) u)
    let last (x : BitString ((q + 1) * a)) : BitString b :=
      g (x ∘ fun j => finProdFinEquiv (Fin.last q, j))
    have hfirst : complexity interpretation first ≤ q * complexity interpretation g :=
      (complexity_comp_le (· ∘ Fin.castLE (Nat.mul_le_mul_right a q.le_succ))
        (fun y : BitString (q * a) => blocksEquiv.symm fun u : Fin q => g (block y u))).trans <|
        (Nat.add_le_add_right (complexity_wiring _).le _).trans <|
          (zero_add _).trans_le (complexity_mapBlocks_le q g)
    have hlast : complexity interpretation last ≤ complexity interpretation g :=
      (complexity_comp_le (· ∘ fun j => finProdFinEquiv (Fin.last q, j)) g).trans <|
        (Nat.add_le_add_right (complexity_wiring _).le _).trans_eq (zero_add _)
    let outWire : Fin ((q + 1) * b) → Fin (q * b + b) := Fin.cast (Nat.succ_mul q b)
    have heq : (fun x : BitString ((q + 1) * a) =>
        blocksEquiv.symm fun u : Fin (q + 1) => g (block x u)) =
        (· ∘ outWire) ∘ fun x => Fin.append (first x) (last x) := funext fun x => funext fun p => by
      obtain ⟨⟨u, j⟩, rfl⟩ := finProdFinEquiv.surjective p
      simp only [Function.comp_apply, blocksEquiv_symm_apply, Equiv.symm_apply_apply]
      by_cases hu : u.val < q
      · have hlt : (finProdFinEquiv (u, j)).val < q * b :=
          (finProdFinEquiv_apply_val _).trans_lt (by nlinarith [j.isLt])
        rw [show outWire (finProdFinEquiv (u, j)) = Fin.castAdd b ⟨_, hlt⟩ from Fin.ext rfl,
          Fin.append_left, show (⟨_, hlt⟩ : Fin (q * b)) = finProdFinEquiv (⟨u.val, hu⟩, j) from
            Fin.ext (by simp [finProdFinEquiv_apply_val])]
        simp only [first, blocksEquiv_symm_apply, Equiv.symm_apply_apply]
        congr 1
      · obtain rfl : u = Fin.last q := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hu) u.isLt)
        rw [show outWire (finProdFinEquiv (Fin.last q, j)) = Fin.natAdd (q * b) j from
          Fin.ext (by simp [outWire, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]),
          Fin.append_right]
        rfl
    exact heq ▸ (complexity_comp_le _ _).trans <|
      (Nat.add_le_add ((complexity_append_le first last).trans (Nat.add_le_add hfirst hlast))
        (complexity_wiring outWire).le).trans_eq ((add_zero _).trans (Nat.succ_mul q _).symm)

/-- Applying `F` to the first `p₁` bits while wiring through `r` bits costs `≤ complexity F`. -/
theorem complexity_append_fst_le {p₁ p₂ r : ℕ} (F : BitString p₁ → BitString p₂) :
    complexity interpretation
      (fun z : BitString (p₁ + r) => Fin.append (F (fstBits z)) (sndBits z)) ≤
      complexity interpretation F :=
  (complexity_append_le _ _).trans <| (Nat.add_le_add
    ((complexity_comp_le fstBits F).trans <|
      (Nat.add_le_add_right (complexity_wiring (Fin.castAdd r)).le _).trans_eq (zero_add _))
    (complexity_wiring (Fin.natAdd p₁)).le).trans_eq (add_zero _)

/-- Applying `F` to the trailing `r₁` bits while wiring through `p` bits costs `≤ complexity F`. -/
theorem complexity_append_snd_le {p r₁ r₂ : ℕ} (F : BitString r₁ → BitString r₂) :
    complexity interpretation
      (fun z : BitString (p + r₁) => Fin.append (fstBits z) (F (sndBits z))) ≤
      complexity interpretation F :=
  (complexity_append_le _ _).trans <| (Nat.add_le_add (complexity_wiring (Fin.castAdd r₁)).le
    ((complexity_comp_le sndBits F).trans <| (Nat.add_le_add_right
      (complexity_wiring (Fin.natAdd p)).le _).trans_eq (zero_add _))).trans_eq (zero_add _)

end CircuitCompilation

/-! ### 2. Binary extension field `GF2Field` and polynomial-tuple bit encoding -/

section BinaryFieldEncoding

/-- Explicit binary extension field `F_{2^r} = (ZMod 2)[X] / (polyOfBits (tail ++ [true]))`. -/
abbrev GF2Field (tail : List Bool) : Type :=
  AdjoinRoot (polyOfBits (tail ++ [true]))

/-- Extract the lower `wq` coordinate bits (mod `2`) from `a : List ℕ`. -/
@[expose] def gf2BitsOfElem (wq : ℕ) (a : List ℕ) : List Bool :=
  (List.range wq).map fun i => decide (a.getD i 0 % 2 = 1)

/-- `gf2BitsOfElem wq a` has length `wq`. -/
@[simp, scoped grind =]
theorem length_gf2BitsOfElem (wq : ℕ) (a : List ℕ) : (gf2BitsOfElem wq a).length = wq :=
  List.length_map _ |>.trans (List.length_range)

/-- Convert a bit word into a `{0, 1}` coordinate list for `gf2Ops`. -/
@[expose] def gf2ElemOfBits (bs : List Bool) : List ℕ := bs.map Bool.toNat

/-- `gf2ElemOfBits bs` preserves length. -/
@[simp, scoped grind =]
theorem length_gf2ElemOfBits (bs : List Bool) : (gf2ElemOfBits bs).length = bs.length :=
  List.length_map _

/-- Additive equivalence `GF2Field tail ≃+ BitString tail.length` via `modulusBasis`. -/
@[expose] noncomputable def gf2BitEquiv (tail : List Bool) :
    GF2Field tail ≃+ BitString tail.length :=
  BinaryField.basisEquivBits (BinaryField.modulusBasis tail)

/-- `gf2ToField tail a` equals power-basis decoding of `gf2BitsOfElem tail.length a`. -/
theorem gf2ToField_eq_fieldOfBits (tail : List Bool) (a : List ℕ) :
    gf2ToField tail a =
      BinaryField.fieldOfBits (BinaryField.modulusBasis tail) (gf2BitsOfElem tail.length a) := by
  rw [gf2ToField, BinaryField.fieldOfBits, BinaryField.ofBits, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BinaryField.modulusBasis_apply, Algebra.smul_def,
    List.getD_eq_getElem (l := gf2BitsOfElem tail.length a) _
      ((length_gf2BitsOfElem tail.length a).symm ▸ i.isLt)]
  simp only [gf2BitsOfElem, List.getElem_map, List.getElem_range]
  rw [show ((a.getD i.val 0 : ℕ) : GF2Field tail) =
      algebraMap (ZMod 2) (GF2Field tail) (a.getD i.val 0 : ZMod 2) from (map_natCast _ _).symm,
    ← ZMod.natCast_mod (a.getD i.val 0) 2]
  rcases Nat.mod_two_eq_zero_or_one (a.getD i.val 0) with h | h <;> rw [h] <;> rfl

/-- `gf2BitsOfElem` yields the exact `gf2BitEquiv` coordinate word of `gf2ToField tail a`. -/
@[simp, scoped grind =]
theorem gf2BitsOfElem_eq_ofFn_gf2BitEquiv (tail : List Bool) (a : List ℕ) :
    gf2BitsOfElem tail.length a = List.ofFn (gf2BitEquiv tail (gf2ToField tail a)) := by
  rw [gf2ToField_eq_fieldOfBits]
  exact (BinaryField.fieldBits_fieldOfBits_of_length (BinaryField.modulusBasis tail)
    (length_gf2BitsOfElem tail.length a)).symm

/-- `gf2ToField ∘ gf2ElemOfBits ∘ List.ofFn` inverts `gf2BitEquiv`. -/
@[simp, scoped grind =]
theorem gf2ToField_gf2ElemOfBits_ofFn (tail : List Bool) (v : BitString tail.length) :
    gf2ToField tail (gf2ElemOfBits (List.ofFn v)) = (gf2BitEquiv tail).symm v := by
  rw [gf2ToField_eq_fieldOfBits]
  have hbits : gf2BitsOfElem tail.length (gf2ElemOfBits (List.ofFn v)) = List.ofFn v :=
    List.ext_getElem (by simp) fun i hi _ => by
      simp only [length_gf2BitsOfElem] at hi
      simp only [gf2BitsOfElem, gf2ElemOfBits, List.getElem_map, List.getElem_range,
        List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_ofFn]
      cases v ⟨i, hi⟩ <;> rfl
  rw [hbits]
  exact BinaryField.fieldOfBits_ofFn_eq_basisEquivBits_symm (BinaryField.modulusBasis tail) v

/-- Every `wq ≥ 1` admits a monic irreducible binary modulus tail of length `wq`. -/
theorem exists_binaryModulusTail {wq : ℕ} (hwq : 1 ≤ wq) :
    ∃ tail : List Bool, tail.length = wq ∧ Irreducible (polyOfBits (tail ++ [true])) := by
  obtain ⟨tail, hmod, hlen⟩ := BinaryField.exists_modulusBits_eq (by omega : wq ≠ 0)
  exact ⟨tail, hlen, hmod ▸ (BinaryField.polyOfBits_modulusBits (by omega : wq ≠ 0)).symm ▸
    Cslib.irreducible_leastIrreducible wq⟩

/-- Any `T.Kq` of order `2 ^ tail.length` is ring-isomorphic to `GF2Field tail`. -/
theorem exists_ringEquiv_gf2Field {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
    (T : SubfieldTower E h c d) {tail : List Bool}
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (hcard : h ^ c = 2 ^ tail.length) :
    Nonempty (T.Kq ≃+* GF2Field tail) := by
  let _ : Fintype T.Kq := Fintype.ofFinite T.Kq
  have : Finite (GF2Field tail) := Nat.finite_of_card_ne_zero
    (BinaryField.natCard_adjoinRoot_append_true tail ▸ Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  let _ : Fintype (GF2Field tail) := Fintype.ofFinite (GF2Field tail)
  exact ⟨FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, T.card_Kq,
      BinaryField.natCard_adjoinRoot_append_true, hcard])⟩

/-- Coordinatewise bitstring encoding of `Fin d → K` from `encKq : K ≃ BitString wq`. -/
@[expose] def coordEnc {K : Type*} {d wq : ℕ} (encKq : K ≃ BitString wq) :
    (Fin d → K) ≃ BitString (d * wq) :=
  (Equiv.piCongrRight fun _ => encKq).trans blocksEquiv.symm

/-- Block `j` of `coordEnc encKq v` is `encKq (v j)`. -/
@[simp, scoped grind =]
theorem block_coordEnc {K : Type*} {d wq : ℕ} (encKq : K ≃ BitString wq) (v : Fin d → K)
    (j : Fin d) : block (coordEnc encKq v) j = encKq (v j) := by simp [coordEnc]

/-- Decoding `coordEnc encKq` reads coordinate `j` from block `j`. -/
@[simp, scoped grind =]
theorem coordEnc_symm_apply {K : Type*} {d wq : ℕ} (encKq : K ≃ BitString wq)
    (u : BitString (d * wq)) (j : Fin d) : (coordEnc encKq).symm u j = encKq.symm (block u j) := by
  simp [coordEnc]

/-- Fixed-width `D * tail.length`-bit encoding of a univariate polynomial over `K` via `eKq`. -/
@[expose] noncomputable def polyBits {K : Type*} [Semiring K] {tail : List Bool}
    (eKq : K ≃+* GF2Field tail) (D : ℕ) (P : K[X]) : BitString (D * tail.length) :=
  blocksEquiv.symm fun t : Fin D => gf2BitEquiv tail (eKq (P.coeff t.val))

/-- Block `t` of `polyBits eKq D P` holds `gf2BitEquiv tail (eKq (P.coeff t))`. -/
@[simp, scoped grind =]
theorem block_polyBits {K : Type*} [Semiring K] {tail : List Bool} (eKq : K ≃+* GF2Field tail)
    (D : ℕ) (P : K[X]) (t : Fin D) :
    block (polyBits eKq D P) t = gf2BitEquiv tail (eKq (P.coeff t.val)) := by simp [polyBits]

/-- Fixed-width `d * (D * tail.length)`-bit encoding of a `d`-tuple of univariate polynomials. -/
@[expose] noncomputable def polyTupleBits {K : Type*} [Semiring K] {d : ℕ} {tail : List Bool}
    (eKq : K ≃+* GF2Field tail) (D : ℕ) (P : Fin d → K[X]) : BitString (d * (D * tail.length)) :=
  blocksEquiv.symm fun j : Fin d => polyBits eKq D (P j)

/-- Block `j` of `polyTupleBits eKq D P` is `polyBits eKq D (P j)`. -/
@[simp, scoped grind =]
theorem block_polyTupleBits {K : Type*} [Semiring K] {d : ℕ} {tail : List Bool}
    (eKq : K ≃+* GF2Field tail) (D : ℕ) (P : Fin d → K[X]) (j : Fin d) :
    block (polyTupleBits eKq D P) j = polyBits eKq D (P j) := by simp [polyTupleBits]

/-- Unpack `D` fixed-width `wq`-bit coefficients into a `gf2Ops` coefficient list. -/
@[expose] def unpackPolyCoeffs (D wq : ℕ) (bs : List Bool) : List (List ℕ) :=
  (List.range D).map fun t => gf2ElemOfBits (BitString.listBlock wq bs t)

/-- `unpackPolyCoeffs D wq bs` has length `D`. -/
@[simp, scoped grind =]
theorem length_unpackPolyCoeffs (D wq : ℕ) (bs : List Bool) :
    (unpackPolyCoeffs D wq bs).length = D := by simp [unpackPolyCoeffs]

/-- Pack the first `D` coefficients of a `gf2Ops` list into a `D * wq`-bit word. -/
@[expose] def packPolyCoeffs (D wq : ℕ) (cs : List (List ℕ)) : List Bool :=
  ((List.range D).map fun t => gf2BitsOfElem wq (cs.getD t [])).flatten

/-- `packPolyCoeffs D wq cs` has length `D * wq`. -/
@[simp, scoped grind =]
theorem length_packPolyCoeffs (D wq : ℕ) (cs : List (List ℕ)) :
    (packPolyCoeffs D wq cs).length = D * wq := by
  simp only [packPolyCoeffs, List.length_flatten, List.map_map, Function.comp_def,
    length_gf2BitsOfElem, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

/-- Unpacking `polyBits eKq D P` recovers `P.map eKq.toRingHom` when `P.degree < D`. -/
theorem ofCoeffList_unpackPolyCoeffs_polyBits {K : Type*} [Semiring K] {tail : List Bool}
    (eKq : K ≃+* GF2Field tail) {D : ℕ} {P : K[X]} (hdeg : P.degree < (D : ℕ)) :
    ofCoeffList ((unpackPolyCoeffs D tail.length (List.ofFn (polyBits eKq D P))).map
      (gf2ToField tail)) = P.map eKq.toRingHom := by
  ext t
  rw [Polynomial.coeff_ofCoeffList, Polynomial.coeff_map]
  by_cases ht : t < D
  · rw [List.getD_eq_getElem _ _ (by simp [ht])]
    simp only [unpackPolyCoeffs, List.getElem_map, List.getElem_range]
    rw [show t = (⟨t, ht⟩ : Fin D).val from rfl, BitString.listBlock_ofFn, block_polyBits,
      gf2ToField_gf2ElemOfBits_ofFn, AddEquiv.symm_apply_apply]
    rfl
  · rw [List.getD_eq_default _ _ (by simp [Nat.le_of_not_lt ht]),
      Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_of_not_lt ht)), map_zero]

/-- Evaluating a `gf2Ops` coefficient list `cs` at the bit encoding of `z : GF2Field tail` computes
polynomial evaluation at `z`. -/
theorem gf2ToField_peval_elem {tail : List Bool} (cs : List (List ℕ)) (z : GF2Field tail) :
    gf2ToField tail ((gf2Ops tail).peval cs (gf2ElemOfBits (List.ofFn (gf2BitEquiv tail z)))) =
      (ofCoeffList (cs.map (gf2ToField tail))).eval z := by
  rw [(gf2Ops_ringLawful tail).toRing_peval, gf2ToField_gf2ElemOfBits_ofFn,
    AddEquiv.symm_apply_apply]

/-- Evaluating unpacked `polyBits eKq D P` via `(gf2Ops tail).peval` at the encoded image of `b`
computes `eKq (P.eval b)` whenever `P.degree < D`. -/
theorem gf2ToField_peval_unpackPolyCoeffs_polyBits {K : Type*} [CommSemiring K] {tail : List Bool}
    (eKq : K ≃+* GF2Field tail) {D : ℕ} {P : K[X]} (hdeg : P.degree < (D : ℕ)) (b : K) :
    gf2ToField tail ((gf2Ops tail).peval
      (unpackPolyCoeffs D tail.length (List.ofFn (polyBits eKq D P)))
      (gf2ElemOfBits (List.ofFn (gf2BitEquiv tail (eKq b))))) = eKq (P.eval b) := by
  rw [gf2ToField_peval_elem, ofCoeffList_unpackPolyCoeffs_polyBits eKq hdeg,
    show eKq b = eKq.toRingHom b from rfl, Polynomial.eval_map_apply]
  rfl

/-- Packing a coefficient list for `P.map eKq.toRingHom` gives `List.ofFn (polyBits eKq D P)`. -/
theorem packPolyCoeffs_eq_ofFn_polyBits {K : Type*} [Semiring K] {tail : List Bool}
    (eKq : K ≃+* GF2Field tail) (D : ℕ) (P : K[X]) {cs : List (List ℕ)}
    (hcs : ofCoeffList (cs.map (gf2ToField tail)) = P.map eKq.toRingHom) :
    packPolyCoeffs D tail.length cs = List.ofFn (polyBits eKq D P) := by
  rw [packPolyCoeffs, polyBits, BitString.ofFn_blocksEquiv_symm]
  refine congrArg List.flatten <| List.ext_getElem (by simp) fun t ht _ => ?_
  simp only [List.length_map, List.length_range] at ht
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    gf2BitsOfElem_eq_ofFn_gf2BitEquiv]
  congr 2
  have hc := congrArg (fun Q : (GF2Field tail)[X] => Q.coeff t) hcs
  rw [Polynomial.coeff_ofCoeffList, Polynomial.coeff_map] at hc
  have hget : (cs.map (gf2ToField tail)).getD t 0 = gf2ToField tail (cs.getD t []) := by
    by_cases hlt : t < cs.length
    · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getD_eq_getElem _ _ hlt]
    · rw [List.getD_eq_default _ _ (by simp [Nat.le_of_not_lt hlt]),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
      simp [gf2ToField]
  rw [← hget, hc]
  rfl

end BinaryFieldEncoding

/-! ### 3. Executable deterministic polytime Stage A and Stage C -/

section ExecutableStep

/-- Hardwired advice for one Stage A / Stage C list-recovery substep over `GF2Field modulusTail`. -/
structure StepAdvice where
  /-- Irreducible binary modulus tail (length `wq`). -/ modulusTail : List Bool
  /-- Window width `m - 1`. -/ mSub1 : ℕ
  /-- Extension degree `d`. -/ dVal : ℕ
  /-- Strict polynomial degree bound `D`. -/ DVal : ℕ
  /-- Predictor list size `L`. -/ LVal : ℕ
  /-- Maximum allowed error count `e = q - A`. -/ eVal : ℕ
  /-- Enumeration of all `q` field points in `gf2Ops` form. -/ allPts : List (List ℕ)
  /-- Disambiguation intersection points in `gf2Ops` form. -/ interPts : List (List ℕ)
  /-- `(gf2BitEquiv, encKq)` lookup table across `T.Kq`. -/ encTable : List (List Bool × List Bool)

/-- Framed encoding of `StepAdvice` (unary/direct bit size for all fields except binary `eVal`). -/
enc_structure encStepAdvice : StepAdvice where
  modulusTail : encBits,
  mSub1 : encUnary,
  dVal : encUnary,
  DVal : encUnary,
  LVal : encUnary,
  eVal : encNat,
  allPts : (encList encGF2Elem),
  interPts : (encList encGF2Elem),
  encTable : (encList (encProd encBits encBits))

/-- Translate a `gf2BitEquiv` word to an `encKq` word via `encTable`. -/
@[expose] def lookupEnc (tbl : List (List Bool × List Bool)) (wq : ℕ) (bs : List Bool) :
    List Bool :=
  ((tbl.find? fun p => decide (p.1 = bs)).map Prod.snd).getD (List.replicate wq false)

/-- Translate an `encKq` word back to a `gf2BitEquiv` word via `encTable`. -/
@[expose] def lookupDec (tbl : List (List Bool × List Bool)) (wq : ℕ) (bs : List Bool) :
    List Bool :=
  ((tbl.find? fun p => decide (p.2 = bs)).map Prod.fst).getD (List.replicate wq false)

/-- **Stage A (`evalPrefixWord`)**: evaluate `m - 1` polynomial tuples at `a.allPts` via
`(gf2Ops a.modulusTail).peval` and emit the `q` concatenated predictor queries. -/
@[expose] def evalPrefixWord (a : StepAdvice) (xBits : List Bool) : List Bool :=
  let wq := a.modulusTail.length
  let tupleW := a.dVal * (a.DVal * wq)
  let ops := gf2Ops a.modulusTail
  (a.allPts.map fun pt =>
    ((List.range a.mSub1).map fun s =>
      let tupBits := BitString.listBlock tupleW xBits s
      ((List.range a.dVal).map fun j =>
        let polyCs := unpackPolyCoeffs a.DVal wq (BitString.listBlock (a.DVal * wq) tupBits j)
        lookupEnc a.encTable wq (gf2BitsOfElem wq (ops.peval polyCs pt))).flatten).flatten).flatten

/-- Build the `q` Reed-Solomon list-recovery coordinate observations for coordinate `j < d`. -/
@[expose] def recoverCoordPts (a : StepAdvice) (predBits : List Bool) (j : ℕ) :
    List (RecoveryPoint (List ℕ)) :=
  let wq := a.modulusTail.length
  a.allPts.zipIdx.map fun p =>
    let blk := BitString.listBlock (a.LVal * (a.dVal * wq)) predBits p.2
    let syms := (List.range a.LVal).map fun ℓ =>
      let vecBlk := BitString.listBlock (a.dVal * wq) blk ℓ
      gf2ElemOfBits (lookupDec a.encTable wq (BitString.listBlock wq vecBlk j))
    ⟨p.1, syms⟩

/-- **Stage C (`recoverTupleWord`)**: run `Cslib.FieldOps.rsListRecoverGF2` per coordinate `j < d`,
select the candidate matching the reference tuple on `a.interPts`, and emit the recovered tuple. -/
@[expose] def recoverTupleWord (a : StepAdvice) (inBits : List Bool) : List Bool :=
  let wq := a.modulusTail.length
  let predLen := a.allPts.length * (a.LVal * (a.dVal * wq))
  let predBits := inBits.take predLen
  let refBits := inBits.drop predLen
  let ops := gf2Ops a.modulusTail
  ((List.range a.dVal).map fun j =>
    let cands := rsListRecoverGF2 a.modulusTail a.DVal a.eVal (recoverCoordPts a predBits j)
    let refCs := unpackPolyCoeffs a.DVal wq (BitString.listBlock (a.DVal * wq) refBits j)
    let chosen := (cands.find? fun cs =>
      a.interPts.all fun z =>
        decide (ops.norm (ops.peval cs z) = ops.norm (ops.peval refCs z))).getD []
    packPolyCoeffs a.DVal wq chosen).flatten

@[local fun_prop]
private theorem computableInPolyTime_gf2BitsOfElem {γ : Type} {encIn : γ ↪ List Bool}
    {wq : γ → ℕ} {a : γ → List ℕ} (hwq : ComputableInPolyTime wq encIn encUnary)
    (ha : ComputableInPolyTime a encIn encGF2Elem) :
    ComputableInPolyTime (fun x => gf2BitsOfElem (wq x) (a x)) encIn encBits := by
  have hbit : ComputableInPolyTime (fun p : γ × ℕ => decide (((a p.1).getD p.2 0) % 2 = 1))
      (encProd encIn encUnary) encBool := by
    have _ : ComputableInPolyTime (fun p : γ × ℕ => (a p.1).getD p.2 0)
        (encProd encIn encUnary) encNat := by polytime
    polytime
  exact ((bits_encList_polyTime encBool).2.comp (listTabulate hwq hbit)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_gf2ElemOfBits {γ : Type} {encIn : γ ↪ List Bool}
    {bs : γ → List Bool} (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => gf2ElemOfBits (bs x)) encIn encGF2Elem :=
  (map (of_finite Bool.toNat (encIn := encBool) (encOut := encNat))).comp
    ((bits_encList_polyTime encBool).1.comp hbs)

@[local fun_prop]
private theorem computableInPolyTime_unpackPolyCoeffs {γ : Type} {encIn : γ ↪ List Bool}
    {D wq : γ → ℕ} {bs : γ → List Bool} (hD : ComputableInPolyTime D encIn encUnary)
    (hwq : ComputableInPolyTime wq encIn encUnary) (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => unpackPolyCoeffs (D x) (wq x) (bs x))
      encIn (encList encGF2Elem) := listTabulate hD (by polytime [BitString.listBlock])

@[local fun_prop]
private theorem computableInPolyTime_packPolyCoeffs {γ : Type} {encIn : γ ↪ List Bool}
    {D wq : γ → ℕ} {cs : γ → List (List ℕ)} (hD : ComputableInPolyTime D encIn encUnary)
    (hwq : ComputableInPolyTime wq encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn (encList encGF2Elem)) :
    ComputableInPolyTime (fun x => packPolyCoeffs (D x) (wq x) (cs x)) encIn encBits :=
  bitsFlatten (listTabulate hD (by polytime))

@[local fun_prop]
private theorem computableInPolyTime_lookupEnc {γ : Type} {encIn : γ ↪ List Bool}
    {tbl : γ → List (List Bool × List Bool)} {wq : γ → ℕ} {bs : γ → List Bool}
    (htbl : ComputableInPolyTime tbl encIn (encList (encProd encBits encBits)))
    (hwq : ComputableInPolyTime wq encIn encUnary) (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => lookupEnc (tbl x) (wq x) (bs x)) encIn encBits :=
  optionGetDWithInput (by polytime : ComputableInPolyTime
      (fun x => ((tbl x).find? fun p => decide (p.1 = bs x)).map Prod.snd)
      encIn (encOption encBits))
    ((bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.replicate hwq (const false)))

@[local fun_prop]
private theorem computableInPolyTime_lookupDec {γ : Type} {encIn : γ ↪ List Bool}
    {tbl : γ → List (List Bool × List Bool)} {wq : γ → ℕ} {bs : γ → List Bool}
    (htbl : ComputableInPolyTime tbl encIn (encList (encProd encBits encBits)))
    (hwq : ComputableInPolyTime wq encIn encUnary) (hbs : ComputableInPolyTime bs encIn encBits) :
    ComputableInPolyTime (fun x => lookupDec (tbl x) (wq x) (bs x)) encIn encBits :=
  optionGetDWithInput (by polytime : ComputableInPolyTime
      (fun x => ((tbl x).find? fun p => decide (p.2 = bs x)).map Prod.fst)
      encIn (encOption encBits))
    ((bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.replicate hwq (const false)))

/-- **Stage A deterministic polynomial-time certificate** for `evalPrefixWord`. -/
theorem evalPrefixWord_polyTime :
    ComputableInPolyTime (fun p : StepAdvice × List Bool => evalPrefixWord p.1 p.2)
      (encProd encStepAdvice encBits) encBits := by
  unfold evalPrefixWord
  refine bitsFlatten (mapWithInput (by polytime) <|
    bitsFlatten (listTabulate (by polytime) <|
      bitsFlatten (listTabulate (by polytime) ?_)))
  have _ := gf2Ops_isPolyTime.peval (encIn := encProd
    (encProd (encProd (encProd encStepAdvice encBits) encGF2Elem) encUnary) encUnary)
    (s := fun r => r.1.1.1.1.modulusTail)
    (P := fun r => unpackPolyCoeffs r.1.1.1.1.DVal r.1.1.1.1.modulusTail.length
      (BitString.listBlock (r.1.1.1.1.DVal * r.1.1.1.1.modulusTail.length)
        (BitString.listBlock (r.1.1.1.1.dVal * (r.1.1.1.1.DVal * r.1.1.1.1.modulusTail.length))
          r.1.1.1.2 r.1.2) r.2)) (z := fun r => r.1.1.2)
    (by polytime) (by polytime [BitString.listBlock]) (by polytime)
  polytime

@[local fun_prop]
private theorem recoverCoordPts_polyTime :
    ComputableInPolyTime (fun q : (StepAdvice × List Bool) × ℕ => recoverCoordPts q.1.1
        (q.1.2.take (q.1.1.allPts.length * (q.1.1.LVal * (q.1.1.dVal * q.1.1.modulusTail.length))))
        q.2) (encProd (encProd encStepAdvice encBits) encUnary) encGF2RecoveryPoints := by
  unfold recoverCoordPts
  exact mapWithInput (by polytime) <|
    ((by polytime : ComputableInPolyTime
      (fun r : ((StepAdvice × List Bool) × ℕ) × (List ℕ × ℕ) => r.2.1) _ encGF2Elem).prod
      (listTabulate (by polytime) (by polytime [BitString.listBlock]))).of_enc_eq fun _ => rfl

/-- **Stage C deterministic polynomial-time certificate** for `recoverTupleWord`. -/
theorem recoverTupleWord_polyTime :
    ComputableInPolyTime (fun p : StepAdvice × List Bool => recoverTupleWord p.1 p.2)
      (encProd encStepAdvice encBits) encBits := by
  unfold recoverTupleWord
  refine bitsFlatten (listTabulate (by polytime) ?_)
  let encQ := encProd (encProd encStepAdvice encBits) encUnary
  have hin : ComputableInPolyTime (fun q : (StepAdvice × List Bool) × ℕ =>
      (⟨q.1.1.modulusTail, q.1.1.DVal, q.1.1.eVal,
        recoverCoordPts q.1.1 (q.1.2.take (q.1.1.allPts.length *
          (q.1.1.LVal * (q.1.1.dVal * q.1.1.modulusTail.length)))) q.2⟩ :
        RSListRecoveryGF2Input)) encQ encRSListRecoveryGF2Input :=
    ((by polytime : ComputableInPolyTime (fun q : (StepAdvice × List Bool) × ℕ =>
        q.1.1.modulusTail) encQ encBits).prod
      ((by polytime : ComputableInPolyTime (fun q : (StepAdvice × List Bool) × ℕ =>
          q.1.1.DVal) encQ encUnary).prod
        ((by polytime : ComputableInPolyTime (fun q : (StepAdvice × List Bool) × ℕ =>
            q.1.1.eVal) encQ encNat).prod recoverCoordPts_polyTime))).of_enc_eq fun _ => rfl
  let test (q : (StepAdvice × List Bool) × ℕ) (cs : List (List ℕ)) : Bool :=
    q.1.1.interPts.all fun z => decide (
      (gf2Ops q.1.1.modulusTail).norm ((gf2Ops q.1.1.modulusTail).peval cs z) =
      (gf2Ops q.1.1.modulusTail).norm ((gf2Ops q.1.1.modulusTail).peval
        (unpackPolyCoeffs q.1.1.DVal q.1.1.modulusTail.length
          (BitString.listBlock (q.1.1.DVal * q.1.1.modulusTail.length)
            (q.1.2.drop (q.1.1.allPts.length *
              (q.1.1.LVal * (q.1.1.dVal * q.1.1.modulusTail.length)))) q.2)) z))
  have hpred : ComputableInPolyTime (fun r => test r.1 r.2) (encProd encQ (encList encGF2Elem))
      encBool :=
    allWithInput (by polytime) (decide_eq'
      (gf2Ops_isPolyTime.norm (by polytime)
        (gf2Ops_isPolyTime.peval (by polytime) (by polytime) (by polytime)))
      (gf2Ops_isPolyTime.norm (by polytime)
        (gf2Ops_isPolyTime.peval (by polytime) (by polytime [BitString.listBlock]) (by polytime))))
  have _ := optionGetDWithInput (findWithInput (rsListRecoverGF2_polyTime.comp hin) hpred)
    (const [])
  polytime

end ExecutableStep

/-! ### 4. Advice instantiation, exact recovery, and Umans Lemma 17 -/

section InterleavedStepTheorem

variable {E : Type*} [Field E] [Fintype E] {h c d : ℕ}

/-- Canonical `StepAdvice` built from `eKq`, `encKq`, `ptsEnum`, and `r'` points `inter`. -/
@[expose] noncomputable def mkStepAdvice (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
    (m L e r' : ℕ) (ptsEnum : Fin (h ^ c) ≃ T.Kq) (inter : Fin r' → T.Kq) : StepAdvice :=
  let toElem (b : T.Kq) : List ℕ := gf2ElemOfBits (List.ofFn (gf2BitEquiv tail (eKq b)))
  { modulusTail := tail, mSub1 := m - 1, dVal := d, DVal := (d + 1) * r' * d * h,
    LVal := L, eVal := e,
    allPts := (List.finRange (h ^ c)).map fun idx => toElem (ptsEnum idx),
    interPts := (List.finRange r').map fun u => toElem (inter u),
    encTable := (List.finRange (h ^ c)).map fun idx =>
      (List.ofFn (gf2BitEquiv tail (eKq (ptsEnum idx))), List.ofFn (encKq (ptsEnum idx))) }

private theorem find?_map_finRange_eq {n : ℕ} {α β γ δ : Type*} [DecidableEq β]
    (e : Fin n ≃ α) (f : α → δ) (key : δ → β) (val : δ → γ)
    (hkey : Function.Injective (key ∘ f)) (d : γ) (x : α) :
    ((((List.finRange n).map fun i => f (e i)).find?
      fun p => decide (key p = key (f x))).map val).getD d = val (f x) := by
  cases hf : ((List.finRange n).map fun i => f (e i)).find?
      (fun p => decide (key p = key (f x))) with
  | none =>
    exact absurd (List.find?_eq_none.mp hf (f x)
      (List.mem_map.mpr ⟨e.symm x, List.mem_finRange _, by simp⟩)) (by simp)
  | some p =>
    obtain ⟨idx, -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    simp [hkey (by simpa using List.find?_some hf)]

private theorem length_encStepAdvice_mkStepAdvice_le (T : SubfieldTower E h c d)
    {tail : List Bool} (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
    (hcard : h ^ c = 2 ^ tail.length) (m L e r' : ℕ) (he : e ≤ h ^ c)
    (ptsEnum : Fin (h ^ c) ≃ T.Kq) (inter : Fin r' → T.Kq) :
    (encStepAdvice (mkStepAdvice T eKq encKq m L e r' ptsEnum inter)).length ≤
      2000 * (m + h ^ c + d + (d + 1) * r' * d * h + L + r' + 1) ^ 2 := by
  set a := mkStepAdvice T eKq encKq m L e r' ptsEnum inter
  set M := m + h ^ c + d + (d + 1) * r' * d * h + L + r' + 1
  have hwq_le : tail.length ≤ h ^ c := hcard ▸ Nat.lt_two_pow_self.le
  have hlist {k : ℕ} (f : Fin k → T.Kq) (hk : k ≤ M) : (encList encGF2Elem ((List.finRange k).map
      fun u => gf2ElemOfBits (List.ofFn (gf2BitEquiv tail (eKq (f u)))))).length ≤ 11 * M ^ 2 :=
    (length_encList_le encGF2Elem _ (b := 5 * tail.length) fun _ hm => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm
      exact (length_encList_le encNat _ (b := 2) fun _ hc => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
        cases b <;> decide).trans (by simp [gf2ElemOfBits, Nat.mul_comm])).trans <|
      (Nat.mul_le_mul (by simpa using hk) (by omega : 2 * (5 * tail.length) + 1 ≤ 11 * M)).trans_eq
        (by ring)
  have _ : (encList encGF2Elem a.allPts).length ≤ 11 * M ^ 2 := hlist ptsEnum (by omega)
  have _ : (encList encGF2Elem a.interPts).length ≤ 11 * M ^ 2 := hlist inter (by omega)
  have _ : (encList (encProd encBits encBits) a.encTable).length ≤ 9 * M ^ 2 :=
    (length_encList_le (encProd encBits encBits) _ (b := 3 * tail.length + 1) fun _ hm => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hm
      enc_len [List.length_ofFn]).trans <| (Nat.mul_le_mul
      (by simpa [a, mkStepAdvice] using (by omega : h ^ c ≤ M))
      (by omega : 2 * (3 * tail.length + 1) + 1 ≤ 9 * M)).trans_eq (by ring)
  have _ : (encNat e).length ≤ h ^ c + 1 := (encNat_apply e ▸ Nat.size_eq_bits_len e ▸
    Nat.size_le.mpr (lt_of_le_of_lt he Nat.lt_two_pow_self)).trans (Nat.le_succ _)
  have _ : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
  have hsc : a.modulusTail = tail ∧ a.mSub1 = m - 1 ∧ a.dVal = d ∧
      a.DVal = (d + 1) * r' * d * h ∧ a.LVal = L ∧ a.eVal = e := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  enc_len [encStepAdvice_apply, encStepAdviceFields, hsc.1, hsc.2.1, hsc.2.2.1, hsc.2.2.2.1,
    hsc.2.2.2.2.1, hsc.2.2.2.2.2]

/-- Fixed-width encoding of `m - 1` consecutive shifted tuples `V_{i+1, ℓ} .. V_{i+m-1, ℓ}`. -/
@[expose] noncomputable def windowTupleBits (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) {n m r' : ℕ} (x : Fin n → Bool)
    (C : Fin ((d + 1) * r') → E) (i : ℕ) (ℓ : Fin d) :
    BitString ((m - 1) * (d * ((d + 1) * r' * d * h * tail.length))) :=
  blocksEquiv.symm fun s : Fin (m - 1) =>
    polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C (i + s.val + 1) ℓ)

/-- Block `s` of `windowTupleBits` encodes `shiftCurvePoly T x C (i + s + 1) ℓ`. -/
@[simp, scoped grind =]
theorem block_windowTupleBits (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) {n m r' : ℕ} (x : Fin n → Bool)
    (C : Fin ((d + 1) * r') → E) (i : ℕ) (ℓ : Fin d) (s : Fin (m - 1)) :
    block (windowTupleBits T eKq (m := m) x C i ℓ) s =
      polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C (i + s.val + 1) ℓ) := by
  simp [windowTupleBits]

/-- **Stage A correctness**: `evalPrefixWord` emits the exact `q` predictor prefixes on `C`. -/
theorem evalPrefixWord_spec (T : SubfieldTower E h c d) {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
    {n m L e r' : ℕ} (x : Fin n → Bool) (hm : 1 ≤ m) (hr' : 1 ≤ r')
    (C : Fin ((d + 1) * r') → E) (i : ℕ) (ℓ : Fin d)
    (ptsEnum : Fin (h ^ c) ≃ T.Kq) (inter : Fin r' → T.Kq) :
    evalPrefixWord (mkStepAdvice T eKq encKq m L e r' ptsEnum inter)
        (List.ofFn (windowTupleBits T eKq (m := m) x C i ℓ)) =
      List.ofFn (blocksEquiv.symm fun idx : Fin (h ^ c) =>
        qaryPrefix (umansQaryPRGBits T (coordEnc encKq) x m)
          ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C (ptsEnum idx)))) := by
  set D := (d + 1) * r' * d * h
  rw [BitString.ofFn_blocksEquiv_symm, evalPrefixWord]
  dsimp only [mkStepAdvice]
  rw [List.map_map]
  refine congrArg List.flatten <| List.ext_getElem (by simp) fun idx hidx _ => ?_
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
    List.getElem_ofFn, Function.comp_apply] at hidx ⊢
  rw [← blocksEquiv_symm_block (qaryPrefix _ _ _), BitString.ofFn_blocksEquiv_symm]
  refine congrArg List.flatten <| List.ext_getElem (by simp) fun s hs _ => ?_
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, block_qaryPrefix, umansQaryPRGBits_apply] at hs ⊢
  rw [← blocksEquiv_symm_block (coordEnc encKq _), BitString.ofFn_blocksEquiv_symm]
  refine congrArg List.flatten <| List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, block_coordEnc] at hj ⊢
  let idxF : Fin (h ^ c) := ⟨idx, hidx⟩
  let sF : Fin (m - 1) := ⟨s, hs⟩
  let jF : Fin d := ⟨j, hj⟩
  change lookupEnc (mkStepAdvice T eKq encKq m L e r' ptsEnum inter).encTable tail.length
      (gf2BitsOfElem tail.length ((gf2Ops tail).peval (unpackPolyCoeffs D tail.length
        (BitString.listBlock (D * tail.length) (BitString.listBlock (d * (D * tail.length))
          (List.ofFn (windowTupleBits T eKq (m := m) x C i ℓ)) sF.val) jF.val))
        (gf2ElemOfBits (List.ofFn (gf2BitEquiv tail (eKq (ptsEnum idxF))))))) = _
  rw [BitString.listBlock_ofFn, block_windowTupleBits, BitString.listBlock_ofFn,
    block_polyTupleBits, gf2BitsOfElem_eq_ofFn_gf2BitEquiv,
    gf2ToField_peval_unpackPolyCoeffs_polyBits eKq
      (degree_shiftCurvePoly_lt T (Nat.mul_pos (Nat.succ_pos d) hr') x C _ ℓ jF),
    eval_shiftCurvePoly,
    show T.alpha ^ (i + s + 1) * (T.sigma ^ ℓ.val) (curveEval T C (ptsEnum idxF)) =
      T.alpha ^ (s + 1) * (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C (ptsEnum idxF)))
      by rw [← mul_assoc, ← pow_add, show s + 1 + i = i + s + 1 by omega]]
  simpa only [lookupEnc, mkStepAdvice, sF, idxF, jF, Fin.val_castLT] using
    find?_map_finRange_eq ptsEnum
      (fun b => (List.ofFn (gf2BitEquiv tail (eKq b)), List.ofFn (encKq b)))
      Prod.fst Prod.snd
      (fun _ _ h => eKq.injective ((gf2BitEquiv tail).injective (List.ofFn_injective h))) _ _

private theorem johnson_lt_of_eight_mul_le {q D L : ℕ} {ρ : ℝ} (hq : 0 < q) (hD : 1 ≤ D)
    (hρ : 0 < ρ) (h8 : 8 * (L : ℝ) * (D : ℝ) ≤ ρ ^ 2 * (q : ℝ)) :
    q * (D - 1) * L < (agreeThresh ρ q) ^ 2 := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [← @Nat.cast_lt ℝ]
  push_cast [Nat.cast_sub hD]
  nlinarith [pow_le_pow_left₀ (by positivity) (le_agreeThresh ρ q) 2,
    mul_le_mul_of_nonneg_right h8 hqR.le, sq_pos_of_pos (mul_pos hρ hqR)]

private theorem gf2ToField_pts_point {T : SubfieldTower E h c d} {tail : List Bool}
    {eKq : T.Kq ≃+* GF2Field tail} {encKq : T.Kq ≃ BitString tail.length} {m L e r' j : ℕ}
    {ptsEnum : Fin (h ^ c) ≃ T.Kq} {inter : Fin r' → T.Kq} {predBits : List Bool}
    (k : Fin
      (recoverCoordPts (mkStepAdvice T eKq encKq m L e r' ptsEnum inter) predBits j).length) :
    gf2ToField tail
      ((recoverCoordPts (mkStepAdvice T eKq encKq m L e r' ptsEnum inter) predBits j)[k]).point =
      eKq (ptsEnum ⟨k.val, k.isLt.trans_eq (by simp [recoverCoordPts, mkStepAdvice])⟩) := by
  change gf2ToField tail ((recoverCoordPts _ _ _)[k.val]'k.isLt).point = _
  simp [recoverCoordPts, mkStepAdvice]

private theorem card_disagree_recoverCoordPts_le_iff (T : SubfieldTower E h c d) [Fintype T.Kq]
    [DecidableEq T.Kq] {tail : List Bool}
    (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
    {n m L r' : ℕ} {ρ : ℝ} (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * (d * tail.length)) → BitString (L * (d * tail.length)))
    (hA_le : agreeThresh ρ (h ^ c) ≤ h ^ c) (C : Fin ((d + 1) * r') → E) (i : ℕ) (ℓ j : Fin d)
    (ptsEnum : Fin (h ^ c) ≃ T.Kq) (inter : Fin r' → T.Kq) (P : T.Kq[X]) :
    let a := mkStepAdvice T eKq encKq m L (h ^ c - agreeThresh ρ (h ^ c)) r' ptsEnum inter
    let predBits := List.ofFn (blocksEquiv.symm fun idx : Fin (h ^ c) =>
      g (qaryPrefix (umansQaryPRGBits T (coordEnc encKq) x m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C (ptsEnum idx)))))
    let pts := recoverCoordPts a predBits j.val
    letI := Classical.decEq (GF2Field tail)
    #{k : Fin pts.length | (P.map eKq.toRingHom).eval (gf2ToField tail pts[k].point) ∉
      (pts[k].symbols.map (gf2ToField tail)).toFinset} ≤ h ^ c - agreeThresh ρ (h ^ c) ↔
    agreeThresh ρ (h ^ c) ≤ #{b : T.Kq | P.eval b ∈ coordCandSet T (coordEnc encKq) x hm g
      (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) j} := by
  classical
  intro a predBits pts
  have hpts_len : pts.length = h ^ c := by simp [pts, recoverCoordPts, a, mkStepAdvice]
  let eB : Fin pts.length ≃ T.Kq := (finCongr hpts_len).trans ptsEnum
  let hit (k : Fin pts.length) := (P.map eKq.toRingHom).eval (gf2ToField tail pts[k].point) ∈
    (pts[k].symbols.map (gf2ToField tail)).toFinset
  let ok (b : T.Kq) := P.eval b ∈ coordCandSet T (coordEnc encKq) x hm g
    (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) j
  have hmem (k : Fin pts.length) : hit k ↔ ok (eB k) := by
    dsimp only [hit, ok]
    rw [show gf2ToField tail pts[k].point = eKq.toRingHom (eB k) from gf2ToField_pts_point k,
      Polynomial.eval_map_apply, mem_coordCandSet_iff, List.mem_toFinset, List.mem_map]
    change (∃ s ∈ (pts[k.val]'k.isLt).symbols, gf2ToField tail s = eKq (P.eval (eB k))) ↔ _
    simp only [pts, recoverCoordPts, List.getElem_map, List.getElem_zipIdx, List.mem_map,
      List.mem_range, zero_add, exists_exists_and_eq_and, Fin.exists_iff]
    refine exists_congr fun ℓIdx => exists_prop.symm.trans (exists_congr fun hℓIdx => ?_)
    dsimp only [predBits, lookupDec, a, mkStepAdvice]
    rw [BitString.listBlock_ofFn _ ⟨k.val, k.isLt.trans_eq hpts_len⟩, block_blocksEquiv_symm,
      BitString.listBlock_ofFn _ (⟨ℓIdx, hℓIdx⟩ : Fin L), BitString.listBlock_ofFn,
      ← Equiv.apply_symm_apply encKq (block _ j), ← coordEnc_symm_apply,
      find?_map_finRange_eq ptsEnum (fun b => (List.ofFn (gf2BitEquiv tail (eKq b)),
        List.ofFn (encKq b))) Prod.snd Prod.fst (fun _ _ h => encKq.injective
        (List.ofFn_injective h)), gf2ToField_gf2ElemOfBits_ofFn, AddEquiv.symm_apply_apply]
    exact eKq.injective.eq_iff
  have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) hit
  rw [Finset.card_univ, Fintype.card_fin, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypeEquiv eB hmem), Fintype.card_subtype] at hadd
  change #{k : Fin pts.length | ¬ hit k} ≤ _ ↔ _ ≤ #{b : T.Kq | ok b}
  omega

/-- **Stage C exact list-recovery specification**: recovers `shiftCurvePoly T x C (i + m) ℓ` from
the `q` predictor outputs and a reference polynomial tuple agreeing on `inter`. -/
theorem recoverTupleWord_spec (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
    {tail : List Bool} [Fact (Irreducible (polyOfBits (tail ++ [true])))]
    (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
    {n m L r' : ℕ} {ρ : ℝ} (x : Fin n → Bool) (hm : 1 ≤ m)
    (g : BitString ((m - 1) * (d * tail.length)) → BitString (L * (d * tail.length)))
    (hρ : 0 < ρ) (hr' : 1 ≤ r')
    (h8 : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
    (C : Fin ((d + 1) * r') → E) (i : ℕ) (ℓ : Fin d)
    (ptsEnum : Fin (h ^ c) ≃ T.Kq) (inter : Fin r' → T.Kq)
    (hgood : agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq =>
      lastPredictHit T (coordEnc encKq) x hm g (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b))))
    (huniq : ∀ (j : Fin d) (P : T.Kq[X]), P.degree < ((d + 1) * r' * d * h : ℕ) →
      agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq => P.eval b ∈
        coordCandSet T (coordEnc encKq) x hm g
          (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) j) →
      (∀ u : Fin r', P.eval (inter u) = (shiftCurvePoly T x C (i + m) ℓ j).eval (inter u)) →
      P = shiftCurvePoly T x C (i + m) ℓ j)
    (refTuple : Fin d → T.Kq[X])
    (href_deg : ∀ j : Fin d, (refTuple j).degree < ((d + 1) * r' * d * h : ℕ))
    (href_eq : ∀ (j : Fin d) (u : Fin r'),
      (refTuple j).eval (inter u) = (shiftCurvePoly T x C (i + m) ℓ j).eval (inter u)) :
    let D := (d + 1) * r' * d * h
    let e := h ^ c - agreeThresh ρ (h ^ c)
    let a := mkStepAdvice T eKq encKq m L e r' ptsEnum inter
    let predBits := List.ofFn (blocksEquiv.symm fun idx : Fin (h ^ c) =>
      g (qaryPrefix (umansQaryPRGBits T (coordEnc encKq) x m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C (ptsEnum idx)))))
    recoverTupleWord a (predBits ++ List.ofFn (polyTupleBits eKq D refTuple)) =
      List.ofFn (polyTupleBits eKq D (shiftCurvePoly T x C (i + m) ℓ)) := by
  classical
  intro D e a predBits
  have hD_pos : 1 ≤ D := mul_pos (mul_pos (mul_pos d.succ_pos hr') T.d_pos)
    (zero_lt_one.trans T.one_lt_h)
  have hA_le : agreeThresh ρ (h ^ c) ≤ h ^ c := hgood.trans <|
    (Finset.card_le_univ _).trans_eq (Nat.card_eq_fintype_card.symm.trans T.card_Kq)
  dsimp only [recoverTupleWord]
  rw [List.take_left' (by simp [predBits, a, mkStepAdvice]),
    List.drop_left' (by simp [predBits, a, mkStepAdvice])]
  conv_rhs => rw [polyTupleBits, BitString.ofFn_blocksEquiv_symm]
  refine congrArg List.flatten <| List.ext_getElem (by simp [a, mkStepAdvice]) fun j hj _ => ?_
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    List.getElem_ofFn] at hj ⊢
  let jF : Fin d := ⟨j, hj⟩
  set pts := recoverCoordPts a predBits jF.val
  have hlen : pts.length = h ^ c := by simp [pts, recoverCoordPts, a, mkStepAdvice]
  have hinj : Function.Injective fun k : Fin pts.length => gf2ToField tail pts[k].point :=
    fun _ _ h => (finCongr hlen).injective <| ptsEnum.injective <| eKq.injective <|
      (gf2ToField_pts_point _).symm.trans (h.trans (gf2ToField_pts_point _))
  have hbound (k : Fin pts.length) : #(pts[k].symbols.map (gf2ToField tail)).toFinset ≤ L :=
    (List.toFinset_card_le _).trans (show ((pts[k.val]'k.isLt).symbols.map _).length ≤ L by
      simp [pts, recoverCoordPts, a, mkStepAdvice])
  have hJ : pts.length * (D - 1) * L < (pts.length - e) ^ 2 :=
    hlen ▸ (Nat.sub_sub_self hA_le).symm ▸ johnson_lt_of_eight_mul_le
      (zero_lt_one.trans T.one_lt_q) hD_pos hρ (by simpa only [Nat.cast_pow] using h8)
  have hdis := card_disagree_recoverCoordPts_le_iff T eKq encKq x hm g hA_le C i ℓ jF ptsEnum inter
  have hrec_iff := mem_rsListRecoverGF2_iff hinj hbound hD_pos hJ
  have hdeg_map := Polynomial.degree_map_eq_of_injective (f := eKq.toRingHom) eKq.injective
  obtain ⟨cs0, hcs0_mem, hcs0_eq⟩ := List.mem_map.mp <| (hrec_iff _).mpr ⟨(hdeg_map _).symm ▸
    degree_shiftCurvePoly_lt T (mul_pos d.succ_pos hr') x C (i + m) ℓ jF,
    (hdis _).mpr <| hgood.trans (Finset.card_le_card fun b hb => mem_filter.mpr ⟨by simp, by
      simpa [eval_shiftCurvePoly, pow_add, mul_left_comm, mul_assoc] using
        eval_mem_coordCandSet_of_lastPredictHit T _ x hm g (mem_filter.mp hb).2 jF⟩)⟩
  let check cs := a.interPts.all fun z => decide ((gf2Ops tail).norm ((gf2Ops tail).peval cs z) =
    (gf2Ops tail).norm ((gf2Ops tail).peval (unpackPolyCoeffs D tail.length
      (BitString.listBlock (D * tail.length)
        (List.ofFn (polyTupleBits eKq D refTuple)) jF.val)) z))
  have htest cs : check cs = true ↔ ∀ u : Fin r', (ofCoeffList (cs.map (gf2ToField tail))).eval
      (eKq (inter u)) = eKq ((shiftCurvePoly T x C (i + m) ℓ jF).eval (inter u)) := by
    simp only [check, List.all_eq_true, decide_eq_true_eq, (gf2Ops_lawful tail).norm_eq_iff, a,
      mkStepAdvice, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, gf2ToField_peval_elem,
      BitString.listBlock_ofFn (polyTupleBits eKq D refTuple) jF, block_polyTupleBits,
      ofCoeffList_unpackPolyCoeffs_polyBits eKq (D := D) (href_deg jF)]
    exact forall_congr' fun u => iff_of_eq <| congrArg (_ = ·) <|
      (eval_map_apply eKq.toRingHom (inter u)).trans (congrArg eKq (href_eq jF u))
  change packPolyCoeffs D tail.length (((rsListRecoverGF2 tail D e pts).find? check).getD []) = _
  cases hf : (rsListRecoverGF2 tail D e pts).find? check with
  | none =>
    exact absurd ((htest cs0).mpr fun u => hcs0_eq.symm ▸ eval_map_apply eKq.toRingHom (inter u))
      (by simpa using List.find?_eq_none.mp hf cs0 hcs0_mem)
  | some cs =>
    obtain ⟨P_kq, (hmapP : P_kq.map eKq.toRingHom = _)⟩ :=
      (Polynomial.mapEquiv eKq).surjective (ofCoeffList (cs.map (gf2ToField tail)))
    have hrec := (hrec_iff (P_kq.map eKq.toRingHom)).mp
      (hmapP.symm ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
    exact packPolyCoeffs_eq_ofFn_polyBits eKq D _ <| (huniq jF P_kq ((hdeg_map _).symm ▸ hrec.1)
      ((hdis P_kq).mp hrec.2) fun u => eKq.injective <|
        (eval_map_apply eKq.toRingHom (inter u)).symm.trans
          (hmapP.symm ▸ (htest cs).mp (List.find?_some hf) u)) ▸ hmapP.symm

private theorem poly_arg_bound {adv m q d D L r' wq : ℕ} (hwq : wq ≤ q)
    (hadv : adv ≤ 2000 * (m + q + d + D + L + r' + 1) ^ 2) :
    let M := m + q + d + D + L + r' + 1
    adv + (m - 1) * (d * (D * wq)) + q * ((m - 1) * (d * wq)) + 1 ≤ 2010 * M ^ 4 ∧
    adv + (q * (L * (d * wq)) + d * (D * wq)) + d * (D * wq) + 1 ≤ 2010 * M ^ 4 := by
  intro M
  have h4 {a b c e : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (he : e ≤ M) :
      a * (b * (c * e)) ≤ M ^ 4 :=
    (Nat.mul_le_mul ha (Nat.mul_le_mul hb (Nat.mul_le_mul hc he))).trans_eq (by ring)
  have _ := h4 (a := m - 1) (b := d) (c := D) (e := wq) (by omega) (by omega) (by omega) (by omega)
  have _ := h4 (a := q) (b := m - 1) (c := d) (e := wq) (by omega) (by omega) (by omega) (by omega)
  have _ := h4 (a := q) (b := L) (c := d) (e := wq) (by omega) (by omega) (by omega) (by omega)
  have _ : d * (D * wq) ≤ M ^ 4 :=
    (Nat.one_mul (d * (D * wq))).symm ▸ h4 (a := 1) (b := d) (c := D) (e := wq)
      (by omega) (by omega) (by omega) (by omega)
  have _ : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have _ : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ (by omega)
  change adv ≤ 2000 * M ^ 2 at hadv
  omega

/-- **Single-curve Stage A+B+C compiled circuit**: recovers `V_{i+m, ℓ}(C)` with circuit size
`≤ q * w + C1 * (m + q + d + D + L + r' + 1) ^ deg1`. -/
theorem exists_singleStep_circuit :
    ∃ C1 deg1 : ℕ, ∀ {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
      (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
      {tail : List Bool} [Fact (Irreducible (polyOfBits (tail ++ [true])))]
      (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
      (_ : h ^ c = 2 ^ tail.length)
      {n m L w r' : ℕ} {ρ : ℝ} (x : Fin n → Bool) (hm : 1 ≤ m)
      (g : BitString ((m - 1) * (d * tail.length)) → BitString (L * (d * tail.length)))
      (_ : complexity interpretation g ≤ w) (_ : 0 < ρ) (_ : 1 ≤ r')
      (_ : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
      (C : Fin ((d + 1) * r') → E) (ℓ : Fin d) (inter : Fin r' → T.Kq)
      (_ : ∀ i : ℕ, agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq =>
        lastPredictHit T (coordEnc encKq) x hm g
          (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b))))
      (_ : ∀ (i : ℕ) (j : Fin d) (P : T.Kq[X]), P.degree < ((d + 1) * r' * d * h : ℕ) →
        agreeThresh ρ (h ^ c) ≤ #(Finset.univ.filter fun b : T.Kq => P.eval b ∈
          coordCandSet T (coordEnc encKq) x hm g
            (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C b)) j) →
        (∀ u : Fin r', P.eval (inter u) = (shiftCurvePoly T x C (i + m) ℓ j).eval (inter u)) →
        P = shiftCurvePoly T x C (i + m) ℓ j),
      ∃ F : BitString ((m - 1) * (d * ((d + 1) * r' * d * h * tail.length)) +
          d * ((d + 1) * r' * d * h * tail.length)) →
          BitString (d * ((d + 1) * r' * d * h * tail.length)),
        complexity interpretation F ≤ h ^ c * w +
          C1 * (m + h ^ c + d + (d + 1) * r' * d * h + L + r' + 1) ^ deg1 ∧
        ∀ (i : ℕ) (refTuple : Fin d → T.Kq[X]),
          (∀ j : Fin d, (refTuple j).degree < ((d + 1) * r' * d * h : ℕ)) →
          (∀ (j : Fin d) (u : Fin r'),
            (refTuple j).eval (inter u) = (shiftCurvePoly T x C (i + m) ℓ j).eval (inter u)) →
          F (Fin.append (windowTupleBits T eKq (m := m) x C i ℓ)
            (polyTupleBits eKq ((d + 1) * r' * d * h) refTuple)) =
            polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x C (i + m) ℓ) := by
  obtain ⟨CA, degA, hCA⟩ :=
    exists_poly_complexity_of_computableInPolyTime_advice evalPrefixWord_polyTime
  obtain ⟨CC, degC, hCC⟩ :=
    exists_poly_complexity_of_computableInPolyTime_advice recoverTupleWord_polyTime
  refine ⟨(CA + CC) * 2010 ^ max degA degC, 4 * max degA degC, ?_⟩
  intro E _ _ h c d T _ _ tail _ eKq encKq hcard n m L w r' ρ x hm g hg hρ hr' h8 C ℓ inter
    hgood huniq
  let ptsEnum : Fin (h ^ c) ≃ T.Kq :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, T.card_Kq])).symm
  let a := mkStepAdvice T eKq encKq m L (h ^ c - agreeThresh ρ (h ^ c)) r' ptsEnum inter
  let stageA (z : BitString ((m - 1) * (d * ((d + 1) * r' * d * h * tail.length))))
      (k : Fin (h ^ c * ((m - 1) * (d * tail.length)))) :=
    (evalPrefixWord a (List.ofFn z)).getD k.val false
  let stageB (z : BitString (h ^ c * ((m - 1) * (d * tail.length)) +
      d * ((d + 1) * r' * d * h * tail.length))) :=
    Fin.append (blocksEquiv.symm fun idx : Fin (h ^ c) => g (block (fstBits z) idx)) (sndBits z)
  refine ⟨(fun z k => (recoverTupleWord a (List.ofFn z)).getD k.val false) ∘ stageB ∘
    fun z => Fin.append (stageA (fstBits z)) (sndBits z), ?_, fun i refTuple href_deg href_eq =>
      funext fun k => ?_⟩
  · set M := m + h ^ c + d + (d + 1) * r' * d * h + L + r' + 1
    have hargs := poly_arg_bound (m := m) (q := h ^ c) (d := d) (D := (d + 1) * r' * d * h)
      (L := L) (r' := r') (wq := tail.length) (hcard ▸ Nat.lt_two_pow_self.le)
      (length_encStepAdvice_mkStepAdvice_le T eKq encKq hcard m L (h ^ c - agreeThresh ρ (h ^ c))
        r' (Nat.sub_le _ _) ptsEnum inter)
    have hpow {k : ℕ} (hk : k ≤ max degA degC) :
        (2010 * M ^ 4) ^ k ≤ 2010 ^ max degA degC * M ^ (4 * max degA degC) :=
      (Nat.mul_pow 2010 (M ^ 4) k).trans_le <| (pow_mul M 4 k) ▸ Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) hk)
        (Nat.pow_le_pow_right (by omega : 1 ≤ M) (Nat.mul_le_mul_left 4 hk))
    exact ((complexity_comp_le _ _).trans (Nat.add_le_add_right (complexity_comp_le _ _) _)).trans
      ((Nat.add_le_add (Nat.add_le_add ((complexity_append_fst_le stageA).trans <| (hCA a _ _).trans
        <| Nat.mul_le_mul_left CA ((Nat.pow_le_pow_left hargs.1 degA).trans
          (hpow (le_max_left _ _)))) ((complexity_append_fst_le _).trans <|
          (complexity_mapBlocks_le (h ^ c) g).trans (Nat.mul_le_mul_left _ hg)))
        ((hCC a _ _).trans <| Nat.mul_le_mul_left CC
          ((Nat.pow_le_pow_left hargs.2 degC).trans (hpow (le_max_right _ _))))).trans_eq (by ring))
  · have hA_out : stageA (windowTupleBits T eKq (m := m) x C i ℓ) = blocksEquiv.symm fun idx =>
        qaryPrefix (umansQaryPRGBits T (coordEnc encKq) x m) ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
          (T.alpha ^ i * (T.sigma ^ ℓ.val) (curveEval T C (ptsEnum idx))) := funext fun j => by
      dsimp only [stageA, a]
      rw [evalPrefixWord_spec T eKq encKq x hm hr' C i ℓ ptsEnum inter, List.getD_ofFn]
    dsimp only [Function.comp_apply]
    rw [fstBits_append, sndBits_append, hA_out]
    simp only [stageB, fstBits_append, sndBits_append, block_blocksEquiv_symm]
    rw [List.ofFn_fin_append, recoverTupleWord_spec T eKq encKq x hm g hρ hr' h8 C i ℓ ptsEnum
      inter (hgood i) (huniq i) refTuple href_deg href_eq, List.getD_ofFn]

private theorem complexity_interleavedPair_le {mSub1 tupW : ℕ} (lastIdx : Fin mSub1)
    (F1 F2 : BitString (mSub1 * tupW + tupW) → BitString tupW) :
    let out1 (z : BitString (mSub1 * tupW + mSub1 * tupW)) :=
      F1 (Fin.append (fstBits z) (block (sndBits z) lastIdx))
    let out2 (z : BitString (mSub1 * tupW + mSub1 * tupW)) := F2 (Fin.append (sndBits z) (out1 z))
    complexity interpretation (fun z => Fin.append (out1 z) (out2 z)) ≤
      complexity interpretation F1 + complexity interpretation F2 := by
  intro out1 out2
  let in1 (z : BitString (mSub1 * tupW + mSub1 * tupW)) :=
    Fin.append (fstBits z) (block (sndBits z) lastIdx)
  have hin1 : complexity interpretation in1 = 0 :=
    (congrArg (complexity interpretation) (funext fun z => funext fun k =>
      Fin.addCases (fun _ => by simp [in1]) (fun _ => by simp [in1]) k :
      in1 = fun z => z ∘ Fin.addCases (Fin.castAdd _)
        (fun b => Fin.natAdd _ (finProdFinEquiv (lastIdx, b))))).trans (complexity_wiring _)
  let dupl (y : BitString (mSub1 * tupW + tupW)) := Fin.append (sndBits y) y
  have hdupl : complexity interpretation dupl = 0 :=
    (congrArg (complexity interpretation) (funext fun y => funext fun k =>
      Fin.addCases (fun _ => by simp [dupl]) (fun _ => by simp [dupl]) k :
      dupl = fun y => y ∘ Fin.addCases (Fin.natAdd _) id)).trans (complexity_wiring _)
  have hmid : complexity interpretation (dupl ∘ fun z => Fin.append (sndBits z) (out1 z)) ≤
      complexity interpretation F1 :=
    (complexity_comp_le _ dupl).trans <| (Nat.add_le_add_left hdupl.le _).trans <|
      (add_zero _).trans_le <| (complexity_append_le _ _).trans <| (Nat.add_le_add
        (complexity_wiring (Fin.natAdd _)).le
        ((complexity_comp_le (I := interpretation) in1 F1).trans
          (by rw [hin1, zero_add]))).trans_eq (zero_add _)
  rw [show (fun z => Fin.append (out1 z) (out2 z)) =
      (fun y => Fin.append (fstBits y) (F2 (sndBits y))) ∘
        (dupl ∘ fun z => Fin.append (sndBits z) (out1 z)) from funext fun z => by simp [dupl, out2]]
  exact (complexity_comp_le _ _).trans (Nat.add_le_add hmid (complexity_append_snd_le F2))

/-- Interleaved step circuit (a step of [Umans2003, Section 6.2, Lemma 17, pp. 19-21]): compiles
a size-`≤ 2 * q * w + C_step * M ^ deg_step` circuit advancing `(W₁(i, ℓ), W₂(i, ℓ))`. -/
theorem exists_interleavedStep_circuit :
    ∃ C_step deg_step : ℕ, ∀ {E : Type*} [Field E] [Fintype E] {h c d : ℕ}
      (T : SubfieldTower E h c d) [Fintype T.Kq] [DecidableEq T.Kq]
      {tail : List Bool} [Fact (Irreducible (polyOfBits (tail ++ [true])))]
      (eKq : T.Kq ≃+* GF2Field tail) (encKq : T.Kq ≃ BitString tail.length)
      (_ : h ^ c = 2 ^ tail.length)
      {n m L w r' : ℕ} {ρ : ℝ} (x : Fin n → Bool) (hm : 2 ≤ m)
      (g : BitString ((m - 1) * (d * tail.length)) → BitString (L * (d * tail.length)))
      (_ : complexity interpretation g ≤ w) (_ : 0 < ρ) (_ : 1 ≤ r')
      (_ : 8 * (L : ℝ) * (((d + 1) * r' * d * h : ℕ) : ℝ) ≤ ρ ^ 2 * (h ^ c : ℝ))
      (R : GoodReferenceCurves T (coordEnc encKq) x (by omega : 1 ≤ m) g ρ r') (ℓ : Fin d),
      let tupW := d * ((d + 1) * r' * d * h * tail.length)
      ∃ Step : BitString ((m - 1) * tupW + (m - 1) * tupW) → BitString (tupW + tupW),
        complexity interpretation Step ≤ 2 * (h ^ c) * w +
          C_step * (m + h ^ c + d + (d + 1) * r' * d * h + L + r' + 1) ^ deg_step ∧
        ∀ i : ℕ,
          Step (Fin.append (windowTupleBits T eKq (m := m) x R.C1 i ℓ)
            (windowTupleBits T eKq (m := m) x R.C2 i ℓ)) =
          Fin.append
            (polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x R.C1 (i + m) ℓ))
            (polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x R.C2 (i + m) ℓ)) := by
  obtain ⟨C1, deg1, hC1⟩ := exists_singleStep_circuit
  refine ⟨2 * C1, deg1, ?_⟩
  intro E _ _ h c d T _ _ tail _ eKq encKq hcard n m L w r' ρ x hm g hg hρ hr' h8 R ℓ
  have hr_pos : 0 < (d + 1) * r' := Nat.mul_pos (Nat.succ_pos d) hr'
  obtain ⟨F1, hF1_size, hF1_spec⟩ := hC1 T eKq encKq hcard x (by omega) g hg hρ hr' h8 R.C1 ℓ
    (fun u => R.pts (ℓ.castSucc, u)) (fun i => R.good_C1 i ℓ) (fun i j => R.unique_C1 i ℓ j)
  obtain ⟨F2, hF2_size, hF2_spec⟩ := hC1 T eKq encKq hcard x (by omega) g hg hρ hr' h8 R.C2 ℓ
    (fun u => R.pts (Fin.last d, u)) (fun i => R.good_C2 i ℓ) (fun i j => R.unique_C2 i ℓ j)
  let lastIdx : Fin (m - 1) := ⟨m - 2, by omega⟩
  let out1 (z : BitString ((m - 1) * (d * ((d + 1) * r' * d * h * tail.length)) +
      (m - 1) * (d * ((d + 1) * r' * d * h * tail.length)))) :=
    F1 (Fin.append (fstBits z) (block (sndBits z) lastIdx))
  let out2 (z : BitString ((m - 1) * (d * ((d + 1) * r' * d * h * tail.length)) +
      (m - 1) * (d * ((d + 1) * r' * d * h * tail.length)))) :=
    F2 (Fin.append (sndBits z) (out1 z))
  refine ⟨fun z => Fin.append (out1 z) (out2 z),
    (complexity_interleavedPair_le lastIdx F1 F2).trans <|
      (Nat.add_le_add hF1_size hF2_size).trans_eq (by ring), fun i => ?_⟩
  have hlast_idx : i + lastIdx.val + 1 = i + m - 1 := show i + (m - 2) + 1 = i + m - 1 by omega
  have hout1 : out1 (Fin.append (windowTupleBits T eKq (m := m) x R.C1 i ℓ)
      (windowTupleBits T eKq (m := m) x R.C2 i ℓ)) =
      polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x R.C1 (i + m) ℓ) := by
    simp only [out1, fstBits_append, sndBits_append, block_windowTupleBits, hlast_idx]
    exact hF1_spec i _ (fun j => degree_shiftCurvePoly_lt T hr_pos x R.C2 _ ℓ j)
      (fun j u => (R.eval_shiftCurvePoly_C1_eq_C2 i ℓ j u).symm)
  have hout2 : out2 (Fin.append (windowTupleBits T eKq (m := m) x R.C1 i ℓ)
      (windowTupleBits T eKq (m := m) x R.C2 i ℓ)) =
      polyTupleBits eKq ((d + 1) * r' * d * h) (shiftCurvePoly T x R.C2 (i + m) ℓ) := by
    simp only [out2, sndBits_append, hout1]
    exact hF2_spec i _ (fun j => degree_shiftCurvePoly_lt T hr_pos x R.C1 _ ℓ j)
      (fun j u => (R.eval_shiftCurvePoly_C2_eq_C1 i ℓ j u).symm)
  exact congrArg₂ Fin.append hout1 hout2

end InterleavedStepTheorem

/-! ### 5. Concrete non-vacuity witness -/

private example :
    (∃ tail : List Bool, tail.length = 2 ∧ Irreducible (polyOfBits (tail ++ [true]))) ∧
    gf2BitsOfElem 2 (gf2ElemOfBits [true, false]) = [true, false] ∧
    (packPolyCoeffs 3 2 [[1, 0], [0, 1], [1, 1]]).length = 6 :=
  ⟨exists_binaryModulusTail (by decide : 1 ≤ 2), by decide, by decide⟩

end Cslib.Crypto.PRG.Umans
