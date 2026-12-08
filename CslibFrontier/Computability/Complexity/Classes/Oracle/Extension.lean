/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Extension oracles

An oracle language `A` is a family of Boolean functions, one on `{0, 1} ^ m` for each `m`: the
indicator of the words of length `m` in `A`. An **extension** of `A`
([AaronsonWigderson2009], Definition 2.2) gives, for every finite field `F` and every `m`, a
polynomial in `m` variables over `F` that agrees with that function on the cube, with the degree in
each variable bounded by one constant.

## Fields, extensions and queries

The source indexes the polynomials by finite fields and does not say how a machine names a field,
or reads a field element. The following choices are ours.

* The extension is one polynomial for each prime `p`, each `k ≠ 0` and each `m`, over Mathlib's
  field `GaloisField p k` with `p ^ k` elements (`Cslib.Complexity.ExtensionOracle`). Unlike the
  source, which asks for positive `m`, this includes `m = 0`, where the polynomial is the constant
  recording whether the empty word is in `A`.
* A machine names a field by a **code**: a prime `p` and a monic irreducible `f` over `ZMod p`,
  naming `AdjoinRoot f` (`Cslib.Complexity.FiniteFieldCode`). A **naming** identifies every named
  field with `GaloisField p (deg f)` (`Cslib.Complexity.FieldNaming`), so that two codes of one
  order are two names of one field and one polynomial.
* A **query** consists of a code, a point over the named field, whose length is the number of
  variables, and the position of one bit of the value: bit `j` of coefficient `i` of the value in
  the power basis of the code (`Cslib.Complexity.ExtensionQuery`). So the reply is read through a
  one-bit language oracle, at the cost of one query for each bit of the value. A polynomial-time
  machine that receives whole values is simulated in this way
  (`CslibFrontier.Computability.Complexity.Classes.Oracle.ExtensionValue`).
* The word of a query (`Cslib.Complexity.encExtensionQuery`) is the framed tuple of: `p` in binary;
  the coefficients of `f` below its leading `1`, from the constant term up; for each coordinate of
  the point, its `deg f` coefficients in the power basis; and `i` and `j`. Coefficients are the
  representatives below `p`, in binary. Every other word, in particular one naming a composite
  characteristic or a reducible modulus, is outside the language of the extension.

## Main definitions

* `Cslib.Complexity.FiniteFieldCode`, `Cslib.Complexity.FieldNaming`.
* `Cslib.Complexity.ExtensionOracle`, and `Cslib.Complexity.ExtensionOracle.multilinear`, the
  multilinear extension of every oracle language.
* `Cslib.Complexity.ExtensionQueryData`, `Cslib.Complexity.ExtensionQuery`,
  `Cslib.Complexity.encExtensionQuery`: queries and their words.
* `Cslib.Complexity.ExtensionOracle.value`, `Cslib.Complexity.ExtensionOracle.language`: the value
  at a point of a named field, and the language answering queries bit by bit.

## Main results

* `Cslib.Complexity.ExtensionQuery.natDegree_le_length`,
  `Cslib.Complexity.ExtensionQuery.length_point_le_length`: the degree of the field and the number
  of variables are at most the length of the query word.
* `Cslib.Complexity.ExtensionOracle.value_multilinear`: the values of the multilinear extension do
  not depend on the naming.
* `Cslib.Complexity.ExtensionOracle.mem_language_bitVal_iff`: the language of an extension answers
  the oracle at the points of the cube.

## References

* [S. Aaronson and A. Wigderson, *Algebrization: a new barrier in complexity theory*]
  [AaronsonWigderson2009], Definition 2.2.
-/

public section

open Polynomial MvPolynomial

namespace Cslib.Complexity

open BitString Turing.MultiTapeTM

/-- A **code of a finite field**: a prime `p` and a monic irreducible polynomial `f` over
`ZMod p`. It names the field `AdjoinRoot f`. -/
structure FiniteFieldCode where
  /-- The characteristic. -/
  p : ℕ
  /-- The characteristic is prime. -/
  prime : Fact p.Prime
  /-- The modulus. -/
  f : (ZMod p)[X]
  /-- The modulus is monic. -/
  monic : f.Monic
  /-- The modulus is irreducible. -/
  irreducible : Irreducible f

attribute [instance] FiniteFieldCode.prime

instance (c : FiniteFieldCode) : Fact (Irreducible c.f) := ⟨c.irreducible⟩

instance (c : FiniteFieldCode) : NeZero c.f.natDegree := ⟨c.irreducible.natDegree_pos.ne'⟩

/-- The field named by a code has `p ^ deg f` elements. -/
theorem FiniteFieldCode.natCard_adjoinRoot (c : FiniteFieldCode) :
    Nat.card (AdjoinRoot c.f) = c.p ^ c.f.natDegree := by
  have := c.monic.finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K := ZMod c.p), Nat.card_zmod,
    (AdjoinRoot.powerBasis' c.monic).finrank, AdjoinRoot.powerBasis'_dim]

/-- A **naming** of the finite fields: for every code, an isomorphism of the field it names with
the field `GaloisField p (deg f)` of the same order. -/
abbrev FieldNaming : Type :=
  ∀ c : FiniteFieldCode, AdjoinRoot c.f ≃+* GaloisField c.p c.f.natDegree

instance : Nonempty FieldNaming :=
  ⟨fun c =>
    have := c.monic.finite_adjoinRoot
    (GaloisField.algEquivGaloisField c.p c.f.natDegree c.natCard_adjoinRoot).toRingEquiv⟩

open Classical in
/-- An **extension oracle** of an oracle language `A` ([AaronsonWigderson2009], Definition 2.2)
with degree at most `d` in each variable: for every prime `p`, every `k ≠ 0` and every `m`, a
polynomial in `m` variables over the field with `p ^ k` elements, of degree at most `d` in each
variable, whose value at a point `x` of the cube records whether the word `x` is in `A`. -/
structure ExtensionOracle (A : Set (List Bool)) (d : ℕ) where
  /-- The polynomial in `m` variables over the field with `p ^ k` elements. -/
  poly (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (m : ℕ) : MvPolynomial (Fin m) (GaloisField p k)
  /-- It has degree at most `d` in each variable. -/
  poly_mem_restrictDegree (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (m : ℕ) :
    poly p k m ∈ restrictDegree (Fin m) (GaloisField p k) d
  /-- On the cube it is the indicator of the words of length `m` in `A`. -/
  eval_poly (p : ℕ) [Fact p.Prime] (k : ℕ) [NeZero k] (m : ℕ) (x : Fin m → Bool) :
    eval (bitPoint x) (poly p k m) = bitVal (GaloisField p k) (decide (List.ofFn x ∈ A))

open Classical in
/-- The **multilinear extension** of an oracle language: an extension oracle of degree at most one
in each variable, so every oracle language has an extension oracle. -/
noncomputable def ExtensionOracle.multilinear (A : Set (List Bool)) : ExtensionOracle A 1 where
  poly p _ k _ m :=
    multilinearExtension fun x : Fin m → Bool => bitVal (GaloisField p k) (decide (List.ofFn x ∈ A))
  poly_mem_restrictDegree _ _ _ _ _ := multilinearExtension_mem_restrictDegree _
  eval_poly _ _ _ _ _ := eval_multilinearExtension _

/-- The fields of the word of a query of an extension oracle, before any check that they name a
field and a point over it. -/
structure ExtensionQueryData where
  /-- The characteristic. -/
  characteristic : ℕ
  /-- The coefficients of the modulus below its leading `1`, from the constant term up. -/
  modulus : List ℕ
  /-- For each coordinate of the point, its coefficients in the power basis. -/
  point : List (List ℕ)
  /-- The position in the power basis of the requested coefficient of the value. -/
  coefficient : ℕ
  /-- The position of the requested bit of that coefficient. -/
  bit : ℕ

/-- The framed tuple of the fields of a query, with numbers in binary. -/
enc_structure encExtensionQueryData : ExtensionQueryData where
  characteristic : encNat,
  modulus : (encList encNat),
  point : (encList (encList encNat)),
  coefficient : encNat,
  bit : encNat

/-- A **query of an extension oracle**: a code of a finite field, a point over the named field,
whose length is the number of variables, and the position of one bit of the value there. -/
structure ExtensionQuery where
  /-- The code of the field. -/
  code : FiniteFieldCode
  /-- The point. -/
  point : List (AdjoinRoot code.f)
  /-- The position in the power basis of the requested coefficient of the value. -/
  coefficient : ℕ
  /-- The position of the requested bit of that coefficient. -/
  bit : ℕ

namespace ExtensionQuery

/-- The fields of the word of a query: coefficients are written as their representatives below the
characteristic, and a coordinate of the point as its coefficients in the power basis. -/
@[expose] noncomputable def data (q : ExtensionQuery) : ExtensionQueryData where
  characteristic := q.code.p
  modulus := List.ofFn fun i : Fin q.code.f.natDegree => (q.code.f.coeff i).val
  point := q.point.map fun a => List.ofFn fun i : Fin q.code.f.natDegree =>
    ((AdjoinRoot.modByMonicHom q.code.monic a).coeff i).val
  coefficient := q.coefficient
  bit := q.bit

/-- A monic polynomial over `ZMod p` is determined by the representatives of its coefficients
below the leading one. -/
private theorem eq_of_ofFn_val_coeff {p : ℕ} [NeZero p] {f g : (ZMod p)[X]} (hf : f.Monic)
    (hg : g.Monic)
    (h : (List.ofFn fun i : Fin f.natDegree => (f.coeff i).val) =
      List.ofFn fun i : Fin g.natDegree => (g.coeff i).val) : f = g := by
  have hdeg : f.natDegree = g.natDegree := by simpa using congrArg List.length h
  ext n
  rcases lt_trichotomy n f.natDegree with hn | rfl | hn
  · have := congrArg (fun l : List ℕ => l[n]?) h
    simp only [List.getElem?_ofFn, hn, hdeg ▸ hn, dite_true, Option.some.injEq] at this
    exact ZMod.val_injective p this
  · rw [hf.coeff_natDegree, hdeg, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt hn, coeff_eq_zero_of_natDegree_lt (hdeg ▸ hn)]

/-- A query is determined by the fields of its word. -/
theorem data_injective : Function.Injective data := by
  rintro ⟨⟨p, hp, f, hf, hfi⟩, y, i, j⟩ ⟨⟨p', hp', g, hg, hgi⟩, y', i', j'⟩ h
  simp only [data, ExtensionQueryData.mk.injEq] at h
  obtain ⟨rfl, hmod, hpoint, rfl, rfl⟩ := h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain rfl : f = g := eq_of_ofFn_val_coeff hf hg hmod
  have hcoord : Function.Injective fun (a : AdjoinRoot f) (i : Fin f.natDegree) =>
      ((AdjoinRoot.modByMonicHom hf a).coeff i).val := fun a b h =>
    (AdjoinRoot.powerBasisAux' hf).equivFun.injective <| funext fun i =>
      ZMod.val_injective p (congrFun h i)
  obtain rfl : y = y' := List.map_injective_iff.mpr (List.ofFn_injective.comp hcoord) hpoint
  rfl

end ExtensionQuery

/-- The word of a query of an extension oracle. -/
@[expose] noncomputable def encExtensionQuery : ExtensionQuery ↪ List Bool :=
  ⟨fun q => encExtensionQueryData q.data,
    encExtensionQueryData.injective.comp ExtensionQuery.data_injective⟩

namespace ExtensionQuery

/-- The degree of the field of a query is at most the length of its word. -/
theorem natDegree_le_length (q : ExtensionQuery) :
    q.code.f.natDegree ≤ (encExtensionQuery q).length :=
  calc q.code.f.natDegree = q.data.modulus.length := by simp [data]
    _ ≤ (encList encNat q.data.modulus).length := length_le_length_encList _ _
    _ ≤ _ := encExtensionQueryData_modulus_length_le q.data

/-- The number of variables of a query is at most the length of its word. -/
theorem length_point_le_length (q : ExtensionQuery) :
    q.point.length ≤ (encExtensionQuery q).length :=
  calc q.point.length = q.data.point.length := by simp [data]
    _ ≤ (encList (encList encNat) q.data.point).length := length_le_length_encList _ _
    _ ≤ _ := encExtensionQueryData_point_length_le q.data

end ExtensionQuery

namespace ExtensionOracle

variable {A : Set (List Bool)} {d : ℕ}

/-- The value of an extension oracle at a point over a named field, under a naming: the polynomial
of the order of the field in as many variables as the point has coordinates, evaluated at the
identified point and read back in the named field. -/
@[expose] noncomputable def value (E : ExtensionOracle A d) (ν : FieldNaming)
    (c : FiniteFieldCode) (y : List (AdjoinRoot c.f)) : AdjoinRoot c.f :=
  (ν c).symm (eval (fun i => ν c (y.get i)) (E.poly c.p c.f.natDegree y.length))

/-- **The language of an extension oracle** under a naming: the words of the queries whose
requested bit, of the requested coefficient in the power basis of the value, is one. -/
@[expose] noncomputable def language (E : ExtensionOracle A d) (ν : FieldNaming) :
    Set (List Bool) :=
  encExtensionQuery '' {q | ((AdjoinRoot.modByMonicHom q.code.monic
    (E.value ν q.code q.point)).coeff q.coefficient).val.testBit q.bit = true}

/-- Whether a word is in the language of an extension oracle depends only on the values of the
oracle at the query that the word codes. -/
theorem mem_language_congr {A' : Set (List Bool)} {d' : ℕ} {E : ExtensionOracle A d}
    {E' : ExtensionOracle A' d'} {ν : FieldNaming} {w : List Bool}
    (h : ∀ q : ExtensionQuery, encExtensionQuery q = w →
      E.value ν q.code q.point = E'.value ν q.code q.point) :
    w ∈ E.language ν ↔ w ∈ E'.language ν := by
  refine exists_congr fun q => and_congr_left fun hq => ?_
  change _ = true ↔ _ = true
  rw [h q hq]

open Classical in
/-- **The value of the multilinear extension at a point of a named field** is the value there of
the multilinear extension, over that field, of the indicator of the oracle. In particular it does
not depend on the naming. -/
theorem value_multilinear (A : Set (List Bool)) (ν : FieldNaming) (c : FiniteFieldCode)
    (y : List (AdjoinRoot c.f)) :
    (multilinear A).value ν c y =
      MvPolynomial.eval y.get (multilinearExtension fun x : Fin y.length → Bool =>
        bitVal (AdjoinRoot c.f) (decide (List.ofFn x ∈ A))) := by
  change (ν c).symm (MvPolynomial.eval (fun i => ν c (y.get i))
    (multilinearExtension fun x : Fin y.length → Bool =>
      bitVal (GaloisField c.p c.f.natDegree) (decide (List.ofFn x ∈ A)))) = _
  rw [eval_multilinearExtension_eq_sum, eval_multilinearExtension_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, eval_indicatorPoly_apply, eval_indicatorPoly_apply, map_prod]
  congr 1
  · cases decide (List.ofFn a ∈ A) <;> simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp

/-- The language of the multilinear extension does not depend on the naming of the finite fields. -/
theorem language_multilinear_eq (A : Set (List Bool)) (ν ν' : FieldNaming) :
    (multilinear A).language ν = (multilinear A).language ν' := by
  have h : (multilinear A).value ν = (multilinear A).value ν' := by
    funext c y
    rw [value_multilinear, value_multilinear]
  simp only [language, h]

/-- **The language of an extension oracle answers the oracle itself** at the points of the cube:
over every named field and under every naming, bit `0` of coefficient `0` of the value at the
point spelling the word `x` is one exactly when `x` is in `A`. -/
theorem mem_language_bitVal_iff (E : ExtensionOracle A d) (ν : FieldNaming)
    (c : FiniteFieldCode) (x : List Bool) :
    encExtensionQuery ⟨c, x.map (bitVal (AdjoinRoot c.f)), 0, 0⟩ ∈ E.language ν ↔ x ∈ A := by
  classical
  have : Fact (1 < c.p) := ⟨c.prime.out.one_lt⟩
  have hvalue : E.value ν c (x.map (bitVal (AdjoinRoot c.f))) =
      bitVal (AdjoinRoot c.f) (decide (x ∈ A)) := by
    have hpoint : (fun i => ν c ((x.map (bitVal (AdjoinRoot c.f))).get i)) =
        bitPoint fun i => x.get (i.cast (List.length_map _)) := by
      funext i
      cases h : x.get (i.cast (List.length_map _)) <;> simp_all [bitPoint]
    have hword : (List.ofFn fun i : Fin (x.map (bitVal (AdjoinRoot c.f))).length =>
        x.get (i.cast (List.length_map _))) = x :=
      List.ext_get (by simp) fun _ _ _ => by simp
    change (ν c).symm (MvPolynomial.eval (fun i => ν c ((x.map (bitVal (AdjoinRoot c.f))).get i))
      (E.poly c.p c.f.natDegree (x.map (bitVal (AdjoinRoot c.f))).length)) = _
    rw [hpoint, E.eval_poly, hword]
    cases decide (x ∈ A) <;> simp
  have hone : AdjoinRoot.modByMonicHom c.monic 1 = 1 := by
    rw [← map_one (AdjoinRoot.mk c.f), AdjoinRoot.modByMonicHom_mk,
      modByMonic_eq_self_iff c.monic, degree_one, degree_eq_natDegree c.monic.ne_zero]
    exact_mod_cast c.irreducible.natDegree_pos
  refine (encExtensionQuery.injective.mem_set_image).trans ?_
  change ((AdjoinRoot.modByMonicHom c.monic (E.value ν c _)).coeff 0).val.testBit 0 = true ↔ _
  rw [hvalue]
  by_cases hx : x ∈ A <;> simp [hx, hone, ZMod.val_one]

end ExtensionOracle

end Cslib.Complexity
