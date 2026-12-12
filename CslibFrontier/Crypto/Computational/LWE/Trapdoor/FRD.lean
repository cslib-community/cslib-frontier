/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Field.ZMod

/-!
# Full-rank-difference (FRD) tag encoding over `ZMod (2 ^ w)`

This module formalizes the unit-difference (often called full-rank-difference, FRD, in the
prime-field literature) tag-encoding map over the power-of-two ring `ZMod (2 ^ w)` for
`CslibFrontier.Crypto.Computational.LWE.Trapdoor` (tracked for the Micciancio–Peikert CCA scheme
in #13172). In [MicciancioPeikert2012] (numbering following the IACR ePrint 2011/501 full
version), Section 6.1 (p. 30, citing Desmedt–Frankel 1994 and Fehr 1998) constructs the
companion-matrix ring homomorphism `h : ℤ_q[x] / (f(x)) → ℤ_q^{n × n}` and its unit criterion
modulo every prime divisor of `q`, and Section 6.3 (p. 35) defines the unit-differences tag subset
`U` directly for prime powers `q = p ^ e`; this module specializes that construction to
`p = 2, q = 2 ^ w` via the lifted companion matrix of `f`.

Given a polynomial `f : (ZMod 2)[X]` of degree `n`, a tag `u : Fin n → ZMod 2` is encoded as
`frdMatrix w f u = ∑ i, (u i).val • C ^ i`, where `C` is the companion matrix of `f` in the power
basis of `AdjoinRoot f` lifted entrywise to `ZMod (2 ^ w)`.

Distinct tags have invertible differences `frdMatrix w f u - frdMatrix w f v` whenever `f` is
irreducible of degree `n` (`frdMatrix_sub_isUnit`): at `w = 0`, `ZMod 1` is subsingleton; for
`1 ≤ w`, reducing modulo `2` maps the difference to a nonzero element of the field
`𝔽₂[X] / (f)`, whose determinant is nonzero in `𝔽₂`, and a matrix over `ZMod (2 ^ w)` is a unit
iff its determinant reduces to a unit modulo `2`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.frdMatrix`: full-rank-difference matrix encoding of
  `u : Fin n → ZMod 2`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.leftMulMatrix_adjoinRoot_root`: companion-matrix formula for left
  multiplication by `AdjoinRoot.root f` over any commutative ring.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_zero`: the zero tag maps to the zero matrix.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_eq_sum_pow`: explicit companion-matrix power sum for
  `frdMatrix w f u` when `f.natDegree = n`.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_sub_isUnit`: distinct tags map to matrices with invertible
  difference over `ZMod (2 ^ w)` (`f` irreducible of degree `n`).
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_isUnit`: nonzero tags map to invertible matrices.

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Sections 6.1 and 6.3 (pp. 30 and 35 in IACR ePrint 2011/501).
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Polynomial

private noncomputable def companionMod2 (f : (ZMod 2)[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  if h : f.Monic ∧ f.natDegree = n then
    Matrix.reindex (finCongr h.2) (finCongr h.2)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' h.1).basis (AdjoinRoot.root f))
  else 0

private def liftMod2 (w : ℕ) (x : ZMod 2) : ZMod (2 ^ w) := (x.val : ZMod (2 ^ w))

private noncomputable def companionLift (w : ℕ) (f : (ZMod 2)[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  (companionMod2 f n).map (liftMod2 w)

/-- The full-rank-difference encoding of a tag `u : Fin n → ZMod 2` over `ZMod (2 ^ w)`:
`∑ i, (u i).val • C ^ i`, where `C` is the lifted companion matrix of `f`. -/
noncomputable def frdMatrix (w : ℕ) (f : (ZMod 2)[X]) {n : ℕ} (u : Fin n → ZMod 2) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  ∑ i : Fin n, liftMod2 w (u i) • companionLift w f n ^ (i : ℕ)

section Theorems

variable {w n : ℕ} {f : (ZMod 2)[X]}

private noncomputable def companionHom (hf : f.Monic) (hn : f.natDegree = n) :
    AdjoinRoot f →ₐ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2) :=
  (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) (finCongr hn)).toAlgHom.comp
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis)

private theorem companionMod2_eq (hf : f.Monic) (hn : f.natDegree = n) :
    companionMod2 f n = companionHom hf hn (AdjoinRoot.root f) := by
  rw [companionMod2, dite_eq_left ⟨hf, hn⟩]
  rfl

/-- Left multiplication by `AdjoinRoot.root f` in `AdjoinRoot.powerBasis' hf` is the companion
matrix of `f` over any commutative ring `R`. -/
theorem leftMulMatrix_adjoinRoot_root {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.root f) =
      Matrix.of fun i j : Fin (AdjoinRoot.powerBasis' hf).dim =>
        if j.val + 1 = (AdjoinRoot.powerBasis' hf).dim then -f.coeff i.val
        else if i.val = j.val + 1 then 1 else 0 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have hmin : (AdjoinRoot.powerBasis' hf).minpolyGen = f := by
    set pb := AdjoinRoot.powerBasis' hf
    by_contra hne
    have hlt : (f - pb.minpolyGen).degree < pb.dim := by
      rw [AdjoinRoot.powerBasis'_dim, ← Polynomial.degree_eq_natDegree hf.ne_zero]
      exact Polynomial.degree_sub_lt_left (by
          rw [pb.degree_minpolyGen, AdjoinRoot.powerBasis'_dim,
            Polynomial.degree_eq_natDegree hf.ne_zero])
        hf.ne_zero (by rw [hf.leadingCoeff, pb.minpolyGen_monic.leadingCoeff])
    have hroot : Polynomial.aeval pb.gen (f - pb.minpolyGen) = 0 := by
      rw [map_sub, pb.aeval_minpolyGen, AdjoinRoot.powerBasis'_gen, AdjoinRoot.aeval_eq,
        AdjoinRoot.mk_self, sub_zero]
    exact (pb.dim_le_degree_of_root (sub_ne_zero.mpr (Ne.symm hne)) hroot).not_gt hlt
  simpa only [AdjoinRoot.powerBasis'_gen, hmin] using (AdjoinRoot.powerBasis' hf).leftMulMatrix

/-- Explicit companion-matrix power sum for `frdMatrix w f u` when `f.natDegree = n`. -/
theorem frdMatrix_eq_sum_pow (hn : f.natDegree = n) (u : Fin n → ZMod 2) :
    frdMatrix w f u =
      ∑ i : Fin n, ((u i).val : ZMod (2 ^ w)) •
        (Matrix.of fun r c : Fin n =>
          if c.val + 1 = n then ((f.coeff r.val).val : ZMod (2 ^ w))
          else if r.val = c.val + 1 then 1 else 0) ^ (i : ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact Subsingleton.elim _ _
  have hf : f.Monic :=
    (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ (Polynomial.leadingCoeff_ne_zero.2 fun h =>
      hn0 (by rw [← hn, h, natDegree_zero]))
  have hC : companionLift w f n = Matrix.of fun r c : Fin n =>
      if c.val + 1 = n then ((f.coeff r.val).val : ZMod (2 ^ w))
      else if r.val = c.val + 1 then 1 else 0 := by
    subst hn
    ext r c
    rw [companionLift, Matrix.map_apply, companionMod2, dite_eq_left ⟨hf, rfl⟩]
    change liftMod2 w (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hf).basis
      (AdjoinRoot.root f) (finCongr (AdjoinRoot.powerBasis'_dim hf).symm r)
      (finCongr (AdjoinRoot.powerBasis'_dim hf).symm c)) = _
    rw [leftMulMatrix_adjoinRoot_root hf]
    simp only [Matrix.of_apply, AdjoinRoot.powerBasis'_dim, finCongr_apply, Fin.val_cast,
      CharTwo.neg_eq]
    split_ifs <;> simp only [liftMod2, ZMod.val_one, Nat.cast_one, ZMod.val_zero, Nat.cast_zero]
  rw [frdMatrix, hC]
  rfl

/-- The zero tag is encoded by the zero matrix. -/
@[simp] theorem frdMatrix_zero : frdMatrix w f (0 : Fin n → ZMod 2) = 0 := by
  simp only [frdMatrix, Pi.zero_apply, liftMod2, ZMod.val_zero, Nat.cast_zero, zero_smul,
    Finset.sum_const_zero]

private theorem castHom_liftMod2 (hw : 1 ≤ w) (x : ZMod 2) :
    ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2) (liftMod2 w x) = x := by
  simp [liftMod2]

private theorem isUnit_of_isUnit_castHom (hw : 1 ≤ w) (d : ZMod (2 ^ w))
    (hd : IsUnit (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2) d)) : IsUnit d := by
  rw [← ZMod.natCast_zmod_val d] at hd ⊢
  rw [map_natCast] at hd
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega)]
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff] at hd
  exact hd

private theorem sum_smul_root_pow_ne_zero (hf : f.Monic) {c : Fin f.natDegree → ZMod 2}
    (hc : c ≠ 0) :
    ∑ i : Fin f.natDegree, c i • AdjoinRoot.root f ^ (i : ℕ) ≠ 0 := by
  intro h
  apply hc
  have hli := (AdjoinRoot.powerBasis' hf).basis.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  funext i
  refine hli c (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h) i
  rw [(AdjoinRoot.powerBasis' hf).basis_eq_pow]
  rfl

private theorem map_frdMatrix (hw : 1 ≤ w) (u : Fin n → ZMod 2) :
    (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix (frdMatrix w f u) =
      ∑ i : Fin n, u i • companionMod2 f n ^ (i : ℕ) := by
  set φ := ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)
  have hC : φ.mapMatrix (companionLift w f n) = companionMod2 f n := by
    ext i j; simp [companionLift, φ, castHom_liftMod2 hw]
  rw [frdMatrix, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul φ), ← RingHom.mapMatrix_apply,
    map_pow, hC, castHom_liftMod2 hw]

/-- Unit-difference (FRD) property ([MicciancioPeikert2012], Sections 6.1 and 6.3, pp. 30 and 35
in IACR ePrint 2011/501, specialized to `q = 2 ^ w`): distinct tags `u ≠ v` have encodings with
invertible difference over `ZMod (2 ^ w)` whenever `f` is irreducible over `ZMod 2` of degree `n`.
-/
theorem frdMatrix_sub_isUnit (hirr : Irreducible f) (hn : f.natDegree = n)
    {u v : Fin n → ZMod 2} (huv : u ≠ v) :
    IsUnit (frdMatrix w f u - frdMatrix w f v) := by
  by_cases hw0 : w = 0
  · subst hw0
    have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    exact isUnit_of_subsingleton _
  have hw : 1 ≤ w := Nat.pos_of_ne_zero hw0
  have hf : f.Monic :=
    (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  subst hn
  have := Fact.mk hirr
  set φ := ZMod.castHom (dvd_pow_self 2 hw0) (ZMod 2)
  have himg : φ.mapMatrix (frdMatrix w f u - frdMatrix w f v) =
      companionHom hf rfl (∑ i, (u - v) i • AdjoinRoot.root f ^ (i : ℕ)) := by
    rw [map_sub, map_frdMatrix hw, map_frdMatrix hw, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_pow, ← companionMod2_eq hf rfl, Pi.sub_apply, sub_smul]
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_isUnit_castHom hw
  rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, himg]
  exact (isUnit_iff_ne_zero.mpr (sum_smul_root_pow_ne_zero hf (sub_ne_zero.mpr huv))).map _

/-- A nonzero tag `u ≠ 0` has an invertible FRD encoding over `ZMod (2 ^ w)`. -/
theorem frdMatrix_isUnit (hirr : Irreducible f) (hn : f.natDegree = n)
    {u : Fin n → ZMod 2} (hu : u ≠ 0) : IsUnit (frdMatrix w f u) := by
  simpa [frdMatrix_zero] using frdMatrix_sub_isUnit hirr hn hu

end Theorems

end Cslib.Crypto.LWE.Trapdoor
