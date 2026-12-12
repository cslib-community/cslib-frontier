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

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot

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

* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_zero`: the zero tag maps to the zero matrix.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_eq_sum_pow`: explicit companion-matrix power sum for
  `frdMatrix w f u` when `f` is monic of degree `n`.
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

private theorem companionMod2_apply (hf : f.Monic) (hn : f.natDegree = n) (i j : Fin n) :
    companionMod2 f n i j =
      if j.val + 1 = n then f.coeff i.val else if i.val = j.val + 1 then 1 else 0 := by
  subst hn
  rw [companionMod2, dite_eq_left ⟨hf, rfl⟩]
  set b := (AdjoinRoot.powerBasis' hf).basis
  let i' : Fin (AdjoinRoot.powerBasis' hf).dim := finCongr (AdjoinRoot.powerBasis'_dim hf).symm i
  let j' : Fin (AdjoinRoot.powerBasis' hf).dim := finCongr (AdjoinRoot.powerBasis'_dim hf).symm j
  refine Eq.trans (Algebra.leftMulMatrix_eq_repr_mul b (AdjoinRoot.root f) i' j') ?_
  rw [(AdjoinRoot.powerBasis' hf).basis_eq_pow, AdjoinRoot.powerBasis'_gen, ← pow_succ']
  have hj' : j'.val = j.val := rfl
  have hi' : i'.val = i.val := rfl
  by_cases hlast : j.val + 1 = f.natDegree
  · rw [ite_eq_left hlast, hj', hlast]
    have h0 : AdjoinRoot.mk f (∑ k ∈ Finset.range f.natDegree, C (f.coeff k) * X ^ k +
        C (f.coeff f.natDegree) * X ^ f.natDegree) = 0 := by
      rw [← Finset.sum_range_succ, ← f.as_sum_range_C_mul_X_pow]
      exact AdjoinRoot.mk_self
    rw [hf.coeff_natDegree, map_one, one_mul, map_add, map_sum, map_pow, AdjoinRoot.mk_X] at h0
    have hroot : AdjoinRoot.root f ^ f.natDegree =
        ∑ k : Fin (AdjoinRoot.powerBasis' hf).dim, f.coeff k.val • b k := by
      rw [eq_neg_of_add_eq_zero_right h0, ← Finset.sum_neg_distrib, ← AdjoinRoot.powerBasis'_dim hf,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      change -(algebraMap (ZMod 2) (AdjoinRoot f) (f.coeff k.val) * AdjoinRoot.root f ^ k.val) = _
      rw [← Algebra.smul_def, ← neg_smul, CharTwo.neg_eq]
      exact congrArg (f.coeff k.val • ·)
        (by simpa only [AdjoinRoot.powerBasis'_gen] using
          ((AdjoinRoot.powerBasis' hf).basis_eq_pow k).symm)
    rw [hroot, map_sum]
    simp [b.repr_self, Finsupp.single_apply, hi']
  · have hlt : j'.val + 1 < (AdjoinRoot.powerBasis' hf).dim := by
      rw [hj', AdjoinRoot.powerBasis'_dim hf]
      omega
    rw [ite_eq_right hlast]
    have hbnext : AdjoinRoot.root f ^ (j'.val + 1) = b ⟨j'.val + 1, hlt⟩ := by
      simpa only [AdjoinRoot.powerBasis'_gen] using
        ((AdjoinRoot.powerBasis' hf).basis_eq_pow ⟨j'.val + 1, hlt⟩).symm
    rw [hbnext, b.repr_self, Finsupp.single_apply]
    by_cases hij : i.val = j.val + 1
    · have hfin : (⟨j'.val + 1, hlt⟩ : Fin (AdjoinRoot.powerBasis' hf).dim) = i' :=
        Fin.ext (by dsimp only; omega)
      simp only [hij, ↓reduceIte, hfin]
    · have hfin : (⟨j'.val + 1, hlt⟩ : Fin (AdjoinRoot.powerBasis' hf).dim) ≠ i' :=
        fun h => hij (by have := congrArg Fin.val h; dsimp only at this; omega)
      simp only [hij, ↓reduceIte, hfin]

/-- Explicit companion-matrix power sum for `frdMatrix w f u` when `f` is monic of degree `n`. -/
theorem frdMatrix_eq_sum_pow (hf : f.Monic) (hn : f.natDegree = n) (u : Fin n → ZMod 2) :
    frdMatrix w f u =
      ∑ i : Fin n, ((u i).val : ZMod (2 ^ w)) •
        (Matrix.of fun r c : Fin n =>
          if c.val + 1 = n then ((f.coeff r.val).val : ZMod (2 ^ w))
          else if r.val = c.val + 1 then 1 else 0) ^ (i : ℕ) := by
  have hC : companionLift w f n = Matrix.of fun r c : Fin n =>
      if c.val + 1 = n then ((f.coeff r.val).val : ZMod (2 ^ w))
      else if r.val = c.val + 1 then 1 else 0 := by
    ext r c
    simp only [companionLift, Matrix.map_apply, companionMod2_apply hf hn, Matrix.of_apply]
    split_ifs
    · rfl
    · simp only [liftMod2, ZMod.val_one, Nat.cast_one]
    · simp only [liftMod2, ZMod.val_zero, Nat.cast_zero]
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
