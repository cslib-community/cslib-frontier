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
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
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

* `Cslib.Crypto.LWE.Trapdoor.companionMatrix`: explicit computable companion matrix of `f` over
  `ZMod 2`.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix`: full-rank-difference matrix encoding of
  `u : Fin n → ZMod 2`.
* `Cslib.Crypto.LWE.Trapdoor.henselStep`: quadratic Newton–Hensel matrix inversion step
  `Y ↦ Y * (2 - H * Y)` over `ZMod (2 ^ w)`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_zero`: the zero tag maps to the zero matrix.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_eq_sum_companionMatrix`: explicit formula for `frdMatrix`
  in terms of `companionMatrix` when `f.natDegree = n`.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_sub_isUnit`: distinct tags map to matrices with invertible
  difference over `ZMod (2 ^ w)` (`f` irreducible of degree `n`).
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_isUnit`: nonzero tags map to invertible matrices.
* `Cslib.Crypto.LWE.Trapdoor.frdMatrix_sub_mul_pow_two_sub_two_mod2`: Fermat inverse
  `A * A ^ (2 ^ n - 2) = 1` over `ZMod 2` for distinct FRD tags.
* `Cslib.Crypto.LWE.Trapdoor.mul_henselStep_iterate_eq_one`: `w` Hensel steps lift any mod-2
  right inverse to an exact right inverse over `ZMod (2 ^ w)`.

## References

* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Sections 6.1 and 6.3 (pp. 30 and 35 in IACR ePrint 2011/501).
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Polynomial

/-- The explicit companion matrix of `f : (ZMod 2)[X]` in dimension `n`: column `j < n - 1` shifts
basis vector `j` to `j + 1`, and the last column `j = n - 1` holds the coefficients `f.coeff i`. -/
@[expose] def companionMatrix (f : (ZMod 2)[X]) (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if j.val + 1 = i.val then 1 else if j.val + 1 = n then f.coeff i.val else 0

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

private theorem map_frdMatrix_sub_eq_companionHom {f : (ZMod 2)[X]} (hf : f.Monic)
    (hw : 1 ≤ w) (u v : Fin f.natDegree → ZMod 2) :
    (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix
        (frdMatrix w f u - frdMatrix w f v) =
      companionHom hf rfl (∑ i, (u - v) i • AdjoinRoot.root f ^ (i : ℕ)) := by
  rw [map_sub, map_frdMatrix hw, map_frdMatrix hw, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_pow, ← companionMod2_eq hf rfl, Pi.sub_apply, sub_smul]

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
  rw [Matrix.isUnit_iff_isUnit_det]
  apply isUnit_of_isUnit_castHom hw
  rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, map_frdMatrix_sub_eq_companionHom hf hw]
  exact (isUnit_iff_ne_zero.mpr (sum_smul_root_pow_ne_zero hf (sub_ne_zero.mpr huv))).map _

/-- A nonzero tag `u ≠ 0` has an invertible FRD encoding over `ZMod (2 ^ w)`. -/
theorem frdMatrix_isUnit (hirr : Irreducible f) (hn : f.natDegree = n)
    {u : Fin n → ZMod 2} (hu : u ≠ 0) : IsUnit (frdMatrix w f u) := by
  simpa [frdMatrix_zero] using frdMatrix_sub_isUnit hirr hn hu

private theorem companionMod2_eq_companionMatrix (hf : f.Monic) (hn : f.natDegree = n) :
    companionMod2 f n = companionMatrix f n := by
  subst hn
  let pb := AdjoinRoot.powerBasis' hf
  have hdim : pb.dim = f.natDegree := AdjoinRoot.powerBasis'_dim hf
  have h1 (j : Fin f.natDegree) :
      ∑ i : Fin f.natDegree, companionMod2 f f.natDegree i j • AdjoinRoot.root f ^ i.val =
        AdjoinRoot.root f ^ (j.val + 1) := by
    let j' : Fin pb.dim := finCongr hdim.symm j
    have hrepr : ∑ i : Fin pb.dim, pb.basis.repr (AdjoinRoot.root f * pb.basis j') i • pb.basis i =
        AdjoinRoot.root f ^ (j.val + 1) :=
      (pb.basis.sum_repr _).trans <| by
        rw [pb.basis_eq_pow, AdjoinRoot.powerBasis'_gen, show j'.val = j.val from rfl, pow_succ']
    rw [← hrepr, ← Equiv.sum_comp (finCongr hdim.symm)]
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) ?_ ?_
    · rw [show companionMod2 f f.natDegree i j =
          Algebra.leftMulMatrix pb.basis (AdjoinRoot.root f) (finCongr hdim.symm i) j' by
        rw [companionMod2, dite_eq_left ⟨hf, rfl⟩]
        rfl]
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rfl
    · rw [pb.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
      rfl
  have h2 (j : Fin f.natDegree) :
      ∑ i : Fin f.natDegree, companionMatrix f f.natDegree i j • AdjoinRoot.root f ^ i.val =
        AdjoinRoot.root f ^ (j.val + 1) := by
    by_cases hj : j.val + 1 < f.natDegree
    · rw [Finset.sum_eq_single (⟨j.val + 1, hj⟩ : Fin f.natDegree)]
      · simp [companionMatrix]
      · intro i _ hi
        simp [companionMatrix, show j.val + 1 ≠ i.val from fun h => hi (Fin.ext h.symm),
          ne_of_lt hj]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · have hjeq : j.val + 1 = f.natDegree := by omega
      have hcol (i : Fin f.natDegree) : companionMatrix f f.natDegree i j = f.coeff i.val := by
        rw [companionMatrix, ite_eq_right (by omega : j.val + 1 ≠ i.val), ite_eq_left hjeq]
      have haeval : ∑ k ∈ Finset.range (f.natDegree + 1),
          f.coeff k • AdjoinRoot.root f ^ k = 0 := by
        have h0 : Polynomial.aeval (AdjoinRoot.root f)
            (∑ k ∈ Finset.range (f.natDegree + 1), C (f.coeff k) * X ^ k) = 0 := by
          rw [← f.as_sum_range_C_mul_X_pow]
          simp [Polynomial.aeval_def]
        simpa only [map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def] using h0
      rw [Finset.sum_range_succ, hf.coeff_natDegree, one_smul] at haeval
      have hneg : -(AdjoinRoot.root f ^ f.natDegree) = AdjoinRoot.root f ^ f.natDegree := by
        rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]
      simp only [hcol, hjeq, Fin.sum_univ_eq_sum_range (fun k => f.coeff k • AdjoinRoot.root f ^ k)]
      exact (eq_neg_of_add_eq_zero_left haeval).trans hneg
  ext i j
  have hdiff : ∑ k : Fin f.natDegree,
      (companionMod2 f f.natDegree k j - companionMatrix f f.natDegree k j) •
        AdjoinRoot.root f ^ k.val = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1 j, h2 j, sub_self]
  by_contra hne
  exact sum_smul_root_pow_ne_zero hf (fun h => hne (sub_eq_zero.mp (congrFun h i))) hdiff

/-- Explicit computable formula for `frdMatrix` in terms of `companionMatrix` whenever
`f.natDegree = n`. -/
theorem frdMatrix_eq_sum_companionMatrix (hn : f.natDegree = n) (u : Fin n → ZMod 2) :
    frdMatrix w f u =
      ∑ i : Fin n, ((u i).val : ZMod (2 ^ w)) •
        ((companionMatrix f n).map fun x => (x.val : ZMod (2 ^ w))) ^ (i : ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact Subsingleton.elim _ _
  have hf0 : f ≠ 0 := fun h => hn0 (by rw [← hn, h, natDegree_zero])
  have hf : f.Monic :=
    (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ (Polynomial.leadingCoeff_ne_zero.2 hf0)
  simp only [frdMatrix, companionLift, liftMod2, companionMod2_eq_companionMatrix hf hn]
  rfl

/-- Over `ZMod 2`, the mod-2 reduction `A` of any distinct-tag FRD difference satisfies Fermat's
inverse identity `A * A ^ (2 ^ n - 2) = 1` whenever `f` is irreducible of degree `n`. -/
theorem frdMatrix_sub_mul_pow_two_sub_two_mod2 (hirr : Irreducible f) (hn : f.natDegree = n)
    (hw : 1 ≤ w) {u v : Fin n → ZMod 2} (huv : u ≠ v) :
    let φ := ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)
    let A := φ.mapMatrix (frdMatrix w f u - frdMatrix w f v)
    A * A ^ (2 ^ n - 2) = 1 := by
  have hf : f.Monic :=
    (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  subst hn
  have := Fact.mk hirr
  let _ : Fintype (AdjoinRoot f) :=
    Fintype.ofEquiv (Fin f.natDegree → ZMod 2)
      (AdjoinRoot.powerBasis' hf).basis.equivFun.symm.toEquiv
  set x : AdjoinRoot f := ∑ i, (u - v) i • AdjoinRoot.root f ^ (i : ℕ)
  have hx : x ≠ 0 := sum_smul_root_pow_ne_zero hf (sub_ne_zero.mpr huv)
  have hcard : Fintype.card (AdjoinRoot f) = 2 ^ f.natDegree := by
    let e := (AdjoinRoot.powerBasis' hf).basis.equivFun
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      AdjoinRoot.powerBasis'_dim]
  have hfermat : x ^ (2 ^ f.natDegree - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  have hdeg : 1 ≤ f.natDegree := hirr.natDegree_pos
  have hpow2 : 2 ≤ 2 ^ f.natDegree := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ f.natDegree := Nat.pow_le_pow_right (by norm_num) hdeg
  have hmul : x * x ^ (2 ^ f.natDegree - 2) = 1 := by
    rw [← pow_succ', show (2 ^ f.natDegree - 2) + 1 = 2 ^ f.natDegree - 1 by omega, hfermat]
  dsimp only
  rw [map_frdMatrix_sub_eq_companionHom hf hw, ← map_pow, ← map_mul, hmul, map_one]

/-- One quadratic Newton–Hensel matrix inversion step `Y ↦ Y * (2 - H * Y)` over `ZMod (2 ^ w)`. -/
@[expose] def henselStep (H Y : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
  Y * (2 - H * Y)

private theorem one_sub_mul_henselStep (H Y : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    1 - H * henselStep H Y = (1 - H * Y) ^ 2 := by
  rw [henselStep, show (2 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) = 1 + 1 from
    one_add_one_eq_two.symm]
  simp only [sq, mul_add, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
  abel

private theorem one_sub_mul_henselStep_iterate (H Y₀ : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (k : ℕ) :
    1 - H * (henselStep H)^[k] Y₀ = (1 - H * Y₀) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', one_sub_mul_henselStep, ih, ← pow_mul, ← pow_succ]

/-- Quadratic Hensel lifting over `ZMod (2 ^ w)`: if `H * Y₀ ≡ 1 (mod 2)` (vacuous when `w = 0`),
then `w` iterations of `henselStep H` produce an exact right inverse `H * Y_w = 1` over
`ZMod (2 ^ w)`. -/
theorem mul_henselStep_iterate_eq_one (H Y₀ : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (hmod2 : ∀ hw : 1 ≤ w,
      (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix (H * Y₀) = 1) :
    H * (henselStep H)^[w] Y₀ = 1 := by
  by_cases hw0 : w = 0
  · subst hw0
    have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  have hw : 1 ≤ w := Nat.pos_of_ne_zero hw0
  set φ := ZMod.castHom (dvd_pow_self 2 hw0) (ZMod 2)
  set E : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) := 1 - H * Y₀
  have hEmod2 : φ.mapMatrix E = 0 := by
    rw [show E = 1 - H * Y₀ from rfl, map_sub, map_one, hmod2 hw, sub_self]
  let M : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)) :=
    fun i j => (((E i j).val / 2 : ℕ) : ZMod (2 ^ w))
  have hEeq : E = (2 : ZMod (2 ^ w)) • M := by
    ext i j
    have h0 : φ (E i j) = 0 := congrFun (congrFun hEmod2 i) j
    have hval : 2 ∣ (E i j).val := by
      rw [← ZMod.natCast_zmod_val (E i j), map_natCast, ZMod.natCast_eq_zero_iff] at h0
      exact h0
    have hmul : 2 * ((E i j).val / 2) = (E i j).val := Nat.mul_div_cancel' hval
    have hcast := congrArg (fun k : ℕ => (k : ZMod (2 ^ w))) hmul
    change E i j = (2 : ZMod (2 ^ w)) * (((E i j).val / 2 : ℕ) : ZMod (2 ^ w))
    simpa using hcast.symm
  have h2w : (2 : ZMod (2 ^ w)) ^ w = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using CharP.cast_eq_zero (ZMod (2 ^ w)) (2 ^ w)
  have h2pow : (2 : ZMod (2 ^ w)) ^ (2 ^ w) = 0 := by
    have hsplit : (2 : ZMod (2 ^ w)) ^ (2 ^ w) =
        (2 : ZMod (2 ^ w)) ^ (2 ^ w - w) * (2 : ZMod (2 ^ w)) ^ w := by
      rw [← pow_add, Nat.sub_add_cancel Nat.lt_two_pow_self.le]
    rw [hsplit, h2w, mul_zero]
  have hzero : 1 - H * (henselStep H)^[w] Y₀ = 0 := by
    rw [one_sub_mul_henselStep_iterate]
    change E ^ (2 ^ w) = 0
    rw [hEeq, smul_pow, h2pow, zero_smul]
  exact (sub_eq_zero.mp hzero).symm

end Theorems

end Cslib.Crypto.LWE.Trapdoor
