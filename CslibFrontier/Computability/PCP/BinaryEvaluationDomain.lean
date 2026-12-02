/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Probability.BitString
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Uniform coordinates in binary polynomial evaluation domains

Read a tape as the coefficients of a binary polynomial, least significant coefficient first,
and map the polynomial into the quotient by a monic modulus. Below the modulus degree, each
evaluation point has a unique such polynomial. This supplies the uniform coordinate decoder
for the binary evaluation domain used in the wrapped de Bruijn construction of
[BenSassonSudan2008], §5.2.
-/

public section

namespace Cslib.PCP

open Polynomial
open scoped Polynomial

/-- Interpret the first `n` bits of a tape as polynomial coefficients in increasing degree,
then reduce modulo `q`. Short tapes are implicitly padded with zero coefficients. -/
@[expose]
noncomputable def decodeBinaryEvaluationPoint (q : (ZMod 2)[X]) (n : ℕ) (tape : List Bool) :
    (degreeLT (ZMod 2) n).map (AdjoinRoot.mkₐ q).toLinearMap :=
  ⟨AdjoinRoot.mk q (polyOfBits (tape.take n)),
    ⟨_, mem_degreeLT.mpr ((degree_polyOfBits_lt _).trans_le
      (Nat.cast_le.mpr (List.length_take_le ..))), rfl⟩⟩

/-- If the modulus is monic and has degree at least `n`, decoding `n` uniform fair bits is
exactly uniform on the degree-bounded evaluation domain. -/
theorem uniformList_map_decodeBinaryEvaluationPoint {q : (ZMod 2)[X]} (hq : q.Monic)
    {n : ℕ} (hn : n ≤ q.natDegree)
    [Fintype ((degreeLT (ZMod 2) n).map (AdjoinRoot.mkₐ q).toLinearMap)] :
    (BitString.uniformList n).map (decodeBinaryEvaluationPoint q n) =
      Probability.PMF.uniformOfFintype
        ((degreeLT (ZMod 2) n).map (AdjoinRoot.mkₐ q).toLinearMap) := by
  let domain := degreeLT (ZMod 2) n
  let f := (AdjoinRoot.mkₐ q).toLinearMap
  have hinj : Function.Injective (f.domRestrict domain) := by
    intro a b hab
    have hsmall (p : domain) : (p : (ZMod 2)[X]).degree < q.degree :=
      (mem_degreeLT.mp p.property).trans_le (by
        rw [degree_eq_natDegree hq.ne_zero]
        exact_mod_cast hn)
    change AdjoinRoot.mk q (a : (ZMod 2)[X]) = AdjoinRoot.mk q (b : (ZMod 2)[X]) at hab
    exact Subtype.ext (by
      simpa only [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hq).mpr (hsmall a),
        (modByMonic_eq_self_iff hq).mpr (hsmall b)] using
          congrArg (AdjoinRoot.modByMonicHom hq) hab)
  let polynomial : (Fin n → Bool) ≃ domain :=
    (Equiv.piCongrRight fun _ : Fin n => BitString.bitEquiv.symm).trans
      (degreeLTEquiv (ZMod 2) n).symm.toEquiv
  let evaluation : domain ≃ ↥(domain.map f) :=
    ((LinearEquiv.ofInjective (f.domRestrict domain) hinj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))).toEquiv
  have hdecode (bits : Fin n → Bool) :
      decodeBinaryEvaluationPoint q n (List.ofFn bits) = evaluation (polynomial bits) := by
    have hdeg : (polyOfBits (List.ofFn bits)).degree < n := by
      simpa only [List.length_ofFn] using degree_polyOfBits_lt (List.ofFn bits)
    have hcoeff : degreeLTEquiv (ZMod 2) n
        ⟨polyOfBits (List.ofFn bits), mem_degreeLT.mpr hdeg⟩ =
        fun i => BitString.bitEquiv.symm (bits i) := by
      funext i
      change (polyOfBits (List.ofFn bits)).coeff i = _
      rw [coeff_polyOfBits, List.getD_ofFn]
    have hpoly :
        (⟨polyOfBits (List.ofFn bits), mem_degreeLT.mpr hdeg⟩ : domain) =
          polynomial bits := by
      apply (degreeLTEquiv (ZMod 2) n).injective
      rw [hcoeff]
      exact ((degreeLTEquiv (ZMod 2) n).apply_symm_apply _).symm
    apply Subtype.ext
    change AdjoinRoot.mk q (polyOfBits ((List.ofFn bits).take n)) =
      AdjoinRoot.mk q (polynomial bits : (ZMod 2)[X])
    have htake : (List.ofFn bits).take n = List.ofFn bits := by
      simpa only [List.length_ofFn] using
        (List.take_length : (List.ofFn bits).take (List.ofFn bits).length = List.ofFn bits)
    rw [htake]
    exact congrArg (fun p : domain => AdjoinRoot.mk q p) hpoly
  rw [BitString.uniformList, PMF.map_comp]
  exact (congrArg (fun g => (Probability.PMF.uniformOfFintype (Fin n → Bool)).map g)
    (funext hdecode)).trans (Probability.PMF.uniformOfFintype_map_equiv
      (polynomial.trans evaluation))

end Cslib.PCP
