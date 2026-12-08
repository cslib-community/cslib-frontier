/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.RealAlgebraic.CriticalJacobianEvaluation
public import CslibFrontier.Computability.Complexity.RealAlgebraic.QuotientCharacteristicEvaluation
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.TotalDegree

/-!
# Characteristic coefficients of zero-centered critical systems

The zero-centered critical equations are `X i ^ ell + C u * pderiv i F = 0`.
Multiplication by a coordinate or by the deformed objective in their quotient has a
characteristic polynomial whose coefficients can be queried from modular evaluations of `F`.
`zeroObjectiveCoefficientValue` queries the objective coefficients, with a counting bound
in `zeroObjectiveCoefficientValue_mem` and prime-field correctness in
`zeroObjectiveCoefficientValue_eq`.

This adapts `LeanCanny.CountingHierarchy.zeroCoordinateCoefficientValue` at
lean-canny `970f28a5ecefc1327402ade16c068aa4b1b2c183`, the modular specialization
of the coordinate construction in [OpenAI2026CountingHierarchy], Proposition 6.3,
equation (6.11).
Selecting a deformation coefficient and proving coordinate coverage remain open.
The objective coefficients adapt `LeanCanny.CountingHierarchy.ZeroCenterAccess` and
`ZeroCenterCoefficientCorrectness` at the same commit. Evaluating the whole relative
characteristic polynomial remains open under
[#6560](https://github.com/cslib-community/cslib-frontier/issues/6560).
-/

public section

namespace Cslib.Complexity.RealAlgebraic

open Turing.MultiTapeTM ComputableInPolyTime MvPolynomial MvPolynomial.CriticalSystem
  MvPolynomial.PurePower

private noncomputable def zeroCenteredCharacteristicValue (p n d u B k : ℕ)
    (multiplier value : List ℕ → ℕ) : ℕ :=
  let ell := d + 1
  quotientCharacteristicValue p n ell B k multiplier
    (fun z => criticalJacobianValue p n ell u z value)
    (fun j z => modularSub p 0 (u * firstPartialResidue p n j z value))

private theorem zeroCenteredCharacteristicValue_mem {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    (E : Decoder enc) {p n d u B k : α → ℕ} {multiplier value : α × List ℕ → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc encNat) (hu : ComputableInPolyTime u enc encNat)
    (hB : ComputableInPolyTime B enc encNat) (hk : ComputableInPolyTime k enc encNat)
    (hmul : multiplier ∈ CountingFunction (a + 1) (encInstancePoint enc) encNat)
    (hv : value ∈ CountingFunction a (encInstancePoint enc) encNat) :
    (fun w => zeroCenteredCharacteristicValue (p w) (n w) (d w) (u w) (B w) (k w)
      (fun z => multiplier (w, z)) (fun y => value (w, y))) ∈
        CountingFunction (a + 9) enc encNat := by
  let Ept := encProd enc (encList encNat)
  let Eidx := encProd enc (encProd encNat (encList encNat))
  have hJ := criticalJacobianValue_mem (enc := Ept) (Decoder.pair E (Decoder.list Decoder.nat))
    (p := fun q => p q.1) (n := fun q => n q.1) (ell := fun q => d q.1 + 1)
    (u := fun q => u q.1) (z := Prod.snd)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (CountingFunction.preprocess hv (input := encProd Ept (encList encNat))
      (g := fun q => (q.1.1, q.2)) (by polytime))
  have hpartial := firstPartialResidue_mem (enc := Eidx)
    (Decoder.pair E (Decoder.pair Decoder.nat (Decoder.list Decoder.nat)))
    (p := fun q => p q.1) (n := fun q => n q.1) (i := fun q => q.2.1) (z := fun q => q.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (CountingFunction.preprocess hv (input := encProd Eidx (encList encNat))
      (g := fun q => (q.1.1, q.2)) (by polytime))
  have hlow := modularSub_mem
    (CountingFunction.of_polyTime (input := Eidx) (f := fun q => p q.1) (by polytime))
    (CountingFunction.of_polyTime (input := Eidx) (f := fun _ => 0) (by polytime))
    (CountingFunction.nat_mul
      (CountingFunction.of_polyTime (input := Eidx) (f := fun q => u q.1) (by polytime)) hpartial)
  simpa only [zeroCenteredCharacteristicValue, Function.comp_apply, Nat.add_assoc] using
    quotientCharacteristicValue_mem E hp hn (by polytime) hB hk hmul hJ hlow

private theorem zeroCenteredCharacteristicValue_eq {p n B : ℕ} [Fact p.Prime]
    (d : ℕ) (hd : 1 ≤ d) (u k : ℕ) (F v : MvPolynomial (Fin n) (ZMod p))
    (hF : F.totalDegree ≤ d + 1)
    {b : ℕ} (hb : 1 ≤ b) (hvdeg : v.totalDegree ≤ b)
    (hB : (d + 1) ^ n * b + n * d ≤ B) (hcut : (d + 1) * (B + 1) + 1 < p)
    (hdegree : (d + 1) ^ n * (d + 1) ^ n < p - 1)
    (multiplier value : List ℕ → ℕ)
    (hmul : ∀ z, (multiplier z : ZMod p) = eval
      (fun j : Fin n => ((z[j.val]?.getD 0 : ℕ) : ZMod p)) v)
    (hv : ∀ z, (value z : ZMod p) = eval
      (fun j : Fin n => ((z[j.val]?.getD 0 : ℕ) : ZMod p)) F) :
    zeroCenteredCharacteristicValue p n d u B k multiplier value =
      ((multiplicationMatrix (by omega : 1 ≤ d + 1)
        (criticalLower (d + 1) (fun _ => 0) (u : ZMod p) F)
        (criticalLower_degree (d + 1) (by omega) _ _ F hF) v).charpoly.coeff k).val := by
  let r := criticalLower (d + 1) (fun _ => 0) (u : ZMod p) F
  have hr (j : Fin n) : (r j).totalDegree ≤ d :=
    Nat.le_of_lt_succ (criticalLower_degree (d + 1) (by omega) _ _ F hF j)
  have hdim : 1 ≤ (d + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hbpos : 1 ≤ (d + 1) ^ n * b := Nat.mul_le_mul hdim hb
  have hsize : (d + 1) * 2 ≤ (d + 1) * (B + 1) := Nat.mul_le_mul_left _ (by omega)
  have hp : 3 < p := by omega
  have hsmall : F.totalDegree < p - 1 := by omega
  unfold zeroCenteredCharacteristicValue
  refine quotientCharacteristicValue_eq d hd r hr v ?_ hcut hdegree _ _ _
    (fun _ _ => hmul _) ?_ ?_
  · intro m _ hm
    total_degree
    exact (Nat.add_le_add (Nat.mul_le_mul_right b hm) (totalDegree_jacobian_le d r hr)).trans hB
  · intro _ _
    exact criticalJacobianValue_cast F (fun _ => 0) (d + 1) u _ value hsmall hp hv
  · intro j _ _
    rw [modularSub_cast (Fact.out : p.Prime).pos, Nat.cast_zero, Nat.cast_mul,
      firstPartialResidue_cast F j _ value hsmall (by omega) hv]
    simp only [r, criticalLower, zero_pow (by omega : d + 1 ≠ 0), map_sub, map_mul, eval_C]

/-- An addressed characteristic coefficient for coordinate multiplication in the
zero-centered quotient at deformation parameter `u`. Point lists are zero-padded. -/
noncomputable def criticalCoordinateCoefficientValue (p n d u i k : ℕ)
    (value : List ℕ → ℕ) : ℕ :=
  zeroCenteredCharacteristicValue p n d u ((d + 1) ^ n + n * d) k
    (fun z => z[i]?.getD 0 % p) value

/-- The arity is unary, and the modulus, degree parameter, deformation parameter,
coordinate index and coefficient index are binary. Source evaluation at level `a`
gives a coordinate characteristic coefficient query at level `a + 9`. -/
theorem criticalCoordinateCoefficientValue_mem {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    (E : Decoder enc) {p n d u i k : α → ℕ} {value : α × List ℕ → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc encNat) (hu : ComputableInPolyTime u enc encNat)
    (hi : ComputableInPolyTime i enc encNat) (hk : ComputableInPolyTime k enc encNat)
    (hv : value ∈ CountingFunction a (encInstancePoint enc) encNat) :
    (fun w => criticalCoordinateCoefficientValue (p w) (n w) (d w) (u w) (i w) (k w)
      (fun y => value (w, y))) ∈ CountingFunction (a + 9) enc encNat := by
  have hread : ComputableInPolyTime (fun q : α × List ℕ => q.2[i q.1]?.getD 0)
      (encInstancePoint enc) encNat := by
    simpa only [List.getD_eq_getElem?_getD] using
      listGetD_binary 0 (l := Prod.snd) (i := fun q => i q.1) (by polytime) (by polytime)
  have hB : ComputableInPolyTime (fun w => (d w + 1) ^ n w + n w * d w) enc encNat := by
    have : ComputableInPolyTime n enc encNat := unary_to_binary.comp hn
    polytime
  simpa only [criticalCoordinateCoefficientValue, Function.comp_apply] using
    zeroCenteredCharacteristicValue_mem E hp hn hd hu hB hk
      (CountingFunction.of_polyTime (a := a + 1)
        (binary_mod.comp (hread.prod (hp.comp (fst enc (encList encNat)))))) hv

/-- The queried residue is the corresponding characteristic coefficient of multiplication
by `X i` in the actual pure-power quotient over the prime field. -/
theorem criticalCoordinateCoefficientValue_eq {p n : ℕ} [Fact p.Prime]
    (d : ℕ) (hd : 1 ≤ d) (u k : ℕ) (i : Fin n) (F : MvPolynomial (Fin n) (ZMod p))
    (hF : F.totalDegree ≤ d + 1)
    (hcut : (d + 1) * ((d + 1) ^ n + n * d + 1) + 1 < p)
    (hdegree : (d + 1) ^ n * (d + 1) ^ n < p - 1)
    (value : List ℕ → ℕ)
    (hv : ∀ z, (value z : ZMod p) = eval
      (fun j : Fin n => ((z[j.val]?.getD 0 : ℕ) : ZMod p)) F) :
    criticalCoordinateCoefficientValue p n d u i.val k value =
      ((multiplicationMatrix (by omega : 1 ≤ d + 1)
        (criticalLower (d + 1) (fun _ => 0) (u : ZMod p) F)
        (criticalLower_degree (d + 1) (by omega) _ _ F hF) (X i)).charpoly.coeff k).val :=
  zeroCenteredCharacteristicValue_eq d hd u k F (X i) hF (b := 1) le_rfl
    (totalDegree_X_le i) (by simpa only [mul_one] using Nat.le_refl ((d + 1) ^ n + n * d))
    hcut hdegree _ value
    (fun _ => by simp only [ZMod.natCast_mod, eval_X]) hv

/-- An addressed characteristic coefficient for multiplication by the zero-centered deformed
objective at parameter `u`. The point lists supplied to `value` use zero padding. -/
noncomputable def zeroObjectiveCoefficientValue (p n d u k : ℕ) (value : List ℕ → ℕ) : ℕ :=
  zeroCenteredCharacteristicValue p n d u ((d + 1) ^ n * (d + 2) + n * d) k
    (fun z => zeroObjectiveValue p n (d + 1) u z value) value

/-- Uniform source evaluation at level `a` gives objective coefficients at level `a + 9`.
The arity is unary. The modulus, degree parameter, deformation and address are binary. -/
theorem zeroObjectiveCoefficientValue_mem {α : Type} {enc : α ↪ List Bool} {a : ℕ}
    (E : Decoder enc) {p n d u k : α → ℕ} {value : α × List ℕ → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc encNat) (hu : ComputableInPolyTime u enc encNat)
    (hk : ComputableInPolyTime k enc encNat)
    (hv : value ∈ CountingFunction a (encInstancePoint enc) encNat) :
    (fun w => zeroObjectiveCoefficientValue (p w) (n w) (d w) (u w) (k w)
      (fun y => value (w, y))) ∈ CountingFunction (a + 9) enc encNat := by
  have hobj := zeroObjectiveValue_mem (enc := encInstancePoint enc)
    (p := fun q => p q.1) (n := fun q => n q.1)
    (ell := fun q => d q.1 + 1) (u := fun q => u q.1) (z := Prod.snd)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (CountingFunction.preprocess hv (input := encProd (encInstancePoint enc) (encList encNat))
      (g := fun q => (q.1.1, q.2)) (by polytime))
  have hB : ComputableInPolyTime (fun w => (d w + 1) ^ n w * (d w + 2) + n w * d w) enc encNat := by
    have : ComputableInPolyTime n enc encNat := unary_to_binary.comp hn
    polytime
  simpa only [zeroObjectiveCoefficientValue, Function.comp_apply] using
    zeroCenteredCharacteristicValue_mem E hp hn hd hu hB hk
      (CountingFunction.mono (by omega : a ≤ a + 1) hobj) hv

/-- The objective coefficient query returns the residue of the actual zero-centered quotient
characteristic coefficient over the prime field, with the trace interpolation cutoffs. -/
theorem zeroObjectiveCoefficientValue_eq {p n : ℕ} [Fact p.Prime]
    (d : ℕ) (hd : 1 ≤ d) (u k : ℕ) (F : MvPolynomial (Fin n) (ZMod p))
    (hF : F.totalDegree ≤ d + 1)
    (hcut : (d + 1) * ((d + 1) ^ n * (d + 2) + n * d + 1) + 1 < p)
    (hdegree : (d + 1) ^ n * (d + 1) ^ n < p - 1)
    (value : List ℕ → ℕ)
    (hv : ∀ z, (value z : ZMod p) = eval
      (fun j : Fin n => ((z[j.val]?.getD 0 : ℕ) : ZMod p)) F) :
    zeroObjectiveCoefficientValue p n d u k value =
      ((multiplicationMatrix (by omega : 1 ≤ d + 1)
        (criticalLower (d + 1) (fun _ => 0) (u : ZMod p) F)
        (criticalLower_degree (d + 1) (by omega) _ _ F hF)
        (deformedPolynomial (d + 1) (fun _ => 0) (u : ZMod p) F)).charpoly.coeff k).val :=
  zeroCenteredCharacteristicValue_eq d hd u k F _ hF (b := d + 2) (by omega)
    (totalDegree_deformedPolynomial_le (d + 1) _ _ F (hF.trans (by omega))) le_rfl
    hcut hdegree _ value (fun z => zeroObjectiveValue_cast F (d + 1) u (by omega) z value hv) hv

end Cslib.Complexity.RealAlgebraic
