/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.DaBit
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `CslibFrontier.Crypto.Protocols.MPC.DaBit`

Concrete `ZMod 17` (`k = 4`, `m = 3`) and `ZMod 16` / `ZMod 37` unit tests for `DaBit`,
`B2A` conversion (`b2aLocalShare`, `b2aAuthShare`, `b2aProtocol`), `EdaBit` correlations,
`a2bMasked` no-wrap and wrap-around carry identities, exact ring uniformity, statistical flooding
bounds, and negative mismatched-bit witnesses.
-/

public section

namespace CslibFrontierTests.Crypto.MPCDaBit

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.BitString
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped Cslib.Probability.PMF

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def testMkShare {p n : ℕ} (s : Fin n → ZMod p) (m : Fin n → ZMod p) :
    AuthShare p n where
  delta := 0
  valShares := s
  macShares := m

private theorem testMkShare_valid {p n : ℕ} (s : Fin n → ZMod p) (alpha : ZMod p) :
    (testMkShare s (fun i => alpha * s i)).Valid alpha := by
  simp only [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, testMkShare, add_zero]
  rw [Finset.mul_sum]

section ZMod17DaBitAndB2A

private def d17 : DaBit 17 3 where
  arithShares := ![5, 6, 7]
  boolShares := ![1, 1, 1]

example : d17.Consistent := by
  refine ⟨true, ?_, ?_⟩
  · simp only [DaBit.arithSecret, d17, Fin.sum_univ_three]; decide
  · simp only [DaBit.boolSecret, d17, Fin.sum_univ_three]; decide

example : d17 ∈ (ProbComp.eval (sampleDaBit 17 3)).support := by
  rw [mem_support_sampleDaBit_iff]
  refine ⟨true, ?_, ?_⟩
  · simp only [DaBit.arithSecret, d17, Fin.sum_univ_three]; decide
  · simp only [DaBit.boolSecret, d17, Fin.sum_univ_three]; decide

private def coalition17 : Finset (Fin 3) := {0, 1}

private theorem coalition17_ne_univ : coalition17 ≠ Finset.univ := by
  intro h
  have h2 : (2 : Fin 3) ∈ coalition17 := h ▸ Finset.mem_univ _
  simp [coalition17] at h2

example :
    (ProbComp.eval (sampleDaBit 17 3)).map
        (fun d => (coalition17.restrict d.arithShares, coalition17.restrict d.boolShares)) =
      PMF.uniformOfFintype (((i : coalition17) → ZMod 17) × ((i : coalition17) → ZMod 2)) :=
  eval_restrict_sampleDaBit coalition17 coalition17_ne_univ

private def xTrueShares : Fin 3 → ZMod 2 := ![1, 0, 0]
private def xFalseShares : Fin 3 → ZMod 2 := ![1, 1, 0]

example :
    let x := bitEquiv (∑ i : Fin 3, xFalseShares i)
    ∑ i : Fin 3, b2aLocalShare (xor x true) i (d17.arithShares i) = (x.toNat : ZMod 17) :=
  sum_b2aLocalShare_eq xFalseShares d17.arithShares true
    (by simp only [d17, Fin.sum_univ_three]; decide)

example :
    (if true then 1 - (1 : ZMod 17) else 1) =
      ((true).toNat : ZMod 17) + 1 - 2 * ((true).toNat : ZMod 17) * 1 :=
  b2aFormula_eq_poly true 1

private def alpha17 : ZMod 17 := 9
private def sb17 : AuthShare 17 3 :=
  testMkShare d17.arithShares (fun i => alpha17 * d17.arithShares i)

example : (b2aAuthShare (xor false true) sb17).Valid alpha17 :=
  Valid.b2aAuthShare _ (testMkShare_valid _ alpha17)

example : (b2aAuthShare (xor false true) sb17).secret = ((false).toNat : ZMod 17) :=
  secret_b2aAuthShare_eq false true
    (by simp only [sb17, testMkShare, AuthShare.secret, d17, Fin.sum_univ_three]; decide)

example {res}
    (hres : res ∈ ((b2aProtocol 17 3).evalWith (daBitWorld 17 3) xTrueShares).support) :
    (∑ i : Fin 3, res.snd i) = 1 := by
  have h := sum_output_b2aProtocol xTrueShares hres
  have hx : bitEquiv (∑ i : Fin 3, xTrueShares i) = true := by
    simp only [xTrueShares, Fin.sum_univ_three]; decide
  rw [hx] at h
  exact h

example :
    ProbComp.eval
        (idealJoint (b2aFunctionality 17 3) coalition17
          (b2aSim 17 3 coalition17) xTrueShares) =
      (b2aProtocol 17 3).realJoint (daBitWorld 17 3) coalition17 xTrueShares :=
  perfectSemiHonestPrivateProper_b2aProtocol 17 3 coalition17 coalition17_ne_univ xTrueShares

end ZMod17DaBitAndB2A

section ZMod17EdaBitAndA2B

private def r4Bits : BitString 4 := ![true, false, true, false]

private def e17 : EdaBit 17 4 3 where
  arithShares := ![10, 12, 0]
  bitShares j := if r4Bits j then ![1, 0, 0] else ![0, 0, 0]

example : (equivFin 4 r4Bits : ℕ) = 5 := by
  simp only [r4Bits, val_equivFin_eq_sum, Fin.sum_univ_four]
  decide

example : bitsToZMod 17 r4Bits = 5 := by
  rw [bitsToZMod_eq_sum]
  simp only [r4Bits, Fin.sum_univ_four]
  decide

example : e17.Consistent := by
  rw [EdaBit.consistent_iff_sum]
  have hbits : e17.bits = r4Bits := by
    ext j
    simp only [EdaBit.bits, e17, r4Bits, Fin.sum_univ_three]
    fin_cases j <;> decide
  rw [hbits]
  simp only [EdaBit.arithSecret, e17, r4Bits, Fin.sum_univ_three, Fin.sum_univ_four]
  decide

example :
    (ProbComp.eval (sampleEdaBit 17 4 3)).map
        (fun e =>
          (coalition17.restrict e.arithShares, fun j => coalition17.restrict (e.bitShares j))) =
      PMF.uniformOfFintype
        (((i : coalition17) → ZMod 17) × (Fin 4 → (i : coalition17) → ZMod 2)) :=
  eval_restrict_sampleEdaBit coalition17 coalition17_ne_univ

example :
    ((equivFin 4 (a2bMasked ((9 : ZMod 17) + bitsToZMod 17 r4Bits) r4Bits) : ℕ) : ZMod 16) =
      (9 : ZMod 16) :=
  a2bMasked_add_zmod_pow_two (q := 17) (k := 4) (x := 9) r4Bits
    (by simp only [r4Bits, val_equivFin_eq_sum, Fin.sum_univ_four]; decide)

example :
    let c : ZMod 17 := (14 : ZMod 17) + bitsToZMod 17 r4Bits
    (c.val : ℤ) + (if c.val < (equivFin 4 r4Bits : ℕ) then (17 : ℤ) else 0) -
      (equivFin 4 r4Bits : ℕ) = 14 :=
  a2bMasked_add_wrap_int (q := 17) (k := 4) (x := 14) r4Bits (by decide)
    (by simp only [r4Bits, val_equivFin_eq_sum, Fin.sum_univ_four]; decide)

example :
    (((3 : ZMod 17) - bitsToZMod 17 r4Bits).val : ℤ) + (equivFin 4 r4Bits : ℕ) -
      (if 3 < (equivFin 4 r4Bits : ℕ) then (17 : ℤ) else 0) = 3 :=
  a2bMasked_sub_wrap_int (q := 17) (k := 4) (x := 3) r4Bits (by decide)
    (by simp only [r4Bits, val_equivFin_eq_sum, Fin.sum_univ_four]; decide)

example :
    (PMF.uniformOfFintype (BitString 4)).map (fun r => (9 : ZMod 16) + bitsToZMod 16 r) =
      PMF.uniformOfFintype (ZMod 16) :=
  eval_map_add_bitsToZMod_pow_two 4 9

example :
    dist
        ((PMF.uniformOfFintype (BitString 4)).map (fun r => (3 : ZMod 37) + bitsToZMod 37 r))
        ((PMF.uniformOfFintype (BitString 4)).map (fun r => bitsToZMod 37 r)) <
      ((2 ^ 2 : ℕ) : ℝ)⁻¹ :=
  dist_add_bitsToZMod_lt_inv_pow (q := 37) (k := 2) (s := 2) (x := 3) (by decide) (by decide)

end ZMod17EdaBitAndA2B

section NegativeWitnesses

private def badDaBit : DaBit 17 3 where
  arithShares := ![0, 0, 0]
  boolShares := ![1, 0, 0]

example : ¬ badDaBit.Consistent := by
  rw [DaBit.consistent_iff]
  have hbit : badDaBit.bit = true := by
    simp only [DaBit.bit, DaBit.boolSecret, badDaBit, Fin.sum_univ_three]; decide
  have ha : badDaBit.arithSecret = 0 := by
    simp only [DaBit.arithSecret, badDaBit, Fin.sum_univ_three]; decide
  rw [hbit, ha]
  decide

example : badDaBit ∉ (ProbComp.eval (sampleDaBit 17 3)).support := by
  rw [mem_support_sampleDaBit_iff]
  rw [DaBit.consistent_iff]
  have hbit : badDaBit.bit = true := by
    simp only [DaBit.bit, DaBit.boolSecret, badDaBit, Fin.sum_univ_three]; decide
  have ha : badDaBit.arithSecret = 0 := by
    simp only [DaBit.arithSecret, badDaBit, Fin.sum_univ_three]; decide
  rw [hbit, ha]
  decide

private def badEdaBit : EdaBit 17 4 3 where
  arithShares := ![6, 0, 0]
  bitShares j := if r4Bits j then ![1, 0, 0] else ![0, 0, 0]

example : ¬ badEdaBit.Consistent := by
  rw [EdaBit.consistent_iff_sum]
  have hbits : badEdaBit.bits = r4Bits := by
    ext j
    simp only [EdaBit.bits, badEdaBit, r4Bits, Fin.sum_univ_three]
    fin_cases j <;> decide
  rw [hbits]
  simp only [EdaBit.arithSecret, badEdaBit, r4Bits, Fin.sum_univ_three, Fin.sum_univ_four]
  decide

example : badEdaBit ∉ (ProbComp.eval (sampleEdaBit 17 4 3)).support :=
  mt consistent_of_mem_support_sampleEdaBit (by
    rw [EdaBit.consistent_iff_sum]
    have hbits : badEdaBit.bits = r4Bits := by
      ext j
      simp only [EdaBit.bits, badEdaBit, r4Bits, Fin.sum_univ_three]
      fin_cases j <;> decide
    rw [hbits]
    simp only [EdaBit.arithSecret, badEdaBit, r4Bits, Fin.sum_univ_three, Fin.sum_univ_four]
    decide)

end NegativeWitnesses

end CslibFrontierTests.Crypto.MPCDaBit
