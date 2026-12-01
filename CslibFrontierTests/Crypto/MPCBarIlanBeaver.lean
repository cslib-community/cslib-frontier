/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests for `CslibFrontier.Crypto.Protocols.MPC.BarIlanBeaver`

Concrete `ZMod 7` and `ZMod 11` unit tests for Bar-Ilan–Beaver secure inversion, `k = 4`
unbounded fan-in and prefix products, SPDZ `AuthShare` lifting, `MPC.Basic` `invProtocol`
correctness and privacy, and negative zero-input / zero-mask witnesses.
-/

public section

namespace CslibFrontierTests.Crypto.MPCBarIlanBeaver

open Cslib Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.SPDZ
open Cslib.Crypto.Protocols.MPC.BarIlanBeaver

instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def testMkShare {p n : ℕ} (s : Fin n → ZMod p) (m : Fin n → ZMod p) :
    AuthShare p n where
  delta := 0
  valShares := s
  macShares := m

private theorem testMkShare_valid {p n : ℕ} (s : Fin n → ZMod p) (alpha : ZMod p) :
    (testMkShare s (fun i => alpha * s i)).Valid alpha := by
  simp only [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, testMkShare, add_zero]
  rw [Finset.mul_sum]

section ZMod7Inversion

private def x7 : Fin 3 → ZMod 7 := ![2, 1, 2]
private def r7Unit : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
private def r7Shares : Fin 3 → ZMod 7 := ![4, 5, 1]

example : (∑ i : Fin 3, x7 i) = 5 := by
  simp only [x7, Fin.sum_univ_three]; decide

example : (∑ i : Fin 3, r7Shares i) = (r7Unit : ZMod 7) := by
  simp only [r7Shares, r7Unit, Units.val_mk0, Fin.sum_univ_three]; decide

example :
    ∑ i : Fin 3, invLocalShare ((∑ j : Fin 3, x7 j) * (r7Unit : ZMod 7)) (r7Shares i) =
      (∑ j : Fin 3, x7 j)⁻¹ :=
  sum_invLocalShare_eq_inv x7 r7Shares r7Unit
    (by simp only [x7, Fin.sum_univ_three]; decide)
    (by simp only [r7Shares, r7Unit, Units.val_mk0, Fin.sum_univ_three]; decide)

example : (∑ i : Fin 3, invLocalShare ((5 : ZMod 7) * 3) (r7Shares i)) = (3 : ZMod 7) := by
  have h15 : (5 : ZMod 7) * 3 = 1 := by decide
  simp only [invLocalShare, h15, inv_one, one_mul, r7Shares, Fin.sum_univ_three]
  decide

example :
    (PMF.uniformOfFintype (ZMod 7)ˣ).map
        (fun r : (ZMod 7)ˣ => Units.mk0 (5 : ZMod 7) (by decide) * r) =
      PMF.uniformOfFintype (ZMod 7)ˣ :=
  eval_map_mul_unit_eq_uniform (F := ZMod 7) (by decide)

private def alpha7 : ZMod 7 := 4
private def sr7 : AuthShare 7 3 :=
  testMkShare ![4, 5, 1] (fun i => alpha7 * (![4, 5, 1] : Fin 3 → ZMod 7) i)
private def sx7 : AuthShare 7 3 :=
  testMkShare ![2, 1, 2] (fun i => alpha7 * (![2, 1, 2] : Fin 3 → ZMod 7) i)
private def sa7 : AuthShare 7 3 :=
  testMkShare ![1, 2, 3] (fun i => alpha7 * (![1, 2, 3] : Fin 3 → ZMod 7) i)
private def sb7 : AuthShare 7 3 :=
  testMkShare ![2, 0, 4] (fun i => alpha7 * (![2, 0, 4] : Fin 3 → ZMod 7) i)
private def sc7 : AuthShare 7 3 :=
  testMkShare ![5, 1, 2] (fun i => alpha7 * (![5, 1, 2] : Fin 3 → ZMod 7) i)

example : (invOnline ((5 : ZMod 7) * 3) sr7).Valid alpha7 :=
  Valid.invOnline _ (testMkShare_valid _ alpha7)

example : (invOnline ((5 : ZMod 7) * 3) sr7).secret = (5 : ZMod 7)⁻¹ :=
  secret_invOnline_eq_inv (p := 7) (n := 3) (x := 5) (r := 3) (by decide) (by decide)
    (by simp only [sr7, testMkShare, AuthShare.secret, Fin.sum_univ_three]; decide)

example : (invViaTriple sx7 sr7 sa7 sb7 sc7).Valid alpha7 :=
  Valid.invViaTriple (testMkShare_valid _ alpha7)

example : (invViaTriple sx7 sr7 sa7 sb7 sc7).secret = sx7.secret⁻¹ :=
  secret_invViaTriple_eq_inv (p := 7) (n := 3)
    (by simp only [sx7, testMkShare, AuthShare.secret, Fin.sum_univ_three]; decide)
    (by simp only [sr7, testMkShare, AuthShare.secret, Fin.sum_univ_three]; decide)
    (by simp only [sa7, sb7, sc7, testMkShare, AuthShare.secret, Fin.sum_univ_three]; decide)

example : (invViaTriple sx7 sr7 sa7 sb7 sc7).secret = 3 := by
  have hsx : sx7.secret = 5 := by
    simp only [sx7, testMkShare, AuthShare.secret, Fin.sum_univ_three]; decide
  have hsec : (invViaTriple sx7 sr7 sa7 sb7 sc7).secret = sx7.secret⁻¹ :=
    secret_invViaTriple_eq_inv (p := 7) (n := 3)
      (by rw [hsx]; decide)
      (by simp only [sr7, testMkShare, AuthShare.secret, Fin.sum_univ_three]; decide)
      (by simp only [sa7, sb7, sc7, testMkShare, AuthShare.secret, Fin.sum_univ_three]; decide)
  rw [hsec, hsx]
  exact inv_eq_of_mul_eq_one_right (by decide)

private def coalition7 : Finset (Fin 3) := {0, 1}

example {res}
    (hres : res ∈ ((invProtocol (ZMod 7) 3).evalWith (invWorld (ZMod 7) 3) x7).support) :
    (∑ i : Fin 3, res.snd i) = 3 := by
  have hx5 : (∑ i : Fin 3, x7 i) = 5 := by
    simp only [x7, Fin.sum_univ_three]; decide
  have h := sum_output_invProtocol x7 (by rw [hx5]; decide) hres
  rw [hx5] at h
  exact h.trans (inv_eq_of_mul_eq_one_right (by decide))

example :
    ProbComp.eval
        (idealJoint (invFunctionality (ZMod 7) 3) coalition7
          (invSim (ZMod 7) 3 coalition7) x7) =
      (invProtocol (ZMod 7) 3).realJoint (invWorld (ZMod 7) 3) coalition7 x7 :=
  idealJoint_eq_realJoint_invProtocol coalition7
    (by
      intro h
      have h2 : (2 : Fin 3) ∈ coalition7 := h ▸ Finset.mem_univ _
      simp [coalition7] at h2)
    x7 (by simp only [x7, Fin.sum_univ_three]; decide)

end ZMod7Inversion

section ZMod11PrefixProducts

private def a11 : Fin 4 → ZMod 11 := ![2, 3, 5, 7]
private def a11Units : Fin 4 → (ZMod 11)ˣ := fun i =>
  Units.mk0 (a11 i) (by fin_cases i <;> dsimp only [a11] <;> decide)
private def r11 : Fin 4 → (ZMod 11)ˣ := fun i =>
  match i with
  | 0 => Units.mk0 (2 : ZMod 11) (by decide)
  | 1 => Units.mk0 (4 : ZMod 11) (by decide)
  | 2 => Units.mk0 (6 : ZMod 11) (by decide)
  | 3 => Units.mk0 (8 : ZMod 11) (by decide)

example (i : Fin 4) :
    prefixProd (blindedRatio a11 r11) i * ((r11 i)⁻¹ : (ZMod 11)ˣ) = prefixProd a11 i :=
  prefixProd_blindedRatio_mul_inv a11 r11 i

example :
    (∏ j : Fin 4, blindedRatio a11 r11 j) * ((r11 3)⁻¹ : (ZMod 11)ˣ) =
      ∏ j : Fin 4, a11 j :=
  prod_blindedRatio_mul_inv (F := ZMod 11) (k := 4) (by decide) a11 r11

example : (∏ j : Fin 4, a11 j) = 1 := by
  simp only [a11, Fin.prod_univ_four]; decide

example :
    (PMF.uniformOfFintype (Fin 4 → (ZMod 11)ˣ)).map (blindedRatiosUnits a11Units) =
      PMF.uniformOfFintype (Fin 4 → (ZMod 11)ˣ) :=
  eval_map_blindedRatiosUnits_eq_uniform a11Units

private def alpha11 : ZMod 11 := 9
private def srInv11 : Fin 4 → AuthShare 11 3 := fun i =>
  testMkShare (fun j => if j = 0 then (((r11 i)⁻¹ : (ZMod 11)ˣ) : ZMod 11) else 0)
    (fun j => alpha11 * (if j = 0 then (((r11 i)⁻¹ : (ZMod 11)ˣ) : ZMod 11) else 0))

example (i : Fin 4) :
    (prefixProdShare (blindedRatio a11 r11) srInv11 i).Valid alpha11 :=
  Valid.prefixProdShare _ _ (fun _k => testMkShare_valid _ alpha11) i

example (i : Fin 4) :
    (prefixProdShare (blindedRatio a11 r11) srInv11 i).secret = prefixProd a11 i := by
  refine secret_prefixProdShare_eq a11 r11 srInv11 (fun k => ?_) i
  simp only [srInv11, testMkShare, AuthShare.secret, Fin.sum_univ_three, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, add_zero]

end ZMod11PrefixProducts

section NegativeWitnesses

private def aZero11 : Fin 4 → ZMod 11 := ![2, 0, 5, 7]

example : blindedRatio aZero11 r11 1 = 0 :=
  blindedRatio_eq_zero_of_zero aZero11 r11 (by simp [aZero11])

example :
    (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun r : (ZMod 7)ˣ => (0 : ZMod 7) * (r : ZMod 7)) =
      PMF.pure 0 :=
  eval_map_zero_mul_unit_eq_pure

example : ((3 : ZMod 7) * 0)⁻¹ * (0 : ZMod 7) ≠ (3 : ZMod 7)⁻¹ := by
  rw [mul_zero]
  exact Ne.symm (inv_ne_zero (by decide))

example : ∑ i : Fin 3, invLocalShare ((∑ _ : Fin 3, (0 : ZMod 7)) * 3) (r7Shares i) = 0 := by
  simp [invLocalShare]

end NegativeWitnesses

end CslibFrontierTests.Crypto.MPCBarIlanBeaver
