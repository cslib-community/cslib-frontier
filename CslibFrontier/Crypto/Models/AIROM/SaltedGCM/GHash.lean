/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedGCM.Defs
import CslibFrontier.Probability.HashFamily.Polynomial
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Concrete Two-Block GHASH Instance over `GaloisField 2 n`

This module constructs a concrete `(2 / 2 ^ n)`-almost-XOR-universal (`AXU`) hash family on
`BitString n x BitString n` keyed by `BitString n`, mirroring two-block `GHASH` evaluation
`kh * (ad * kh + c)` in `GaloisField 2 n`.

## Main definitions

* `Cslib.Crypto.AIROM.twoBlockGHash`: two-block polynomial hash over `GaloisField 2 n`.

## Main results

* `Cslib.Crypto.AIROM.isBitStringAXU_twoBlockGHash`: `twoBlockGHash n` is `(2 / 2 ^ n)`-AXU.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability
open scoped ENNReal

private noncomputable def bitStringToZModEquiv (n : ℕ) : BitString n ≃+ (Fin n → ZMod 2) where
  toFun v i := if v i then 1 else 0
  invFun w i := w i != 0
  left_inv v := funext fun i => by
    dsimp only
    cases v i <;> simp
  right_inv w := funext fun i => by
    dsimp only
    have h : w i = 0 ∨ w i = 1 := by
      have hlt : (w i).val < 2 := (w i).val_lt
      interval_cases hv : (w i).val
      · left
        exact (ZMod.val_eq_zero _).mp hv
      · right
        exact Fin.ext hv
    rcases h with h | h <;> simp [h]
  map_add' u v := funext fun i => by
    change (if (u i ^^ v i) then (1 : ZMod 2) else 0) =
      (if u i then 1 else 0) + (if v i then 1 else 0)
    cases u i <;> cases v i <;> decide

private noncomputable def bitStringFieldEquiv (n : ℕ) [NeZero n] :
    BitString n ≃+ GaloisField 2 n := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    have h := GaloisField.card 2 n (NeZero.ne n)
    simpa [Nat.card_eq_fintype_card] using h
  have hrank : Module.finrank (ZMod 2) (GaloisField 2 n) = n := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 n)
    rw [ZMod.card, hcard] at h
    exact Nat.pow_right_injective (by decide : 1 < 2) h.symm
  have hlin : (Fin n → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 n :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hrank])
  exact (bitStringToZModEquiv n).trans hlin.toAddEquiv

/-- Concrete two-block `GHASH`-style polynomial hash over `GaloisField 2 n`:
`kh * (ad * kh + c)`. -/
public noncomputable def twoBlockGHash (n : ℕ) [NeZero n]
    (kh : BitString n) (x : BitString n × BitString n) : BitString n :=
  let e := bitStringFieldEquiv n
  e.symm (e kh * coeffPolyHash (e kh) ![e x.1, e x.2])

/-- `twoBlockGHash n` is `(2 / 2 ^ n)`-almost-XOR-universal under a uniform `n`-bit key. -/
public theorem isBitStringAXU_twoBlockGHash (n : ℕ) [NeZero n] :
    IsBitStringAXU (twoBlockGHash n) ((2 : ℝ) / (2 : ℝ) ^ n) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    have h := GaloisField.card 2 n (NeZero.ne n)
    simpa [Nat.card_eq_fintype_card] using h
  have hdu := isDeltaUniversalHash_mul_coeffPolyHash (F := GaloisField 2 n) 2
  intro x y hxy d
  let e := bitStringFieldEquiv n
  let vx : Fin 2 → GaloisField 2 n := ![e x.1, e x.2]
  let vy : Fin 2 → GaloisField 2 n := ![e y.1, e y.2]
  have hvne : vx ≠ vy := fun heq => hxy <| Prod.ext
    (e.injective (by simpa [vx, vy] using congrFun heq 0))
    (e.injective (by simpa [vx, vy] using congrFun heq 1))
  have hbound := hdu vx vy hvne (e d)
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype] at hbound
  have htoReal : ((Finset.univ.filter fun k : GaloisField 2 n =>
      k * coeffPolyHash k vx - k * coeffPolyHash k vy = e d).card : ℝ) /
      (Fintype.card (GaloisField 2 n) : ℝ) ≤ (2 : ℝ) / (Fintype.card (GaloisField 2 n) : ℝ) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.div_ne_top (by norm_num) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv] at h1
    simpa [Set.coe_ofPred] using h1
  have hsub (kh : BitString n) :
      (twoBlockGHash n kh x + twoBlockGHash n kh y = d) ↔
        (e kh * coeffPolyHash (e kh) vx - e kh * coeffPolyHash (e kh) vy = e d) := by
    have hadd : twoBlockGHash n kh x + twoBlockGHash n kh y =
        twoBlockGHash n kh x - twoBlockGHash n kh y :=
      congrArg (twoBlockGHash n kh x + ·) (funext fun i => by cases twoBlockGHash n kh y i <;> rfl)
    rw [hadd]
    constructor
    · intro h
      have := congrArg e h
      simpa [twoBlockGHash, e, vx, vy, map_sub] using this
    · intro h
      exact e.injective (by simpa [twoBlockGHash, e, vx, vy, map_sub] using h)
  have hcard_eq :
      (Finset.univ.filter fun kh : BitString n =>
        twoBlockGHash n kh x + twoBlockGHash n kh y = d).card =
      (Finset.univ.filter fun k : GaloisField 2 n =>
        k * coeffPolyHash k vx - k * coeffPolyHash k vy = e d).card :=
    Finset.card_bij (fun kh _ => e kh)
      (fun kh hkh => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hsub kh).mp (Finset.mem_filter.mp hkh).2⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun k hk => ⟨e.symm k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hsub (e.symm k)).mpr (by simpa [e] using (Finset.mem_filter.mp hk).2)⟩,
        by simp [e]⟩)
  rw [hcard_eq, BitString.card]
  simpa [hcard] using htoReal

end Cslib.Crypto.AIROM
