/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity
public import CslibFrontier.Crypto.Computational.DamgardJurik
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Basic

/-!
# Group structure for Damgård–Jurik encryption and DCR compatibility

This module develops the multiplicative group structure of `(ZMod (N ^ (s + 1)))ˣ` needed for
the word-level Damgård–Jurik encryption scheme and its IND-CPA reduction from the standard
decisional composite residuosity assumption (`Cslib.Crypto.DCR`, modulo `N ^ 2`).

For a positive modulus `N > 1` with `gcd(N, φ(N)) = 1` and `s < minFac N`:

* `powSelfPowHom N s : (ZMod N)ˣ →* (ZMod (N ^ (s + 1)))ˣ` sends `b` to `b ^ (N ^ s)` via least
  representatives, and depends only on the residue modulo `N` (`powSelfPowHom_unitsMap`).
* `unitsEquiv N s` is the group isomorphism
  `Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ ≃* (ZMod (N ^ (s + 1)))ˣ`, sending `(a, b)` to
  `(1 + N) ^ a * b ^ (N ^ s)`.
* For `1 ≤ s`, reducing `unitsEquiv N s (ofAdd a, b)` modulo `N ^ 2` lands on
  `Paillier.unitsEquiv N hcop (ofAdd (a.val : ZMod N), b ^ (N ^ (s - 1)))`
  (`unitsMap_two_unitsEquiv`). Lifting a DCR challenge `y : (ZMod (N ^ 2))ˣ` to
  `liftUnitFromSq N s y : (ZMod (N ^ (s + 1)))ˣ` therefore preserves its `(1 + N)`-exponent
  modulo `N` (`natCast_val_fst_symm_unitsEquiv_liftUnitFromSq`).
* `bind_uniform_add_mul_modulus` shows that adding a uniform `ZMod N` digit to `N` times a uniform
  `ZMod (N ^ s)` value yields a uniform element of `ZMod (N ^ s)`, which drives each hybrid step
  of the DCR-to-IND-CPA reduction.

## Main definitions

* `Cslib.Crypto.DamgardJurik.liftUnit`, `Cslib.Crypto.DamgardJurik.powSelfPowHom`
* `Cslib.Crypto.DamgardJurik.unitsEquiv`
* `Cslib.Crypto.DamgardJurik.liftUnitFromSq`

## Main results

* `Cslib.Crypto.DamgardJurik.totient_pow_succ`
* `Cslib.Crypto.DamgardJurik.powSelfPowHom_unitsMap`
* `Cslib.Crypto.DamgardJurik.unitsMap_two_unitsEquiv`
* `Cslib.Crypto.DamgardJurik.natCast_val_fst_symm_unitsEquiv_liftUnitFromSq`
* `Cslib.Crypto.DamgardJurik.bind_uniform_add_mul_modulus`
* `Cslib.Crypto.DamgardJurik.lt_minFac_modulus_of_size`

## References

* I. Damgård and M. Jurik, *A Generalisation, a Simplification and Some Applications of Paillier's
  Probabilistic Public-Key System*, PKC 2001.
-/

public section

namespace Cslib.Crypto.DamgardJurik

open Probability BalancedModulus

/-! ### Totient of powers and `N ^ s`-th power lifting -/

/-- Euler's totient of a positive power: `φ(N ^ (s + 1)) = N ^ s * φ(N)`. -/
theorem totient_pow_succ (N : ℕ) : ∀ s : ℕ, (N ^ (s + 1)).totient = N ^ s * N.totient
  | 0 => by simp
  | s + 1 => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hgcd : (N ^ (s + 1)).gcd N = N :=
      Nat.gcd_eq_right (dvd_pow_self N s.succ_ne_zero)
    have hkey := Nat.totient_gcd_mul_totient_mul (N ^ (s + 1)) N
    rw [hgcd, ← pow_succ] at hkey
    have hmul : N.totient * (N ^ (s + 2)).totient =
        N.totient * (N ^ (s + 1) * N.totient) := by
      rw [hkey, totient_pow_succ N s, pow_succ]
      ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hN) hmul

/-- An `N ^ s`-th power modulo `N ^ (s + 1)` depends only on the base modulo `N`. -/
theorem natCast_pow_pow_mod (N s a : ℕ) :
    ((a % N : ℕ) : ZMod (N ^ (s + 1))) ^ N ^ s = (a : ZMod (N ^ (s + 1))) ^ N ^ s := by
  have hdvd : (N : ZMod (N ^ (s + 1))) ∣ (a : ZMod (N ^ (s + 1))) - ((a % N : ℕ) : _) := by
    refine ⟨(a / N : ℕ), ?_⟩
    have hcast : (a : ZMod (N ^ (s + 1))) = ((a % N : ℕ) : _) + N * (a / N : ℕ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    rw [hcast, add_sub_cancel_left]
  have hpow := dvd_sub_pow_of_dvd_sub hdvd s
  rw [← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, sub_eq_zero] at hpow
  exact hpow.symm

/-- A unit modulo `N`, read through its least representative, is a unit modulo `N ^ (s + 1)`. -/
def liftUnit (N s : ℕ) (b : (ZMod N)ˣ) : (ZMod (N ^ (s + 1)))ˣ :=
  ZMod.unitOfCoprime (b : ZMod N).val (Nat.Coprime.pow_right (s + 1) (ZMod.val_coe_unit_coprime b))

@[simp]
theorem coe_liftUnit (N s : ℕ) (b : (ZMod N)ˣ) :
    (liftUnit N s b : ZMod (N ^ (s + 1))) = ((b : ZMod N).val : ZMod (N ^ (s + 1))) := by
  rfl

/-- `b ↦ b ^ (N ^ s)` from `(ZMod N)ˣ` to `(ZMod (N ^ (s + 1)))ˣ`, through least
representatives. -/
def powSelfPowHom (N s : ℕ) : (ZMod N)ˣ →* (ZMod (N ^ (s + 1)))ˣ where
  toFun b := liftUnit N s b ^ N ^ s
  map_one' := by
    ext
    simp only [Units.val_pow_eq_pow_val, coe_liftUnit, Units.val_one, ZMod.val_one_eq_one_mod]
    rw [natCast_pow_pow_mod, Nat.cast_one, one_pow]
  map_mul' a b := by
    ext
    simp only [Units.val_pow_eq_pow_val, coe_liftUnit, Units.val_mul, ZMod.val_mul]
    rw [natCast_pow_pow_mod, Nat.cast_mul, mul_pow]

@[simp]
theorem powSelfPowHom_apply (N s : ℕ) (b : (ZMod N)ˣ) :
    powSelfPowHom N s b = liftUnit N s b ^ N ^ s := by
  rfl

/-- The `N ^ s`-th power of a unit modulo `N ^ (s + 1)` is `powSelfPowHom` of its reduction
modulo `N`. -/
theorem powSelfPowHom_unitsMap (N s : ℕ) [NeZero N] (u : (ZMod (N ^ (s + 1)))ˣ) :
    powSelfPowHom N s (ZMod.unitsMap (dvd_pow_self N s.succ_ne_zero) u) = u ^ N ^ s := by
  ext
  rw [powSelfPowHom_apply, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, coe_liftUnit,
    ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast, natCast_pow_pow_mod,
    ZMod.natCast_zmod_val]

/-! ### Group isomorphism `(ZMod (N ^ (s + 1)))ˣ ≃* Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ` -/

/-- The image of `(ofAdd a, b)` under `(oneAddPowHom N s).coprod (powSelfPowHom N s)` is
`(1 + N) ^ a.val * b.val ^ (N ^ s)`. -/
private theorem coe_coprod_ofAdd (N s : ℕ) [NeZero N] (a : ZMod (N ^ s)) (b : (ZMod N)ˣ) :
    (((oneAddPowHom N s).coprod (powSelfPowHom N s) (Multiplicative.ofAdd a, b) :
      (ZMod (N ^ (s + 1)))ˣ) : ZMod (N ^ (s + 1))) =
      (1 + N) ^ a.val * ((b : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s := by
  simp only [MonoidHom.coprod_apply, Units.val_mul, coe_oneAddPowHom, toAdd_ofAdd,
    powSelfPowHom_apply, Units.val_pow_eq_pow_val, coe_liftUnit]

/-- When `1 < N`, `s < minFac N`, and `gcd(N, φ(N)) = 1`, the map
`(a, b) ↦ (1 + N) ^ a * b ^ (N ^ s)` is bijective. -/
theorem bijective_coprod (N s : ℕ) [NeZero N] (hn : 1 < N) (hs : s < N.minFac)
    (hcop : N.Coprime N.totient) :
    Function.Bijective ((oneAddPowHom N s).coprod (powSelfPowHom N s)) := by
  have : NeZero (N ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have : NeZero (N ^ s) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨(injective_iff_map_eq_one _).mpr ?_, ?_⟩
  · rintro ⟨a, b⟩ hab
    have hval := congrArg Units.val hab
    have happ := coe_coprod_ofAdd N s (Multiplicative.toAdd a) b
    simp only [ofAdd_toAdd] at happ
    rw [happ, Units.val_one] at hval
    have hcast := congrArg (ZMod.castHom (dvd_pow_self N s.succ_ne_zero) (ZMod N)) hval
    simp only [map_mul, map_pow, map_add, map_one, map_natCast, ZMod.natCast_self, add_zero,
      one_pow, one_mul, ZMod.natCast_zmod_val] at hcast
    have hbNs : b ^ N ^ s = 1 := Units.ext (by simpa using hcast)
    obtain rfl : b = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop.pow_left s)
      (orderOf_dvd_of_pow_eq_one hbNs) (ZMod.card_units_eq_totient N ▸ orderOf_dvd_card))
    have ha1 : oneAddPowHom N s a = oneAddPowHom N s 1 := by
      simpa only [MonoidHom.coprod_apply, map_one, mul_one] using hab
    exact Prod.ext (oneAddPowHom_injective hn hs ha1) rfl
  · rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      totient_pow_succ, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- Group isomorphism `Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ ≃* (ZMod (N ^ (s + 1)))ˣ`
sending `(a, b)` to `(1 + N) ^ a * b ^ (N ^ s)`. -/
noncomputable def unitsEquiv (N s : ℕ) [NeZero N] (hn : 1 < N) (hs : s < N.minFac)
    (hcop : N.Coprime N.totient) :
    Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ ≃* (ZMod (N ^ (s + 1)))ˣ :=
  MulEquiv.ofBijective ((oneAddPowHom N s).coprod (powSelfPowHom N s))
    (bijective_coprod N s hn hs hcop)

/-- `unitsEquiv` acts as `(oneAddPowHom N s).coprod (powSelfPowHom N s)`. -/
theorem unitsEquiv_apply (N s : ℕ) [NeZero N] (hn : 1 < N) (hs : s < N.minFac)
    (hcop : N.Coprime N.totient) (p : Multiplicative (ZMod (N ^ s)) × (ZMod N)ˣ) :
    unitsEquiv N s hn hs hcop p = oneAddPowHom N s p.1 * powSelfPowHom N s p.2 := by
  rfl

/-- `unitsEquiv` sends `(ofAdd a, b)` to `(1 + N) ^ a.val * b.val ^ (N ^ s)`. -/
theorem coe_unitsEquiv_ofAdd (N s : ℕ) [NeZero N] (hn : 1 < N) (hs : s < N.minFac)
    (hcop : N.Coprime N.totient) (a : ZMod (N ^ s)) (b : (ZMod N)ˣ) :
    ((unitsEquiv N s hn hs hcop (Multiplicative.ofAdd a, b) : (ZMod (N ^ (s + 1)))ˣ) :
      ZMod (N ^ (s + 1))) =
      (1 + N) ^ a.val * ((b : ZMod N).val : ZMod (N ^ (s + 1))) ^ N ^ s :=
  coe_coprod_ofAdd N s a b

/-! ### Compatibility with Paillier's `ZMod (N ^ 2)` isomorphism -/

/-- Reducing `unitsEquiv N s (ofAdd a, b)` modulo `N ^ 2` gives Paillier's isomorphism at
`(a mod N, b ^ (N ^ (s - 1)))`. -/
theorem unitsMap_two_unitsEquiv (N s : ℕ) [NeZero N] (hs1 : 1 ≤ s) (hn : 1 < N)
    (hs : s < N.minFac) (hcop : N.Coprime N.totient)
    (a : ZMod (N ^ s)) (b : (ZMod N)ˣ) :
    ZMod.unitsMap (pow_dvd_pow N (by omega : 2 ≤ s + 1))
        (unitsEquiv N s hn hs hcop (Multiplicative.ofAdd a, b)) =
      Paillier.unitsEquiv N hcop (Multiplicative.ofAdd (a.val : ZMod N), b ^ N ^ (s - 1)) := by
  have hN2 : NeZero (N ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne N)⟩
  ext
  rw [ZMod.unitsMap_val]
  change ZMod.castHom (pow_dvd_pow N (by omega : 2 ≤ s + 1)) (ZMod (N ^ 2)) _ = _
  rw [coe_unitsEquiv_ofAdd, Paillier.coe_unitsEquiv_ofAdd, map_mul, map_pow,
    map_pow, map_add, map_one, map_natCast, map_natCast]
  have h1 : (1 + (N : ZMod (N ^ 2))) ^ a.val =
      (1 + (N : ZMod (N ^ 2))) ^ (a.val : ZMod N).val := by
    rw [ZMod.val_natCast, ← pow_eq_pow_mod a.val (ZMod.one_add_natCast_pow_self N)]
  have h2 : (((b : ZMod N).val : ZMod (N ^ 2))) ^ N ^ s =
      (((b ^ N ^ (s - 1) : (ZMod N)ˣ) : ZMod N).val : ZMod (N ^ 2)) ^ N := by
    have hpow : N ^ s = N ^ (s - 1) * N := by
      conv_lhs => rw [show s = s - 1 + 1 by omega, pow_succ]
    rw [hpow, pow_mul, ← Nat.cast_pow, ZMod.natCast_pow_self_mod]
    congr 2
    rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]
  rw [h1, h2]

/-- Lift a unit of `ZMod (N ^ 2)` to a unit of `ZMod (N ^ (s + 1))` through its least
representative. -/
def liftUnitFromSq (N s : ℕ) (y : (ZMod (N ^ 2))ˣ) : (ZMod (N ^ (s + 1)))ˣ :=
  ZMod.unitOfCoprime (y : ZMod (N ^ 2)).val
    (Nat.Coprime.pow_right (s + 1)
      ((ZMod.val_coe_unit_coprime y).coprime_dvd_right (dvd_pow_self N two_ne_zero)))

@[simp]
theorem coe_liftUnitFromSq (N s : ℕ) (y : (ZMod (N ^ 2))ˣ) :
    (liftUnitFromSq N s y : ZMod (N ^ (s + 1))) =
      ((y : ZMod (N ^ 2)).val : ZMod (N ^ (s + 1))) := by
  rfl

/-- Reducing `liftUnitFromSq N s y` modulo `N ^ 2` recovers `y`. -/
theorem unitsMap_two_liftUnitFromSq (N s : ℕ) [NeZero N] (hs1 : 1 ≤ s) (y : (ZMod (N ^ 2))ˣ) :
    ZMod.unitsMap (pow_dvd_pow N (by omega : 2 ≤ s + 1)) (liftUnitFromSq N s y) = y := by
  have : NeZero (N ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne N)⟩
  ext
  rw [ZMod.unitsMap_val]
  change ZMod.castHom (pow_dvd_pow N (by omega : 2 ≤ s + 1)) (ZMod (N ^ 2)) _ = _
  rw [coe_liftUnitFromSq, map_natCast, ZMod.natCast_zmod_val]

/-- The `(1 + N)`-exponent of `liftUnitFromSq N s y` modulo `N` equals the `(1 + N)`-exponent
of `y` in `Paillier.unitsEquiv`. -/
theorem natCast_val_fst_symm_unitsEquiv_liftUnitFromSq (N s : ℕ) [NeZero N] (hs1 : 1 ≤ s)
    (hn : 1 < N) (hs : s < N.minFac) (hcop : N.Coprime N.totient) (y : (ZMod (N ^ 2))ˣ) :
    ((Multiplicative.toAdd ((unitsEquiv N s hn hs hcop).symm (liftUnitFromSq N s y)).1).val :
        ZMod N) =
      Multiplicative.toAdd ((Paillier.unitsEquiv N hcop).symm y).1 := by
  set p := (unitsEquiv N s hn hs hcop).symm (liftUnitFromSq N s y)
  have hp : liftUnitFromSq N s y =
      unitsEquiv N s hn hs hcop (Multiplicative.ofAdd (Multiplicative.toAdd p.1), p.2) := by
    simp only [p, ofAdd_toAdd, Prod.mk.eta, MulEquiv.apply_symm_apply]
  have hred : y = Paillier.unitsEquiv N hcop
      (Multiplicative.ofAdd (Multiplicative.toAdd p.1).val, p.2 ^ N ^ (s - 1)) := by
    rw [← unitsMap_two_liftUnitFromSq N s hs1 y, hp, unitsMap_two_unitsEquiv N s hs1 hn hs hcop]
  have hsymm := congrArg (fun u => ((Paillier.unitsEquiv N hcop).symm u).1) hred
  simp only [MulEquiv.symm_apply_apply] at hsymm
  exact (congrArg Multiplicative.toAdd hsymm).symm

/-! ### Base-`N` uniform relabeling for hybrid steps -/

/-- Forward map of the base-`N` splitting bijection on `ZMod N × ZMod (N ^ s)`. -/
private def splitAddToFun (N s : ℕ) (p : ZMod N × ZMod (N ^ s)) : ZMod (N ^ s) × ZMod N :=
  (((p.1.val + N * p.2.val : ℕ) : ZMod (N ^ s)), ((p.2.val / N ^ (s - 1) : ℕ) : ZMod N))

/-- Inverse map of the base-`N` splitting bijection. -/
private def splitAddInvFun (N s : ℕ) (q : ZMod (N ^ s) × ZMod N) : ZMod N × ZMod (N ^ s) :=
  (((q.1.val % N : ℕ) : ZMod N),
    ((q.1.val / N + N ^ (s - 1) * q.2.val : ℕ) : ZMod (N ^ s)))

/-- `splitAddToFun` and `splitAddInvFun` form an equivalence `ZMod N × ZMod (N ^ s) ≃
ZMod (N ^ s) × ZMod N` for `1 ≤ s`. -/
private def splitAddEquiv (N s : ℕ) [NeZero N] (hs1 : 1 ≤ s) :
    ZMod N × ZMod (N ^ s) ≃ ZMod (N ^ s) × ZMod N where
  toFun := splitAddToFun N s
  invFun := splitAddInvFun N s
  left_inv := fun ⟨u, a⟩ => by
    have hN : 0 < N := NeZero.pos N
    have hNs1 : 0 < N ^ (s - 1) := pow_pos hN _
    have hpow : N * N ^ (s - 1) = N ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel hs1]
    have : NeZero (N ^ s) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have hu : u.val < N := ZMod.val_lt u
    have ha : a.val < N ^ s := ZMod.val_lt a
    set r := a.val % N ^ (s - 1)
    set q := a.val / N ^ (s - 1)
    have hr : r < N ^ (s - 1) := Nat.mod_lt _ hNs1
    have hq : q < N := by
      rw [Nat.div_lt_iff_lt_mul hNs1, hpow]
      exact ha
    have hsplit : u.val + N * a.val = (u.val + N * r) + N ^ s * q := by
      have ha_eq : a.val = r + N ^ (s - 1) * q := (Nat.mod_add_div a.val (N ^ (s - 1))).symm
      rw [ha_eq, mul_add, ← mul_assoc, hpow, add_assoc]
    have hlt : u.val + N * r < N ^ s := by
      have hr1 : r + 1 ≤ N ^ (s - 1) := hr
      have hmul : N * (r + 1) ≤ N ^ s := by rw [← hpow]; exact Nat.mul_le_mul_left N hr1
      nlinarith
    have hval1 : ((u.val + N * a.val : ℕ) : ZMod (N ^ s)).val = u.val + N * r := by
      rw [ZMod.val_natCast, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hval2 : ((a.val / N ^ (s - 1) : ℕ) : ZMod N).val = q := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    ext
    · simp only [splitAddInvFun, splitAddToFun, hval1, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hu, ZMod.natCast_zmod_val]
    · simp only [splitAddInvFun, splitAddToFun, hval1, hval2,
        Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hu, zero_add]
      rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv := fun ⟨c, q⟩ => by
    have hN : 0 < N := NeZero.pos N
    have hNs1 : 0 < N ^ (s - 1) := pow_pos hN _
    have hpow : N * N ^ (s - 1) = N ^ s := by
      rw [← pow_succ', Nat.sub_add_cancel hs1]
    have : NeZero (N ^ s) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
    have hc : c.val < N ^ s := ZMod.val_lt c
    have hq : q.val < N := ZMod.val_lt q
    have hdiv : c.val / N < N ^ (s - 1) := by
      rw [Nat.div_lt_iff_lt_mul hN, mul_comm, hpow]
      exact hc
    have halt : c.val / N + N ^ (s - 1) * q.val < N ^ s := by
      have hq1 : q.val + 1 ≤ N := hq
      have hmul : N ^ (s - 1) * (q.val + 1) ≤ N ^ s := by
        rw [← hpow, mul_comm N]; exact Nat.mul_le_mul_left _ hq1
      nlinarith
    have hval1 : ((c.val % N : ℕ) : ZMod N).val = c.val % N := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)]
    have hval2 : ((c.val / N + N ^ (s - 1) * q.val : ℕ) : ZMod (N ^ s)).val =
        c.val / N + N ^ (s - 1) * q.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt halt]
    ext
    · simp only [splitAddToFun, splitAddInvFun, hval1, hval2]
      have hcomb : c.val % N + N * (c.val / N + N ^ (s - 1) * q.val) = c.val + N ^ s * q.val := by
        rw [mul_add, ← add_assoc, Nat.mod_add_div, ← mul_assoc, hpow]
      rw [hcomb, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    · simp only [splitAddToFun, splitAddInvFun, hval2, Nat.add_mul_div_left _ _ hNs1,
        Nat.div_eq_of_lt hdiv, zero_add, ZMod.natCast_zmod_val]

/-- Adding a uniform `ZMod N` digit to `N` times a uniform `ZMod (N ^ s)` element yields a
uniform element of `ZMod (N ^ s)`. -/
theorem bind_uniform_add_mul_modulus {β : Type} (N s : ℕ) [NeZero N] (hs1 : 1 ≤ s)
    (k : ZMod (N ^ s) → PMF β) :
    (PMF.uniformOfFintype (ZMod N)).bind (fun u =>
      (PMF.uniformOfFintype (ZMod (N ^ s))).bind fun a =>
        k ((u.val + N * a.val : ℕ) : ZMod (N ^ s))) =
      (PMF.uniformOfFintype (ZMod (N ^ s))).bind k := by
  have : NeZero (N ^ s) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  have hprod : (PMF.uniformOfFintype (ZMod N)).bind (fun u =>
      (PMF.uniformOfFintype (ZMod (N ^ s))).bind fun a =>
        k ((u.val + N * a.val : ℕ) : ZMod (N ^ s))) =
      ((PMF.uniformOfFintype (ZMod N × ZMod (N ^ s))).map (splitAddEquiv N s hs1)).bind
        (fun q => k q.1) := by
    rw [PMF.bind_map, ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, splitAddEquiv, Equiv.coe_fn_mk, splitAddToFun]
  rw [hprod, Probability.PMF.uniformOfFintype_map_equiv (splitAddEquiv N s hs1),
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, PMF.bind_const]

/-! ### Prime-factor lower bounds for balanced moduli -/

/-- For a balanced modulus `N = p * q`, if `s < p` and `s < q` then `s < minFac N`. -/
theorem lt_minFac_modulus_of_lt {d : Desc} {s : ℕ} (hp : s < d.p) (hq : s < d.q) :
    s < d.modulus.minFac := by
  have hne : d.modulus ≠ 1 := by have := d.one_lt_modulus; omega
  have hpr : d.modulus.minFac.Prime := Nat.minFac_prime hne
  have hdvd : d.modulus.minFac ∣ d.p * d.q := Nat.minFac_dvd d.modulus
  rcases hpr.dvd_mul.mp hdvd with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hpr d.property.prime_fst).mp h]; exact hp
  · rw [(Nat.prime_dvd_prime_iff_eq hpr d.property.prime_snd).mp h]; exact hq

/-- If both prime factors of `d : Desc` have at least `n` bits and `s + 2 ≤ n`, then
`s < d.modulus.minFac`. -/
theorem lt_minFac_modulus_of_size {d : Desc} {n s : ℕ} (hn : s + 2 ≤ n)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) : s < d.modulus.minFac := by
  have hbound : ∀ {x : ℕ}, n ≤ x.size → s < x := fun {x} hx => by
    have hpow : 2 ^ (n - 1) ≤ x := Nat.lt_size.mp (by omega)
    have hlt : s < 2 ^ (n - 1) :=
      lt_of_lt_of_le (Nat.lt_two_pow_self (n := s)) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact lt_minFac_modulus_of_lt (hbound hsize.1) (hbound hsize.2)

end Cslib.Crypto.DamgardJurik
