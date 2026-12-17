/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Layered
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.LayeredPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Shared runtime-prime modular arithmetic and Raz–Shpilka engine for `ℚ`

This module provides the shared runtime-modulus `ℕ`-modular primitives and polynomial-time
certificates backing deterministic rational non-commutative PIT and equivalence over `ℚ`:

* **Rational modular reduction**: `ratToZMod`, `cleared_rat_facts`,
  `natCast_cleared_eq_mul_ratToZMod`, `ratModNat`, `natCast_ratModNat`, and
  `ratModNat_polyTime`.
* **Runtime-`p` modular basis reduction and layered/general PIT helpers**: `natModAdd`,
  `natModMul`, `razShpilkaNatIsZero`, `matMulNat`, `constClosureNat`, `generalLayerWidthsNat`,
  and `generalLayerWeightsNat`, operating on unary integers `< max p 1` with `ComputableInPolyTime`
  certificates and exact `ZMod p` correspondence.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits FreeAlgebra Turing.MultiTapeTM

/-! ### Part 1: Modular reduction of rationals and denominator-clearing helpers -/

section ModularRat

/-- Canonical map `ℚ → ZMod p`, acting as a ring homomorphism on rationals whose denominator is
coprime to a prime `p`. -/
@[expose] def ratToZMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

/-- `ratToZMod p 0 = 0`. -/
@[simp]
private theorem ratToZMod_zero (p : ℕ) : ratToZMod p 0 = 0 := by
  simp [ratToZMod]

/-- For prime `p`, a rational denominator not divisible by `p` is nonzero in `ZMod p`. -/
private theorem den_ne_zero_zmod {p : ℕ} [Fact p.Prime] {q : ℚ} (h : ¬ p ∣ q.den) :
    (q.den : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- If `(D : ℚ) * q = z` for a positive integer `D` and `z : ℤ`, then `q = 0 ↔ z = 0`,
`q.den ∣ D`, and `q.num.natAbs ∣ z.natAbs`. -/
theorem cleared_rat_facts {D : ℕ} (hD : 0 < D) {z : ℤ} {q : ℚ} (hq : (D : ℚ) * q = (z : ℚ)) :
    (q = 0 ↔ z = 0) ∧ q.den ∣ D ∧ q.num.natAbs ∣ z.natAbs := by
  have hiff : q = 0 ↔ z = 0 := by
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    constructor
    · intro h0
      rw [h0, mul_zero] at hq
      exact Int.cast_injective hq.symm
    · intro h0
      rw [h0, Int.cast_zero] at hq
      exact (mul_eq_zero.mp hq).resolve_left hD0
  have hqnum : (D : ℤ) * q.num = z * (q.den : ℤ) := by
    have hq' := hq
    rw [← Rat.num_div_den q, mul_div_assoc', div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)] at hq'
    exact_mod_cast hq'
  have hnat : D * q.num.natAbs = z.natAbs * q.den := by
    have h := congrArg Int.natAbs hqnum
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hden : q.den ∣ D :=
    q.reduced.symm.dvd_of_dvd_mul_right ⟨z.natAbs, by rw [hnat, mul_comm]⟩
  have hnum : q.num.natAbs ∣ z.natAbs :=
    q.reduced.dvd_of_dvd_mul_right ⟨D, by rw [← hnat, mul_comm]⟩
  exact ⟨hiff, hden, hnum⟩

/-- Relating cleared integer `(S : ℤ)`-scaled rational `m` and `ratToZMod p q` when `¬ p ∣ S`. -/
theorem natCast_cleared_eq_mul_ratToZMod {p S : ℕ} [Fact p.Prime] {m : ℤ} {q : ℚ}
    (hS : 0 < S) (hpS : ¬ p ∣ S) (hm : (S : ℚ) * q = (m : ℚ)) :
    (m : ZMod p) = (S : ZMod p) * ratToZMod p q := by
  obtain ⟨_, hden, _⟩ := cleared_rat_facts hS hm
  have hpden : (q.den : ZMod p) ≠ 0 := den_ne_zero_zmod fun h => hpS (h.trans hden)
  have hqeq : (S : ℤ) * q.num = m * (q.den : ℤ) := by
    rw [← Rat.num_div_den q, mul_div_assoc', div_eq_iff (Nat.cast_ne_zero.mpr q.den_nz)] at hm
    exact_mod_cast hm
  have hz := congrArg (Int.cast : ℤ → ZMod p) hqeq
  simp only [Int.cast_mul, Int.cast_natCast] at hz
  rw [ratToZMod, ← mul_assoc]
  exact (eq_mul_inv_iff_mul_eq₀ hpden).mpr hz.symm

/-- Modular inverse on unary `ℕ` by linear search in `List.range p`. -/
private def natModInv (p a : ℕ) : ℕ :=
  ((List.range p).find? fun x => decide (a * x % p == 1 % p)).getD 0

/-- Modular reduction of a rational `q : ℚ` to a canonical representative
in `{0, …, max p 1 - 1}`. -/
def ratModNat (p : ℕ) (q : ℚ) : ℕ :=
  let m := max p 1
  ((q.num % (m : ℤ)).toNat * natModInv m (q.den % m)) % m

/-- `ratModNat p 0 = 0`. -/
theorem ratModNat_zero (p : ℕ) : ratModNat p 0 = 0 := by
  simp [ratModNat]

/-- Every `natModInv (max p 1) a` is at most `p`. -/
private theorem natModInv_max_le (p a : ℕ) : natModInv (max p 1) a ≤ p := by
  dsimp only [natModInv]
  cases hf : (List.range (max p 1)).find? (fun x => decide (a * x % max p 1 == 1 % max p 1)) with
  | none => simp
  | some x =>
    have hx : x < max p 1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    simp only [Option.getD_some]
    omega

/-- For prime `p` not dividing `q.den`, `natModInv p (q.den % p)` casts to `(q.den : ZMod p)⁻¹`. -/
private theorem natCast_natModInv {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : a % p ≠ 0) :
    (natModInv p a : ZMod p) = (a : ZMod p)⁻¹ := by
  have haz : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  let invVal := ((a : ZMod p)⁻¹).val
  have hinv_lt : invVal < p := ZMod.val_lt _
  have hinv_eq : a * invVal % p = 1 % p := by
    dsimp only [invVal]
    rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_one,
      ZMod.natCast_zmod_val, mul_inv_cancel₀ haz]
  have hp1 : max p 1 = p := Nat.max_eq_left (Fact.out : p.Prime).one_lt.le
  have hsome : ∃ x, (List.range p).find? (fun y => decide (a * y % p = 1 % p)) = some x := by
    by_contra hnone
    cases hf : (List.range p).find? (fun y => decide (a * y % p = 1 % p)) with
    | some x => exact hnone ⟨x, hf⟩
    | none =>
      have hbad := List.find?_eq_none.mp hf invVal (List.mem_range.mpr hinv_lt)
      simp [hinv_eq] at hbad
  obtain ⟨x, hx⟩ := hsome
  have heq_mod : a * x % p = 1 % p := by
    have := List.find?_some hx
    simpa only [decide_eq_true_eq] using this
  have hmul : (a : ZMod p) * (x : ZMod p) = 1 := by
    have hz : ((a * x : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq_mod
    simpa only [Nat.cast_mul, Nat.cast_one] using hz
  have hres : natModInv p a = x := by simp [natModInv, hx]
  rw [hres]
  exact mul_left_cancel₀ haz (hmul.trans (mul_inv_cancel₀ haz).symm)

/-- For prime `p` not dividing `q.den`, `ratModNat p q` casts to `ratToZMod p q` in `ZMod p`. -/
theorem natCast_ratModNat {p : ℕ} [Fact p.Prime] {q : ℚ} (hden : q.den % p ≠ 0) :
    (ratModNat p q : ZMod p) = ratToZMod p q := by
  have hp1 : max p 1 = p := Nat.max_eq_left (Fact.out : p.Prime).one_lt.le
  dsimp only [ratModNat]
  rw [hp1, ZMod.natCast_mod, Nat.cast_mul,
    natCast_natModInv (a := q.den % p) (by simpa [Nat.mod_mod] using hden)]
  have hmod_nn : 0 ≤ q.num % (p : ℤ) :=
    Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hnum_cast : (((q.num % (p : ℤ)).toNat : ℕ) : ZMod p) = (q.num : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod_nn, ZMod.intCast_mod]
  rw [hnum_cast]
  simp [ratToZMod, ZMod.natCast_mod]

section ModularRatPolyTime

open ComputableInPolyTime

private theorem natModInv_polyTime :
    ComputableInPolyTime (fun x : ℕ × ℕ => natModInv x.1 x.2)
      (encProd encUnary encUnary) encUnary := by
  unfold natModInv
  polytime

@[local fun_prop]
private theorem natModInv_polyTime' {α : Type} {encIn : α ↪ List Bool} {p a : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => natModInv (p x) (a x)) encIn encUnary :=
  natModInv_polyTime.comp (hp.prod ha)

/-- Polynomial-time divisibility check `q.den % p != 0` with unary `p` and binary rational `q`. -/
theorem ratDenCoprimeMod_polyTime {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ}
    {q : α → ℚ} (hp : ComputableInPolyTime p encIn encUnary)
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => (q x).den % p x != 0) encIn encBool := by
  have hp_bin : ComputableInPolyTime p encIn encNat := unary_to_binary.comp hp
  have hmod : ComputableInPolyTime (fun x => (q x).den % p x) encIn encNat :=
    binary_mod' (rat_den.comp hq) hp_bin
  exact ComputableInPolyTime.bne hmod (const 0)

/-- Polynomial-time reduction `ratModNat p q` from unary `p` and binary rational `q` to unary. -/
theorem ratModNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ} {q : α → ℚ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hq : ComputableInPolyTime q encIn encRat) :
    ComputableInPolyTime (fun x => ratModNat (p x) (q x)) encIn encUnary := by
  have hp_max : ComputableInPolyTime (fun x => max (p x) 1) encIn encUnary :=
    unary_max.comp (hp.prod (const 1))
  have hm_bin : ComputableInPolyTime (fun x => (max (p x) 1 : ℕ)) encIn encNat :=
    unary_to_binary.comp hp_max
  have hm_pos : ∀ x, (0 : ℕ) < max (p x) 1 := fun x => by omega
  have hnum_bin : ComputableInPolyTime
      (fun x => ((q x).num % ((max (p x) 1 : ℕ) : ℤ)).toNat) encIn encNat :=
    intBin_emodNat' (rat_num.comp hq) hm_bin
  have hnum_un : ComputableInPolyTime
      (fun x => ((q x).num % ((max (p x) 1 : ℕ) : ℤ)).toNat) encIn encUnary := by
    refine binary_to_unary_bounded hnum_bin hp_max fun x => ?_
    have hm_zpos : (0 : ℤ) < max (p x) 1 := Int.natCast_pos.mpr (hm_pos x)
    have hlt := Int.emod_lt_of_pos (q x).num hm_zpos
    omega
  have hden_bin : ComputableInPolyTime (fun x => (q x).den % max (p x) 1) encIn encNat :=
    binary_mod' (rat_den.comp hq) hm_bin
  have hden_un : ComputableInPolyTime (fun x => (q x).den % max (p x) 1) encIn encUnary :=
    binary_to_unary_bounded hden_bin hp_max fun x => (Nat.mod_lt _ (hm_pos x)).le
  have hmul : ComputableInPolyTime
      (fun x => ((q x).num % ((max (p x) 1 : ℕ) : ℤ)).toNat *
        natModInv (max (p x) 1) ((q x).den % max (p x) 1))
      encIn encUnary :=
    unary_mul' hnum_un (natModInv_polyTime' hp_max hden_un)
  exact unary_mod' hmul hp_max

end ModularRatPolyTime

end ModularRat

/-! ### Part 2: Runtime-prime `ℕ`-modular Raz–Shpilka layered engine -/

section NatModEngine

private def natModAdd (p a b : ℕ) : ℕ := (a + b) % max p 1

private def natModSub (p a b : ℕ) : ℕ := (a % max p 1 + (max p 1 - b % max p 1)) % max p 1

private def natModMul (p a b : ℕ) : ℕ := (a * b) % max p 1

private def natModNeg (p a : ℕ) : ℕ := (max p 1 - a % max p 1) % max p 1

private theorem mod_max_le (p a : ℕ) : a % max p 1 ≤ p := by
  have h := Nat.mod_lt a (by omega : 0 < max p 1)
  omega

private theorem natModSub_le (p a b : ℕ) : natModSub p a b ≤ p := mod_max_le p _
private theorem natModMul_le (p a b : ℕ) : natModMul p a b ≤ p := mod_max_le p _
private theorem natModAdd_le (p a b : ℕ) : natModAdd p a b ≤ p := mod_max_le p _
private theorem natModNeg_le (p a : ℕ) : natModNeg p a ≤ p := mod_max_le p _

private theorem natCast_natModAdd {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (natModAdd p a b : ZMod p) = (a : ZMod p) + (b : ZMod p) := by
  simp [natModAdd, Nat.max_eq_left (Fact.out : p.Prime).one_lt.le, ZMod.natCast_mod]

private theorem natCast_natModMul {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (natModMul p a b : ZMod p) = (a : ZMod p) * (b : ZMod p) := by
  simp [natModMul, Nat.max_eq_left (Fact.out : p.Prime).one_lt.le, ZMod.natCast_mod]

private theorem natCast_natModNeg {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (natModNeg p a : ZMod p) = -(a : ZMod p) := by
  have hle : a % p ≤ p := (Nat.mod_lt a (Fact.out : p.Prime).pos).le
  dsimp only [natModNeg]
  rw [Nat.max_eq_left (Fact.out : p.Prime).one_lt.le, ZMod.natCast_mod, Nat.cast_sub hle,
    ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

private theorem natCast_natModSub {p : ℕ} [Fact p.Prime] (a b : ℕ) :
    (natModSub p a b : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  have hle : b % p ≤ p := (Nat.mod_lt b (Fact.out : p.Prime).pos).le
  dsimp only [natModSub]
  rw [Nat.max_eq_left (Fact.out : p.Prime).one_lt.le, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
    sub_eq_add_neg]

/-- Encoding of a matrix `List (List ℕ)` with unary entries via `encUnary`. -/
abbrev encUnaryMat : List (List ℕ) ↪ List Bool := encList (encList encUnary)

private abbrev BasisVecNat := (ℕ × ℕ) × (List ℕ × List ℕ)

private abbrev encBasisVecNat : BasisVecNat ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encProd (encList encUnary) (encList encUnary))

private abbrev BasisStateNat := List BasisVecNat × List (List ℕ)

private abbrev encBasisStateNat : BasisStateNat ↪ List Bool :=
  encProd (encList encBasisVecNat) encUnaryMat

private def vecSubScaleNat (p m : ℕ) (u : List ℕ) (α : ℕ) (w : List ℕ) : List ℕ :=
  (List.range m).map fun col => natModSub p (u.getD col 0) (natModMul p α (w.getD col 0))

private def vecAddScaleNat (p r : ℕ) (u : List ℕ) (α : ℕ) (w : List ℕ) : List ℕ :=
  (List.range r).map fun a => natModAdd p (u.getD a 0) (natModMul p α (w.getD a 0))

private def reduceOneRowNatStep (p m r : ℕ) (acc : List ℕ × List ℕ) (b : BasisVecNat) :
    List ℕ × List ℕ :=
  let α := acc.1.getD b.1.1 0
  (vecSubScaleNat p m acc.1 α b.2.1, vecAddScaleNat p r acc.2 α b.2.2)

private def reduceOneRowNat (p m : ℕ) (basis : List BasisVecNat) (v : List ℕ) :
    List ℕ × List ℕ :=
  basis.foldl (reduceOneRowNatStep p m basis.length)
    ((List.range m).map fun col => v.getD col 0 % max p 1, List.replicate basis.length 0)

private def basisReduceNatStep (p m : ℕ) (st : BasisStateNat) (vp : List ℕ × ℕ) :
    BasisStateNat :=
  let q := max p 1
  let r := st.1.length
  let res := reduceOneRowNat p m st.1 vp.1
  let cur := res.1
  let coord := res.2
  ((List.range m).find? fun col => decide (cur.getD col 0 % q ≠ 0)).elim
    (st.1, st.2 ++ [coord])
    fun pcol =>
      let inv := natModInv q (cur.getD pcol 0 % q)
      let normRow := cur.map fun x => natModMul p inv x
      let invCoord := coord.map (fun x => natModNeg p (natModMul p inv x)) ++ [inv]
      let unitCoord := List.replicate r 0 ++ [1 % q]
      (st.1 ++ [((pcol, vp.2), (normRow, invCoord))], st.2 ++ [unitCoord])

private def basisReduceNat (p m : ℕ) (rows : List (List ℕ)) : List ℕ × List (List ℕ) :=
  let st := rows.zipIdx.foldl (basisReduceNatStep p m) ([], [])
  (st.1.map (fun b => b.1.2), st.2)

private def transEntryNat (p : ℕ) (widths : List ℕ) (weights : List (List (List (List ℕ))))
    (k : ℕ) (C : List (List ℕ)) (j a x : ℕ) : ℕ :=
  (List.range (widths.getD k 0)).foldl
    (fun acc l =>
      natModAdd p acc
        (natModMul p ((C.getD l []).getD a 0)
          ((((weights.getD k []).getD x []).getD l []).getD j 0)))
    0

private def razShpilkaNatTransitionRows (p numVars : ℕ) (widths : List ℕ)
    (weights : List (List (List (List ℕ)))) (k r : ℕ) (C : List (List ℕ)) : List (List ℕ) :=
  (List.range (widths.getD (k + 1) 0)).map fun j =>
    (List.range r).flatMap fun a =>
      (List.range numVars).map fun x => transEntryNat p widths weights k C j a x

private def razShpilkaNatStep (p numVars : ℕ) (widths : List ℕ)
    (weights : List (List (List (List ℕ)))) (st : List ℕ × List (List ℕ)) (k : ℕ) :
    List ℕ × List (List ℕ) :=
  basisReduceNat p (st.1.length * numVars)
    (razShpilkaNatTransitionRows p numVars widths weights k st.1.length st.2)

/-- Runtime-`p` modular layered Raz–Shpilka zero checker on serialized `ℕ` weights modulo
`max p 1`. -/
def razShpilkaNatIsZero (p numVars degree : ℕ) (widths : List ℕ)
    (weights : List (List (List (List ℕ)))) : Bool :=
  let q := max p 1
  ((List.range degree).foldl (razShpilkaNatStep p numVars widths weights)
    ([0], [[1 % q]])).1.isEmpty

/-! #### Equivalence between `ℕ`-modular reduction and `ZMod p` `razShpilkaIsZero` -/

private def natRowToZMod (p : ℕ) (r : List ℕ) : List (ZMod p) :=
  r.map Nat.cast

private def basisVecNatToZMod (p : ℕ) (b : BasisVecNat) : BasisVec (ZMod p) :=
  ⟨b.1.1, b.1.2, natRowToZMod p b.2.1, natRowToZMod p b.2.2⟩

private def basisStateNatToZMod (p : ℕ) (st : BasisStateNat) : BasisState (ZMod p) :=
  ⟨st.1.map (basisVecNatToZMod p), st.2.map (natRowToZMod p)⟩

private theorem getD_natRowToZMod (p : ℕ) (r : List ℕ) (i : ℕ) :
    (natRowToZMod p r).getD i 0 = ((r.getD i 0 : ℕ) : ZMod p) := by
  dsimp only [natRowToZMod]
  by_cases hi : i < r.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hge : r.length ≤ i := Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem getD_map_natRowToZMod (p : ℕ) (rs : List (List ℕ)) (i j : ℕ) :
    ((rs.map (natRowToZMod p)).getD i []).getD j 0 = (((rs.getD i []).getD j 0 : ℕ) : ZMod p) := by
  by_cases hi : i < rs.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
    exact getD_natRowToZMod p rs[i] j
  · have hge : rs.length ≤ i := Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem natRowToZMod_vecSubScale {p : ℕ} [Fact p.Prime] (m : ℕ) (u : List ℕ) (α : ℕ)
    (w : List ℕ) :
    natRowToZMod p (vecSubScaleNat p m u α w) =
      vecSubScale m (natRowToZMod p u) (α : ZMod p) (natRowToZMod p w) := by
  rw [natRowToZMod, vecSubScaleNat, vecSubScale, List.map_map]
  refine List.map_congr_left fun col _ => ?_
  dsimp only [Function.comp_apply]
  rw [natCast_natModSub, natCast_natModMul, getD_natRowToZMod, getD_natRowToZMod]

private theorem natRowToZMod_vecAddScale {p : ℕ} [Fact p.Prime] (r : ℕ) (u : List ℕ) (α : ℕ)
    (w : List ℕ) :
    natRowToZMod p (vecAddScaleNat p r u α w) =
      vecAddScale r (natRowToZMod p u) (α : ZMod p) (natRowToZMod p w) := by
  rw [natRowToZMod, vecAddScaleNat, vecAddScale, List.map_map]
  refine List.map_congr_left fun a _ => ?_
  dsimp only [Function.comp_apply]
  rw [natCast_natModAdd, natCast_natModMul, getD_natRowToZMod, getD_natRowToZMod]

private theorem reduceOneRowNat_eq {p : ℕ} [Fact p.Prime] (m : ℕ) (basis : List BasisVecNat)
    (v : List ℕ) :
    let res := reduceOneRowNat p m basis v
    (natRowToZMod p res.1, natRowToZMod p res.2) =
      reduceOneRow (K := ZMod p) m (basis.map (basisVecNatToZMod p)) (natRowToZMod p v) := by
  dsimp only [reduceOneRowNat, reduceOneRow]
  have hlen : (basis.map (basisVecNatToZMod p)).length = basis.length := by simp
  rw [hlen, List.foldl_map]
  have hinit : (natRowToZMod p ((List.range m).map fun col => v.getD col 0 % max p 1),
      natRowToZMod p (List.replicate basis.length 0)) =
      ((List.range m).map fun col => (natRowToZMod p v).getD col 0,
        List.replicate basis.length (0 : ZMod p)) := by
    refine Prod.ext ?_ ?_
    · rw [natRowToZMod, List.map_map]
      refine List.map_congr_left fun col _ => ?_
      dsimp only [Function.comp_apply]
      rw [Nat.max_eq_left (Fact.out : p.Prime).one_lt.le, ZMod.natCast_mod, getD_natRowToZMod]
    · simp [natRowToZMod, List.map_replicate]
  have hgen : ∀ (bs : List BasisVecNat) (acc : List ℕ × List ℕ)
      (zacc : List (ZMod p) × List (ZMod p)),
      (natRowToZMod p acc.1, natRowToZMod p acc.2) = zacc →
      let res := bs.foldl (reduceOneRowNatStep p m basis.length) acc
      (natRowToZMod p res.1, natRowToZMod p res.2) =
        bs.foldl (fun z (b : BasisVecNat) =>
          let zb := basisVecNatToZMod p b
          let α := z.1.getD zb.pivCol 0
          (vecSubScale m z.1 α zb.normRow, vecAddScale basis.length z.2 α zb.invCoord))
          zacc := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ h
      exact h
    | cons b bs ih =>
      intro acc zacc h
      simp only [List.foldl_cons]
      refine ih _ _ ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      dsimp only [reduceOneRowNatStep, basisVecNatToZMod]
      rw [← h1, ← h2, getD_natRowToZMod, natRowToZMod_vecSubScale, natRowToZMod_vecAddScale]
  exact hgen basis _ _ hinit

private theorem basisReduceNatStep_eq {p : ℕ} [Fact p.Prime] (m : ℕ) (st : BasisStateNat)
    (vp : List ℕ × ℕ) :
    basisStateNatToZMod p (basisReduceNatStep p m st vp) =
      basisReduceStep (K := ZMod p) m (basisStateNatToZMod p st) (natRowToZMod p vp.1, vp.2) := by
  have hp1 : max p 1 = p := Nat.max_eq_left (Fact.out : p.Prime).one_lt.le
  have hres := reduceOneRowNat_eq (p := p) m st.1 vp.1
  dsimp only [basisReduceNatStep, basisReduceStep, basisStateNatToZMod]
  set res := reduceOneRowNat p m st.1 vp.1
  set zres := reduceOneRow m (st.1.map (basisVecNatToZMod p)) (natRowToZMod p vp.1)
  have hres1 : natRowToZMod p res.1 = zres.1 := congrArg Prod.fst hres
  have hres2 : natRowToZMod p res.2 = zres.2 := congrArg Prod.snd hres
  have hfind : (List.range m).find? (fun col => decide (res.1.getD col 0 % max p 1 ≠ 0)) =
      (List.range m).find? (fun col => decide (zres.1.getD col 0 ≠ 0)) := by
    congr 1
    funext col
    refine decide_eq_decide.mpr ?_
    rw [hp1, ← hres1, getD_natRowToZMod, ne_eq, ne_eq, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
  rw [hfind]
  cases hf : (List.range m).find? (fun col => decide (zres.1.getD col 0 ≠ 0)) with
  | none => simp [Option.elim, hres2]
  | some pcol =>
    have hp_nz_z : zres.1.getD pcol 0 ≠ 0 := by
      have := List.find?_some hf
      simpa only [decide_eq_true_eq] using this
    have hp_nz : res.1.getD pcol 0 % p ≠ 0 := by
      rwa [← hres1, getD_natRowToZMod, ne_eq, ZMod.natCast_eq_zero_iff,
        Nat.dvd_iff_mod_eq_zero] at hp_nz_z
    have hinv_z : (natModInv (max p 1) (res.1.getD pcol 0 % max p 1) : ZMod p) =
        (zres.1.getD pcol 0)⁻¹ := by
      rw [hp1,
        natCast_natModInv (a := res.1.getD pcol 0 % p) (by simpa [Nat.mod_mod] using hp_nz),
        ← hres1, getD_natRowToZMod, ZMod.natCast_mod]
    simp only [Option.elim, List.map_append, List.map_singleton, List.length_map]
    refine congrArg₂ BasisState.mk ?_ ?_
    · refine congrArg (st.1.map (basisVecNatToZMod p) ++ [·]) ?_
      dsimp only [basisVecNatToZMod, natRowToZMod]
      refine congrArg₂ (BasisVec.mk pcol vp.2) ?_ ?_
      · rw [List.map_map, ← hres1, natRowToZMod, List.map_map]
        refine List.map_congr_left fun x _ => ?_
        dsimp only [Function.comp_apply]
        rw [natCast_natModMul, hinv_z,
          show List.map (Nat.cast : ℕ → ZMod p) res.1 = zres.1 from hres1]
      · rw [List.map_append, List.map_singleton, List.map_map, ← hres2, natRowToZMod,
          List.map_map]
        refine congrArg₂ List.append (List.map_congr_left fun x _ => ?_)
          (congrArg List.singleton hinv_z)
        dsimp only [Function.comp_apply]
        rw [natCast_natModNeg, natCast_natModMul, hinv_z]
    · refine congrArg (st.2.map (natRowToZMod p) ++ [·]) ?_
      simp [natRowToZMod, List.map_replicate, hp1,
        Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]

private theorem basisReduceNat_eq {p : ℕ} [Fact p.Prime] (m : ℕ) (rows : List (List ℕ)) :
    let out := basisReduceNat p m rows
    let zout := basisReduce (K := ZMod p) m (rows.map (natRowToZMod p))
    out.1 = zout.1 ∧ out.2.map (natRowToZMod p) = zout.2 := by
  dsimp only [basisReduceNat, basisReduce]
  have hzip : (rows.map (natRowToZMod p)).zipIdx =
      rows.zipIdx.map fun vp => (natRowToZMod p vp.1, vp.2) := by
    induction rows using List.reverseRecOn with
    | nil => simp
    | append_singleton rs r ih =>
      simp [List.zipIdx_append, List.map_append, ih]
  rw [hzip, List.foldl_map]
  have hfold : ∀ (l : List (List ℕ × ℕ)) (st : BasisStateNat),
      basisStateNatToZMod p (l.foldl (basisReduceNatStep p m) st) =
        l.foldl (fun zst vp => basisReduceStep m zst (natRowToZMod p vp.1, vp.2))
          (basisStateNatToZMod p st) := by
    intro l
    induction l with
    | nil =>
      intro st
      rfl
    | cons vp l ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih, basisReduceNatStep_eq]
  have hres := hfold rows.zipIdx ([], [])
  have h0 : basisStateNatToZMod p ([], []) = ⟨[], []⟩ := rfl
  rw [h0] at hres
  have hb : (rows.zipIdx.foldl (basisReduceNatStep p m) ([], [])).1.map (basisVecNatToZMod p) =
      (List.foldl (fun zst vp => basisReduceStep m zst (natRowToZMod p vp.1, vp.2))
        ⟨[], []⟩ rows.zipIdx).basis :=
    congrArg BasisState.basis hres
  have hrc := congrArg BasisState.rowCoords hres
  refine ⟨?_, hrc⟩
  have hmap : (rows.zipIdx.foldl (basisReduceNatStep p m) ([], [])).1.map (fun b => b.1.2) =
      ((rows.zipIdx.foldl (basisReduceNatStep p m) ([], [])).1.map
        (basisVecNatToZMod p)).map BasisVec.rowIdx := by
    rw [List.map_map]
    rfl
  rw [hmap, hb]

/-- `razShpilkaNatIsZero` matches `razShpilkaIsZero A` for any `NoncommABP (ZMod p) (Fin numVars)
degree` whose widths and weights match `widths` and `weights` mod `p`. -/
theorem razShpilkaNatIsZero_eq {p numVars degree : ℕ} [Fact p.Prime] (widths : List ℕ)
    (weights : List (List (List (List ℕ)))) (A : NoncommABP (ZMod p) (Fin numVars) degree)
    (hw : ∀ k ≤ degree, A.width k = widths.getD k 0)
    (hwt : ∀ (k : ℕ) (_ : k < degree) (x : Fin numVars) (l : Fin (A.width k))
      (j : Fin (A.width (k + 1))),
      ((((weights.getD k []).getD x.val []).getD l.val []).getD j.val 0 : ZMod p) =
        A.weight k x l j) :
    razShpilkaNatIsZero p numVars degree widths weights = razShpilkaIsZero A := by
  have hfold : ∀ t ≤ degree,
      let out := (List.range t).foldl (razShpilkaNatStep p numVars widths weights)
        ([0], [[1 % max p 1]])
      let zout := (List.range t).foldl (razShpilkaStep A) ([0], [[1]])
      out.1 = zout.1 ∧ out.2.map (natRowToZMod p) = zout.2 := by
    intro t ht
    induction t with
    | zero =>
      simp [Nat.max_eq_left (Fact.out : p.Prime).one_lt.le, natRowToZMod,
        Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
    | succ t ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_lt ht)
      set st := (List.range t).foldl (razShpilkaNatStep p numVars widths weights)
        ([0], [[1 % max p 1]])
      set zst := (List.range t).foldl (razShpilkaStep A) ([0], [[1]])
      dsimp only [razShpilkaNatStep, razShpilkaStep]
      have hrows : (razShpilkaNatTransitionRows p numVars widths weights t st.1.length st.2).map
          (natRowToZMod p) = razShpilkaTransitionRows A t zst.1.length zst.2 := by
        dsimp only [razShpilkaNatTransitionRows, razShpilkaTransitionRows]
        rw [List.map_map, h1, ← hw (t + 1) ht]
        refine List.map_congr_left fun j hj => ?_
        have hj_lt : j < A.width (t + 1) := List.mem_range.mp hj
        dsimp only [Function.comp_apply, natRowToZMod]
        rw [List.map_flatMap]
        refine List.flatMap_congr fun a _ => ?_
        rw [List.map_map]
        refine List.map_congr_left fun x hx => ?_
        have hx_lt : x < numVars := List.mem_range.mp hx
        dsimp only [Function.comp_apply, transEntryNat]
        simp only [hj_lt, hx_lt, ↓reduceDIte, ← hw t (Nat.le_of_lt ht)]
        have hstep_cast : ∀ (n : ℕ) (hn : n ≤ A.width t) (acc0 : ℕ) (zacc0 : ZMod p),
            (acc0 : ZMod p) = zacc0 →
            (((List.range n).foldl (fun acc l => natModAdd p acc
              (natModMul p ((st.2.getD l []).getD a 0)
                ((((weights.getD t []).getD x []).getD l []).getD j 0))) acc0 : ℕ) : ZMod p) =
            (List.range n).foldl (fun zacc l =>
              if hl : l < A.width t then
                zacc + (zst.2.getD l []).getD a 0 * A.weight t ⟨x, hx_lt⟩ ⟨l, hl⟩ ⟨j, hj_lt⟩
              else zacc) zacc0 := by
          intro n
          induction n with
          | zero =>
            intro _ _ _ h
            exact h
          | succ n ihn =>
            intro hn acc0 zacc0 h
            have hn_lt : n < A.width t := hn
            simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
              hn_lt, ↓reduceDIte]
            rw [natCast_natModAdd, natCast_natModMul, ihn (Nat.le_of_lt hn_lt) acc0 zacc0 h,
              ← h2, getD_map_natRowToZMod, hwt t ht ⟨x, hx_lt⟩ ⟨n, hn_lt⟩ ⟨j, hj_lt⟩]
        exact hstep_cast (A.width t) le_rfl 0 0 Nat.cast_zero
      have hbr := basisReduceNat_eq (p := p) (st.1.length * numVars)
        (razShpilkaNatTransitionRows p numVars widths weights t st.1.length st.2)
      rw [hrows, show basisReduce (st.1.length * numVars)
        (razShpilkaTransitionRows A t zst.1.length zst.2) = basisReduce (zst.1.length * numVars)
        (razShpilkaTransitionRows A t zst.1.length zst.2) by rw [h1]] at hbr
      exact hbr
  dsimp only [razShpilkaNatIsZero, razShpilkaIsZero, razShpilkaLayers, razShpilkaLayerAt]
  exact congrArg List.isEmpty (hfold degree le_rfl).1

section NatModPolyTime

open ComputableInPolyTime

attribute [local fun_prop] polytime_getElem?_getD natModInv_polyTime'

@[local fun_prop]
private theorem natModAdd_polyTime {α : Type} {encIn : α ↪ List Bool} {p a b : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => natModAdd (p x) (a x) (b x)) encIn encUnary := by
  have hp_max := unary_max.comp (hp.prod (const 1))
  exact unary_mod' (unary_add' ha hb) hp_max

@[local fun_prop]
private theorem natModMul_polyTime {α : Type} {encIn : α ↪ List Bool} {p a b : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => natModMul (p x) (a x) (b x)) encIn encUnary := by
  have hp_max := unary_max.comp (hp.prod (const 1))
  exact unary_mod' (unary_mul' ha hb) hp_max

@[local fun_prop]
private theorem natModNeg_polyTime {α : Type} {encIn : α ↪ List Bool} {p a : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => natModNeg (p x) (a x)) encIn encUnary := by
  have hp_max := unary_max.comp (hp.prod (const 1))
  exact unary_mod' (unary_sub' hp_max (unary_mod' ha hp_max)) hp_max

@[local fun_prop]
private theorem natModSub_polyTime {α : Type} {encIn : α ↪ List Bool} {p a b : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => natModSub (p x) (a x) (b x)) encIn encUnary := by
  have hp_max := unary_max.comp (hp.prod (const 1))
  exact unary_mod' (unary_add' (unary_mod' ha hp_max) (unary_sub' hp_max (unary_mod' hb hp_max)))
    hp_max

private theorem vecSubScaleNat_props (p m : ℕ) (u : List ℕ) (α : ℕ) (w : List ℕ) :
    (vecSubScaleNat p m u α w).length = m ∧ ∀ x ∈ vecSubScaleNat p m u α w, x ≤ p := by
  refine ⟨by simp [vecSubScaleNat], fun x hx => ?_⟩
  obtain ⟨col, _, rfl⟩ := List.mem_map.mp hx
  exact natModSub_le p _ _

private theorem vecAddScaleNat_props (p r : ℕ) (u : List ℕ) (α : ℕ) (w : List ℕ) :
    (vecAddScaleNat p r u α w).length = r ∧ ∀ x ∈ vecAddScaleNat p r u α w, x ≤ p := by
  refine ⟨by simp [vecAddScaleNat], fun x hx => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact natModAdd_le p _ _

private theorem reduceOneRowNat_spec :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List BasisVecNat) × List ℕ => reduceOneRowNat q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) (encList encBasisVecNat)) (encList encUnary))
      (encProd (encList encUnary) (encList encUnary)) ∧
    ∀ p m basis v,
      (reduceOneRowNat p m basis v).1.length = m ∧
      (reduceOneRowNat p m basis v).2.length = basis.length ∧
      (∀ x ∈ (reduceOneRowNat p m basis v).1, x ≤ p) ∧
      (∀ x ∈ (reduceOneRowNat p m basis v).2, x ≤ p) := by
  let encIn := encProd (encProd (encProd encUnary encUnary) (encList encBasisVecNat))
    (encList encUnary)
  let inv : ((ℕ × ℕ) × List BasisVecNat) × List ℕ → List BasisVecNat → List ℕ × List ℕ → Prop :=
    fun ⟨⟨⟨p, m⟩, basis⟩, _⟩ _ acc =>
      acc.1.length = m ∧ acc.2.length = basis.length ∧
      (∀ x ∈ acc.1, x ≤ p) ∧ (∀ x ∈ acc.2, x ≤ p)
  have hstep_pt : ComputableInPolyTime
      (fun x : ((ℕ × ℕ × ℕ) × (List ℕ × List ℕ)) × BasisVecNat =>
        reduceOneRowNatStep x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2)
      (encProd (encProd (encProd encUnary (encProd encUnary encUnary))
        (encProd (encList encUnary) (encList encUnary))) encBasisVecNat)
      (encProd (encList encUnary) (encList encUnary)) := by
    polytime [reduceOneRowNatStep, vecSubScaleNat, vecAddScaleNat]
  have hres := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encProd encUnary (encProd encUnary encUnary))
    (encA := encBasisVecNat) (encB := encProd (encList encUnary) (encList encUnary))
    (encL := encList encBasisVecNat)
    (par := fun q => (q.1.1.1, q.1.1.2, q.1.2.length))
    (list := fun q => q.1.2)
    (init := fun ⟨⟨⟨p, m⟩, basis⟩, v⟩ =>
      ((List.range m).map fun col => v.getD col 0 % max p 1, List.replicate basis.length 0))
    (step := fun ⟨p, m, r⟩ acc b => reduceOneRowNatStep p m r acc b)
    (by polytime) (by polytime) (by polytime) hstep_pt inv
    (fun ⟨⟨⟨p, m⟩, basis⟩, v⟩ => by
      refine ⟨by simp, by simp, fun x hx => ?_, fun x hx => ?_⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        exact mod_max_le p _
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
        exact Nat.zero_le p)
    (fun ⟨⟨⟨p, m⟩, basis⟩, _⟩ _ _ _ _ _ =>
      ⟨(vecSubScaleNat_props ..).1, (vecAddScaleNat_props ..).1,
        (vecSubScaleNat_props ..).2, (vecAddScaleNat_props ..).2⟩)
    (size := fun q => 16 * ((encIn q).length + 1) ^ 2) (by growth_poly)
    (fun ⟨⟨⟨p, m⟩, basis⟩, v⟩ _ acc _ ⟨h1, h2, h3, h4⟩ => by
      set L := (encIn (((p, m), basis), v)).length
      have hp_le : p ≤ L := by enc_len [L, encIn]
      have hm_le : m ≤ L := by enc_len [L, encIn]
      have hb_le : basis.length ≤ L := by
        have := length_le_length_encList encBasisVecNat basis
        enc_len [L, encIn]
      have ha1 := length_encList_unary_le (h1.le.trans hm_le) fun x hx => (h3 x hx).trans hp_le
      have ha2 := length_encList_unary_le (h2.le.trans hb_le) fun x hx => (h4 x hx).trans hp_le
      rw [length_encProd]
      nlinarith)
  exact ⟨hres.1, fun p m basis v => hres.2 (((p, m), basis), v)⟩

private theorem reduceOneRowNat_props (p m : ℕ) (basis : List BasisVecNat) (v : List ℕ) :
    (reduceOneRowNat p m basis v).1.length = m ∧
    (reduceOneRowNat p m basis v).2.length = basis.length ∧
    (∀ x ∈ (reduceOneRowNat p m basis v).1, x ≤ p) ∧
    (∀ x ∈ (reduceOneRowNat p m basis v).2, x ≤ p) :=
  reduceOneRowNat_spec.2 p m basis v

@[local fun_prop]
private theorem reduceOneRowNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p m : α → ℕ} {basis : α → List BasisVecNat} {v : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hb : ComputableInPolyTime basis encIn (encList encBasisVecNat))
    (hv : ComputableInPolyTime v encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => reduceOneRowNat (p x) (m x) (basis x) (v x))
      encIn (encProd (encList encUnary) (encList encUnary)) :=
  reduceOneRowNat_spec.1.comp (((hp.prod hm).prod hb).prod hv)

private structure BasisReduceNatInv (q : (ℕ × ℕ) × List (List ℕ))
    (consumed : List (List ℕ × ℕ)) (st : BasisStateNat) : Prop where
  basis_len : st.1.length ≤ consumed.length
  basis_props : ∀ b ∈ st.1, b.1.1 ≤ q.1.2 ∧ b.1.2 ≤ q.2.length ∧
    b.2.1.length = q.1.2 ∧ (∀ x ∈ b.2.1, x ≤ q.1.1) ∧
    b.2.2.length ≤ consumed.length ∧ ∀ x ∈ b.2.2, x ≤ q.1.1
  rc_len : st.2.length = consumed.length
  rc_props : ∀ c ∈ st.2, c.length ≤ consumed.length ∧ ∀ x ∈ c, x ≤ q.1.1

private theorem basisReduceNatStep_preserves (q : (ℕ × ℕ) × List (List ℕ))
    (consumed : List (List ℕ × ℕ)) (st : BasisStateNat) (vp : List ℕ × ℕ)
    (hpref : consumed ++ [vp] <+: q.2.zipIdx) (hinv : BasisReduceNatInv q consumed st) :
    BasisReduceNatInv q (consumed ++ [vp]) (basisReduceNatStep q.1.1 q.1.2 st vp) := by
  have hj_lt : vp.2 < q.2.length := by
    have hmem : vp ∈ q.2.zipIdx := hpref.subset (by simp)
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hget⟩
    rw [List.getElem_zipIdx] at hget
    have hidx_len : idx < q.2.length := by simpa using hidx
    have hvp2 : vp.2 = idx := by simpa using congrArg Prod.snd hget.symm
    omega
  obtain ⟨hr1, hr2, hr3, hr4⟩ := reduceOneRowNat_props q.1.1 q.1.2 st.1 vp.1
  have hlen := hinv.basis_len
  dsimp only [basisReduceNatStep]
  cases hf : (List.range q.1.2).find?
      (fun col => decide ((reduceOneRowNat q.1.1 q.1.2 st.1 vp.1).1.getD col 0 %
        max q.1.1 1 ≠ 0)) with
  | none =>
    refine ⟨hlen.trans (by simp), fun b hb => ?_, by simp [hinv.rc_len], fun c hc => ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.basis_props b hb
      exact ⟨h1, h2, h3, h4, h5.trans (by simp), h6⟩
    · rcases List.mem_append.mp hc with hc | hc
      · exact ⟨(hinv.rc_props c hc).1.trans (by simp), (hinv.rc_props c hc).2⟩
      · rcases List.mem_singleton.mp hc with rfl
        refine ⟨?_, hr4⟩
        simp [hr2]
        omega
  | some pcol =>
    have hpcol_lt : pcol < q.1.2 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    refine ⟨by simp [hlen], fun b hb => ?_, by simp [hinv.rc_len], fun c hc => ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.basis_props b hb
        exact ⟨h1, h2, h3, h4, h5.trans (by simp), h6⟩
      · rcases List.mem_singleton.mp hb with rfl
        refine ⟨hpcol_lt.le, hj_lt.le, by simpa using hr1, fun x hx => ?_, by simp [hr2, hlen],
          fun x hx => ?_⟩
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
          exact natModMul_le q.1.1 _ _
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
            exact natModNeg_le q.1.1 _
          · rcases List.mem_singleton.mp hx with rfl
            exact natModInv_max_le q.1.1 _
    · rcases List.mem_append.mp hc with hc | hc
      · exact ⟨(hinv.rc_props c hc).1.trans (by simp), (hinv.rc_props c hc).2⟩
      · rcases List.mem_singleton.mp hc with rfl
        refine ⟨by simp [hlen], fun x hx => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
          exact Nat.zero_le _
        · rcases List.mem_singleton.mp hx with rfl
          exact mod_max_le q.1.1 1

private theorem length_encBasisStateNat_of_inv (q : (ℕ × ℕ) × List (List ℕ))
    (consumed : List (List ℕ × ℕ)) (st : BasisStateNat)
    (hpref : consumed <+: q.2.zipIdx) (hinv : BasisReduceNatInv q consumed st) :
    (encBasisStateNat st).length ≤ 64 *
      ((encProd (encProd encUnary encUnary) (encList (encList encUnary)) q).length + 1) ^ 3 := by
  set encIn := encProd (encProd encUnary encUnary) (encList (encList encUnary))
  set L := (encIn q).length
  have hcons_le : consumed.length ≤ q.2.length := by simpa using hpref.length_le
  have hp_le : q.1.1 ≤ L := by enc_len [L, encIn]
  have hm_le : q.1.2 ≤ L := by enc_len [L, encIn]
  have hrows_le : q.2.length ≤ L := by
    have := length_le_length_encList (encList encUnary) q.2
    enc_len [L, encIn]
  have hlen_le : consumed.length ≤ L := hcons_le.trans hrows_le
  have hB : (encList encBasisVecNat st.1).length ≤
      L * (2 * (2 * (2 * L + 1 + L) + 1 +
        (2 * (L * (2 * L + 1)) + 1 + L * (2 * L + 1))) + 1) := by
    refine length_encList_le_mul encBasisVecNat (hinv.basis_len.trans hlen_le) fun b hb => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.basis_props b hb
    dsimp only [encBasisVecNat]
    simp only [length_encProd, encUnary_apply, List.length_replicate]
    have hnorm := length_encList_unary_le (h3.le.trans hm_le) fun x hx => (h4 x hx).trans hp_le
    have hinvC := length_encList_unary_le (h5.trans hlen_le) fun x hx => (h6 x hx).trans hp_le
    have h1' : b.1.1 ≤ L := h1.trans hm_le
    have h2' : b.1.2 ≤ L := h2.trans hrows_le
    omega
  have hR : (encList (encList encUnary) st.2).length ≤ L * (2 * (L * (2 * L + 1)) + 1) :=
    length_encList_le_mul (encList encUnary) (hinv.rc_len ▸ hlen_le) fun c hc => by
      obtain ⟨hlc, hxc⟩ := hinv.rc_props c hc
      exact length_encList_unary_le (hlc.trans hlen_le) fun x hx => (hxc x hx).trans hp_le
  dsimp only [encBasisStateNat]
  rw [length_encProd]
  nlinarith

private theorem basisReduceNat_spec :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℕ) => basisReduceNat q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) (encList (encList encUnary)))
      (encProd (encList encUnary) (encList (encList encUnary))) ∧
    ∀ p m rows,
      (basisReduceNat p m rows).1.length ≤ rows.length ∧
      (∀ i ∈ (basisReduceNat p m rows).1, i ≤ rows.length) ∧
      (basisReduceNat p m rows).2.length = rows.length ∧
      (∀ c ∈ (basisReduceNat p m rows).2, c.length ≤ rows.length ∧ ∀ x ∈ c, x ≤ p) := by
  let encIn := encProd (encProd encUnary encUnary) (encList (encList encUnary))
  have hstep_pt : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × BasisStateNat) × (List ℕ × ℕ) =>
        basisReduceNatStep x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encUnary encUnary) encBasisStateNat)
        (encProd (encList encUnary) encUnary))
      encBasisStateNat := by
    unfold basisReduceNatStep
    exact ComputableInPolyTime.optionElimWithInput (encB := encUnary)
      (by polytime) (by polytime) (by polytime)
  have hres := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encProd encUnary encUnary)
    (encA := encProd (encList encUnary) encUnary) (encB := encBasisStateNat)
    (encL := encList (encProd (encList encUnary) encUnary))
    (par := Prod.fst) (list := fun q => q.2.zipIdx)
    (init := fun _ => (([], []) : BasisStateNat))
    (step := fun par st vp => basisReduceNatStep par.1 par.2 st vp)
    (by polytime) (by polytime) (by polytime) hstep_pt
    BasisReduceNatInv (fun _ => ⟨by simp, by simp, rfl, by simp⟩)
    (fun q consumed st vp hpref hinv => basisReduceNatStep_preserves q consumed st vp hpref hinv)
    (PolyBounded.of_forall_le 64 3 fun _ => le_rfl)
    length_encBasisStateNat_of_inv
  have hpt : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List (List ℕ) => basisReduceNat q.1.1 q.1.2 q.2)
      encIn (encProd (encList encUnary) (encList (encList encUnary))) :=
    ComputableInPolyTime.prod
      (ComputableInPolyTime.mapWithInput hres.1.fst' (by polytime))
      hres.1.snd'
  refine ⟨hpt, fun p m rows => ?_⟩
  obtain ⟨hlen_b, hprops_b, hlen_r, hprops_r⟩ := hres.2 ((p, m), rows)
  simp only [List.length_zipIdx] at hlen_b hlen_r hprops_r
  dsimp only [basisReduceNat]
  refine ⟨by simpa using hlen_b, fun i hi => ?_, by simpa using hlen_r, hprops_r⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
  exact (hprops_b b hb).2.1

private theorem basisReduceNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p m : α → ℕ} {rows : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => basisReduceNat (p x) (m x) (rows x))
      encIn (encProd (encList encUnary) (encList (encList encUnary))) := by
  have hc := basisReduceNat_spec.1.comp ((hp.prod hm).prod hrows)
  exact hc.of_enc_eq fun _ => rfl

private theorem foldl_natModAdd_polyTime {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {p : α → ℕ} {par : α → β} {list : α → List ℕ}
    (term : ℕ → β → ℕ → ℕ) (hp : ComputableInPolyTime p encIn encUnary)
    (hpar : ComputableInPolyTime par encIn encB)
    (hlist : ComputableInPolyTime list encIn (encList encUnary))
    (hterm : ComputableInPolyTime (fun q : (ℕ × β) × ℕ => term q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encB) encUnary) encUnary) :
    ComputableInPolyTime (fun z =>
      (list z).foldl (fun acc l => natModAdd (p z) acc (term (p z) (par z) l)) 0)
      encIn encUnary := by
  let encP := encProd encUnary encB
  let encTop := encProd encP (encList encUnary)
  have hterm' : ComputableInPolyTime (fun q : ((ℕ × β) × ℕ) × ℕ => term q.1.1.1 q.1.1.2 q.2)
      (encProd (encProd encP encUnary) encUnary) encUnary :=
    hterm.comp ((ComputableInPolyTime.id'.fst'.fst').prod ComputableInPolyTime.id'.snd')
  have hfold : ComputableInPolyTime
      (fun q : (ℕ × β) × List ℕ =>
        q.2.foldl (fun acc l => natModAdd q.1.1 acc (term q.1.1 q.1.2 l)) 0)
      encTop encUnary := by
    refine ComputableInPolyTime.foldlWith_inv (encIn := encTop) (encP := encP)
      (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
      (par := Prod.fst) (list := Prod.snd) (init := fun _ => 0)
      (step := fun q acc l => natModAdd q.1 acc (term q.1 q.2 l))
      (by polytime) (by polytime) (by polytime)
      (natModAdd_polyTime (by polytime) (by polytime) hterm')
      (fun q acc => acc ≤ q.1.1) (fun _ => Nat.zero_le _)
      (fun _ _ _ _ _ => natModAdd_le _ _ _)
      (PolyBounded.of_forall_le 4 1 fun _ => le_rfl) (fun q acc h => by
        set L := (encTop q).length
        have hp_le : q.1.1 ≤ L := by enc_len [L, encTop, encP]
        simp only [encUnary_apply, List.length_replicate]
        nlinarith [h.trans hp_le])
  exact (hfold.comp ((hp.prod hpar).prod hlist)).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem transEntryNat_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {widths : α → List ℕ} {weights : α → List (List (List (List ℕ)))}
    {k : α → ℕ} {C : α → List (List ℕ)} {j a x : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hwidths : ComputableInPolyTime widths encIn (encList encUnary))
    (hweights : ComputableInPolyTime weights encIn (encList (encList encUnaryMat)))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hC : ComputableInPolyTime C encIn encUnaryMat)
    (hj : ComputableInPolyTime j encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun z =>
      transEntryNat (p z) (widths z) (weights z) (k z) (C z) (j z) (a z) (x z))
      encIn encUnary := by
  let encPar := encProd (encList (encList encUnaryMat))
    (encProd (encProd encUnary encUnaryMat) (encProd encUnary (encProd encUnary encUnary)))
  let term : ℕ →
      List (List (List (List ℕ))) × (ℕ × List (List ℕ)) × ℕ × ℕ × ℕ → ℕ → ℕ :=
    fun p par l => natModMul p ((par.2.1.2.getD l []).getD par.2.2.2.1 0)
      ((((par.1.getD par.2.1.1 []).getD par.2.2.2.2 []).getD l []).getD par.2.2.1 0)
  have hterm : ComputableInPolyTime (fun q => term q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encPar) encUnary) encUnary := by
    dsimp only [term]
    polytime
  dsimp only [transEntryNat]
  exact (foldl_natModAdd_polyTime term hp
    (hweights.prod ((hk.prod hC).prod (hj.prod (ha.prod hx))))
    (show ComputableInPolyTime (fun z => List.range ((widths z).getD (k z) 0))
      encIn (encList encUnary) by polytime)
    hterm).of_enc_eq fun _ => by dsimp only [term, Function.comp_apply]

@[local fun_prop]
private theorem razShpilkaNatTransitionRows_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p numVars : α → ℕ} {widths : α → List ℕ} {weights : α → List (List (List (List ℕ)))}
    {k r : α → ℕ} {C : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hn : ComputableInPolyTime numVars encIn encUnary)
    (hwidths : ComputableInPolyTime widths encIn (encList encUnary))
    (hweights : ComputableInPolyTime weights encIn (encList (encList encUnaryMat)))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hC : ComputableInPolyTime C encIn encUnaryMat) :
    ComputableInPolyTime (fun z =>
      razShpilkaNatTransitionRows (p z) (numVars z) (widths z) (weights z) (k z) (r z) (C z))
      encIn encUnaryMat := by
  polytime [razShpilkaNatTransitionRows]

private theorem getD_unary_le_encList {l : List ℕ} {i : ℕ} :
    l.getD i 0 ≤ (encList encUnary l).length := by
  by_cases hlt : i < l.length
  · have h1 := length_le_encList_of_mem encUnary (List.getElem_mem hlt)
    simp only [encUnary_apply, List.length_replicate] at h1
    simpa [List.getD_eq_getElem?_getD, hlt] using h1
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

/-- Polynomial-time computability of the runtime-`p` modular layered Raz–Shpilka decider
`razShpilkaNatIsZero`. -/
theorem razShpilkaNatIsZero_polyTime {α : Type} {encIn : α ↪ List Bool}
    {p numVars degree : α → ℕ} {widths : α → List ℕ}
    {weights : α → List (List (List (List ℕ)))}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hn : ComputableInPolyTime numVars encIn encUnary)
    (hd : ComputableInPolyTime degree encIn encUnary)
    (hwidths : ComputableInPolyTime widths encIn (encList encUnary))
    (hweights : ComputableInPolyTime weights encIn (encList (encList encUnaryMat))) :
    ComputableInPolyTime (fun x =>
      razShpilkaNatIsZero (p x) (numVars x) (degree x) (widths x) (weights x)) encIn encBool := by
  let encPar := encProd (encProd encUnary encUnary)
    (encProd (encList encUnary) (encList (encList encUnaryMat)))
  let encSt := encProd (encList encUnary) encUnaryMat
  let encTop := encProd encPar encUnary
  let inv : ((ℕ × ℕ) × (List ℕ × List (List (List (List ℕ))))) × ℕ →
      List ℕ × List (List ℕ) → Prop :=
    fun q st =>
      let L := (encTop q).length
      st.1.length ≤ L + 1 ∧ (∀ i ∈ st.1, i ≤ L) ∧
      st.2.length ≤ L + 1 ∧ ∀ c ∈ st.2, c.length ≤ L + 1 ∧ ∀ y ∈ c, y ≤ q.1.1.1
  have hbase : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List ℕ × List (List (List (List ℕ))))) × ℕ =>
        (List.range q.2).foldl (fun st k =>
          razShpilkaNatStep q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 st k)
          ([0], [[1 % max q.1.1.1 1]]))
      encTop encSt := by
    refine ComputableInPolyTime.foldlWith_inv (encIn := encTop) (encP := encPar)
      (encA := encUnary) (encB := encSt) (encL := encList encUnary)
      (par := Prod.fst) (list := fun q => List.range q.2)
      (init := fun q => ([0], [[1 % max q.1.1.1 1]]))
      (step := fun par st k => razShpilkaNatStep par.1.1 par.1.2 par.2.1 par.2.2 st k)
      (by polytime) (by polytime) (by polytime)
      (basisReduceNat_polyTime (by polytime) (by polytime) (by polytime)) inv ?_ ?_
      (PolyBounded.of_forall_le 24 3 fun _ => le_rfl) ?_
    · intro q
      refine ⟨by simp, by simp, by simp, fun c hc => ?_⟩
      rcases List.mem_singleton.mp hc with rfl
      refine ⟨by simp, fun y hy => ?_⟩
      rcases List.mem_singleton.mp hy with rfl
      exact mod_max_le _ _
    · intro q st k _ _
      set L := (encTop q).length
      set rows := razShpilkaNatTransitionRows q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 k st.1.length st.2
      have hrows_le : rows.length ≤ L := by
        have hlen : rows.length = q.1.2.1.getD (k + 1) 0 := by
          simp [rows, razShpilkaNatTransitionRows]
        rw [hlen]
        exact getD_unary_le_encList.trans (by enc_len [L, encTop, encPar])
      obtain ⟨hb1, hb2, hb3, hb4⟩ := basisReduceNat_spec.2 q.1.1.1 (st.1.length * q.1.1.2) rows
      exact ⟨hb1.trans (hrows_le.trans (Nat.le_succ _)),
        fun i hi => (hb2 i hi).trans hrows_le,
        hb3.le.trans (hrows_le.trans (Nat.le_succ _)),
        fun c hc => ⟨(hb4 c hc).1.trans (hrows_le.trans (Nat.le_succ _)), (hb4 c hc).2⟩⟩
    · intro q st hinv
      set L := (encTop q).length
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hp_le : q.1.1.1 ≤ L := by enc_len [L, encTop, encPar]
      have hst1 := length_encList_unary_le h1 fun i hi => h2 i hi
      have hst2 := length_encList_le_mul (encList encUnary) h3 fun c hc =>
        length_encList_unary_le (h4 c hc).1 fun y hy => ((h4 c hc).2 y hy).trans hp_le
      rw [length_encProd]
      nlinarith
  exact ((ComputableInPolyTime.listIsEmpty (encA := encUnary) (encL := encList encUnary)).comp
    (hbase.comp (((hp.prod hn).prod (hwidths.prod hweights)).prod hd)).fst').of_enc_eq
      fun _ => rfl

end NatModPolyTime

end NatModEngine

/-! ### Part 3: Runtime-prime `ℕ`-modular matrix operations and general-ABP reduction helpers -/

section NatModMatrixOps

private theorem mod_sum_range_eq_foldl_zmod {p : ℕ} (f : ℕ → ZMod p) (n : ℕ) (acc0 : ZMod p) :
    (List.range n).foldl (fun acc i => acc + f i) acc0 = acc0 + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih, add_assoc]

private def matZeroNat (m : ℕ) : List (List ℕ) :=
  List.replicate m (List.replicate m 0)

private def matIdNat (p m : ℕ) : List (List ℕ) :=
  (List.range m).map fun i => (List.range m).map fun j => if i == j then 1 % max p 1 else 0

private def matAddNat (p m : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range m).map fun i => (List.range m).map fun j =>
    natModAdd p ((A.getD i []).getD j 0) ((B.getD i []).getD j 0)

private def matMulEntryNat (p m : ℕ) (A B : List (List ℕ)) (i j : ℕ) : ℕ :=
  (List.range m).foldl
    (fun acc k => natModAdd p acc (natModMul p ((A.getD i []).getD k 0) ((B.getD k []).getD j 0)))
    0

/-- Runtime-`p` modular matrix multiplication on `m × m` unary `ℕ` matrices. -/
def matMulNat (p m : ℕ) (A B : List (List ℕ)) : List (List ℕ) :=
  (List.range m).map fun i => (List.range m).map fun j => matMulEntryNat p m A B i j

private def constClosureStepNat (p m : ℕ) (C T : List (List ℕ)) (_ : ℕ) : List (List ℕ) :=
  matAddNat p m (matIdNat p m) (matMulNat p m C T)

/-- Runtime-`p` modular constant-path closure `I + C + … + C^(m - 1)` on an `m × m` matrix. -/
def constClosureNat (p m : ℕ) (C : List (List ℕ)) : List (List ℕ) :=
  (List.range m).foldl (constClosureStepNat p m C) (matZeroNat m)

/-- Homogenized degree-`d` layer width schedule `[1, inner, …, inner, 1]` for general ABPs. -/
def generalLayerWidthsNat (inner d : ℕ) : List ℕ :=
  (List.range (d + 1)).map fun k => if (k == 0) || (k == d) then 1 else inner

private def generalLayerMatNat (inner d k : ℕ) (stepM lastM : List (List ℕ)) :
    List (List ℕ) :=
  if d == 1 then [[(lastM.getD 0 []).getD (inner + 1) 0]]
  else if k == 0 then [(List.range inner).map fun j => (stepM.getD 0 []).getD (j + 1) 0]
  else if k + 1 == d then
    (List.range inner).map fun i => [(lastM.getD (i + 1) []).getD (inner + 1) 0]
  else
    (List.range inner).map fun i =>
      (List.range inner).map fun j => (stepM.getD (i + 1) []).getD (j + 1) 0

/-- Homogenized degree-`d` layer transition tables built from `stepMats` and `lastMats`. -/
def generalLayerWeightsNat (n inner d : ℕ)
    (stepMats lastMats : List (List (List ℕ))) : List (List (List (List ℕ))) :=
  (List.range d).map fun k =>
    (List.range n).map fun x =>
      generalLayerMatNat inner d k (stepMats.getD x []) (lastMats.getD x [])

private theorem matZeroNat_entry {m i j : ℕ} :
    ((matZeroNat m).getD i []).getD j 0 = 0 := by
  dsimp only [matZeroNat]
  by_cases hi : i < m
  · simp only [List.getD_eq_getElem?_getD, hi, ↓reduceIte, List.getElem?_replicate,
      Option.getD_some]
    by_cases hj : j < m <;> simp [hj]
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp hi]

private theorem matAddNat_entry {p m : ℕ} [Fact p.Prime] (A B : List (List ℕ))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    (((matAddNat p m A B).getD i []).getD j 0 : ZMod p) =
      ((A.getD i []).getD j 0 : ZMod p) + ((B.getD i []).getD j 0 : ZMod p) := by
  dsimp only [matAddNat]
  rw [List.getD_map_range _ _ hi, List.getD_map_range _ _ hj, natCast_natModAdd]

private theorem matIdNat_entry {p m i j : ℕ} [Fact p.Prime] (hi : i < m) (hj : j < m) :
    (((matIdNat p m).getD i []).getD j 0 : ZMod p) = if i = j then 1 else 0 := by
  dsimp only [matIdNat]
  rw [List.getD_map_range _ _ hi, List.getD_map_range _ _ hj]
  by_cases hij : i = j
  · simp [hij, Nat.max_eq_left (Fact.out : p.Prime).one_lt.le,
      Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  · simp [hij]

/-- Entrywise correspondence between `matMulNat` and matrix multiplication over `ZMod p`. -/
theorem matMulNat_entry {p m : ℕ} [Fact p.Prime] (A B : List (List ℕ))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    (((matMulNat p m A B).getD i []).getD j 0 : ZMod p) =
      ∑ k : Fin m, ((A.getD i []).getD k.val 0 : ZMod p) *
        ((B.getD k.val []).getD j 0 : ZMod p) := by
  dsimp only [matMulNat, matMulEntryNat]
  rw [List.getD_map_range _ _ hi, List.getD_map_range _ _ hj]
  have hfold : ∀ (n : ℕ) (acc0 : ℕ) (zacc0 : ZMod p), (acc0 : ZMod p) = zacc0 →
      (((List.range n).foldl (fun acc k =>
        natModAdd p acc (natModMul p ((A.getD i []).getD k 0) ((B.getD k []).getD j 0)))
          acc0 : ℕ) : ZMod p) =
      (List.range n).foldl (fun zacc k => zacc +
        ((A.getD i []).getD k 0 : ZMod p) * ((B.getD k []).getD j 0 : ZMod p)) zacc0 := by
    intro n
    induction n with
    | zero =>
      intro _ _ h
      exact h
    | succ n ih =>
      intro acc0 zacc0 h
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [natCast_natModAdd, natCast_natModMul, ih acc0 zacc0 h]
  rw [hfold m 0 0 Nat.cast_zero, mod_sum_range_eq_foldl_zmod, zero_add]
  exact (Fin.sum_univ_eq_sum_range _ m).symm

/-- Entrywise correspondence between `constClosureNat p m Cnat` and `∑ r ∈ range m, C ^ r`. -/
theorem constClosureNat_entry {p m : ℕ} [Fact p.Prime] {Cnat : List (List ℕ)}
    {C : Matrix (Fin m) (Fin m) (ZMod p)}
    (hC : ∀ u v : Fin m, ((Cnat.getD u.val []).getD v.val 0 : ZMod p) = C u v)
    (i j : Fin m) :
    (((constClosureNat p m Cnat).getD i.val []).getD j.val 0 : ZMod p) =
      (∑ r ∈ Finset.range m, C ^ r) i j := by
  have hstep : ∀ t ≤ m, ∀ u v : Fin m,
      ((((List.range t).foldl (constClosureStepNat p m Cnat)
        (matZeroNat m)).getD u.val []).getD v.val 0 : ZMod p) =
        (∑ r ∈ Finset.range t, C ^ r) u v := by
    intro t
    induction t with
    | zero =>
      intro _ u v
      rw [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, matZeroNat_entry]
      simp only [Matrix.zero_apply, Nat.cast_zero]
    | succ t ih =>
      intro ht u v
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ', pow_zero]
      erw [Matrix.add_apply, Matrix.one_apply]
      rw [add_comm ((∑ r ∈ Finset.range t, C ^ (r + 1)) u v)]
      dsimp only [constClosureStepNat]
      rw [matAddNat_entry _ _ u.isLt v.isLt, matIdNat_entry u.isLt v.isLt,
        matMulNat_entry _ _ u.isLt v.isLt]
      congr 1
      · by_cases huv : u = v
        · subst huv
          simp
        · simp [huv, Fin.val_eq_val]
      · have hmul : (∑ k : Fin m,
            ((Cnat.getD u.val []).getD k.val 0 : ZMod p) *
              ((((List.range t).foldl (constClosureStepNat p m Cnat)
                (matZeroNat m)).getD k.val []).getD v.val 0 : ZMod p)) =
            (C * ∑ r ∈ Finset.range t, C ^ r) u v := by
          erw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ => by
            rw [hC u k, ih (Nat.le_of_lt ht) k v]
        erw [hmul, Matrix.mul_sum, Matrix.sum_apply, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun r _ => by rw [← pow_succ']
  exact hstep m le_rfl i j

/-- Every in-bounds entry of `constClosureNat p m Cnat` is strictly below prime `p`. -/
theorem constClosureNat_entry_lt {p m : ℕ} [Fact p.Prime] (Cnat : List (List ℕ))
    {i j : ℕ} (hi : i < m) (hj : j < m) :
    ((constClosureNat p m Cnat).getD i []).getD j 0 < p := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  dsimp only [constClosureNat]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    constClosureStepNat, matAddNat, List.getD_map_range _ _ hi, List.getD_map_range _ _ hj]
  exact (Nat.mod_lt _ (by omega : 0 < max p 1)).trans_eq
    (Nat.max_eq_left (Fact.out : p.Prime).one_lt.le)

/-- Entry lookup for `generalLayerWidthsNat`. -/
theorem generalLayerWidthsNat_getD (inner d k : ℕ) (hk : k ≤ d) :
    (generalLayerWidthsNat inner d).getD k 0 = if k = 0 ∨ k = d then 1 else inner := by
  dsimp only [generalLayerWidthsNat]
  rw [List.getD_map_range _ _ (Nat.lt_succ_of_le hk)]
  simp

/-- Entry lookup for `generalLayerWeightsNat`. -/
theorem generalLayerWeightsNat_entry {n inner d k x l j : ℕ}
    (stepMats lastMats : List (List (List ℕ))) (hk : k < d) (hx : x < n)
    (hl : l < if k = 0 ∨ k = d then 1 else inner)
    (hj : j < if k + 1 = 0 ∨ k + 1 = d then 1 else inner) :
    ((((generalLayerWeightsNat n inner d stepMats lastMats).getD k []).getD x []).getD l []).getD j
        0 =
      if d = 1 then ((lastMats.getD x []).getD 0 []).getD (inner + 1) 0
      else if k = 0 then ((stepMats.getD x []).getD 0 []).getD (j + 1) 0
      else if k + 1 = d then ((lastMats.getD x []).getD (l + 1) []).getD (inner + 1) 0
      else ((stepMats.getD x []).getD (l + 1) []).getD (j + 1) 0 := by
  dsimp only [generalLayerWeightsNat]
  rw [List.getD_map_range _ _ hk, List.getD_map_range _ _ hx]
  dsimp only [generalLayerMatNat]
  by_cases hd1 : d = 1
  · subst hd1
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    have hl0 : l = 0 := Nat.lt_one_iff.mp (by simpa using hl)
    have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa using hj)
    simp [hl0, hj0]
  · have hbd1 : (d == 1) = false := beq_false_of_ne hd1
    by_cases hk0 : k = 0
    · subst hk0
      have hl0 : l = 0 := Nat.lt_one_iff.mp (by simpa using hl)
      have hj' : j < inner := by simpa [hd1, Ne.symm hd1] using hj
      simp only [hbd1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hl0,
        List.getD_cons_zero]
      rw [List.getD_map_range _ _ hj']
      simp [hd1]
    · have hbk0 : (k == 0) = false := beq_false_of_ne hk0
      by_cases hkd : k + 1 = d
      · have hk_ne_d : k ≠ d := by omega
        have hl' : l < inner := by simpa [hk0, hk_ne_d] using hl
        have hj0 : j = 0 := Nat.lt_one_iff.mp (by simpa [hkd] using hj)
        simp only [hbd1, hbk0, Bool.false_eq_true, ↓reduceIte, hkd, beq_self_eq_true]
        rw [List.getD_map_range _ _ hl', hj0, List.getD_cons_zero]
        simp [hd1, hk0]
      · have hbkd : (k + 1 == d) = false := beq_false_of_ne hkd
        have hk_ne_d : k ≠ d := by omega
        have hl' : l < inner := by simpa [hk0, hk_ne_d] using hl
        have hj' : j < inner := by simpa [hkd] using hj
        simp only [hbd1, hbk0, hbkd, Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_map_range _ _ hl', List.getD_map_range _ _ hj']
        simp [hd1, hk0, hkd]

section NatModMatrixPolyTime

open ComputableInPolyTime

attribute [local fun_prop] polytime_getElem?_getD natModAdd_polyTime natModMul_polyTime

@[local fun_prop]
private theorem matIdNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary) :
    ComputableInPolyTime (fun z => matIdNat (p z) (m z)) encIn encUnaryMat := by
  polytime [matIdNat]

@[local fun_prop]
private theorem matMulEntryNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    {A B : α → List (List ℕ)} {i j : α → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encUnaryMat)
    (hB : ComputableInPolyTime B encIn encUnaryMat)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun z => matMulEntryNat (p z) (m z) (A z) (B z) (i z) (j z))
      encIn encUnary := by
  let encPar := encProd (encProd encUnaryMat encUnaryMat) (encProd encUnary encUnary)
  let term : ℕ → (List (List ℕ) × List (List ℕ)) × ℕ × ℕ → ℕ → ℕ :=
    fun p par k => natModMul p ((par.1.1.getD par.2.1 []).getD k 0)
      ((par.1.2.getD k []).getD par.2.2 0)
  have hterm : ComputableInPolyTime (fun q => term q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encPar) encUnary) encUnary := by
    dsimp only [term]
    polytime
  dsimp only [matMulEntryNat]
  exact (foldl_natModAdd_polyTime term hp ((hA.prod hB).prod (hi.prod hj))
    (ComputableInPolyTime.range.comp hm) hterm).of_enc_eq
      fun _ => by dsimp only [term, Function.comp_apply]

/-- Polynomial-time computability of `matMulNat`. -/
@[local fun_prop]
theorem matMulNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    {A B : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hA : ComputableInPolyTime A encIn encUnaryMat)
    (hB : ComputableInPolyTime B encIn encUnaryMat) :
    ComputableInPolyTime (fun z => matMulNat (p z) (m z) (A z) (B z)) encIn encUnaryMat := by
  polytime [matMulNat]

/-- Polynomial-time computability of `constClosureNat`. -/
@[local fun_prop]
theorem constClosureNat_polyTime {α : Type} {encIn : α ↪ List Bool} {p m : α → ℕ}
    {C : α → List (List ℕ)}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hC : ComputableInPolyTime C encIn encUnaryMat) :
    ComputableInPolyTime (fun z => constClosureNat (p z) (m z) (C z)) encIn encUnaryMat := by
  let encPar := encProd (encProd encUnary encUnary) encUnaryMat
  let encMat := encUnaryMat
  let encTop := encProd encPar encUnary
  let inv : ((ℕ × ℕ) × List (List ℕ)) × ℕ → List (List ℕ) → Prop := fun q T =>
    T.length ≤ q.1.1.2 ∧ ∀ r ∈ T, r.length ≤ q.1.1.2 ∧ ∀ y ∈ r, y ≤ q.1.1.1
  have hfold : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × ℕ =>
        (List.range q.2).foldl (constClosureStepNat q.1.1.1 q.1.1.2 q.1.2)
          (matZeroNat q.1.1.2))
      encTop encMat := by
    refine ComputableInPolyTime.foldlWith_inv (encIn := encTop) (encP := encPar)
      (encA := encUnary) (encB := encMat) (encL := encList encUnary)
      (par := Prod.fst) (list := fun q => List.range q.2)
      (init := fun q => matZeroNat q.1.1.2)
      (step := fun par T k => constClosureStepNat par.1.1 par.1.2 par.2 T k)
      (by polytime) (by polytime) (by polytime [matZeroNat])
      (by polytime [constClosureStepNat, matAddNat]) inv ?_ ?_
      (PolyBounded.of_forall_le 8 3 fun _ => le_rfl) ?_
    · intro q
      refine ⟨by simp [matZeroNat], fun r hr => ?_⟩
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hr
      refine ⟨by simp, fun y hy => ?_⟩
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp hy
      exact Nat.zero_le _
    · intro q T k _ _
      refine ⟨by simp [constClosureStepNat, matAddNat], fun r hr => ?_⟩
      dsimp only [constClosureStepNat, matAddNat] at hr
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      refine ⟨by simp, fun y hy => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact natModAdd_le _ _ _
    · intro q T hinv
      set L := (encTop q).length
      have hp_le : q.1.1.1 ≤ L := by enc_len [L, encTop, encPar]
      have hm_le : q.1.1.2 ≤ L := by enc_len [L, encTop, encPar]
      have hlen := length_encList_le_mul (encList encUnary) (hinv.1.trans hm_le) fun r hr =>
        length_encList_unary_le ((hinv.2 r hr).1.trans hm_le)
          fun y hy => ((hinv.2 r hr).2 y hy).trans hp_le
      nlinarith
  exact (hfold.comp ((hp.prod hm).prod hC |>.prod hm)).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `generalLayerWidthsNat`. -/
@[local fun_prop]
theorem generalLayerWidthsNat_polyTime {α : Type} {encIn : α ↪ List Bool} {inner d : α → ℕ}
    (hi : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun z => generalLayerWidthsNat (inner z) (d z))
      encIn (encList encUnary) := by
  polytime [generalLayerWidthsNat]

@[local fun_prop]
private theorem generalLayerMatNat_polyTime {α : Type} {encIn : α ↪ List Bool} {inner d k : α → ℕ}
    {stepM lastM : α → List (List ℕ)}
    (hi : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime stepM encIn encUnaryMat)
    (hl : ComputableInPolyTime lastM encIn encUnaryMat) :
    ComputableInPolyTime (fun z => generalLayerMatNat (inner z) (d z) (k z) (stepM z) (lastM z))
      encIn encUnaryMat := by
  polytime [generalLayerMatNat]

/-- Polynomial-time computability of `generalLayerWeightsNat`. -/
@[local fun_prop]
theorem generalLayerWeightsNat_polyTime {α : Type} {encIn : α ↪ List Bool} {n inner d : α → ℕ}
    {stepMats lastMats : α → List (List (List ℕ))}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime inner encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime stepMats encIn (encList encUnaryMat))
    (hl : ComputableInPolyTime lastMats encIn (encList encUnaryMat)) :
    ComputableInPolyTime
      (fun z => generalLayerWeightsNat (n z) (inner z) (d z) (stepMats z) (lastMats z))
      encIn (encList (encList encUnaryMat)) := by
  polytime [generalLayerWeightsNat]

end NatModMatrixPolyTime

end NatModMatrixOps

end Cslib.Circuits.Arithmetic
