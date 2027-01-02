/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.TrinomialWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Probability.SmallBias.TaShma.ExpanderWalkBias
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Data.List.GetD

/-!
# Polynomial-time executable building blocks for Ta-Shma's small-bias construction

Bit-level executable evaluators, semantic equality theorems, and native
`Turing.MultiTapeTM.ComputableInPolyTime` certificates for the four building blocks of Ta-Shma's
`s`-wide replacement small-bias construction [Ta-Shma, ECCC TR17-041][TaShma2017]: powered
Gabber-Galil walks (`gabberGalilPowExec`) and local label inversion (`outerLocalInvExec`),
`TrinomialField` AGHP powering (`trinomialPoweringWord`) and inner Cayley XOR steps, the
zero-padded Justesen starter (`justesenStarterBitExec`, `justesenStarterWord`), and the
expander-walk base sample (`expanderWalkSmallBiasBitExec`).

## Main definitions

* `Cslib.BitString.GabberGalilPowQuery`, `encGabberGalilPowQuery`, `gabberGalilStepExec`,
  `gabberGalilPowExec`, `outerLocalInvExec`.
* `Cslib.BitString.TrinomialPoweringQuery`, `encTrinomialPoweringQuery`, `trinomialPoweringStep`,
  `trinomialPoweringWord`.
* `Cslib.BitString.JustesenStarterQuery`, `encJustesenStarterQuery`, `JustesenStarterWordQuery`,
  `encJustesenStarterWordQuery`, `justesenStarterBitWithTable`, `justesenStarterBitExec`,
  `justesenStarterWord`.
* `Cslib.BitString.ExpanderWalkQuery`, `encExpanderWalkQuery`,
  `expanderWalkSmallBiasBitWithTable`, `expanderWalkSmallBiasBitExec`.

## Main results

* `gabberGalilPowExec_eq`, `outerLocalInvExec_eq`, `computableInPolyTime_gabberGalilStepExec`,
  `computableInPolyTime_gabberGalilPowExec`, `computableInPolyTime_outerLocalInvExec`.
* `trinomialPoweringWord_eq`, `trinomialInnerCayley_zipWith_xor_eq`,
  `computableInPolyTime_trinomialPoweringWord`.
* `justesenStarterBitExec_eq`, `justesenStarterWord_eq`,
  `computableInPolyTime_justesenStarterBitExec`, `computableInPolyTime_justesenStarterWord`.
* `expanderWalkSmallBiasBitExec_eq`, `computableInPolyTime_expanderWalkSmallBiasBitExec`.

## References

* [A. Ta-Shma, *Explicit, Almost Optimal, Epsilon-Balanced Codes*, ECCC TR17-041][TaShma2017],
  Section 2 (Definition 5, Lemma 7, Theorem 8, pp. 9-10), Section 3 (Lemma 16, p. 17), and
  Section 5 (Claim 23, p. 22).
* [O. Gabber, Z. Galil, *Explicit constructions of linear-sized
  superconcentrators*][GabberGalil1981].
* [J. Justesen, *Class of constructive asymptotically good algebraic codes*][Justesen1972].
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992].
* Builds on
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.TrinomialWord`
  (and transitively `PolyTime.Nat.Binary`, `PolyTime.Nat.BinaryDiv`, Samuel Schlesinger, Karn Seth),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure`,
  `CslibFrontier.Computability.PolyTime.BinaryField`, and
  `CslibFrontier.Foundations.Data.List.Lookup` (Christian Reitwiessner, Samuel Schlesinger),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt`
  (Anton Kovsharov), transitively `CslibFrontier.Foundations.Data.BitString.Binary`
  (Samuel Schlesinger, Renfei Zhou), and
  `CslibFrontier.Probability.SmallBias.TaShma.ExpanderWalkBias`, `PolyTime.BitString`,
  `PolyTime.BitString.Dot`, `PolyTime.Nat.Div`, `PolyTime.Nat.Eq`, and `PolyTime.Nat.Log`
  (Samuel Schlesinger).
-/

public section

namespace Cslib.BitString

open Cslib Cslib.BinaryField Cslib.RotationMap
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators

section GabberGalilExec

/-- Binary query record for `(gabberGalil modulus).pow r` along `stepBits` (3 bits/step). -/
@[ext]
structure GabberGalilPowQuery where
  /-- Torus side length `m` (`encNat`). -/
  modulus : ℕ
  /-- First torus coordinate `x` (`encNat`). -/
  vertexX : ℕ
  /-- Second torus coordinate `y` (`encNat`). -/
  vertexY : ℕ
  /-- Packed `3 * r`-bit walk label (`encBits`). -/
  stepBits : List Bool
  deriving DecidableEq, Repr

/-- Framed binary encoding of `GabberGalilPowQuery`. -/
enc_structure encGabberGalilPowQuery : GabberGalilPowQuery where
  modulus : encNat, vertexX : encNat, vertexY : encNat, stepBits : encBits

/-- Single executable step of `gabberGalil m` on `ℕ × ℕ`, returning `(0, 0)` when `m = 0`. The
3-bit code `c = code % 8` encodes `(k, b)` via `c = 2 * k + b.toNat`. -/
@[expose] def gabberGalilStepExec (m : ℕ) (v : ℕ × ℕ) (code : ℕ) : ℕ × ℕ :=
  if m = 0 then (0, 0)
  else
    let x := v.1 % m
    let y := v.2 % m
    let c := code % 8
    if c = 0 then ((x + y) % m, y)
    else if c = 1 then ((x + m - y) % m, y)
    else if c = 2 then ((x + y + 1) % m, y)
    else if c = 3 then ((x + 2 * m - y - 1) % m, y)
    else if c = 4 then (x, (y + x) % m)
    else if c = 5 then (x, (y + m - x) % m)
    else if c = 6 then (x, (y + x + 1) % m)
    else (x, (y + 2 * m - x - 1) % m)

/-- On modulus `0`, `gabberGalilStepExec` returns `(0, 0)`. -/
@[simp, scoped grind =]
theorem gabberGalilStepExec_zero (v : ℕ × ℕ) (code : ℕ) :
    gabberGalilStepExec 0 v code = (0, 0) := by simp only [gabberGalilStepExec, ↓reduceIte]

/-- For positive modulus `m`, both coordinates of `gabberGalilStepExec m v code` lie in `[0, m)`. -/
theorem gabberGalilStepExec_lt {m : ℕ} (hm : 0 < m) (v : ℕ × ℕ) (code : ℕ) :
    (gabberGalilStepExec m v code).1 < m ∧ (gabberGalilStepExec m v code).2 < m := by
  simp only [gabberGalilStepExec, hm.ne', ↓reduceIte]
  split_ifs <;> exact ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

/-- Unconditionally, both coordinates of `gabberGalilStepExec m v code` are at most `m`. -/
theorem gabberGalilStepExec_le (m : ℕ) (v : ℕ × ℕ) (code : ℕ) :
    (gabberGalilStepExec m v code).1 ≤ m ∧ (gabberGalilStepExec m v code).2 ≤ m :=
  Nat.eq_zero_or_pos m |>.elim (fun h => h ▸ by simp) fun hm =>
    ⟨(gabberGalilStepExec_lt hm v code).1.le, (gabberGalilStepExec_lt hm v code).2.le⟩

/-- Modular subtraction on `ZMod m`: `((a + m - b) % m) = (a - b).val` for `a, b : ZMod m`. -/
private theorem val_zmod_sub_eq {m : ℕ} [NeZero m] (a b : ZMod m) :
    (a.val + m - b.val) % m = (a - b).val := by
  have hb : b.val < m := b.val_lt
  have hcast : (((a.val + m - b.val : ℕ) : ZMod m)) = a - b := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← ZMod.val_natCast, hcast]

/-- Modular subtraction by `b + 1` on `ZMod m`: `((a + 2 * m - b - 1) % m) = (a - 1 - b).val`. -/
private theorem val_zmod_sub_one_sub_eq {m : ℕ} [NeZero m] (a b : ZMod m) :
    (a.val + 2 * m - b.val - 1) % m = (a - 1 - b).val := by
  have hm : 0 < m := NeZero.pos m
  have hb : b.val < m := b.val_lt
  have hcast : (((a.val + 2 * m - b.val - 1 : ℕ) : ZMod m)) = a - 1 - b := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Nat.cast_one]
    ring
  rw [← ZMod.val_natCast, hcast]

/-- `gabberGalilStepExec` agrees coordinatewise with `(gabberGalil m).neighbor`. -/
theorem gabberGalilStepExec_eq (m : ℕ) [NeZero m] (v : ZMod m × ZMod m) (e : Fin 4 × Bool) :
    gabberGalilStepExec m (v.1.val, v.2.val) (e.1.val * 2 + e.2.toNat) =
      (((gabberGalil m).neighbor v e).1.val, ((gabberGalil m).neighbor v e).2.val) := by
  have hm : m ≠ 0 := NeZero.ne m
  have h1 : v.1.val % m = v.1.val := Nat.mod_eq_of_lt v.1.val_lt
  have h2 : v.2.val % m = v.2.val := Nat.mod_eq_of_lt v.2.val_lt
  have hadd (a b : ZMod m) : (a.val + b.val) % m = (a + b).val := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hadd1 (a b : ZMod m) : (a.val + b.val + 1) % m = (a + b + 1).val := by
    rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, Nat.cast_one]
  rcases e with ⟨k, b⟩
  fin_cases k <;> cases b <;> simp [gabberGalilStepExec, hm, h1, h2, gabberGalil, gabberGalilMove,
    shearFst_symm, shearSnd_symm, ← sub_eq_add_neg, hadd, hadd1, val_zmod_sub_eq,
    val_zmod_sub_one_sub_eq]

/-- Executable `r`-step walk on `(gabberGalil m).pow r` driven by `stepBits` (3 bits per step,
LSB-first), where `r = stepBits.length / 3`. -/
@[expose] def gabberGalilPowExec (m : ℕ) (v : ℕ × ℕ) (stepBits : List Bool) : ℕ × ℕ :=
  if m = 0 then (0, 0)
  else
    (List.range (stepBits.length / 3)).foldl (fun cur j =>
      let b0 := stepBits.getD (3 * j) false
      let b1 := stepBits.getD (3 * j + 1) false
      let b2 := stepBits.getD (3 * j + 2) false
      gabberGalilStepExec m cur (b0.toNat + 2 * b1.toNat + 4 * b2.toNat))
      (v.1 % m, v.2 % m)

/-- On modulus `0`, `gabberGalilPowExec` returns `(0, 0)`. -/
@[simp, scoped grind =]
theorem gabberGalilPowExec_zero (v : ℕ × ℕ) (stepBits : List Bool) :
    gabberGalilPowExec 0 v stepBits = (0, 0) := by
  simp only [gabberGalilPowExec, ↓reduceIte]

/-- For positive modulus `m`, both coordinates of `gabberGalilPowExec m v stepBits` lie in `[0, m)`.
-/
theorem gabberGalilPowExec_lt {m : ℕ} (hm : 0 < m) (v : ℕ × ℕ) (stepBits : List Bool) :
    (gabberGalilPowExec m v stepBits).1 < m ∧ (gabberGalilPowExec m v stepBits).2 < m := by
  simp only [gabberGalilPowExec, hm.ne', ↓reduceIte]
  exact List.foldlRecOn (motive := fun (st : ℕ × ℕ) => st.1 < m ∧ st.2 < m)
    (List.range (stepBits.length / 3)) _ ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩
    fun _ _ _ _ => gabberGalilStepExec_lt hm _ _

/-- Unconditionally, both coordinates of `gabberGalilPowExec m v stepBits` are at most `m`. -/
theorem gabberGalilPowExec_le (m : ℕ) (v : ℕ × ℕ) (stepBits : List Bool) :
    (gabberGalilPowExec m v stepBits).1 ≤ m ∧ (gabberGalilPowExec m v stepBits).2 ≤ m :=
  Nat.eq_zero_or_pos m |>.elim (fun h => h ▸ by simp) fun hm =>
    ⟨(gabberGalilPowExec_lt hm v stepBits).1.le, (gabberGalilPowExec_lt hm v stepBits).2.le⟩

/-- Extracting step `j` from `gabberGalilPowLabelEquiv r k` in base `8 = 2 ^ 3`. -/
private theorem gabberGalilPowLabelEquiv_digit {r : ℕ} (k : Fin r → Fin 4 × Bool) (j : Fin r) :
    ((gabberGalilPowLabelEquiv r k).val / 2 ^ (3 * j.val)) % 8 =
      (k j).1.val * 2 + (k j).2.toNat := by
  have hpow : 2 ^ (3 * j.val) = 8 ^ j.val := Nat.pow_mul 2 3 j.val
  let g : Fin r → Fin 8 := fun i => finProdFinEquiv ((k i).1, finTwoEquiv.symm (k i).2)
  have hval : (gabberGalilPowLabelEquiv r k).val = (finFunctionFinEquiv g).val := rfl
  have hinv := congrArg (fun f => (f j).val) (finFunctionFinEquiv.symm_apply_apply g)
  change (finFunctionFinEquiv g).val / 8 ^ j.val % 8 = (g j).val at hinv
  rw [hpow, hval, hinv]
  simp only [g, finProdFinEquiv_apply_val]
  cases (k j).2 <;> simp [finTwoEquiv] <;> omega

/-- Reading the 3 bits at offset `3 * j` of `lowBits (3 * r) (gabberGalilPowLabelEquiv r k).val`
recovers `(k j).1.val * 2 + (k j).2.toNat`. -/
private theorem gabberGalilPowLabelEquiv_threeBits {r : ℕ} (k : Fin r → Fin 4 × Bool) (j : Fin r) :
    let w := lowBits (3 * r) (gabberGalilPowLabelEquiv r k).val
    (w.getD (3 * j.val) false).toNat + 2 * (w.getD (3 * j.val + 1) false).toNat +
        4 * (w.getD (3 * j.val + 2) false).toNat =
      (k j).1.val * 2 + (k j).2.toNat := by
  dsimp only
  have hget (p : ℕ) (hp : p < 3 * r) :
      (lowBits (3 * r) (gabberGalilPowLabelEquiv r k).val).getD p false =
        (gabberGalilPowLabelEquiv r k).val.testBit p := by
    rw [lowBits, List.getD_map_range _ false hp]
  rw [hget _ (by omega), hget _ (by omega), hget _ (by omega)]
  set q := (gabberGalilPowLabelEquiv r k).val / 2 ^ (3 * j.val)
  have hq : q % 8 = (k j).1.val * 2 + (k j).2.toNat := gabberGalilPowLabelEquiv_digit k j
  have ht0 : (gabberGalilPowLabelEquiv r k).val.testBit (3 * j.val) = decide (q % 2 = 1) :=
    Nat.testBit_eq_decide_div_mod_eq
  have ht1 : (gabberGalilPowLabelEquiv r k).val.testBit (3 * j.val + 1) =
      decide (q / 2 % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have ht2 : (gabberGalilPowLabelEquiv r k).val.testBit (3 * j.val + 2) =
      decide (q / 4 % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq,
      show 2 ^ (3 * j.val + 2) = 2 ^ (3 * j.val) * 4 by rw [Nat.pow_add],
      ← Nat.div_div_eq_div_mul]
  rw [ht0, ht1, ht2, ← hq]
  have hb (x : ℕ) : (decide (x % 2 = 1)).toNat = x % 2 := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  rw [hb, hb, hb]
  omega

/-- **`gabberGalilPowExec` equals `(gabberGalil m).pow r`** on every vertex and packed label. -/
theorem gabberGalilPowExec_eq (m : ℕ) [NeZero m] (r : ℕ) (v : ZMod m × ZMod m)
    (k : Fin r → Fin 4 × Bool) :
    gabberGalilPowExec m (v.1.val, v.2.val) (lowBits (3 * r) (gabberGalilPowLabelEquiv r k).val) =
      ((((gabberGalil m).pow r).neighbor v k).1.val,
        (((gabberGalil m).pow r).neighbor v k).2.val) := by
  have hm : m ≠ 0 := NeZero.ne m
  have hlen : (lowBits (3 * r) (gabberGalilPowLabelEquiv r k).val).length / 3 = r := by
    simp only [length_lowBits]
    omega
  have hv1 : v.1.val % m = v.1.val := Nat.mod_eq_of_lt v.1.val_lt
  have hv2 : v.2.val % m = v.2.val := Nat.mod_eq_of_lt v.2.val_lt
  simp only [gabberGalilPowExec, hm, ↓reduceIte, hlen, hv1, hv2]
  have hrec : ∀ n (hn : n ≤ r),
      (List.range n).foldl (fun cur j =>
        let w := lowBits (3 * r) (gabberGalilPowLabelEquiv r k).val
        gabberGalilStepExec m cur
          ((w.getD (3 * j) false).toNat + 2 * (w.getD (3 * j + 1) false).toNat +
            4 * (w.getD (3 * j + 2) false).toNat))
        (v.1.val, v.2.val) =
      ((((gabberGalil m).pow n).neighbor v fun i => k ⟨i.val, by omega⟩).1.val,
        (((gabberGalil m).pow n).neighbor v fun i => k ⟨i.val, by omega⟩).2.val) := by
    intro n
    induction n with
    | zero => exact fun _ => by simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only
      rw [gabberGalilPowLabelEquiv_threeBits k ⟨n, by omega⟩, gabberGalilStepExec_eq,
        neighbor_pow_succ']
      rfl
  exact hrec r le_rfl

/-- `gabberGalilStepExec` is computable in polynomial time on binary modulus, binary coordinates,
and binary 3-bit code. -/
@[fun_prop]
theorem computableInPolyTime_gabberGalilStepExec {α : Type} {encIn : α ↪ List Bool}
    {m x y code : α → ℕ}
    (hm : ComputableInPolyTime m encIn encNat)
    (hx : ComputableInPolyTime x encIn encNat)
    (hy : ComputableInPolyTime y encIn encNat)
    (hcode : ComputableInPolyTime code encIn encNat) :
    ComputableInPolyTime (fun a => gabberGalilStepExec (m a) (x a, y a) (code a))
      encIn (encProd encNat encNat) := by
  have hc : ComputableInPolyTime (fun a => code a % 8) encIn encNat :=
    binary_mod' hcode (const 8)
  have hx' := binary_mod' hx hm
  have hy' := binary_mod' hy hm
  have hm0 := decide_eq' hm (const 0)
  have h0 := (binary_mod' (binary_add' hx' hy') hm).prod hy'
  have h1 := (binary_mod' (binary_sub' (binary_add' hx' hm) hy') hm).prod hy'
  have h2 := (binary_mod' (binary_add' (binary_add' hx' hy') (const 1)) hm).prod hy'
  have h3 := (binary_mod' (binary_sub' (binary_sub' (binary_add' hx' (binary_mul' (const 2) hm))
    hy') (const 1)) hm).prod hy'
  have h4 := hx'.prod (binary_mod' (binary_add' hy' hx') hm)
  have h5 := hx'.prod (binary_mod' (binary_sub' (binary_add' hy' hm) hx') hm)
  have h6 := hx'.prod (binary_mod' (binary_add' (binary_add' hy' hx') (const 1)) hm)
  have h7 := hx'.prod (binary_mod' (binary_sub' (binary_sub' (binary_add' hy'
    (binary_mul' (const 2) hm)) hx') (const 1)) hm)
  have hbr := (decide_eq' hc (const 0)).ite_decide h0 <|
    (decide_eq' hc (const 1)).ite_decide h1 <|
    (decide_eq' hc (const 2)).ite_decide h2 <|
    (decide_eq' hc (const 3)).ite_decide h3 <|
    (decide_eq' hc (const 4)).ite_decide h4 <|
    (decide_eq' hc (const 5)).ite_decide h5 <|
    (decide_eq' hc (const 6)).ite_decide h6 h7
  exact (hm0.ite_decide (const (0, 0)) hbr).of_enc_eq fun _ => rfl

/-- Composable polynomial-time certificate for `gabberGalilPowExec` with binary modulus, binary
coordinates, and bit-list walk labels. -/
@[fun_prop]
theorem computableInPolyTime_gabberGalilPowExec' {α : Type} {encIn : α ↪ List Bool}
    {m x y : α → ℕ} {stepBits : α → List Bool}
    (hm : ComputableInPolyTime m encIn encNat)
    (hx : ComputableInPolyTime x encIn encNat)
    (hy : ComputableInPolyTime y encIn encNat)
    (hs : ComputableInPolyTime stepBits encIn encBits) :
    ComputableInPolyTime (fun a => gabberGalilPowExec (m a) (x a, y a) (stepBits a))
      encIn (encProd encNat encNat) := by
  let encP := encProd encNat encBits
  let encB := encProd encNat encNat
  let stepFn (par : ℕ × List Bool) (cur : ℕ × ℕ) (j : ℕ) : ℕ × ℕ :=
    gabberGalilStepExec par.1 cur
      ((par.2.getD (3 * j) false).toNat + 2 * (par.2.getD (3 * j + 1) false).toNat +
        4 * (par.2.getD (3 * j + 2) false).toNat)
  have hstep : ComputableInPolyTime (fun q : ((ℕ × List Bool) × (ℕ × ℕ)) × ℕ =>
      stepFn q.1.1 q.1.2 q.2) (encProd (encProd encP encB) encUnary) encB := by
    have hq1 := fst (encProd encP encB) encUnary
    have hp := hq1.fst'
    have hcur := hq1.snd'
    have hj3 := unary_mul' (const 3) (snd (encProd encP encB) encUnary)
    have hcode := unary_add'
      (unary_add' ((of_finite Bool.toNat).comp (bitsGetDWithInput hp.snd' hj3 false))
        (unary_mul' (const 2) ((of_finite Bool.toNat).comp
          (bitsGetDWithInput hp.snd' (unary_add' hj3 (const 1)) false))))
      (unary_mul' (const 4) ((of_finite Bool.toNat).comp
        (bitsGetDWithInput hp.snd' (unary_add' hj3 (const 2)) false)))
    exact computableInPolyTime_gabberGalilStepExec hp.fst' hcur.fst' hcur.snd'
      (unary_to_binary.comp hcode)
  have hlist := range.comp ((unary_div_const 3).comp (length_bits_comp hs))
  have hinit := (decide_eq' hm (const 0)).ite_decide (const (0, 0))
    ((binary_mod' hx hm).prod (binary_mod' hy hm))
  have hmsize : PolyBounded (fun a => (encIn a).length) (fun a => 3 * (m a).size + 4) :=
    ((PolyBounded.const 3).mul (binary_size.comp hm).polyBounded).add (.const 4)
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encB)
    (encP := encP) (step := stepFn) (hm.prod hs) hlist hinit hstep
    (fun a _ st => st.1 ≤ m a ∧ st.2 ≤ m a)
    (fun a => by
      split_ifs with hm0
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · exact ⟨(Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)).le,
          (Nat.mod_lt _ (Nat.pos_of_ne_zero hm0)).le⟩)
    (fun a _ _ _ _ _ => gabberGalilStepExec_le (m a) _ _) hmsize
    (fun a _ st _ hst => by
      have s1 := Nat.size_le_size hst.1
      have s2 := Nat.size_le_size hst.2
      have hb1 := Nat.size_eq_bits_len st.1
      have hb2 := Nat.size_eq_bits_len st.2
      simp only [encB, length_encProd, encNat_apply]
      omega)).1
  exact ((decide_eq' hm (const 0)).ite_decide (const (0, 0)) hfold).of_enc_eq fun a => by
    rcases eq_or_ne (m a) 0 with hm0 | hm0 <;>
      simp only [gabberGalilPowExec, stepFn, hm0, ↓reduceIte] <;>
      rfl

/-- **`gabberGalilPowExec` is computable in polynomial time** on `GabberGalilPowQuery` (binary
modulus, binary coordinates, and bit-list step labels). -/
theorem computableInPolyTime_gabberGalilPowExec :
    ComputableInPolyTime
      (fun q : GabberGalilPowQuery =>
        gabberGalilPowExec q.modulus (q.vertexX, q.vertexY) q.stepBits)
      encGabberGalilPowQuery (encProd encNat encNat) :=
  computableInPolyTime_gabberGalilPowExec'
    (encGabberGalilPowQuery_modulus_polyTime id')
    (encGabberGalilPowQuery_vertexX_polyTime id')
    (encGabberGalilPowQuery_vertexY_polyTime id')
    (encGabberGalilPowQuery_stepBits_polyTime id')

/-- Executable local edge-label inversion for `(gabberGalil m).pow r` on packed `3 * r`-bit labels:
reverses the `r` 3-bit chunks and negates the direction bit (bit `0`) of each chunk. -/
@[expose] def outerLocalInvExec (r : ℕ) (stepBits : List Bool) : List Bool :=
  (List.range (3 * r)).map fun pos =>
    let j := pos / 3
    let off := pos % 3
    let bit := stepBits.getD (3 * (r - 1 - j) + off) false
    if off = 0 then !bit else bit

/-- `outerLocalInvExec r stepBits` always has length `3 * r`. -/
@[simp, scoped grind =]
theorem length_outerLocalInvExec (r : ℕ) (stepBits : List Bool) :
    (outerLocalInvExec r stepBits).length = 3 * r := by
  simp only [outerLocalInvExec, List.length_map, List.length_range]

/-- `outerLocalInvExec` matches `powLocalInv (Prod.map id (!·))` on packed `3 * r`-bit labels. -/
theorem outerLocalInvExec_eq (r : ℕ) (k : Fin r → Fin 4 × Bool) :
    outerLocalInvExec r (lowBits (3 * r) (gabberGalilPowLabelEquiv r k).val) =
      lowBits (3 * r) (gabberGalilPowLabelEquiv r (powLocalInv (Prod.map id (!·)) k)).val := by
  apply List.ext_getElem (by simp)
  intro pos h1 h2
  have hpos : pos < 3 * r := by simpa only [length_outerLocalInvExec] using h1
  set j := pos / 3
  set off := pos % 3
  have hj : j < r := by omega
  have hrev : r - 1 - j < r := by omega
  have hbit (f : Fin r → Fin 4 × Bool) (i : Fin r) (d : ℕ) (hd : d < 3) :
      (gabberGalilPowLabelEquiv r f).val.testBit (3 * i.val + d) =
        ((f i).1.val * 2 + (f i).2.toNat).testBit d := by
    have htest : (gabberGalilPowLabelEquiv r f).val.testBit (3 * i.val + d) =
        (((gabberGalilPowLabelEquiv r f).val / 2 ^ (3 * i.val)) % 2 ^ 3).testBit d := by
      rw [Nat.testBit_mod_two_pow]
      simp only [hd, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add,
        ← Nat.div_div_eq_div_mul]
    rw [htest, show (2 ^ 3 : ℕ) = 8 from rfl, gabberGalilPowLabelEquiv_digit f i]
  simp only [outerLocalInvExec, lowBits, List.getElem_map, List.getElem_range]
  rw [List.getD_map_range _ false (by omega), hbit k ⟨r - 1 - j, hrev⟩ off (by omega),
    show pos = 3 * j + off by omega,
    hbit (powLocalInv (Prod.map id (!·)) k) ⟨j, hj⟩ off (by omega)]
  have hrev_eq : (⟨j, hj⟩ : Fin r).rev = ⟨r - 1 - j, hrev⟩ := Fin.ext (by
    simp only [Fin.val_rev]
    omega)
  have hdiv1 (n : ℕ) : (n * 2 + 1) / 2 = n := by omega
  simp only [powLocalInv_apply, hrev_eq, Prod.map_fst, Prod.map_snd, id_eq,
    show (3 * j + off) % 3 = off by omega]
  rcases (by omega : off = 0 ∨ off = 1 ∨ off = 2) with h0 | h1 | h2
  · rw [h0]
    cases (k ⟨r - 1 - j, hrev⟩).2 <;> simp [Nat.testBit_zero, Nat.add_mod]
  · rw [h1]
    cases (k ⟨r - 1 - j, hrev⟩).2 <;> simp [Nat.testBit_succ, hdiv1]
  · rw [h2]
    cases (k ⟨r - 1 - j, hrev⟩).2 <;> simp [Nat.testBit_succ, hdiv1]

/-- Composable polynomial-time certificate for `outerLocalInvExec`. -/
@[fun_prop]
theorem computableInPolyTime_outerLocalInvExec' {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {stepBits : α → List Bool}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hs : ComputableInPolyTime stepBits encIn encBits) :
    ComputableInPolyTime (fun a => outerLocalInvExec (r a) (stepBits a)) encIn encBits := by
  unfold outerLocalInvExec
  refine mapToBitsWithInput (range.comp (unary_mul' (const 3) hr)) ?_
  have ha := fst encIn encUnary
  have hpos := snd encIn encUnary
  have hj := (unary_div_const 3).comp hpos
  have hoff := unary_mod' hpos (const 3)
  have hidx := unary_add' (unary_mul' (const 3)
    (unary_sub' (unary_sub' (hr.comp ha) (const 1)) hj)) hoff
  have hbit := bitsGetDWithInput (hs.comp ha) hidx false
  exact (unary_decide_eq hoff (const 0)).ite_decide ((of_finite Bool.not).comp hbit) hbit

/-- `outerLocalInvExec` is computable in polynomial time in unary `r` and bit-list `stepBits`. -/
theorem computableInPolyTime_outerLocalInvExec :
    ComputableInPolyTime (fun p : ℕ × List Bool => outerLocalInvExec p.1 p.2)
      (encProd encUnary encBits) encBits :=
  computableInPolyTime_outerLocalInvExec' (fst encUnary encBits) (snd encUnary encBits)

end GabberGalilExec

section TrinomialPoweringExec

/-- Query record for evaluating `trinomialPoweringWord`: unary half-degree `r = 3 ^ u`, unary
output bit-length `n`, and raw `2 * d_T`-bit seed. -/
@[ext]
structure TrinomialPoweringQuery where
  /-- Half-degree `r = 3 ^ u` of `TrinomialField u` (`encUnary`). -/
  halfDeg : ℕ
  /-- Output bit-length `n` (`encUnary`). -/
  outLen : ℕ
  /-- Raw `4 * r`-bit seed `(x, y)` (`encBits`). -/
  seed : List Bool
  deriving DecidableEq, Repr

/-- Framed encoding of `TrinomialPoweringQuery`. -/
enc_structure encTrinomialPoweringQuery : TrinomialPoweringQuery where
  halfDeg : encUnary, outLen : encUnary, seed : encBits

/-- Single iteration step of `trinomialPoweringWord`: appends `⟨powCode, yBits⟩` and multiplies
`powCode` by `xCode` modulo `X ^ (2 * r) + X ^ r + 1`. -/
@[expose] def trinomialPoweringStep (r xCode : ℕ) (yBits : List Bool)
    (st : ℕ × List Bool) : ℕ × List Bool :=
  let bit := listDot (lowBits (2 * r) st.1) yBits
  (trinomialMul r st.1 xCode, st.2 ++ [bit])

/-- Executable `TrinomialField` AGHP powering word of length `n` for half-degree `r = 3 ^ u`. -/
@[expose] def trinomialPoweringWord (r n : ℕ) (seed : List Bool) : List Bool :=
  let xCode := lsbValue (seed.take (2 * r))
  let yBits := (seed.drop (2 * r)).take (2 * r)
  ((trinomialPoweringStep r xCode yBits)^[n] (1, [])).2

/-- `trinomialPoweringWord r n seed` always has length `n`. -/
@[simp, scoped grind =]
theorem length_trinomialPoweringWord (r n : ℕ) (seed : List Bool) :
    (trinomialPoweringWord r n seed).length = n := by
  have hiter (k : ℕ) (st : ℕ × List Bool) :
      ((trinomialPoweringStep r (lsbValue (seed.take (2 * r)))
        ((seed.drop (2 * r)).take (2 * r)))^[k] st).2.length = st.2.length + k := by
    induction k generalizing st with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih]
      simp only [trinomialPoweringStep, List.length_append, List.length_singleton]
      omega
  simpa only [trinomialPoweringWord, List.length_nil, zero_add] using hiter n (1, [])

/-- The unit `1 : TrinomialField u` has `equivFin` coordinate `1`. -/
private theorem val_trinomialEquivFin_one (u : ℕ) :
    (TrinomialField.equivFin u 1).val = 1 := by
  have hlt : 1 < 2 ^ (2 * 3 ^ u) :=
    Nat.one_lt_pow (TrinomialField.deg_ne_zero u) one_lt_two
  have h1 : (1 : TrinomialField u) = AdjoinRoot.mk (trinomial u) (polyOfCode 1) := by
    rw [polyOfCode_one, map_one]
  rw [h1, TrinomialField.val_equivFin_mk_polyOfCode u hlt]

/-- Splitting `List.ofFn seed` into its two `d`-bit halves matches `poweringSeedEquiv`. -/
private theorem take_drop_ofFn_poweringSeed (u : ℕ) (seed : BitString (2 * (2 * 3 ^ u))) :
    (List.ofFn seed).take (2 * 3 ^ u) =
      List.ofFn (TrinomialField.equivBits u
        (poweringSeedEquiv (TrinomialField.equivBits u) seed).1) ∧
    ((List.ofFn seed).drop (2 * 3 ^ u)).take (2 * 3 ^ u) =
      List.ofFn (TrinomialField.equivBits u
        (poweringSeedEquiv (TrinomialField.equivBits u) seed).2) := by
  have hfst : TrinomialField.equivBits u
      (poweringSeedEquiv (TrinomialField.equivBits u) seed).1 =
      fun j : Fin (2 * 3 ^ u) => seed ⟨j.val, by omega⟩ := by
    change (TrinomialField.equivBits u) ((TrinomialField.equivBits u).symm _) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  have hsnd : TrinomialField.equivBits u
      (poweringSeedEquiv (TrinomialField.equivBits u) seed).2 =
      fun j : Fin (2 * 3 ^ u) => seed ⟨2 * 3 ^ u + j.val, by omega⟩ := by
    change (TrinomialField.equivBits u) ((TrinomialField.equivBits u).symm _) = _
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [hfst, hsnd]
  refine ⟨List.ext_getElem (by
      simp only [List.length_take, List.length_ofFn]
      omega) fun i h1 h2 => by simp only [List.getElem_take, List.getElem_ofFn],
    List.ext_getElem (by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega) fun i h1 h2 => by simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]⟩

/-- **`trinomialPoweringWord` matches `trinomialPowering` bit-for-bit** at `r = 3 ^ u`. -/
theorem trinomialPoweringWord_eq (u n : ℕ) (seed : BitString (2 * (2 * 3 ^ u))) :
    trinomialPoweringWord (3 ^ u) n (List.ofFn seed) = List.ofFn (trinomialPowering u n seed) := by
  set xy := poweringSeedEquiv (TrinomialField.equivBits u) seed
  obtain ⟨hxBits, hyBits⟩ := take_drop_ofFn_poweringSeed u seed
  have hxCode : lsbValue ((List.ofFn seed).take (2 * 3 ^ u)) =
      (TrinomialField.equivFin u xy.1).val := by
    rw [hxBits, lsbValue_ofFn]
    rfl
  have hiter : ∀ k,
      (trinomialPoweringStep (3 ^ u) (TrinomialField.equivFin u xy.1).val
          (List.ofFn (TrinomialField.equivBits u xy.2)))^[k] (1, []) =
        ((TrinomialField.equivFin u (xy.1 ^ k)).val, List.ofFn (trinomialPowering u k seed)) := by
    intro k
    induction k with
    | zero => simp [val_trinomialEquivFin_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext (by simpa only [trinomialPoweringStep, pow_succ] using
        trinomialMul_equivFin u (xy.1 ^ k) xy.1) ?_
      simp only [trinomialPoweringStep]
      have hlow : lowBits (2 * 3 ^ u) (TrinomialField.equivFin u (xy.1 ^ k)).val =
          List.ofFn (TrinomialField.equivBits u (xy.1 ^ k)) := by
        rw [lowBits_eq_ofFn_equivFin_symm]
        exact congrArg List.ofFn (Equiv.symm_apply_apply (equivFin (2 * 3 ^ u)) _)
      rw [hlow, listDot_ofFn]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using h2)) with hlt | rfl
      · rw [List.getElem_append_left (by simpa using hlt)]
        simp only [List.getElem_ofFn, trinomialPowering_eq, poweringBits, powering]
      · rw [List.getElem_append_right (by simp)]
        simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn,
          trinomialPowering_eq, poweringBits, powering]
        rfl
  simpa only [trinomialPoweringWord, hxCode, hyBits] using congrArg Prod.snd (hiter n)

/-- Pointwise XOR of a flattened `s * m`-bit cloud with `trinomialPoweringWord` executes a step
of `trinomialInnerCayley u s m`. -/
theorem trinomialInnerCayley_zipWith_xor_eq (u s m : ℕ) (a : Fin s → BitString m)
    (d : Fin (2 ^ (2 * (2 * 3 ^ u)))) :
    (List.ofFn (blocksEquiv.symm a)).zipWith Bool.xor
        (trinomialPoweringWord (3 ^ u) (s * m) (lowBits (2 * (2 * 3 ^ u)) d.val)) =
      List.ofFn (blocksEquiv.symm ((trinomialInnerCayley u s m).neighbor a d)) := by
  rw [lowBits_eq_ofFn_equivFin_symm, trinomialPoweringWord_eq, ← ofFn_add]
  refine congrArg List.ofFn ?_
  funext p
  rcases h : finProdFinEquiv.symm p with ⟨r, j⟩
  have hp : p = finProdFinEquiv (r, j) := by rw [← h, Equiv.apply_symm_apply]
  subst hp
  simp only [Pi.add_apply, blocksEquiv_symm_apply, Equiv.symm_apply_apply,
    neighbor_trinomialInnerCayley, block_apply]

/-- State-size invariant for iterating `trinomialPoweringStep`. -/
private theorem trinomialPoweringStep_iterate_bound (r xCode : ℕ) (yBits : List Bool) (j : ℕ)
    (st : ℕ × List Bool) (hlt : st.1 < 2 ^ (2 * r + 1)) :
    let res := (trinomialPoweringStep r xCode yBits)^[j] st
    res.1 < 2 ^ (2 * r + 1) ∧ res.2.length = st.2.length + j := by
  induction j with
  | zero => exact ⟨hlt, by simp⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(trinomialMul_lt r _ _).trans_le (Nat.pow_le_pow_right two_pos (by omega)), ?_⟩
    simp only [trinomialPoweringStep, List.length_append, List.length_singleton]
    omega

/-- Composable polynomial-time certificate for `trinomialPoweringWord` in unary `(halfDeg, outLen)`
and bit-list `seed`. -/
@[fun_prop]
theorem computableInPolyTime_trinomialPoweringWord' {α : Type} {encIn : α ↪ List Bool}
    {r n : α → ℕ} {seed : α → List Bool}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hseed : ComputableInPolyTime seed encIn encBits) :
    ComputableInPolyTime (fun a => trinomialPoweringWord (r a) (n a) (seed a)) encIn encBits := by
  let encP := encProd encUnary (encProd encNat encBits)
  let encS := encProd encNat encBits
  have hlsb : ComputableInPolyTime lsbValue encBits encNat :=
    (bitsBinaryValue.comp bitsReverse).of_enc_eq fun w =>
      congrArg encNat (lsbValue_eq_binaryValue_reverse w)
  have h2r := unary_mul' (const 2) hr
  have hpar := hr.prod ((hlsb.comp (bitsTakeWithInput hseed h2r)).prod
    (bitsTakeWithInput (bitsDropWithInput hseed h2r) h2r))
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × (ℕ × List Bool)) × (ℕ × List Bool) =>
        trinomialPoweringStep q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd encP encS) encS := by
    have hp := fst encP encS
    have hs := snd encP encS
    have hmul := computableInPolyTime_trinomialMul.comp (hp.fst'.prod (hs.fst'.prod hp.snd'.fst'))
    have hbit := bitsListDot (bitsLow (unary_mul' (const 2) hp.fst') hs.fst') hp.snd'.snd'
    exact hmul.prod (bitsAppend hs.snd' (bitsCons hbit (const [])))
  have hbound : PolyBounded (fun a => (encIn a).length) (fun a => 4 * r a + n a + 4) :=
    (((PolyBounded.const 4).mul hr.polyBounded).add hn.polyBounded).add (.const 4)
  exact (iterateWith (encPar := encP) (encState := encS)
    (step := fun p => trinomialPoweringStep p.1 p.2.1 p.2.2)
    hpar hn (const (1, [])) hstep hbound (fun a k hk => by
      dsimp only [Function.comp_apply]
      set xC := lsbValue ((seed a).take (2 * r a))
      set yB := ((seed a).drop (2 * r a)).take (2 * r a)
      obtain ⟨h1, h2⟩ := trinomialPoweringStep_iterate_bound (r a) xC yB k (1, [])
        (Nat.one_lt_pow (by omega) one_lt_two)
      have hsz := Nat.size_le.mpr h1
      have hbl := Nat.size_eq_bits_len (((trinomialPoweringStep (r a) xC yB)^[k] (1, [])).1)
      simp only [encS, length_encProd, encNat_apply, encBits_apply, List.length_nil,
        zero_add] at h2 ⊢
      omega)).snd'

/-- **`trinomialPoweringWord` is computable in polynomial time** on `TrinomialPoweringQuery`
(i.e. in `poly(d_T, outLen, seed.length)`). -/
theorem computableInPolyTime_trinomialPoweringWord :
    ComputableInPolyTime
      (fun q : TrinomialPoweringQuery => trinomialPoweringWord q.halfDeg q.outLen q.seed)
      encTrinomialPoweringQuery encBits :=
  computableInPolyTime_trinomialPoweringWord'
    (encTrinomialPoweringQuery_halfDeg_polyTime id')
    (encTrinomialPoweringQuery_outLen_polyTime id')
    (encTrinomialPoweringQuery_seed_polyTime id')

end TrinomialPoweringExec

section JustesenStarterExec

/-- Query record for a single bit of `justesenStarter`: unary `bitLen`, binary sample index
`sampleIdx`, and binary coordinate index `coordIdx`. -/
@[ext]
structure JustesenStarterQuery where
  /-- Output bit-length `k` (`encUnary`). -/
  bitLen : ℕ
  /-- Sample index `idx < justesenStarterSize k` (`encNat`). -/
  sampleIdx : ℕ
  /-- Output coordinate `i < k` (`encNat`). -/
  coordIdx : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `JustesenStarterQuery`. -/
enc_structure encJustesenStarterQuery : JustesenStarterQuery where
  bitLen : encUnary, sampleIdx : encNat, coordIdx : encNat

/-- Query record for a full `k`-bit sample word of `justesenStarter`. -/
@[ext]
structure JustesenStarterWordQuery where
  /-- Output bit-length `k` (`encUnary`). -/
  bitLen : ℕ
  /-- Sample index `idx < justesenStarterSize k` (`encNat`). -/
  sampleIdx : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `JustesenStarterWordQuery`. -/
enc_structure encJustesenStarterWordQuery : JustesenStarterWordQuery where
  bitLen : encUnary, sampleIdx : encNat

/-- Evaluate bit `i` of sample `idx` of the zero-padded Justesen starter at field degree `b`,
reusing a precomputed `BinaryField.fieldTable b` (returns `false` when `b = 0`). -/
@[expose] def justesenStarterBitWithTable (tab : List (List (List Bool))) (b idx i : ℕ) : Bool :=
  if b = 0 then false
  else
    let M := 2 ^ b - 1
    let B := 2 * b
    if idx / (M * B) = 1 then false
    else
      let uCode := (idx % (M * B)) / B + 1
      let half := (idx % B) / b
      let bit := idx % b
      let j := i / b
      let t := i % b
      let uPow := powerWordBinary tab uCode.bits (j + half)
      let basisT := List.replicate t false ++ [true]
      (fieldMul tab basisT uPow).getD bit false

/-- Executable single-bit evaluator for `justesenStarter k`. -/
@[expose] def justesenStarterBitExec (k idx i : ℕ) : Bool :=
  let b := justesenDeg (justesenScale k)
  justesenStarterBitWithTable (fieldTable b) b idx i

/-- Executable full-word evaluator for `justesenStarter k`. -/
@[expose] def justesenStarterWord (k idx : ℕ) : List Bool :=
  let b := justesenDeg (justesenScale k)
  let tab := fieldTable b
  (List.range k).map fun i => justesenStarterBitWithTable tab b idx i

/-- `justesenStarterWord k idx` always has length `k`. -/
@[simp, scoped grind =]
theorem length_justesenStarterWord (k idx : ℕ) : (justesenStarterWord k idx).length = k := by
  simp only [justesenStarterWord, List.length_map, List.length_range]

/-- Decoding `List.replicate t false ++ [true]` in `BinaryField.basis hb` yields basis element `t`.
-/
private theorem fieldOfBits_basisSingle {b : ℕ} (hb : b ≠ 0) (t : Fin b) :
    fieldOfBits (BinaryField.basis hb) (List.replicate t.val false ++ [true]) =
      BinaryField.basis hb t := by
  rw [fieldOfBits_basis]
  apply (BinaryField.equivBits hb).injective
  rw [AddEquiv.apply_symm_apply]
  funext m
  have hlen : (List.replicate t.val false ++ [true]).length = t.val + 1 := by simp
  have hget : (List.replicate t.val false ++ [true]).getD m.val false = decide (m.val = t.val) := by
    by_cases hlt : m.val < t.val
    · rw [List.getD_eq_getElem _ _ (by omega),
        List.getElem_append_left (by simpa only [List.length_replicate] using hlt),
        List.getElem_replicate]
      simp [Nat.ne_of_lt hlt]
    · by_cases heq : m.val = t.val
      · rw [heq, List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by simp)]
        simp
      · rw [List.getD_eq_default _ _ (by omega)]
        simp [heq]
  rw [hget, BinaryField.equivBits_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hm : t = m
  · subst hm
    simp [bitEquiv]
  · have hne : m.val ≠ t.val := fun h => hm (Fin.ext h.symm)
    simp only [Ne.symm hm, hne, decide_false, ↓reduceIte, map_zero]
    rfl

/-- Decoding the binary digits of `(BinaryField.equivFin hb u).val` recovers `u`. -/
private theorem fieldOfBits_bits_equivFin {b : ℕ} (hb : b ≠ 0) (u : BinaryField b) :
    fieldOfBits (BinaryField.basis hb) (BinaryField.equivFin hb u).val.bits = u := by
  rw [fieldOfBits_basis]
  apply (BinaryField.equivBits hb).injective
  rw [AddEquiv.apply_symm_apply]
  funext m
  rw [← testBit_lsbValue, lsbValue_bits]
  exact testBit_equivFin (BinaryField.equivBits hb u) m

/-- Scale-level agreement of `justesenStarterBitWithTable` against
`zeroPadSample (justesenRawSample s)`. -/
private theorem justesenStarterBitWithTable_scale_eq (s : ℕ) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis (justesenDeg_ne_zero s)) tab)
    (idx : Fin (justesenBlockSize s)) (i : Fin (justesenDim s)) :
    justesenStarterBitWithTable tab (justesenDeg s) idx.val i.val =
      zeroPadSample (justesenRawSample s) (justesenSeedEquiv s idx) i := by
  have hb : justesenDeg s ≠ 0 := justesenDeg_ne_zero s
  obtain ⟨padBit, u, half, bit, hseed⟩ :
      ∃ padBit u half bit, justesenSeedEquiv s idx = (padBit, u, half, bit) :=
    ⟨_, _, _, _, rfl⟩
  obtain ⟨hpad, hu, hhalf, hbit⟩ := (justesenSeedEquiv_eq_iff s idx padBit u half bit).mp hseed
  rw [hseed]
  simp only [justesenStarterBitWithTable, hb, ↓reduceIte]
  split_ifs with h1
  · rw [hpad.trans (decide_eq_true h1), zeroPadSample_true]
    rfl
  · rw [hpad.trans (decide_eq_false h1), zeroPadSample_false, justesenRawSample_apply]
    have ht : i.val % justesenDeg s < justesenDeg s := Nat.mod_lt _ (NeZero.pos (justesenDeg s))
    let b := justesenDeg s
    let w := fieldMul tab (List.replicate (i.val % b) false ++ [true])
      (powerWordBinary tab (((idx.val % ((2 ^ b - 1) * (2 * b))) / (2 * b) + 1).bits)
        (i.val / b + (idx.val % (2 * b)) / b))
    have hmul : fieldOfBits (BinaryField.basis hb) w =
        BinaryField.basis hb ⟨i.val % b, ht⟩ * (u : BinaryField b) ^ (i.val / b + half.val) := by
      dsimp only [w]
      rw [fieldOfBits_fieldMul htab, fieldOfBits_basisSingle hb ⟨i.val % b, ht⟩,
        fieldOfBits_powerWordBinary_of_isMulTable htab (fieldOfBits_one hb),
        ← hu, ← hhalf, fieldOfBits_bits_equivFin hb]
    have hev := equivBits_fieldOfBits hb w bit
    rw [hmul, hbit] at hev
    exact hev.symm

/-- For any valid multiplication table `tab` of `BinaryField.basis hb`,
`justesenStarterBitWithTable tab` matches `justesenStarter k` bit-for-bit. -/
theorem justesenStarterBitWithTable_eq_of_isMulTable (k : ℕ) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis (justesenDeg_ne_zero (justesenScale k))) tab)
    (idx : Fin (justesenStarterSize k)) (i : Fin k) :
    justesenStarterBitWithTable tab (justesenDeg (justesenScale k)) idx.val i.val =
      justesenStarter k idx i := by
  rw [justesenStarter_apply]
  have h := justesenStarterBitWithTable_scale_eq (justesenScale k) htab idx
    (Fin.castLE (le_justesenDim_justesenScale k) i)
  rwa [Fin.val_castLE] at h

/-- `justesenStarterBitWithTable` at `fieldTable (justesenDeg (justesenScale k))` matches
`justesenStarter k` bit-for-bit. -/
theorem justesenStarterBitWithTable_eq (k : ℕ) (idx : Fin (justesenStarterSize k)) (i : Fin k) :
    justesenStarterBitWithTable (fieldTable (justesenDeg (justesenScale k)))
      (justesenDeg (justesenScale k)) idx.val i.val = justesenStarter k idx i :=
  justesenStarterBitWithTable_eq_of_isMulTable k
    (isMulTable_fieldTable (justesenDeg_ne_zero (justesenScale k))) idx i

/-- **`justesenStarterBitExec` matches `justesenStarter` bit-for-bit.** -/
theorem justesenStarterBitExec_eq (k : ℕ) (idx : Fin (justesenStarterSize k)) (i : Fin k) :
    justesenStarterBitExec k idx.val i.val = justesenStarter k idx i :=
  justesenStarterBitWithTable_eq k idx i

/-- **`justesenStarterWord` matches `justesenStarter` bit-for-bit.** -/
theorem justesenStarterWord_eq (k : ℕ) (idx : Fin (justesenStarterSize k)) :
    justesenStarterWord k idx.val = List.ofFn (justesenStarter k idx) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [justesenStarterWord, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact justesenStarterBitWithTable_eq k idx ⟨i, by simpa using h2⟩

/-- `justesenScale k` is computable in polynomial time on unary `k`. -/
@[fun_prop]
theorem computableInPolyTime_justesenScale :
    ComputableInPolyTime justesenScale encUnary encUnary := by
  let stepFn (k s : ℕ) : ℕ := if k ≤ justesenDim s then s else s + 1
  have hstep : ComputableInPolyTime (fun p : ℕ × ℕ => stepFn p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
    have hk := fst encUnary encUnary
    have hs := snd encUnary encUnary
    have hdeg := unary_mul' (const 16) (unary_add' hs (const 1))
    have hdim : ComputableInPolyTime (fun p : ℕ × ℕ => justesenDim p.2)
        (encProd encUnary encUnary) encNat :=
      binary_mul' (binary_two_pow.comp (unary_sub' hdeg (const 1))) (unary_to_binary.comp hdeg)
    exact (binary_le' (unary_to_binary.comp hk) hdim).ite_decide hs (unary_add' hs (const 1))
  have hfuel := (unary_div_const 16).comp unary_log_two
  have hiter := iterateWith (encPar := encUnary) (encState := encUnary) (step := stepFn)
    id' hfuel (const 0) hstep (PolyBounded.add PolyBounded.self (.const 1)) (fun k i hi => by
      have hle : ∀ j s, (stepFn k)^[j] s ≤ s + j := by
        intro j
        induction j with
        | zero => exact fun s => Nat.le_add_right s 0
        | succ j ih =>
          intro s
          rw [Function.iterate_succ_apply]
          refine (ih _).trans ?_
          dsimp only [stepFn]
          split_ifs <;> omega
      have hlog : Nat.log 2 k / 16 ≤ k := (Nat.div_le_self _ _).trans (Nat.log_le_self 2 k)
      have hbd := hle i 0
      dsimp only [Function.comp_apply] at hi
      simp only [encUnary_apply, List.length_replicate]
      omega)
  refine hiter.of_enc_eq fun k => congrArg encUnary ?_
  have heq : ∀ fuel s, (stepFn k)^[fuel] s = justesenScaleAux k fuel s := by
    intro fuel
    induction fuel with
    | zero => exact fun _ => rfl
    | succ fuel ih =>
      intro s
      rw [Function.iterate_succ_apply, justesenScaleAux]
      dsimp only [stepFn]
      split_ifs with hks
      · clear ih
        induction fuel with
        | zero => rfl
        | succ f ihf =>
          rw [Function.iterate_succ_apply]
          simp only [hks, ↓reduceIte, ihf]
      · exact ih (s + 1)
  exact (heq (Nat.log 2 k / 16) 0).symm

/-- Uniform `2 ^ justesenDeg (justesenScale k) ≤ 2 ^ 16 * (k + 1)` bound covering `k = 0`. -/
private theorem two_pow_justesenDeg_le_succ (k : ℕ) :
    2 ^ justesenDeg (justesenScale k) ≤ 2 ^ 16 * (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · exact (two_pow_justesenDeg_le hk).trans (Nat.mul_le_mul_left _ (Nat.le_succ k))

/-- Composable polynomial-time certificate for `justesenStarterBitWithTable`. -/
@[fun_prop]
theorem computableInPolyTime_justesenStarterBitWithTable {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {b idx i : α → ℕ}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime
      (fun a => justesenStarterBitWithTable (tab a) (b a) (idx a) (i a)) encIn encBool := by
  have hb0 := unary_decide_eq hb (const 0)
  have hM := binary_sub' (binary_two_pow.comp hb) (const 1)
  have hB := unary_to_binary.comp (unary_mul' (const 2) hb)
  have hMB := binary_mul' hM hB
  have hbNat := unary_to_binary.comp hb
  have hpad := decide_eq' (binary_div' hidx hMB) (const 1)
  have huCode := binary_add' (binary_div' (binary_mod' hidx hMB) hB) (const 1)
  have hhalf := binary_div' (binary_mod' hidx hB) hbNat
  have hbitU := binary_min_unary' hb (binary_mod' hidx hbNat)
  have hj := binary_div' hi hbNat
  have htU := binary_min_unary' hb (binary_mod' hi hbNat)
  have huPow := powerWordBinary_polyTime htab (natBits.comp huCode) (binary_add' hj hhalf)
  have hbasisT := bitsAppend ((bitsReplicate false).comp htU) (const [true])
  have hmul := computableInPolyTime_fieldMul' htab hbasisT huPow
  have hres := bitsGetDWithInput hmul hbitU false
  exact (hb0.ite_decide (const false) (hpad.ite_decide (const false) hres)).of_enc_eq fun a => by
    congr 1
    dsimp only [justesenStarterBitWithTable, Function.comp_apply]
    by_cases h0 : b a = 0
    · simp only [h0, ↓reduceIte]
    · by_cases h1 : idx a / ((2 ^ b a - 1) * (2 * b a)) = 1
      · simp only [h0, h1, ↓reduceIte]
      · simp only [h0, h1, ↓reduceIte,
          Nat.min_eq_right (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le]

/-- Polynomial-time certificate for `justesenDeg (justesenScale k)` on unary `k`. -/
@[fun_prop]
theorem computableInPolyTime_justesenDeg {α : Type} {encIn : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => justesenDeg (justesenScale (k a))) encIn encUnary :=
  unary_mul' (const 16) (unary_add' (computableInPolyTime_justesenScale.comp hk) (const 1))

/-- Polynomial-time certificate for constructing `fieldTable (justesenDeg (justesenScale k))`
from unary `k`. -/
theorem computableInPolyTime_justesenFieldTable {α : Type} {encIn : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => fieldTable (justesenDeg (justesenScale (k a))))
      encIn encTable :=
  computableInPolyTime_fieldTable (computableInPolyTime_justesenDeg hk) <|
    ((PolyBounded.const (2 ^ 16)).mul (hk.polyBounded.add (.const 1))).mono fun a =>
      two_pow_justesenDeg_le_succ (k a)

/-- **`justesenStarterBitExec` is computable in polynomial time** on `JustesenStarterQuery`. -/
theorem computableInPolyTime_justesenStarterBitExec :
    ComputableInPolyTime
      (fun q : JustesenStarterQuery => justesenStarterBitExec q.bitLen q.sampleIdx q.coordIdx)
      encJustesenStarterQuery encBool :=
  let hk := encJustesenStarterQuery_bitLen_polyTime id'
  computableInPolyTime_justesenStarterBitWithTable
    (computableInPolyTime_justesenFieldTable hk) (computableInPolyTime_justesenDeg hk)
    (encJustesenStarterQuery_sampleIdx_polyTime id')
    (encJustesenStarterQuery_coordIdx_polyTime id')

/-- **`justesenStarterWord` is computable in polynomial time** on `JustesenStarterWordQuery`. -/
theorem computableInPolyTime_justesenStarterWord :
    ComputableInPolyTime
      (fun q : JustesenStarterWordQuery => justesenStarterWord q.bitLen q.sampleIdx)
      encJustesenStarterWordQuery encBits := by
  have hk := encJustesenStarterWordQuery_bitLen_polyTime id'
  unfold justesenStarterWord
  refine mapToBitsWithInput (range.comp hk) ?_
  have hq := fst encJustesenStarterWordQuery encUnary
  have hkq := hk.comp hq
  exact computableInPolyTime_justesenStarterBitWithTable
    (computableInPolyTime_justesenFieldTable hkq) (computableInPolyTime_justesenDeg hkq)
    ((encJustesenStarterWordQuery_sampleIdx_polyTime id').comp hq)
    (unary_to_binary.comp (snd encJustesenStarterWordQuery encUnary))

end JustesenStarterExec

section ExpanderWalkExec

/-- Query record for a single bit of `expanderWalkSmallBias`: unary `bitLen` and `precision`,
binary `sampleIdx` and `coordIdx`. -/
@[ext]
structure ExpanderWalkQuery where
  /-- Output bit-length `k` (`encUnary`). -/
  bitLen : ℕ
  /-- Dyadic precision `κ` (`encUnary`). -/
  precision : ℕ
  /-- Sample index `idx < expanderWalkSmallBiasSize k κ` (`encNat`). -/
  sampleIdx : ℕ
  /-- Output coordinate `i < k` (`encNat`). -/
  coordIdx : ℕ
  deriving DecidableEq, Repr

/-- Framed encoding of `ExpanderWalkQuery`. -/
enc_structure encExpanderWalkQuery : ExpanderWalkQuery where
  bitLen : encUnary, precision : encUnary, sampleIdx : encNat, coordIdx : encNat

/-- Internal parameter bundle for the expander-walk loop. -/
private structure ExpanderWalkLoopPar where
  tab : List (List (List Bool))
  b : ℕ
  jSize : ℕ
  m0 : ℕ
  stepsCode : ℕ
  coordIdx : ℕ

private enc_structure encExpanderWalkLoopPar : ExpanderWalkLoopPar where
  tab : encTable, b : encUnary, jSize : encNat, m0 : encNat, stepsCode : encNat, coordIdx : encNat

/-- Evaluate bit `i` of sample `idx` of `expanderWalkSmallBias k κ`, reusing a precomputed
Justesen multiplication table `tab`, field degree `b`, starter size `jSize`, and grid side `m₀`. -/
@[expose] def expanderWalkSmallBiasBitWithTable (tab : List (List (List Bool)))
    (b jSize m₀ κ idx i : ℕ) : Bool :=
  let t := expanderWalkSteps κ
  let stepsBlock := 2 ^ (3 * expanderWalkPower * t)
  let vCode := idx / stepsBlock
  let stepsCode := idx % stepsBlock
  let v0 := if m₀ = 0 then (0, 0) else (vCode / m₀, vCode % m₀)
  let initBit := justesenStarterBitWithTable tab b ((v0.1 * m₀ + v0.2) % jSize) i
  ((List.range t).foldl (fun (st : (ℕ × ℕ) × Bool) r =>
    let lbl := lowBits (3 * expanderWalkPower) (stepsCode >>> (3 * expanderWalkPower * r))
    let v' := gabberGalilPowExec m₀ st.1 lbl
    let bit := justesenStarterBitWithTable tab b ((v'.1 * m₀ + v'.2) % jSize) i
    (v', xor st.2 bit)) (v0, initBit)).2

/-- Executable single-bit evaluator for `expanderWalkSmallBias k κ`. -/
@[expose] def expanderWalkSmallBiasBitExec (k κ idx i : ℕ) : Bool :=
  let b := justesenDeg (justesenScale k)
  let jSize := justesenStarterSize k
  let m0 := expanderWalkGridSide k
  expanderWalkSmallBiasBitWithTable (fieldTable b) b jSize m0 κ idx i

/-- Right-shifting by `w * r` bits before `lowBits w` extracts digit `r` in base `2 ^ w`. -/
theorem lowBits_shiftRight_mul (w code r : ℕ) :
    lowBits w (code >>> (w * r)) = lowBits w ((code / (2 ^ w) ^ r) % 2 ^ w) := by
  apply List.ext_getElem (by simp)
  intro d h1 h2
  have hd : d < w := by simpa only [length_lowBits] using h1
  simp only [lowBits, List.getElem_map, List.getElem_range, Nat.testBit_shiftRight,
    Nat.testBit_mod_two_pow, hd, decide_true, Bool.true_and, ← Nat.pow_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]

/-- Unpacking `finFunctionFinEquiv.symm` applied to `finProdFinEquiv.symm` without evaluating
concrete exponents. -/
private theorem val_finFunctionFinEquiv_symm_modNat {A B t : ℕ} (idx : Fin (A * B ^ t))
    (r : Fin t) :
    (finFunctionFinEquiv.symm (finProdFinEquiv.symm idx).2 r).val =
      (idx.val % B ^ t) / B ^ r.val % B :=
  rfl

/-- Unpacking coordinates of `expanderWalkSeedEquiv k κ idx` without expanding `2 ^ 510`. -/
private theorem expanderWalkSeedEquiv_unpack (k κ : ℕ)
    (idx : Fin (expanderWalkSmallBiasSize k κ)) :
    let p := expanderWalkSeedEquiv k κ idx
    let v := p.1
    let m0 := expanderWalkGridSide k
    let t := expanderWalkSteps κ
    (idx.val / 2 ^ (3 * expanderWalkPower * t) / m0,
      idx.val / 2 ^ (3 * expanderWalkPower * t) % m0) = (v.1.val, v.2.val) ∧
    ∀ r : Fin t,
      lowBits (3 * expanderWalkPower)
          ((idx.val % 2 ^ (3 * expanderWalkPower * t)) >>> (3 * expanderWalkPower * r.val)) =
        lowBits (3 * expanderWalkPower)
          (gabberGalilPowLabelEquiv expanderWalkPower (p.2 r)).val := by
  let m0 := expanderWalkGridSide k
  let t := expanderWalkSteps κ
  let idx' : Fin ((m0 * m0) * (2 ^ (3 * expanderWalkPower)) ^ t) := idx
  have hsteps_pow : (2 ^ (3 * expanderWalkPower)) ^ t = 2 ^ (3 * expanderWalkPower * t) :=
    (Nat.pow_mul 2 (3 * expanderWalkPower) t).symm
  have h1 : (expanderWalkSeedEquiv k κ idx).1 =
      (zmodProdEquivFin m0).symm (finProdFinEquiv.symm idx').1 := rfl
  have h2 (r : Fin t) : (expanderWalkSeedEquiv k κ idx).2 r =
      (gabberGalilPowLabelEquiv expanderWalkPower).symm
        (finFunctionFinEquiv.symm (finProdFinEquiv.symm idx').2 r) := rfl
  have hvCode : idx.val / 2 ^ (3 * expanderWalkPower * t) =
      (expanderWalkSeedEquiv k κ idx).1.1.val * m0 + (expanderWalkSeedEquiv k κ idx).1.2.val := by
    rw [← val_zmodProdEquivFin, h1, Equiv.apply_symm_apply]
    change _ = idx.val / (2 ^ (3 * expanderWalkPower)) ^ t
    rw [hsteps_pow]
  refine ⟨?_, fun r => ?_⟩
  · have hlt2 := (expanderWalkSeedEquiv k κ idx).1.2.val_lt
    rw [hvCode, Prod.mk.injEq]
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (NeZero.pos m0),
        Nat.div_eq_of_lt hlt2, zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]⟩
  · rw [lowBits_shiftRight_mul]
    refine congrArg (lowBits (3 * expanderWalkPower)) ?_
    have hidx' : idx'.val = idx.val := rfl
    rw [h2 r, Equiv.apply_symm_apply, val_finFunctionFinEquiv_symm_modNat idx' r, hidx',
      hsteps_pow]

/-- `expanderWalkSmallBiasBitWithTable` matches `expanderWalkSmallBias` bit-for-bit. -/
theorem expanderWalkSmallBiasBitWithTable_eq (k κ : ℕ)
    (idx : Fin (expanderWalkSmallBiasSize k κ)) (i : Fin k) :
    expanderWalkSmallBiasBitWithTable (fieldTable (justesenDeg (justesenScale k)))
      (justesenDeg (justesenScale k)) (justesenStarterSize k)
      (expanderWalkGridSide k) κ idx.val i.val = expanderWalkSmallBias k κ idx i := by
  let m0 := expanderWalkGridSide k
  let t := expanderWalkSteps κ
  have hm0 : m0 ≠ 0 := NeZero.ne m0
  obtain ⟨hv0, hstepLbl⟩ := expanderWalkSeedEquiv_unpack k κ idx
  let p := expanderWalkSeedEquiv k κ idx
  let Z := modPadGridSample 512 (justesenStarter k)
  let G := (gabberGalil m0).pow expanderWalkPower
  have hZ (v : ZMod m0 × ZMod m0) :
      justesenStarterBitWithTable (fieldTable (justesenDeg (justesenScale k)))
          (justesenDeg (justesenScale k)) ((v.1.val * m0 + v.2.val) % justesenStarterSize k) i.val =
        Z v i := by
    have hmod : Z v i = justesenStarter k
        ⟨(v.1.val * m0 + v.2.val) % justesenStarterSize k,
          Nat.mod_lt _ (justesenStarterSize_pos k)⟩ i :=
      congrFun (modPadGridSample_apply 512 (justesenStarter k) v) i
    rw [hmod]
    exact justesenStarterBitWithTable_eq k ⟨_, Nat.mod_lt _ (justesenStarterSize_pos k)⟩ i
  have hfold : ∀ n (hn : n ≤ t),
      (List.range n).foldl (fun (st : (ℕ × ℕ) × Bool) r =>
        let lbl := lowBits (3 * expanderWalkPower)
          ((idx.val % 2 ^ (3 * expanderWalkPower * t)) >>> (3 * expanderWalkPower * r))
        let v' := gabberGalilPowExec m0 st.1 lbl
        let bit := justesenStarterBitWithTable (fieldTable (justesenDeg (justesenScale k)))
          (justesenDeg (justesenScale k)) ((v'.1 * m0 + v'.2) % justesenStarterSize k) i.val
        (v', xor st.2 bit)) ((p.1.1.val, p.1.2.val), Z p.1 i) =
      (((G.walkAt p n).1.val, (G.walkAt p n).2.val),
        ∑ r : Fin (n + 1), Z (G.walkAt p r.val) i) := by
    intro n
    induction n with
    | zero => exact fun _ => by simp [G]
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      dsimp only
      rw [hstepLbl ⟨n, by omega⟩, gabberGalilPowExec_eq, hZ, ← G.walkAt_succ_of_lt p (by omega)]
      refine Prod.ext rfl ?_
      symm
      rw [Fin.sum_univ_castSucc, Bool.add_eq_xor, Fin.val_last]
      rfl
  dsimp only [expanderWalkSmallBiasBitWithTable]
  rw [ite_eq_right hm0, hv0, hZ, congrArg Prod.snd (hfold t le_rfl), expanderWalkSmallBias_apply]
  exact (Finset.sum_apply i Finset.univ fun r : Fin (t + 1) => Z (G.walkAt p r.val)).symm

/-- **`expanderWalkSmallBiasBitExec` matches `expanderWalkSmallBias` bit-for-bit.** -/
theorem expanderWalkSmallBiasBitExec_eq (k κ : ℕ)
    (idx : Fin (expanderWalkSmallBiasSize k κ)) (i : Fin k) :
    expanderWalkSmallBiasBitExec k κ idx.val i.val = expanderWalkSmallBias k κ idx i :=
  expanderWalkSmallBiasBitWithTable_eq k κ idx i

/-- Single loop step of `expanderWalkSmallBiasBitWithTable`. -/
private def expanderWalkLoopStep (par : ExpanderWalkLoopPar) (st : (ℕ × ℕ) × Bool) (r : ℕ) :
    (ℕ × ℕ) × Bool :=
  let lbl := lowBits (3 * expanderWalkPower) (par.stepsCode >>> (3 * expanderWalkPower * r))
  let v' := gabberGalilPowExec par.m0 st.1 lbl
  let bit := justesenStarterBitWithTable par.tab par.b
    ((v'.1 * par.m0 + v'.2) % par.jSize) par.coordIdx
  (v', xor st.2 bit)

/-- Single-step polynomial-time certificate for the expander-walk loop. -/
private theorem computableInPolyTime_expanderWalkLoopStep :
    ComputableInPolyTime
      (fun q : (ExpanderWalkLoopPar × ((ℕ × ℕ) × Bool)) × ℕ =>
        expanderWalkLoopStep q.1.1 q.1.2 q.2)
      (encProd (encProd encExpanderWalkLoopPar (encProd (encProd encNat encNat) encBool)) encUnary)
      (encProd (encProd encNat encNat) encBool) := by
  let encS := encProd (encProd encNat encNat) encBool
  have hp := (fst (encProd encExpanderWalkLoopPar encS) encUnary).fst'
  have hst := (fst (encProd encExpanderWalkLoopPar encS) encUnary).snd'
  have hm := encExpanderWalkLoopPar_m0_polyTime hp
  have hv' := computableInPolyTime_gabberGalilPowExec' hm hst.fst'.fst' hst.fst'.snd'
    (bitsLow (const (3 * expanderWalkPower)) (binary_shiftRight'
      (encExpanderWalkLoopPar_stepsCode_polyTime hp) (unary_to_binary.comp (unary_mul'
        (const (3 * expanderWalkPower)) (snd (encProd encExpanderWalkLoopPar encS) encUnary)))))
  have hbit := computableInPolyTime_justesenStarterBitWithTable
    (encExpanderWalkLoopPar_tab_polyTime hp) (encExpanderWalkLoopPar_b_polyTime hp)
    (binary_mod' (binary_add' (binary_mul' hv'.fst' hm) hv'.snd')
      (encExpanderWalkLoopPar_jSize_polyTime hp)) (encExpanderWalkLoopPar_coordIdx_polyTime hp)
  exact hv'.prod (((of_finite (fun p : Bool × Bool => xor p.1 p.2) :
    ComputableInPolyTime _ (encProd encBool encBool) encBool)).comp (hst.snd'.prod hbit))

/-- Composable polynomial-time certificate for `expanderWalkSmallBiasBitWithTable`. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkSmallBiasBitWithTable {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {b jSize m0 κ idx i : α → ℕ}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hb : ComputableInPolyTime b encIn encUnary)
    (hjSize : ComputableInPolyTime jSize encIn encNat)
    (hm0 : ComputableInPolyTime m0 encIn encNat)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encNat)
    (hi : ComputableInPolyTime i encIn encNat) :
    ComputableInPolyTime
      (fun a =>
        expanderWalkSmallBiasBitWithTable (tab a) (b a) (jSize a) (m0 a) (κ a) (idx a) (i a))
      encIn encBool := by
  let encS := encProd (encProd encNat encNat) encBool
  have ht : ComputableInPolyTime (fun a => expanderWalkSteps (κ a)) encIn encUnary :=
    unary_mul' (const 510) hκ
  have hstepsBlock := binary_two_pow.comp (unary_mul' (const (3 * expanderWalkPower)) ht)
  have hvCode := binary_div' hidx hstepsBlock
  have hv0 := (decide_eq' hm0 (const 0)).ite_decide (const (0, 0))
    ((binary_div' hvCode hm0).prod (binary_mod' hvCode hm0))
  have hinitBit := computableInPolyTime_justesenStarterBitWithTable htab hb
    (binary_mod' (binary_add' (binary_mul' hv0.fst' hm0) hv0.snd') hjSize) hi
  have hpar := encExpanderWalkLoopPar_mk_polyTime htab hb hjSize hm0
    (binary_mod' hidx hstepsBlock) hi
  have hbound : PolyBounded (fun a => (encIn a).length)
      (fun a => 6 * (m0 a).size + 6 * (idx a).size + 20) :=
    (((PolyBounded.const 6).mul (binary_size.comp hm0).polyBounded).add
      ((PolyBounded.const 6).mul (binary_size.comp hidx).polyBounded)).add (.const 20)
  have hstepEq (p : ExpanderWalkLoopPar) : expanderWalkLoopStep p = fun st r =>
      let lbl := lowBits (3 * expanderWalkPower) (p.stepsCode >>> (3 * expanderWalkPower * r))
      let v' := gabberGalilPowExec p.m0 st.1 lbl
      (v', xor st.2 (justesenStarterBitWithTable p.tab p.b
        ((v'.1 * p.m0 + v'.2) % p.jSize) p.coordIdx)) := rfl
  exact ((foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encS)
    (encP := encExpanderWalkLoopPar) (step := expanderWalkLoopStep) hpar (range.comp ht)
    (hv0.prod hinitBit) computableInPolyTime_expanderWalkLoopStep
    (fun a _ st => st.1.1 ≤ max (m0 a) (idx a) ∧ st.1.2 ≤ max (m0 a) (idx a))
    (fun a => by
      dsimp only
      split_ifs with hm
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · exact ⟨(Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans (le_max_right _ _)),
          (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)).le.trans (le_max_left _ _)⟩)
    (fun a _ st r _ _ =>
      let hle := gabberGalilPowExec_le (m0 a) st.1 _
      ⟨hle.1.trans (le_max_left _ _), hle.2.trans (le_max_left _ _)⟩)
    hbound
    (fun a _ st _ hst => by
      have s1 := Nat.size_le_size hst.1
      have s2 := Nat.size_le_size hst.2
      have hm : (max (m0 a) (idx a)).size ≤ (m0 a).size + (idx a).size := by grind
      simp only [encS, length_encProd, encNat_apply, encBool_apply, List.length_singleton,
        Nat.size_eq_bits_len] at s1 s2 hm ⊢
      omega)).1).snd'.of_enc_eq fun a => by
    rw [hstepEq]
    dsimp only [expanderWalkSmallBiasBitWithTable, Function.comp_apply]

/-- Polynomial-time certificate for `justesenStarterSize` on unary `k` (binary output). -/
@[fun_prop]
theorem computableInPolyTime_justesenStarterSize {α : Type} {encIn : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => justesenStarterSize (k a)) encIn encNat := by
  have hb := computableInPolyTime_justesenDeg hk
  exact (binary_mul' (const 2) (binary_mul' (binary_sub' (binary_two_pow.comp hb) (const 1))
    (unary_to_binary.comp (unary_mul' (const 2) hb)))).of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `modPadGridSide` on binary `(q, n)` (binary output). -/
@[fun_prop]
theorem computableInPolyTime_modPadGridSide {α : Type} {encIn : α ↪ List Bool} {q n : α → ℕ}
    (hq : ComputableInPolyTime q encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun a => modPadGridSide (q a) (n a)) encIn encNat :=
  (binary_add' (binary_sqrt' (binary_sub' (binary_mul' hq hn) (const 1))) (const 1)).of_enc_eq
    fun _ => rfl

/-- **`expanderWalkSmallBiasBitExec` is computable in polynomial time** on `ExpanderWalkQuery`. -/
theorem computableInPolyTime_expanderWalkSmallBiasBitExec :
    ComputableInPolyTime
      (fun q : ExpanderWalkQuery =>
        expanderWalkSmallBiasBitExec q.bitLen q.precision q.sampleIdx q.coordIdx)
      encExpanderWalkQuery encBool :=
  let hk := encExpanderWalkQuery_bitLen_polyTime id'
  let hjSize := computableInPolyTime_justesenStarterSize hk
  computableInPolyTime_expanderWalkSmallBiasBitWithTable
    (computableInPolyTime_justesenFieldTable hk) (computableInPolyTime_justesenDeg hk) hjSize
    (computableInPolyTime_modPadGridSide (const 512) hjSize)
    (encExpanderWalkQuery_precision_polyTime id')
    (encExpanderWalkQuery_sampleIdx_polyTime id')
    (encExpanderWalkQuery_coordIdx_polyTime id')

end ExpanderWalkExec

section Witnesses

/-- Concrete boundary, involution, evaluation, and query-encoding injectivity witnesses on
`gabberGalilPowExec`, `outerLocalInvExec`, `trinomialPoweringWord`, and query encodings. -/
private example :
    gabberGalilPowExec 0 (5, 7) [false, false, false] = (0, 0) ∧
    gabberGalilPowExec 3 (1, 2) [false, false, false, true, false, false] = (1, 2) ∧
    outerLocalInvExec 2 (outerLocalInvExec 2 [true, false, true, false, true, false]) =
      [true, false, true, false, true, false] ∧
    trinomialPoweringWord 1 4 [false, true, true, false] = [true, false, true, true] ∧
    justesenStarterBitWithTable [] 0 5 3 = false ∧
    (encGabberGalilPowQuery ⟨3, 1, 2, [false]⟩ ≠ encGabberGalilPowQuery ⟨4, 1, 2, [false]⟩) ∧
    (encTrinomialPoweringQuery ⟨1, 4, [false, true, true, false]⟩ ≠
      encTrinomialPoweringQuery ⟨1, 3, [false, true, true, false]⟩) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    (fun h => by cases encGabberGalilPowQuery.injective h),
    (fun h => by cases encTrinomialPoweringQuery.injective h)⟩

end Witnesses

end Cslib.BitString
