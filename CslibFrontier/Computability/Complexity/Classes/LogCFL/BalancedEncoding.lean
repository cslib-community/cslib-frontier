/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting
public import CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import Mathlib.Tactic.Ring

/-!
# Arithmetic decoding and logspace oracles for `balancedCircuitFin`

This module provides pure binary-natural arithmetic routines matching the `Fin N` gate indexing
`Cslib.Circuits.Boolean.balancedGateEquivFin S R` of `BalancedCircuit.lean`, together with native
`ComputableInSpace` certificates linear in the encoded query parameters:

* `gateLayer`: layer index of gate `g < balancedGateCount S R`.
* `gateKindTag`, `gateChild1`, `gateChild2`: gate kind (`0` = true leaf, `1` = unary AND,
  `2` = binary AND, `3` = OR) and child gate indices for AND gates.
* `orChildQuery1`, `orChildQuery2`, `orChildBool`: the at-most-two input-bit query indices and
  Boolean child-relation predicate for OR gates of the `AuxPDA` balanced contraction circuit.

This is internal uniform-circuit infrastructure for
LogCFL uniformity circuits.
-/

public section

namespace Cslib.Complexity.LogCFL.BalancedEncoding

open Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace

/-! ### Exact block offsets and mixed-radix packing for `balancedGateEquivFin` -/

/-- Square `S * S` used by `balancedGateEquivFin`. -/
@[expose] def bS2 (S : ℕ) : ℕ := S * S

/-- Fourth power `(S * S) * (S * S)` used by `balancedGateEquivFin`. -/
@[expose] def bS4 (S : ℕ) : ℕ := bS2 S * bS2 S

/-- Fifth power `((S * S) * (S * S)) * S` used by `balancedGateEquivFin`. -/
@[expose] def bS5 (S : ℕ) : ℕ := bS4 S * S

/-- Sixth power `((S * S) * (S * S)) * (S * S)` used by `balancedGateEquivFin`. -/
@[expose] def bS6 (S : ℕ) : ℕ := bS4 S * bS2 S

/-- Start index of the `orP` block (`2`). -/
@[expose] def bOffOrP : ℕ := 2

/-- Start index of the `orQ` block. -/
@[expose] def bOffOrQ (S R : ℕ) : ℕ := 2 + (R + 1) * bS2 S

/-- Start index of the `andPPlug` block. -/
@[expose] def bOffAndPPlug (S R : ℕ) : ℕ := bOffOrQ S R + (R + 1) * bS4 S

/-- Start index of the `andQComp` block. -/
@[expose] def bOffAndQComp (S R : ℕ) : ℕ := bOffAndPPlug S R + R * bS4 S

/-- Start index of the `andQLeft` block. -/
@[expose] def bOffAndQLeft (S R : ℕ) : ℕ := bOffAndQComp S R + R * bS6 S

/-- Start index of the `andQRight` block. -/
@[expose] def bOffAndQRight (S R : ℕ) : ℕ := bOffAndQLeft S R + R * bS5 S

/-- Start index of the `andAccept` block. -/
@[expose] def bOffAndAccept (S R : ℕ) : ℕ := bOffAndQRight S R + R * bS5 S

/-- Index of the unique output gate (`balancedGateCount S R - 1`). -/
@[expose] def bOffOutput (S R : ℕ) : ℕ := bOffAndAccept S R + S

theorem balancedGateCount_eq_bOffOutput_succ (S R : ℕ) :
    balancedGateCount S R = bOffOutput S R + 1 := rfl

/-- Row-major pair packing matching `finProdFinEquiv` on `Fin S × Fin S`. -/
@[expose] def pack2 (S u v : ℕ) : ℕ := S * u + v

/-- Row-major 4-tuple packing matching `fin4` in `balancedGateEquivFin`. -/
@[expose] def pack4 (S u v x y : ℕ) : ℕ := bS2 S * pack2 S u v + pack2 S x y

/-- Row-major 5-tuple packing matching `fin5` in `balancedGateEquivFin`. -/
@[expose] def pack5 (S u w v x y : ℕ) : ℕ := S * pack4 S u w v x + y

/-- Row-major 6-tuple packing matching `fin6` in `balancedGateEquivFin`. -/
@[expose] def pack6 (S u v a b x y : ℕ) : ℕ := bS2 S * pack4 S u v a b + pack2 S x y

/-- Gate index of `.orP r u v`. -/
@[expose] def encOrP (S r u v : ℕ) : ℕ := bOffOrP + bS2 S * r + pack2 S u v

/-- Gate index of `.orQ r u v x y`. -/
@[expose] def encOrQ (S R r u v x y : ℕ) : ℕ := bOffOrQ S R + bS4 S * r + pack4 S u v x y

private lemma pack2_lt {S u v : ℕ} (hu : u < S) (hv : v < S) : pack2 S u v < bS2 S := by
  unfold pack2 bS2
  have h1 : S * u + S ≤ S * S := by
    calc S * u + S = S * (u + 1) := by ring
      _ ≤ S * S := Nat.mul_le_mul_left S hu
  omega

private lemma pack4_lt {S u v x y : ℕ} (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    pack4 S u v x y < bS4 S := by
  unfold pack4 bS4
  have h1 := pack2_lt hu hv
  have h2 := pack2_lt hx hy
  have h3 : bS2 S * pack2 S u v + bS2 S ≤ bS2 S * bS2 S := by
    calc bS2 S * pack2 S u v + bS2 S = bS2 S * (pack2 S u v + 1) := by ring
      _ ≤ bS2 S * bS2 S := Nat.mul_le_mul_left (bS2 S) h1
  omega

private lemma pack5_lt {S u w v x y : ℕ}
    (hu : u < S) (hw : w < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    pack5 S u w v x y < bS5 S := by
  unfold pack5 bS5
  have h1 := pack4_lt hu hw hv hx
  have h2 : S * pack4 S u w v x + S ≤ bS4 S * S := by
    calc S * pack4 S u w v x + S = (pack4 S u w v x + 1) * S := by ring
      _ ≤ bS4 S * S := Nat.mul_le_mul_right S h1
  omega

private lemma pack6_lt {S u v a b x y : ℕ}
    (hu : u < S) (hv : v < S) (ha : a < S) (hb : b < S) (hx : x < S) (hy : y < S) :
    pack6 S u v a b x y < bS6 S := by
  unfold pack6 bS6
  have h1 := pack4_lt hu hv ha hb
  have h2 := pack2_lt hx hy
  have h3 : bS2 S * pack4 S u v a b + bS2 S ≤ bS4 S * bS2 S := by
    calc bS2 S * pack4 S u v a b + bS2 S = (pack4 S u v a b + 1) * bS2 S := by ring
      _ ≤ bS4 S * bS2 S := Nat.mul_le_mul_right (bS2 S) h1
  omega

private lemma div_pack_eq {m r p : ℕ} (hp : p < m) : (m * r + p) / m = r := by
  have hm : 0 < m := Nat.zero_lt_of_lt hp
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hp, add_zero]

private lemma mod_pack_eq {m r p : ℕ} (hp : p < m) : (m * r + p) % m = p := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

private lemma mul_add_lt_mul {m r n p : ℕ} (hr : r < n) (hp : p < m) :
    m * r + p < n * m := by
  calc m * r + p < m * r + m := Nat.add_lt_add_left hp _
    _ = (r + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right m hr

/-- Exact `Nat` index of every `BalancedGate (Fin S) R` under `balancedGateEquivFin S R`. -/
theorem balancedGateEquivFin_val (S R : ℕ) (g : BalancedGate (Fin S) R) :
    (balancedGateEquivFin S R g).val =
      match g with
      | .leafTrue => 0
      | .andTrue => 1
      | .orP r u v => encOrP S r.val u.val v.val
      | .orQ r u v x y => encOrQ S R r.val u.val v.val x.val y.val
      | .andPPlug r u v x y => bOffAndPPlug S R + bS4 S * r.val + pack4 S u.val v.val x.val y.val
      | .andQComp r u v a b x y =>
          bOffAndQComp S R + bS6 S * r.val + pack6 S u.val v.val a.val b.val x.val y.val
      | .andQLeft r u w v x y =>
          bOffAndQLeft S R + bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val
      | .andQRight r u w v x y =>
          bOffAndQRight S R + bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val
      | .andAccept v => bOffAndAccept S R + v.val
      | .output => bOffOutput S R := by
  cases g with
  | leafTrue => rfl
  | andTrue => rfl
  | orP r u v =>
    change 2 + ((v.val + S * u.val) + bS2 S * r.val) = _
    unfold encOrP bOffOrP pack2; ring
  | orQ r u v x y =>
    change bOffOrQ S R + (((y.val + S * x.val) + bS2 S * (v.val + S * u.val)) + bS4 S * r.val) = _
    unfold encOrQ pack4 pack2; ring
  | andPPlug r u v x y =>
    change bOffAndPPlug S R +
      (((y.val + S * x.val) + bS2 S * (v.val + S * u.val)) + bS4 S * r.val) = _
    unfold pack4 pack2; ring
  | andQComp r u v a b x y =>
    change bOffAndQComp S R +
      (((y.val + S * x.val) + bS2 S * ((b.val + S * a.val) + bS2 S * (v.val + S * u.val))) +
        bS6 S * r.val) = _
    unfold pack6 pack4 pack2; ring
  | andQLeft r u w v x y =>
    change bOffAndQLeft S R +
      ((y.val + S * ((x.val + S * v.val) + bS2 S * (w.val + S * u.val))) + bS5 S * r.val) = _
    unfold pack5 pack4 pack2; ring
  | andQRight r u w v x y =>
    change bOffAndQRight S R +
      ((y.val + S * ((x.val + S * v.val) + bS2 S * (w.val + S * u.val))) + bS5 S * r.val) = _
    unfold pack5 pack4 pack2; ring
  | andAccept v => rfl
  | output => exact Nat.add_zero _

theorem balancedGateEquivFin_leafTrue (S R : ℕ) :
    (balancedGateEquivFin S R .leafTrue).val = 0 :=
  balancedGateEquivFin_val S R .leafTrue

theorem balancedGateEquivFin_andTrue (S R : ℕ) :
    (balancedGateEquivFin S R .andTrue).val = 1 :=
  balancedGateEquivFin_val S R .andTrue

theorem balancedOutputGate_val (S R : ℕ) :
    (balancedOutputGate S R).val = bOffOutput S R :=
  balancedGateEquivFin_val S R .output

/-! ### Arithmetic circuit queries (`layer`, `kind`, `orChild`) -/

/-- Layer index of gate `g < balancedGateCount S R` in `balancedCircuitFin`. -/
@[expose] def gateLayer (S R g : ℕ) : ℕ :=
  if g = 0 then 0
  else if g = 1 then 1
  else if g < bOffOrQ S R then 2 * ((g - bOffOrP) / bS2 S) + 2
  else if g < bOffAndPPlug S R then 2 * ((g - bOffOrQ S R) / bS4 S) + 2
  else if g < bOffAndQComp S R then 2 * ((g - bOffAndPPlug S R) / bS4 S) + 3
  else if g < bOffAndQLeft S R then 2 * ((g - bOffAndQComp S R) / bS6 S) + 3
  else if g < bOffAndQRight S R then 2 * ((g - bOffAndQLeft S R) / bS5 S) + 3
  else if g < bOffAndAccept S R then 2 * ((g - bOffAndQRight S R) / bS5 S) + 3
  else if g < bOffOutput S R then 2 * R + 3
  else 2 * R + 4

/-- Gate kind tag: `0` = true leaf, `1` = unary AND, `2` = binary AND, `3` = OR gate. -/
@[expose] def gateKindTag (S R g : ℕ) : ℕ :=
  if g = 0 then 0
  else if g = 1 then 1
  else if g < bOffAndPPlug S R then 3
  else if g < bOffAndAccept S R then 2
  else if g < bOffOutput S R then 1
  else 3

/-- First (or sole) child gate index of an AND gate `g` (`0` on non-AND gates). -/
@[expose] def gateChild1 (S R startSurf g : ℕ) : ℕ :=
  if g = 1 then 0
  else if bOffAndPPlug S R ≤ g ∧ g < bOffAndQComp S R then
    let d := g - bOffAndPPlug S R
    let r := d / bS4 S
    let p := d % bS4 S
    bOffOrQ S R + bS4 S * r + p
  else if bOffAndQComp S R ≤ g ∧ g < bOffAndQLeft S R then
    let d := g - bOffAndQComp S R
    let r := d / bS6 S
    let p := d % bS6 S
    let uvab := p / bS2 S
    bOffOrQ S R + bS4 S * r + uvab
  else if bOffAndQLeft S R ≤ g ∧ g < bOffAndQRight S R then
    let d := g - bOffAndQLeft S R
    let r := d / bS5 S
    let p := d % bS5 S
    let uwvx := p / S
    let uw := uwvx / bS2 S
    bOffOrP + bS2 S * r + uw
  else if bOffAndQRight S R ≤ g ∧ g < bOffAndAccept S R then
    let d := g - bOffAndQRight S R
    let r := d / bS5 S
    let p := d % bS5 S
    let uwvx := p / S
    let y := p % S
    let uw := uwvx / bS2 S
    let vx := uwvx % bS2 S
    let x := vx % S
    bOffOrQ S R + bS4 S * r + (bS2 S * uw + (S * x + y))
  else if bOffAndAccept S R ≤ g ∧ g < bOffOutput S R then
    let v := g - bOffAndAccept S R
    encOrP S R startSurf v
  else 0

/-- Second child gate index of a binary AND gate `g` (`0` on non-binary gates). -/
@[expose] def gateChild2 (S R g : ℕ) : ℕ :=
  if bOffAndPPlug S R ≤ g ∧ g < bOffAndQComp S R then
    let d := g - bOffAndPPlug S R
    let r := d / bS4 S
    let p := d % bS4 S
    let xy := p % bS2 S
    bOffOrP + bS2 S * r + xy
  else if bOffAndQComp S R ≤ g ∧ g < bOffAndQLeft S R then
    let d := g - bOffAndQComp S R
    let r := d / bS6 S
    let p := d % bS6 S
    let uvab := p / bS2 S
    let ab := uvab % bS2 S
    let xy := p % bS2 S
    bOffOrQ S R + bS4 S * r + (bS2 S * ab + xy)
  else if bOffAndQLeft S R ≤ g ∧ g < bOffAndQRight S R then
    let d := g - bOffAndQLeft S R
    let r := d / bS5 S
    let p := d % bS5 S
    let uwvx := p / S
    let y := p % S
    let uw := uwvx / bS2 S
    let vx := uwvx % bS2 S
    let w := uw % S
    let v := vx / S
    let x := vx % S
    bOffOrQ S R + bS4 S * r + (bS2 S * (S * w + v) + (S * x + y))
  else if bOffAndQRight S R ≤ g ∧ g < bOffAndAccept S R then
    let d := g - bOffAndQRight S R
    let r := d / bS5 S
    let p := d % bS5 S
    let uwvx := p / S
    let uw := uwvx / bS2 S
    let vx := uwvx % bS2 S
    let w := uw % S
    let v := vx / S
    bOffOrP + bS2 S * r + (S * w + v)
  else 0

/-- First input-bit query index needed to evaluate `orChild g c` (`0` when no query is needed). -/
@[expose] noncomputable def orChildQuery1 {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (S R n s g : ℕ) : ℕ :=
  if bOffOrP ≤ g ∧ g < bOffOrQ S R then
    let d := g - bOffOrP
    let u := (d % bS2 S) / S
    surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u
  else if bOffOrQ S R ≤ g ∧ g < bOffAndPPlug S R then
    let d := g - bOffOrQ S R
    let p := d % bS4 S
    let u := (p / bS2 S) / S
    surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u
  else 0

/-- Second input-bit query index needed to evaluate `orChild g c` (used only by `orQ 0` pushPop). -/
@[expose] noncomputable def orChildQuery2 {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (S R n s g : ℕ) : ℕ :=
  if bOffOrQ S R ≤ g ∧ g < bOffAndPPlug S R then
    let d := g - bOffOrQ S R
    let p := d % bS4 S
    let y := (p % bS2 S) % S
    surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s y
  else 0

/-- Boolean child predicate for `balancedCircuitFin` OR gates given input bits `(b1, b2)` at
`orChildQuery1` and `orChildQuery2`. -/
@[expose] noncomputable def orChildBool {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (S R n s g c : ℕ) (b1 b2 : Bool) : Bool :=
  if bOffOrP ≤ g ∧ g < bOffOrQ S R then
    let d := g - bOffOrP
    let r := d / bS2 S
    let uv := d % bS2 S
    let u := uv / S
    let v := uv % S
    if r = 0 then
      decide (c = 1) && (decide (u = v) || staySurfBool M' n s u v b1)
    else
      decide (bOffAndPPlug S R ≤ c ∧ c < bOffAndQComp S R) &&
        let dc := c - bOffAndPPlug S R
        let rc := dc / bS4 S
        let uvc := (dc % bS4 S) / bS2 S
        decide (rc + 1 = r ∧ uvc = uv)
  else if bOffOrQ S R ≤ g ∧ g < bOffAndPPlug S R then
    let d := g - bOffOrQ S R
    let r := d / bS4 S
    let p := d % bS4 S
    let uv := p / bS2 S
    let xy := p % bS2 S
    let u := uv / S
    let v := uv % S
    let x := xy / S
    let y := xy % S
    if r = 0 then
      decide (c = 1) && ((decide (u = x) && decide (v = y)) || pushPopSurfBool M' n s u x y v b1 b2)
    else if bOffAndQComp S R ≤ c ∧ c < bOffAndQLeft S R then
      let dc := c - bOffAndQComp S R
      let rc := dc / bS6 S
      let pc := dc % bS6 S
      let uvc := (pc / bS2 S) / bS2 S
      let xyc := pc % bS2 S
      decide (rc + 1 = r ∧ uvc = uv ∧ xyc = xy)
    else if bOffAndQLeft S R ≤ c ∧ c < bOffAndQRight S R then
      let dc := c - bOffAndQLeft S R
      let rc := dc / bS5 S
      let pc := dc % bS5 S
      let uwvx := pc / S
      let yc := pc % S
      let uc := (uwvx / bS2 S) / S
      let vxc := uwvx % bS2 S
      let vc := vxc / S
      let xc := vxc % S
      decide (rc + 1 = r ∧ uc = u ∧ vc = v ∧ xc = x ∧ yc = y)
    else if bOffAndQRight S R ≤ c ∧ c < bOffAndAccept S R then
      let dc := c - bOffAndQRight S R
      let rc := dc / bS5 S
      let pc := dc % bS5 S
      let uwvx := pc / S
      let yc := pc % S
      let uc := (uwvx / bS2 S) / S
      let vxc := uwvx % bS2 S
      let vc := vxc / S
      let xc := vxc % S
      decide (rc + 1 = r ∧ uc = u ∧ vc = v ∧ xc = x ∧ yc = y)
    else false
  else if g = bOffOutput S R then
    decide (bOffAndAccept S R ≤ c ∧ c < bOffOutput S R) &&
      acceptSurfBool (k := k) (StackSym := StackSym) (State' := State') n s (c - bOffAndAccept S R)
  else false

/-! ### Exact agreement with `balancedCircuitFin` -/

section Agreement

private lemma off_mono (S R : ℕ) :
    2 = bOffOrP ∧
    bOffOrP ≤ bOffOrQ S R ∧
    bOffOrQ S R ≤ bOffAndPPlug S R ∧
    bOffAndPPlug S R ≤ bOffAndQComp S R ∧
    bOffAndQComp S R ≤ bOffAndQLeft S R ∧
    bOffAndQLeft S R ≤ bOffAndQRight S R ∧
    bOffAndQRight S R ≤ bOffAndAccept S R ∧
    bOffAndAccept S R ≤ bOffOutput S R := by
  unfold bOffOrP bOffOrQ bOffAndPPlug bOffAndQComp bOffAndQLeft bOffAndQRight bOffAndAccept
    bOffOutput
  refine ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private lemma unpack2_div {S u v : ℕ} (hv : v < S) : pack2 S u v / S = u :=
  div_pack_eq hv

private lemma unpack2_mod {S u v : ℕ} (hv : v < S) : pack2 S u v % S = v :=
  mod_pack_eq hv

private lemma unpack4_div {S u v x y : ℕ} (hx : x < S) (hy : y < S) :
    pack4 S u v x y / bS2 S = pack2 S u v :=
  div_pack_eq (pack2_lt hx hy)

private lemma unpack4_mod {S u v x y : ℕ} (hx : x < S) (hy : y < S) :
    pack4 S u v x y % bS2 S = pack2 S x y :=
  mod_pack_eq (pack2_lt hx hy)

private lemma unpack5_div {S u w v x y : ℕ} (hy : y < S) :
    pack5 S u w v x y / S = pack4 S u w v x :=
  div_pack_eq hy

private lemma unpack5_mod {S u w v x y : ℕ} (hy : y < S) :
    pack5 S u w v x y % S = y :=
  mod_pack_eq hy

private lemma unpack6_div {S u v a b x y : ℕ} (hx : x < S) (hy : y < S) :
    pack6 S u v a b x y / bS2 S = pack4 S u v a b :=
  div_pack_eq (pack2_lt hx hy)

private lemma unpack6_mod {S u v a b x y : ℕ} (hx : x < S) (hy : y < S) :
    pack6 S u v a b x y % bS2 S = pack2 S x y :=
  mod_pack_eq (pack2_lt hx hy)

/-- `gateLayer S R g.val` equals the layer of `g` in `balancedCircuitFin`. -/
theorem gateLayer_eq {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (g : Fin (balancedGateCount S R)) :
    gateLayer S R g.val = (balancedCircuitFin start accept stay pushPop R).layer g := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply g]
  generalize (balancedGateEquivFin S R).symm g = bg
  simp only [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex_layer, balancedCircuit]
  rw [balancedGateEquivFin_val]
  have hm := off_mono S R
  cases bg with
  | leafTrue => simp [gateLayer, BalancedGate.layer]
  | andTrue => simp [gateLayer, BalancedGate.layer]
  | orP r u v =>
    have hp := pack2_lt u.isLt v.isLt; have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffOrP + bS2 S * r.val + pack2 S u.val v.val
    have hhi : idx < bOffOrQ S R := by unfold bOffOrQ; omega
    change gateLayer S R idx = _; unfold gateLayer; simp only [BalancedGate.layer]
    split_ifs <;> try omega
    rw [show idx - bOffOrP = bS2 S * r.val + pack2 S u.val v.val by omega, div_pack_eq hp]
  | orQ r u v x y =>
    have hp := pack4_lt u.isLt v.isLt x.isLt y.isLt; have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffOrQ S R + bS4 S * r.val + pack4 S u.val v.val x.val y.val
    have hhi : idx < bOffAndPPlug S R := by unfold bOffAndPPlug; omega
    change gateLayer S R idx = _; unfold gateLayer; simp only [BalancedGate.layer]
    split_ifs <;> first | omega | (rw [show idx - bOffOrQ S R =
      bS4 S * r.val + pack4 S u.val v.val x.val y.val by omega, div_pack_eq hp])
  | andPPlug r u v x y =>
    have hp := pack4_lt u.isLt v.isLt x.isLt y.isLt; have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffAndPPlug S R + bS4 S * r.val + pack4 S u.val v.val x.val y.val
    have hhi : idx < bOffAndQComp S R := by unfold bOffAndQComp; omega
    change gateLayer S R idx = _; unfold gateLayer; simp only [BalancedGate.layer]
    split_ifs <;> first | omega | (rw [show idx - bOffAndPPlug S R =
      bS4 S * r.val + pack4 S u.val v.val x.val y.val by omega, div_pack_eq hp])
  | andQComp r u v a b x y =>
    have hp := pack6_lt u.isLt v.isLt a.isLt b.isLt x.isLt y.isLt
    have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffAndQComp S R + bS6 S * r.val + pack6 S u.val v.val a.val b.val x.val y.val
    have hhi : idx < bOffAndQLeft S R := by unfold bOffAndQLeft; omega
    change gateLayer S R idx = _; unfold gateLayer; simp only [BalancedGate.layer]
    split_ifs <;> first | omega | (rw [show idx - bOffAndQComp S R =
      bS6 S * r.val + pack6 S u.val v.val a.val b.val x.val y.val by omega, div_pack_eq hp])
  | andQLeft r u w v x y =>
    have hp := pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt; have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffAndQLeft S R + bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val
    have hhi : idx < bOffAndQRight S R := by unfold bOffAndQRight; omega
    change gateLayer S R idx = _; unfold gateLayer; simp only [BalancedGate.layer]
    split_ifs <;> first | omega | (rw [show idx - bOffAndQLeft S R =
      bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val by omega, div_pack_eq hp])
  | andQRight r u w v x y =>
    have hp := pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt; have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffAndQRight S R + bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val
    have hhi : idx < bOffAndAccept S R := by unfold bOffAndAccept; omega
    change gateLayer S R idx = _; unfold gateLayer; simp only [BalancedGate.layer]
    split_ifs <;> first | omega | (rw [show idx - bOffAndQRight S R =
      bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val by omega, div_pack_eq hp])
  | andAccept v =>
    have hv := v.isLt; set idx := bOffAndAccept S R + v.val
    have hhi : idx < bOffOutput S R := by unfold bOffOutput; omega
    change gateLayer S R idx = _; unfold gateLayer; simp only [BalancedGate.layer]
    split_ifs <;> first | rfl | omega
  | output =>
    unfold gateLayer; simp only [BalancedGate.layer]; split_ifs <;> first | rfl | omega

/-- Exact agreement of `gateKindTag`, `gateChild1`, and `gateChild2` with
`balancedCircuitFin.kind`. -/
theorem gateKind_eq {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (g : Fin (balancedGateCount S R)) :
    match (balancedCircuitFin start accept stay pushPop R).kind g with
    | .leaf true => gateKindTag S R g.val = 0
    | .leaf false => False
    | .and (.unary c) =>
        gateKindTag S R g.val = 1 ∧ gateChild1 S R start.val g.val = c.val
    | .and (.binary l r) =>
        gateKindTag S R g.val = 2 ∧
        gateChild1 S R start.val g.val = l.val ∧
        gateChild2 S R g.val = r.val
    | .or => gateKindTag S R g.val = 3 := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply g]
  generalize (balancedGateEquivFin S R).symm g = bg
  have hm := off_mono S R
  have hkind : (balancedCircuitFin start accept stay pushPop R).kind (balancedGateEquivFin S R bg) =
      (BalancedGate.kind start bg).map (balancedGateEquivFin S R) := by
    simp [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit]
  have htag2 (idx : ℕ) (hlo : bOffAndPPlug S R ≤ idx) (hhi : idx < bOffAndAccept S R) :
      gateKindTag S R idx = 2 := by unfold gateKindTag; split_ifs <;> first | rfl | omega
  rw [hkind]
  cases bg with
  | leafTrue =>
    simp [BalancedGate.kind, GateKind.map, balancedGateEquivFin_val, gateKindTag]
  | andTrue =>
    simp [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val, gateKindTag,
      gateChild1]
  | orP r u v =>
    have hp := pack2_lt u.isLt v.isLt; have hlt := mul_add_lt_mul r.isLt hp
    simp only [BalancedGate.kind, GateKind.map, balancedGateEquivFin_val, gateKindTag, encOrP]
    have hhi : bOffOrP + bS2 S * r.val + pack2 S u.val v.val < bOffAndPPlug S R := by
      unfold bOffOrQ bOffOrP at *; omega
    split_ifs <;> first | rfl | omega
  | orQ r u v x y =>
    have hp := pack4_lt u.isLt v.isLt x.isLt y.isLt; have hlt := mul_add_lt_mul r.isLt hp
    simp only [BalancedGate.kind, GateKind.map, balancedGateEquivFin_val, gateKindTag, encOrQ]
    have hhi : bOffOrQ S R + bS4 S * r.val + pack4 S u.val v.val x.val y.val < bOffAndPPlug S R :=
      by unfold bOffAndPPlug; omega
    split_ifs <;> first | rfl | omega
  | andPPlug r u v x y =>
    have hp := pack4_lt u.isLt v.isLt x.isLt y.isLt; have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffAndPPlug S R + bS4 S * r.val + pack4 S u.val v.val x.val y.val
    have hhi : idx < bOffAndQComp S R := by unfold bOffAndQComp; omega
    have hsub : idx - bOffAndPPlug S R = bS4 S * r.val + pack4 S u.val v.val x.val y.val := by omega
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_castSucc]
    refine ⟨htag2 idx (by omega) (by omega), ?_, ?_⟩
    · change gateChild1 S R start.val idx = _; unfold gateChild1 encOrQ
      split_ifs <;> try omega
      dsimp only; rw [hsub, div_pack_eq hp, mod_pack_eq hp]
    · change gateChild2 S R idx = _; unfold gateChild2 encOrP
      split_ifs <;> try omega
      dsimp only; rw [hsub, div_pack_eq hp, mod_pack_eq hp, unpack4_mod x.isLt y.isLt]
  | andQComp r u v a b x y =>
    have hp := pack6_lt u.isLt v.isLt a.isLt b.isLt x.isLt y.isLt
    have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffAndQComp S R + bS6 S * r.val + pack6 S u.val v.val a.val b.val x.val y.val
    have hhi : idx < bOffAndQLeft S R := by unfold bOffAndQLeft; omega
    have hsub : idx - bOffAndQComp S R =
        bS6 S * r.val + pack6 S u.val v.val a.val b.val x.val y.val := by omega
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_castSucc]
    refine ⟨htag2 idx (by omega) (by omega), ?_, ?_⟩
    · change gateChild1 S R start.val idx = _; unfold gateChild1 encOrQ
      split_ifs <;> try omega
      dsimp only; rw [hsub, div_pack_eq hp, mod_pack_eq hp, unpack6_div x.isLt y.isLt]
    · change gateChild2 S R idx = _; unfold gateChild2 encOrQ
      split_ifs <;> try omega
      dsimp only
      rw [hsub, div_pack_eq hp, mod_pack_eq hp, unpack6_div x.isLt y.isLt,
        unpack6_mod x.isLt y.isLt, unpack4_mod a.isLt b.isLt]
      unfold pack4 pack2; ring
  | andQLeft r u w v x y =>
    have hp := pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt; have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffAndQLeft S R + bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val
    have hhi : idx < bOffAndQRight S R := by unfold bOffAndQRight; omega
    have hsub : idx - bOffAndQLeft S R =
        bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val := by omega
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_castSucc]
    refine ⟨htag2 idx (by omega) (by omega), ?_, ?_⟩
    · change gateChild1 S R start.val idx = _; unfold gateChild1 encOrP
      split_ifs <;> try omega
      dsimp only
      rw [hsub, div_pack_eq hp, mod_pack_eq hp, unpack5_div y.isLt, unpack4_div v.isLt x.isLt]
    · change gateChild2 S R idx = _; unfold gateChild2 encOrQ
      split_ifs <;> try omega
      dsimp only
      rw [hsub, div_pack_eq hp, mod_pack_eq hp, unpack5_div y.isLt, unpack5_mod y.isLt,
        unpack4_div v.isLt x.isLt, unpack4_mod v.isLt x.isLt, unpack2_mod w.isLt,
        unpack2_div x.isLt, unpack2_mod x.isLt]
      unfold pack4 pack2; ring
  | andQRight r u w v x y =>
    have hp := pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt; have hlt := mul_add_lt_mul r.isLt hp
    set idx := bOffAndQRight S R + bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val
    have hhi : idx < bOffAndAccept S R := by unfold bOffAndAccept; omega
    have hsub : idx - bOffAndQRight S R =
        bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val := by omega
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_castSucc]
    refine ⟨htag2 idx (by omega) (by omega), ?_, ?_⟩
    · change gateChild1 S R start.val idx = _; unfold gateChild1 encOrQ
      split_ifs <;> try omega
      dsimp only
      rw [hsub, div_pack_eq hp, mod_pack_eq hp, unpack5_div y.isLt, unpack5_mod y.isLt,
        unpack4_div v.isLt x.isLt, unpack4_mod v.isLt x.isLt, unpack2_mod x.isLt]
      unfold pack4 pack2; ring
    · change gateChild2 S R idx = _; unfold gateChild2 encOrP
      split_ifs <;> try omega
      dsimp only
      rw [hsub, div_pack_eq hp, mod_pack_eq hp, unpack5_div y.isLt, unpack4_div v.isLt x.isLt,
        unpack4_mod v.isLt x.isLt, unpack2_mod w.isLt, unpack2_div x.isLt]
      unfold pack2; ring
  | andAccept v =>
    have hv := v.isLt; set idx := bOffAndAccept S R + v.val
    have hhi : idx < bOffOutput S R := by unfold bOffOutput; omega
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_last]
    refine ⟨by change gateKindTag S R idx = 1; unfold gateKindTag
               split_ifs <;> first | rfl | omega, ?_⟩
    change gateChild1 S R start.val idx = _; unfold gateChild1
    split_ifs <;> try omega
    dsimp only; exact congrArg (encOrP S R start.val) (Nat.add_sub_cancel_left _ _)
  | output =>
    simp only [BalancedGate.kind, GateKind.map, balancedGateEquivFin_val, gateKindTag]
    split_ifs <;> first | rfl | omega

theorem balancedGateEquivFin_bounds (S R : ℕ) (g : BalancedGate (Fin S) R) :
    match g with
    | .leafTrue => (balancedGateEquivFin S R g).val = 0
    | .andTrue => (balancedGateEquivFin S R g).val = 1
    | .orP _ _ _ =>
        bOffOrP ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffOrQ S R
    | .orQ _ _ _ _ _ =>
        bOffOrQ S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndPPlug S R
    | .andPPlug _ _ _ _ _ =>
        bOffAndPPlug S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndQComp S R
    | .andQComp _ _ _ _ _ _ _ =>
        bOffAndQComp S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndQLeft S R
    | .andQLeft _ _ _ _ _ _ =>
        bOffAndQLeft S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndQRight S R
    | .andQRight _ _ _ _ _ _ =>
        bOffAndQRight S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndAccept S R
    | .andAccept _ =>
        bOffAndAccept S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffOutput S R
    | .output => (balancedGateEquivFin S R g).val = bOffOutput S R := by
  cases g with
  | leafTrue => exact balancedGateEquivFin_val S R .leafTrue
  | andTrue => exact balancedGateEquivFin_val S R .andTrue
  | orP r u v =>
    have h := mul_add_lt_mul r.isLt (pack2_lt u.isLt v.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold encOrP bOffOrQ bOffOrP; omega
  | orQ r u v x y =>
    have h := mul_add_lt_mul r.isLt (pack4_lt u.isLt v.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold encOrQ bOffAndPPlug; omega
  | andPPlug r u v x y =>
    have h := mul_add_lt_mul r.isLt (pack4_lt u.isLt v.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffAndQComp; omega
  | andQComp r u v a b x y =>
    have h := mul_add_lt_mul r.isLt (pack6_lt u.isLt v.isLt a.isLt b.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffAndQLeft; omega
  | andQLeft r u w v x y =>
    have h := mul_add_lt_mul r.isLt (pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffAndQRight; omega
  | andQRight r u w v x y =>
    have h := mul_add_lt_mul r.isLt (pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffAndAccept; omega
  | andAccept v =>
    have h := v.isLt
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffOutput; omega
  | output => exact balancedGateEquivFin_val S R .output

/-- Exact agreement of `orChildBool` (fed with bits queried at `orChildQuery1` and `orChildQuery2`)
with `orChild` of the `AuxPDA` balanced circuit `balancedCircuitFin`. -/
theorem orChildBool_eq {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (w : List Bool) (s R : ℕ)
    (g c : Fin (balancedGateCount
      (surfBound k (Fintype.card State') (Fintype.card StackSym) w.length s) R)) :
    let S := surfBound k (Fintype.card State') (Fintype.card StackSym) w.length s
    let C := balancedCircuitFin
      (⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ : Fin S)
      (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := State')
        w.length s v.val = true)
      (fun a b => staySurfBool M' w.length s a.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          w.length s a.val) false) = true)
      (fun a a' b' b => pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          w.length s a.val) false)
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          w.length s b'.val) false) = true)
      R
    let b1 := w.getD (orChildQuery1 (k := k) (StackSym := StackSym) (State' := State')
      S R w.length s g.val) false
    let b2 := w.getD (orChildQuery2 (k := k) (StackSym := StackSym) (State' := State')
      S R w.length s g.val) false
    orChildBool M' S R w.length s g.val c.val b1 b2 = true ↔ C.orChild g c := by
  intro S C b1 b2
  dsimp only [b1, b2]
  rw [← (balancedGateEquivFin S R).apply_symm_apply g,
    ← (balancedGateEquivFin S R).apply_symm_apply c]
  generalize (balancedGateEquivFin S R).symm g = bg
  generalize (balancedGateEquivFin S R).symm c = bc
  have hm := off_mono S R
  have horEq : C.orChild (balancedGateEquivFin S R bg) (balancedGateEquivFin S R bc) ↔
      BalancedGate.orChild
        (fun v : Fin S => acceptSurfBool (k := k) (StackSym := StackSym) (State' := State')
          w.length s v.val = true)
        (fun a b : Fin S => staySurfBool M' w.length s a.val b.val
          (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
            w.length s a.val) false) = true)
        (fun a a' b' b : Fin S => pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
          (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
            w.length s a.val) false)
          (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
            w.length s b'.val) false) = true)
        bg bc := by
    simp [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit]
  rw [horEq]
  have hbg := balancedGateEquivFin_bounds S R bg
  have hbc := balancedGateEquivFin_bounds S R bc
  cases bg with
  | orP r u v =>
    dsimp only at hbg
    have hp := pack2_lt u.isLt v.isLt
    have hgv := balancedGateEquivFin_val S R (.orP r u v)
    dsimp only [encOrP] at hgv
    have hsubG : (balancedGateEquivFin S R (.orP r u v)).val - bOffOrP =
        bS2 S * r.val + pack2 S u.val v.val := by rw [hgv]; omega
    have hq1 : orChildQuery1 (k := k) (StackSym := StackSym) (State' := State') S R w.length s
        (balancedGateEquivFin S R (.orP r u v)).val =
        surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') w.length s u.val := by
      unfold orChildQuery1
      simp only [hbg, and_self, ↓reduceIte]
      rw [hsubG, mod_pack_eq hp, unpack2_div v.isLt]
    unfold orChildBool
    simp only [hbg, and_self, ↓reduceIte]
    rw [hsubG, div_pack_eq hp, mod_pack_eq hp, unpack2_div v.isLt, unpack2_mod v.isLt, hq1]
    rcases r with ⟨r, hr⟩
    cases r with
    | zero =>
      simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      cases bc with
      | andTrue => dsimp only at hbc; simp [BalancedGate.orChild, hbc, Fin.ext_iff]
      | _ =>
        dsimp only at hbc
        simp only [BalancedGate.orChild, iff_false, not_and]
        intro h1; exfalso; omega
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      cases bc with
      | andPPlug r' u' v' x' y' =>
        dsimp only at hbc
        have hpc := pack4_lt u'.isLt v'.isLt x'.isLt y'.isLt
        have hcv := balancedGateEquivFin_val S R (.andPPlug r' u' v' x' y')
        dsimp only at hcv
        have hsubC : (balancedGateEquivFin S R (.andPPlug r' u' v' x' y')).val - bOffAndPPlug S R =
            bS4 S * r'.val + pack4 S u'.val v'.val x'.val y'.val := by rw [hcv]; omega
        rw [hsubC, div_pack_eq hpc, mod_pack_eq hpc, unpack4_div x'.isLt y'.isLt]
        simp only [hbc, and_self, true_and, BalancedGate.orChild, Nat.add_right_cancel_iff]
        constructor
        · rintro ⟨hr', huv⟩
          refine ⟨hr',
            Fin.ext (by
              have := congrArg (· / S) huv; rwa [unpack2_div v'.isLt, unpack2_div v.isLt] at this),
            Fin.ext (by
              have := congrArg (· % S) huv; rwa [unpack2_mod v'.isLt, unpack2_mod v.isLt] at this)⟩
        · rintro ⟨hr', rfl, rfl⟩; exact ⟨hr', rfl⟩
      | _ =>
        dsimp only at hbc
        simp only [BalancedGate.orChild, iff_false, not_and]
        intro hbad; exfalso; omega
  | orQ r u v x y =>
    dsimp only at hbg
    have hp := pack4_lt u.isLt v.isLt x.isLt y.isLt
    have hgv := balancedGateEquivFin_val S R (.orQ r u v x y)
    dsimp only [encOrQ] at hgv
    have hnotP : ¬(bOffOrP ≤ (balancedGateEquivFin S R (.orQ r u v x y)).val ∧
        (balancedGateEquivFin S R (.orQ r u v x y)).val < bOffOrQ S R) := by omega
    have hsubG : (balancedGateEquivFin S R (.orQ r u v x y)).val - bOffOrQ S R =
        bS4 S * r.val + pack4 S u.val v.val x.val y.val := by rw [hgv]; omega
    have hq1 : orChildQuery1 (k := k) (StackSym := StackSym) (State' := State') S R w.length s
        (balancedGateEquivFin S R (.orQ r u v x y)).val =
        surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') w.length s u.val := by
      unfold orChildQuery1
      simp only [hnotP, hbg, and_self, ↓reduceIte]
      rw [hsubG, mod_pack_eq hp, unpack4_div x.isLt y.isLt, unpack2_div v.isLt]
    have hq2 : orChildQuery2 (k := k) (StackSym := StackSym) (State' := State') S R w.length s
        (balancedGateEquivFin S R (.orQ r u v x y)).val =
        surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') w.length s y.val := by
      unfold orChildQuery2
      simp only [hbg, and_self, ↓reduceIte]
      rw [hsubG, mod_pack_eq hp, unpack4_mod x.isLt y.isLt, unpack2_mod y.isLt]
    unfold orChildBool
    simp only [hnotP, hbg, and_self, ↓reduceIte]
    rw [hsubG, div_pack_eq hp, mod_pack_eq hp,
      unpack4_div x.isLt y.isLt, unpack4_mod x.isLt y.isLt,
      unpack2_div v.isLt, unpack2_mod v.isLt, unpack2_div y.isLt, unpack2_mod y.isLt, hq1, hq2]
    rcases r with ⟨r, hr⟩
    cases r with
    | zero =>
      simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      cases bc with
      | andTrue => dsimp only at hbc; simp [BalancedGate.orChild, hbc, Fin.ext_iff]
      | _ =>
        dsimp only at hbc
        simp only [BalancedGate.orChild, iff_false, not_and]
        intro h1; exfalso; omega
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      cases bc with
      | andQComp r' u' v' a' b' x' y' =>
        dsimp only at hbc
        have hpc := pack6_lt u'.isLt v'.isLt a'.isLt b'.isLt x'.isLt y'.isLt
        have hcv := balancedGateEquivFin_val S R (.andQComp r' u' v' a' b' x' y')
        dsimp only at hcv
        have hsubC : (balancedGateEquivFin S R (.andQComp r' u' v' a' b' x' y')).val -
            bOffAndQComp S R =
            bS6 S * r'.val + pack6 S u'.val v'.val a'.val b'.val x'.val y'.val := by rw [hcv]; omega
        simp only [hbc, and_self, ↓reduceIte]
        rw [hsubC, div_pack_eq hpc, mod_pack_eq hpc,
          unpack6_div x'.isLt y'.isLt, unpack6_mod x'.isLt y'.isLt, unpack4_div a'.isLt b'.isLt]
        simp only [decide_eq_true_eq, BalancedGate.orChild, Nat.add_right_cancel_iff]
        constructor
        · rintro ⟨hr', huv, hxy⟩
          refine ⟨hr',
            Fin.ext (by
              have := congrArg (· / S) huv; rwa [unpack2_div v'.isLt, unpack2_div v.isLt] at this),
            Fin.ext (by
              have := congrArg (· % S) huv; rwa [unpack2_mod v'.isLt, unpack2_mod v.isLt] at this),
            Fin.ext (by
              have := congrArg (· / S) hxy; rwa [unpack2_div y'.isLt, unpack2_div y.isLt] at this),
            Fin.ext (by
              have := congrArg (· % S) hxy; rwa [unpack2_mod y'.isLt, unpack2_mod y.isLt] at this)⟩
        · rintro ⟨hr', rfl, rfl, rfl, rfl⟩; exact ⟨hr', rfl, rfl⟩
      | andQLeft r' u' w' v' x' y' | andQRight r' u' w' v' x' y' =>
        dsimp only at hbc
        have hpc := pack5_lt u'.isLt w'.isLt v'.isLt x'.isLt y'.isLt
        have hstep : ∀ (off : ℕ) (vc : ℕ),
            vc - off = bS5 S * r'.val + pack5 S u'.val w'.val v'.val x'.val y'.val →
            ((decide ((vc - off) / bS5 S + 1 = r + 1 ∧
              (((vc - off) % bS5 S / S) / bS2 S) / S = u.val ∧
              (((vc - off) % bS5 S / S) % bS2 S) / S = v.val ∧
              (((vc - off) % bS5 S / S) % bS2 S) % S = x.val ∧
              ((vc - off) % bS5 S) % S = y.val) = true) ↔
            (r'.val = r ∧ u' = u ∧ v' = v ∧ x' = x ∧ y' = y)) := fun off vc hsubC => by
          rw [hsubC, div_pack_eq hpc, mod_pack_eq hpc,
            unpack5_div y'.isLt, unpack5_mod y'.isLt, unpack4_div v'.isLt x'.isLt,
            unpack4_mod v'.isLt x'.isLt, unpack2_div w'.isLt, unpack2_div x'.isLt,
            unpack2_mod x'.isLt]
          simp only [decide_eq_true_eq, Nat.add_right_cancel_iff, Fin.ext_iff]
        first
        | (have hcv := balancedGateEquivFin_val S R (.andQLeft r' u' w' v' x' y')
           dsimp only at hcv
           set vc := (balancedGateEquivFin S R (.andQLeft r' u' w' v' x' y')).val
           simp only [show ¬(bOffAndQComp S R ≤ vc ∧ vc < bOffAndQLeft S R) by omega,
             hbc, and_self, ↓reduceIte, BalancedGate.orChild]
           exact hstep (bOffAndQLeft S R) vc (by rw [hcv]; omega))
        | (have hcv := balancedGateEquivFin_val S R (.andQRight r' u' w' v' x' y')
           dsimp only at hcv
           set vc := (balancedGateEquivFin S R (.andQRight r' u' w' v' x' y')).val
           simp only [show ¬(bOffAndQComp S R ≤ vc ∧ vc < bOffAndQLeft S R) by omega,
             show ¬(bOffAndQLeft S R ≤ vc ∧ vc < bOffAndQRight S R) by omega,
             hbc, and_self, ↓reduceIte, BalancedGate.orChild]
           exact hstep (bOffAndQRight S R) vc (by rw [hcv]; omega))
      | _ =>
        dsimp only at hbc
        set vc := (balancedGateEquivFin S R _).val
        simp only [show ¬(bOffAndQComp S R ≤ vc ∧ vc < bOffAndQLeft S R) by omega,
          show ¬(bOffAndQLeft S R ≤ vc ∧ vc < bOffAndQRight S R) by omega,
          show ¬(bOffAndQRight S R ≤ vc ∧ vc < bOffAndAccept S R) by omega,
          ↓reduceIte, BalancedGate.orChild, Bool.false_eq_true]
  | output =>
    dsimp only at hbg
    unfold orChildBool
    simp only [hbg, show ¬(bOffOrP ≤ bOffOutput S R ∧ bOffOutput S R < bOffOrQ S R) by omega,
      show ¬(bOffOrQ S R ≤ bOffOutput S R ∧ bOffOutput S R < bOffAndPPlug S R) by omega,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    cases bc with
    | andAccept v =>
      dsimp only at hbc
      have hcv := balancedGateEquivFin_val S R (.andAccept v)
      dsimp only at hcv
      simp only [hbc.1, hbc.2, and_self, true_and, BalancedGate.orChild]
      rw [hcv, Nat.add_sub_cancel_left]
    | _ =>
      dsimp only at hbc
      simp only [BalancedGate.orChild, iff_false, not_and]
      intro hbad; exfalso; omega
  | _ =>
    dsimp only at hbg
    set vg := (balancedGateEquivFin S R _).val
    unfold orChildBool
    simp only [show ¬(bOffOrP ≤ vg ∧ vg < bOffOrQ S R) by omega,
      show ¬(bOffOrQ S R ≤ vg ∧ vg < bOffAndPPlug S R) by omega,
      show vg ≠ bOffOutput S R by omega,
      ↓reduceIte, BalancedGate.orChild, Bool.false_eq_true]

/-- Layer `1` of `balancedCircuitFin` consists exclusively of gate `1` (`andTrue`). -/
theorem layer_eq_one_iff {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (u : Fin (balancedGateCount S R)) :
    (balancedCircuitFin start accept stay pushPop R).layer u = 1 ↔
      u = balancedGateEquivFin S R .andTrue := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply u]
  generalize (balancedGateEquivFin S R).symm u = bg
  simp only [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex_layer, balancedCircuit,
    Equiv.apply_eq_iff_eq]
  cases bg with
  | andTrue => simp [BalancedGate.layer]
  | _ => simp [BalancedGate.layer]

/-- Layer `2 * R + 4` of `balancedCircuitFin` consists exclusively of `balancedOutputGate S R`. -/
theorem layer_eq_top_iff {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (g : Fin (balancedGateCount S R)) :
    (balancedCircuitFin start accept stay pushPop R).layer g = 2 * R + 4 ↔
      g = balancedOutputGate S R := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply g]
  generalize (balancedGateEquivFin S R).symm g = bg
  simp only [balancedCircuitFin, balancedOutputGate, LayeredSemiUnboundedCircuit.reindex_layer,
    balancedCircuit, Equiv.apply_eq_iff_eq]
  cases bg with
  | output => simp [BalancedGate.layer]
  | leafTrue | andTrue | andAccept _ => simp [BalancedGate.layer]
  | orP r _ _ | orQ r _ _ _ _ | andPPlug r _ _ _ _ | andQComp r _ _ _ _ _ _
  | andQLeft r _ _ _ _ _ | andQRight r _ _ _ _ _ =>
    have := r.isLt
    simp only [BalancedGate.layer, reduceCtorEq, iff_false]
    omega

/-- Every gate in `balancedCircuitFin` has layer at most `2 * R + 4`. -/
theorem balancedCircuitFin_layer_le {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (g : Fin (balancedGateCount S R)) :
    (balancedCircuitFin start accept stay pushPop R).layer g ≤ 2 * R + 4 := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply g]
  generalize (balancedGateEquivFin S R).symm g = bg
  simp only [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex_layer, balancedCircuit]
  cases bg with
  | leafTrue | andTrue | andAccept _ | output => simp [BalancedGate.layer]
  | orP r _ _ | orQ r _ _ _ _ | andPPlug r _ _ _ _ | andQComp r _ _ _ _ _ _
  | andQLeft r _ _ _ _ _ | andQRight r _ _ _ _ _ =>
    have := r.isLt; simp only [BalancedGate.layer]; omega

/-- At layer `0` (`m = 0`), the exact layer summary of `balancedCircuitFin` is `⟨1, w 1⟩` whenever
leaves have weight `0`. -/
theorem balancedCircuitFin_layerSummary_zero {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (w : Fin (balancedGateCount S R) → ℕ)
    (hleaf : ∀ x b, (balancedCircuitFin start accept stay pushPop R).kind x = .leaf b → w x = 0) :
    (balancedCircuitFin start accept stay pushPop R).layerSummary w 0 =
      ⟨1, w (balancedGateEquivFin S R .andTrue)⟩ := by
  let C := balancedCircuitFin start accept stay pushPop R
  rw [C.layerSummary_zero_of_leaf_zero w (balancedCircuitFin_inNormalForm _ _ _ _ _) hleaf]
  have heval1 : C.Eval (balancedGateEquivFin S R .andTrue) := by
    rw [C.eval_andUnary (c := balancedGateEquivFin S R .leafTrue)
      (by simp [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit,
        BalancedGate.kind, GateKind.map, AndInputs.map]),
      C.eval_leaf (b := true)
      (by simp [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit,
        BalancedGate.kind, GateKind.map])]
  have hset : C.trueAndGatesAt 0 = {balancedGateEquivFin S R .andTrue} := by
    ext u
    simp only [LayeredSemiUnboundedCircuit.trueAndGatesAt, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, Nat.mul_zero, zero_add]
    exact ⟨fun h => (layer_eq_one_iff u).mp h.1,
      fun h => h ▸ ⟨(layer_eq_one_iff _).mpr rfl, heval1⟩⟩
  simp [hset]

end Agreement

/-! ### Native `ComputableInSpace` certificates -/

section InSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem budget_inRange {lo hi v : α → ℕ}
    (hlo : ComputableInSpace lo encIn encNat Bs)
    (hhi : ComputableInSpace hi encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs) :
    ComputableInSpace (fun x => decide (lo x ≤ v x ∧ v x < hi x)) encIn encBool Bs :=
  (budget_boolAnd (budget_natLe hlo hv) (budget_natLt hv hhi)).of_enc_eq fun x => by
    simp [Bool.decide_and]

private theorem bS2_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => bS2 (S x)) encIn encNat Bs := by
  unfold bS2; fun_prop

private theorem bS4_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => bS4 (S x)) encIn encNat Bs := by
  have := bS2_inSpace hS; unfold bS4; fun_prop

private theorem bS5_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => bS5 (S x)) encIn encNat Bs := by
  have := bS4_inSpace hS; unfold bS5; fun_prop

private theorem bS6_inSpace {S : α → ℕ} (hS : ComputableInSpace S encIn encNat Bs) :
    ComputableInSpace (fun x => bS6 (S x)) encIn encNat Bs := by
  have := bS2_inSpace hS; have := bS4_inSpace hS; unfold bS6; fun_prop

theorem bOffOrQ_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => bOffOrQ (S x) (R x)) encIn encNat Bs := by
  have := bS2_inSpace hS; unfold bOffOrQ; fun_prop

theorem bOffAndPPlug_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => bOffAndPPlug (S x) (R x)) encIn encNat Bs := by
  have := bOffOrQ_inSpace hS hR; have := bS4_inSpace hS; unfold bOffAndPPlug; fun_prop

theorem bOffAndQComp_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => bOffAndQComp (S x) (R x)) encIn encNat Bs := by
  have := bOffAndPPlug_inSpace hS hR; have := bS4_inSpace hS; unfold bOffAndQComp; fun_prop

theorem bOffAndQLeft_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => bOffAndQLeft (S x) (R x)) encIn encNat Bs := by
  have := bOffAndQComp_inSpace hS hR; have := bS6_inSpace hS; unfold bOffAndQLeft; fun_prop

theorem bOffAndQRight_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => bOffAndQRight (S x) (R x)) encIn encNat Bs := by
  have := bOffAndQLeft_inSpace hS hR; have := bS5_inSpace hS; unfold bOffAndQRight; fun_prop

theorem bOffAndAccept_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => bOffAndAccept (S x) (R x)) encIn encNat Bs := by
  have := bOffAndQRight_inSpace hS hR; have := bS5_inSpace hS; unfold bOffAndAccept; fun_prop

theorem bOffOutput_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => bOffOutput (S x) (R x)) encIn encNat Bs := by
  have := bOffAndAccept_inSpace hS hR; unfold bOffOutput; fun_prop

theorem balancedGateCount_inSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    ComputableInSpace (fun x => balancedGateCount (S x) (R x)) encIn encNat Bs :=
  (budget_natSucc (bOffOutput_inSpace hS hR)).of_enc_eq fun _ => rfl

/-- Bundled `ComputableInSpace` certificates for all `S`-powers and block offsets. -/
private structure BalancedOffsetsInSpace (encIn : α ↪ List Bool) (Bs : α → ℕ)
    (S R : α → ℕ) : Prop where
  hS2 : ComputableInSpace (fun x => bS2 (S x)) encIn encNat Bs
  hS4 : ComputableInSpace (fun x => bS4 (S x)) encIn encNat Bs
  hS5 : ComputableInSpace (fun x => bS5 (S x)) encIn encNat Bs
  hS6 : ComputableInSpace (fun x => bS6 (S x)) encIn encNat Bs
  hQ : ComputableInSpace (fun x => bOffOrQ (S x) (R x)) encIn encNat Bs
  hP : ComputableInSpace (fun x => bOffAndPPlug (S x) (R x)) encIn encNat Bs
  hC : ComputableInSpace (fun x => bOffAndQComp (S x) (R x)) encIn encNat Bs
  hL : ComputableInSpace (fun x => bOffAndQLeft (S x) (R x)) encIn encNat Bs
  hRi : ComputableInSpace (fun x => bOffAndQRight (S x) (R x)) encIn encNat Bs
  hA : ComputableInSpace (fun x => bOffAndAccept (S x) (R x)) encIn encNat Bs
  hO : ComputableInSpace (fun x => bOffOutput (S x) (R x)) encIn encNat Bs

private theorem mkBalancedOffsetsInSpace {S R : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs) (hR : ComputableInSpace R encIn encNat Bs) :
    BalancedOffsetsInSpace encIn Bs S R :=
  ⟨bS2_inSpace hS, bS4_inSpace hS, bS5_inSpace hS, bS6_inSpace hS, bOffOrQ_inSpace hS hR,
   bOffAndPPlug_inSpace hS hR, bOffAndQComp_inSpace hS hR, bOffAndQLeft_inSpace hS hR,
   bOffAndQRight_inSpace hS hR, bOffAndAccept_inSpace hS hR, bOffOutput_inSpace hS hR⟩

theorem gateLayer_inSpace {S R g : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs) :
    ComputableInSpace (fun x => gateLayer (S x) (R x) (g x)) encIn encNat Bs := by
  obtain ⟨hS2, hS4, hS5, hS6, hQ, hP, hC, hL, hRi, hA, hO⟩ := mkBalancedOffsetsInSpace hS hR
  have hf1 : ComputableInSpace (fun x => 2 * ((g x - 2) / bS2 (S x)) + 2) encIn encNat Bs := by
    fun_prop
  have hf2 : ComputableInSpace (fun x => 2 * ((g x - bOffOrQ (S x) (R x)) / bS4 (S x)) + 2)
      encIn encNat Bs := by fun_prop
  have hf3 : ComputableInSpace (fun x => 2 * ((g x - bOffAndPPlug (S x) (R x)) / bS4 (S x)) + 3)
      encIn encNat Bs := by fun_prop
  have hf4 : ComputableInSpace (fun x => 2 * ((g x - bOffAndQComp (S x) (R x)) / bS6 (S x)) + 3)
      encIn encNat Bs := by fun_prop
  have hf5 : ComputableInSpace (fun x => 2 * ((g x - bOffAndQLeft (S x) (R x)) / bS5 (S x)) + 3)
      encIn encNat Bs := by fun_prop
  have hf6 : ComputableInSpace (fun x => 2 * ((g x - bOffAndQRight (S x) (R x)) / bS5 (S x)) + 3)
      encIn encNat Bs := by fun_prop
  have hf7 : ComputableInSpace (fun x => 2 * R x + 3) encIn encNat Bs := by fun_prop
  have hf8 : ComputableInSpace (fun x => 2 * R x + 4) encIn encNat Bs := by fun_prop
  refine (budget_ite (budget_natEq hg (budget_const 0)) (budget_const 0)
    (budget_ite (budget_natEq hg (budget_const 1)) (budget_const 1)
    (budget_ite (budget_natLt hg hQ) hf1
    (budget_ite (budget_natLt hg hP) hf2
    (budget_ite (budget_natLt hg hC) hf3
    (budget_ite (budget_natLt hg hL) hf4
    (budget_ite (budget_natLt hg hRi) hf5
    (budget_ite (budget_natLt hg hA) hf6
    (budget_ite (budget_natLt hg hO) hf7 hf8))))))))).of_enc_eq fun x => ?_
  unfold gateLayer bOffOrP
  simp only [decide_eq_true_eq]

theorem gateKindTag_inSpace {S R g : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs) :
    ComputableInSpace (fun x => gateKindTag (S x) (R x) (g x)) encIn encNat Bs := by
  have o := mkBalancedOffsetsInSpace hS hR
  refine (budget_ite (budget_natEq hg (budget_const 0)) (budget_const (encB := encNat) 0)
    (budget_ite (budget_natEq hg (budget_const 1)) (budget_const (encB := encNat) 1)
    (budget_ite (budget_natLt hg o.hP) (budget_const (encB := encNat) 3)
    (budget_ite (budget_natLt hg o.hA) (budget_const (encB := encNat) 2)
    (budget_ite (budget_natLt hg o.hO) (budget_const (encB := encNat) 1)
      (budget_const (encB := encNat) 3)))))).of_enc_eq fun x => ?_
  unfold gateKindTag
  simp only [decide_eq_true_eq]

theorem gateChild1_inSpace {S R st g : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs)
    (hst : ComputableInSpace st encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs) :
    ComputableInSpace (fun x => gateChild1 (S x) (R x) (st x) (g x)) encIn encNat Bs := by
  obtain ⟨hS2, hS4, hS5, hS6, hQ, hP, hC, hL, hRi, hA, hO⟩ := mkBalancedOffsetsInSpace hS hR
  have hb1 : ComputableInSpace (fun x =>
      let d := g x - bOffAndPPlug (S x) (R x)
      bOffOrQ (S x) (R x) + bS4 (S x) * (d / bS4 (S x)) + d % bS4 (S x)) encIn encNat Bs := by
    dsimp only; fun_prop
  have hb2 : ComputableInSpace (fun x =>
      let d := g x - bOffAndQComp (S x) (R x)
      bOffOrQ (S x) (R x) + bS4 (S x) * (d / bS6 (S x)) + (d % bS6 (S x)) / bS2 (S x))
      encIn encNat Bs := by dsimp only; fun_prop
  have hb3 : ComputableInSpace (fun x =>
      let d := g x - bOffAndQLeft (S x) (R x)
      2 + bS2 (S x) * (d / bS5 (S x)) + ((d % bS5 (S x)) / S x) / bS2 (S x))
      encIn encNat Bs := by dsimp only; fun_prop
  have hb4 : ComputableInSpace (fun x =>
      let d := g x - bOffAndQRight (S x) (R x)
      let p := d % bS5 (S x)
      let uwvx := p / S x
      bOffOrQ (S x) (R x) + bS4 (S x) * (d / bS5 (S x)) +
        (bS2 (S x) * (uwvx / bS2 (S x)) + (S x * ((uwvx % bS2 (S x)) % S x) + p % S x)))
      encIn encNat Bs := by dsimp only; fun_prop
  have hb5 : ComputableInSpace (fun x =>
      2 + bS2 (S x) * R x + (S x * st x + (g x - bOffAndAccept (S x) (R x))))
      encIn encNat Bs := by fun_prop
  refine (budget_ite (budget_natEq hg (budget_const 1)) (budget_const 0)
    (budget_ite (budget_inRange hP hC hg) hb1
    (budget_ite (budget_inRange hC hL hg) hb2
    (budget_ite (budget_inRange hL hRi hg) hb3
    (budget_ite (budget_inRange hRi hA hg) hb4
    (budget_ite (budget_inRange hA hO hg) hb5 (budget_const 0))))))).of_enc_eq fun x => ?_
  unfold gateChild1 encOrP bOffOrP pack2
  simp only [decide_eq_true_eq]

theorem gateChild2_inSpace {S R g : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs) :
    ComputableInSpace (fun x => gateChild2 (S x) (R x) (g x)) encIn encNat Bs := by
  obtain ⟨hS2, hS4, hS5, hS6, hQ, hP, hC, hL, hRi, hA, _⟩ := mkBalancedOffsetsInSpace hS hR
  have hb1 : ComputableInSpace (fun x =>
      let d := g x - bOffAndPPlug (S x) (R x)
      2 + bS2 (S x) * (d / bS4 (S x)) + (d % bS4 (S x)) % bS2 (S x)) encIn encNat Bs := by
    dsimp only; fun_prop
  have hb2 : ComputableInSpace (fun x =>
      let d := g x - bOffAndQComp (S x) (R x)
      let p := d % bS6 (S x)
      bOffOrQ (S x) (R x) + bS4 (S x) * (d / bS6 (S x)) +
        (bS2 (S x) * ((p / bS2 (S x)) % bS2 (S x)) + p % bS2 (S x))) encIn encNat Bs := by
    dsimp only; fun_prop
  have hb3 : ComputableInSpace (fun x =>
      let d := g x - bOffAndQLeft (S x) (R x)
      let p := d % bS5 (S x)
      let uwvx := p / S x
      let uw := uwvx / bS2 (S x)
      let vx := uwvx % bS2 (S x)
      bOffOrQ (S x) (R x) + bS4 (S x) * (d / bS5 (S x)) +
        (bS2 (S x) * (S x * (uw % S x) + vx / S x) + (S x * (vx % S x) + p % S x)))
      encIn encNat Bs := by dsimp only; fun_prop
  have hb4 : ComputableInSpace (fun x =>
      let d := g x - bOffAndQRight (S x) (R x)
      let uwvx := (d % bS5 (S x)) / S x
      2 + bS2 (S x) * (d / bS5 (S x)) +
        (S x * ((uwvx / bS2 (S x)) % S x) + (uwvx % bS2 (S x)) / S x)) encIn encNat Bs := by
    dsimp only; fun_prop
  refine (budget_ite (budget_inRange hP hC hg) hb1
    (budget_ite (budget_inRange hC hL hg) hb2
    (budget_ite (budget_inRange hL hRi hg) hb3
    (budget_ite (budget_inRange hRi hA hg) hb4 (budget_const 0))))).of_enc_eq fun x => ?_
  unfold gateChild2 bOffOrP
  simp only [decide_eq_true_eq]

theorem orChildQuery1_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (cSpace : ℕ) {S R n g : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs)
    (hn : ComputableInSpace n encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs) :
    ComputableInSpace (fun x =>
      orChildQuery1 (k := k) (StackSym := StackSym) (State' := State')
        (S x) (R x) (n x) (cSpace * (Nat.log2 (n x) + 1)) (g x)) encIn encNat Bs := by
  obtain ⟨hS2, hS4, _, _, hQ, hP, _, _, _, _, _⟩ := mkBalancedOffsetsInSpace hS hR
  have hu1 : ComputableInSpace (fun x => ((g x - 2) % bS2 (S x)) / S x) encIn encNat Bs := by
    fun_prop
  have hu2 : ComputableInSpace (fun x =>
      (((g x - bOffOrQ (S x) (R x)) % bS4 (S x)) / bS2 (S x)) / S x) encIn encNat Bs := by
    fun_prop
  refine (budget_ite (budget_inRange (budget_const 2) hQ hg)
    (surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := State') cSpace hn hu1)
    (budget_ite (budget_inRange hQ hP hg)
      (surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := State') cSpace hn hu2)
      (budget_const 0))).of_enc_eq fun x => ?_
  unfold orChildQuery1 bOffOrP
  simp only [decide_eq_true_eq]

theorem orChildQuery2_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (cSpace : ℕ) {S R n g : α → ℕ}
    (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs)
    (hn : ComputableInSpace n encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs) :
    ComputableInSpace (fun x =>
      orChildQuery2 (k := k) (StackSym := StackSym) (State' := State')
        (S x) (R x) (n x) (cSpace * (Nat.log2 (n x) + 1)) (g x)) encIn encNat Bs := by
  obtain ⟨hS2, hS4, _, _, hQ, hP, _, _, _, _, _⟩ := mkBalancedOffsetsInSpace hS hR
  have hy : ComputableInSpace (fun x =>
      (((g x - bOffOrQ (S x) (R x)) % bS4 (S x)) % bS2 (S x)) % S x) encIn encNat Bs := by
    fun_prop
  refine (budget_ite (budget_inRange hQ hP hg)
    (surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := State') cSpace hn hy)
    (budget_const 0)).of_enc_eq fun x => ?_
  unfold orChildQuery2
  simp only [decide_eq_true_eq]

private theorem staySurfBool_dyn_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (cSpace : ℕ) {n u v : α → ℕ} {b1 : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs)
    (hb1 : ComputableInSpace b1 encIn encBool Bs) :
    ComputableInSpace (fun x =>
      staySurfBool M' (n x) (cSpace * (Nat.log2 (n x) + 1)) (u x) (v x) (b1 x))
      encIn encBool Bs :=
  (budget_ite hb1
    (staySurfBool_inSpace M' cSpace true hn hu hv)
    (staySurfBool_inSpace M' cSpace false hn hu hv)).of_enc_eq fun x => by
      cases b1 x <;> rfl

private theorem pushPopSurfBool_dyn_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (cSpace : ℕ) {n u x' y v : α → ℕ} {b1 b2 : α → Bool}
    (hn : ComputableInSpace n encIn encNat Bs)
    (hu : ComputableInSpace u encIn encNat Bs)
    (hx : ComputableInSpace x' encIn encNat Bs)
    (hy : ComputableInSpace y encIn encNat Bs)
    (hv : ComputableInSpace v encIn encNat Bs)
    (hb1 : ComputableInSpace b1 encIn encBool Bs)
    (hb2 : ComputableInSpace b2 encIn encBool Bs) :
    ComputableInSpace (fun a =>
      pushPopSurfBool M' (n a) (cSpace * (Nat.log2 (n a) + 1))
        (u a) (x' a) (y a) (v a) (b1 a) (b2 a))
      encIn encBool Bs :=
  (budget_ite hb1
    (budget_ite hb2
      (pushPopSurfBool_inSpace M' cSpace true true hn hu hx hy hv)
      (pushPopSurfBool_inSpace M' cSpace true false hn hu hx hy hv))
    (budget_ite hb2
      (pushPopSurfBool_inSpace M' cSpace false true hn hu hx hy hv)
      (pushPopSurfBool_inSpace M' cSpace false false hn hu hx hy hv))).of_enc_eq fun a => by
        cases b1 a <;> cases b2 a <;> rfl

theorem orChildBool_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (cSpace : ℕ) {S R n g c : α → ℕ} {b1 b2 : α → Bool}
    (hS : ComputableInSpace S encIn encNat Bs)
    (hR : ComputableInSpace R encIn encNat Bs)
    (hn : ComputableInSpace n encIn encNat Bs)
    (hg : ComputableInSpace g encIn encNat Bs)
    (hc : ComputableInSpace c encIn encNat Bs)
    (hb1 : ComputableInSpace b1 encIn encBool Bs)
    (hb2 : ComputableInSpace b2 encIn encBool Bs) :
    ComputableInSpace (fun x =>
      orChildBool M' (S x) (R x) (n x) (cSpace * (Nat.log2 (n x) + 1))
        (g x) (c x) (b1 x) (b2 x))
      encIn encBool Bs := by
  obtain ⟨hS2, hS4, hS5, hS6, hQ, hP, hC, hL, hRi, hA, hO⟩ := mkBalancedOffsetsInSpace hS hR
  -- Branch 1: `g` in `orP`
  have hOrP : ComputableInSpace (fun a =>
      let d := g a - 2
      let r := d / bS2 (S a)
      let uv := d % bS2 (S a)
      let u := uv / S a
      let v := uv % S a
      if r = 0 then
        decide (c a = 1) && (decide (u = v) ||
          staySurfBool M' (n a) (cSpace * (Nat.log2 (n a) + 1)) u v (b1 a))
      else
        decide (bOffAndPPlug (S a) (R a) ≤ c a ∧ c a < bOffAndQComp (S a) (R a)) &&
          let dc := c a - bOffAndPPlug (S a) (R a)
          decide (dc / bS4 (S a) + 1 = r ∧ (dc % bS4 (S a)) / bS2 (S a) = uv))
      encIn encBool Bs := by
    have hr : ComputableInSpace (fun a => (g a - 2) / bS2 (S a)) encIn encNat Bs := by fun_prop
    have huv : ComputableInSpace (fun a => (g a - 2) % bS2 (S a)) encIn encNat Bs := by fun_prop
    have hu : ComputableInSpace (fun a => ((g a - 2) % bS2 (S a)) / S a) encIn encNat Bs := by
      fun_prop
    have hv : ComputableInSpace (fun a => ((g a - 2) % bS2 (S a)) % S a) encIn encNat Bs := by
      fun_prop
    have h0 := budget_boolAnd (budget_natEq hc (budget_const 1))
      (budget_boolOr (budget_natEq hu hv) (staySurfBool_dyn_inSpace M' cSpace hn hu hv hb1))
    have hrc : ComputableInSpace (fun a => (c a - bOffAndPPlug (S a) (R a)) / bS4 (S a) + 1)
        encIn encNat Bs := by fun_prop
    have huvc : ComputableInSpace (fun a =>
        ((c a - bOffAndPPlug (S a) (R a)) % bS4 (S a)) / bS2 (S a)) encIn encNat Bs := by fun_prop
    have h1 := budget_boolAnd (budget_inRange hP hC hc)
      (budget_boolAnd (budget_natEq hrc hr) (budget_natEq huvc huv))
    exact (budget_ite (budget_natEq hr (budget_const 0)) h0 h1).of_enc_eq fun a => by
      congr 1; simp only [decide_eq_true_eq, Bool.decide_and]
  -- Branch 2: `g` in `orQ`
  have hOrQ : ComputableInSpace (fun a =>
      let d := g a - bOffOrQ (S a) (R a)
      let r := d / bS4 (S a)
      let p := d % bS4 (S a)
      let uv := p / bS2 (S a)
      let xy := p % bS2 (S a)
      let u := uv / S a
      let v := uv % S a
      let x := xy / S a
      let y := xy % S a
      if r = 0 then
        decide (c a = 1) && ((decide (u = x) && decide (v = y)) ||
          pushPopSurfBool M' (n a) (cSpace * (Nat.log2 (n a) + 1)) u x y v (b1 a) (b2 a))
      else if bOffAndQComp (S a) (R a) ≤ c a ∧ c a < bOffAndQLeft (S a) (R a) then
        let dc := c a - bOffAndQComp (S a) (R a)
        let pc := dc % bS6 (S a)
        decide (dc / bS6 (S a) + 1 = r ∧ (pc / bS2 (S a)) / bS2 (S a) = uv ∧ pc % bS2 (S a) = xy)
      else if bOffAndQLeft (S a) (R a) ≤ c a ∧ c a < bOffAndQRight (S a) (R a) then
        let dc := c a - bOffAndQLeft (S a) (R a)
        let pc := dc % bS5 (S a)
        let uwvx := pc / S a
        let vxc := uwvx % bS2 (S a)
        decide (dc / bS5 (S a) + 1 = r ∧ (uwvx / bS2 (S a)) / S a = u ∧ vxc / S a = v ∧
          vxc % S a = x ∧ pc % S a = y)
      else if bOffAndQRight (S a) (R a) ≤ c a ∧ c a < bOffAndAccept (S a) (R a) then
        let dc := c a - bOffAndQRight (S a) (R a)
        let pc := dc % bS5 (S a)
        let uwvx := pc / S a
        let vxc := uwvx % bS2 (S a)
        decide (dc / bS5 (S a) + 1 = r ∧ (uwvx / bS2 (S a)) / S a = u ∧ vxc / S a = v ∧
          vxc % S a = x ∧ pc % S a = y)
      else false) encIn encBool Bs := by
    have hr : ComputableInSpace (fun a => (g a - bOffOrQ (S a) (R a)) / bS4 (S a))
        encIn encNat Bs := by fun_prop
    have huv : ComputableInSpace (fun a =>
        ((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) / bS2 (S a)) encIn encNat Bs := by fun_prop
    have hxy : ComputableInSpace (fun a =>
        ((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) % bS2 (S a)) encIn encNat Bs := by fun_prop
    have hu : ComputableInSpace (fun a =>
        (((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) / bS2 (S a)) / S a) encIn encNat Bs := by
      fun_prop
    have hv : ComputableInSpace (fun a =>
        (((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) / bS2 (S a)) % S a) encIn encNat Bs := by
      fun_prop
    have hx : ComputableInSpace (fun a =>
        (((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) % bS2 (S a)) / S a) encIn encNat Bs := by
      fun_prop
    have hy : ComputableInSpace (fun a =>
        (((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) % bS2 (S a)) % S a) encIn encNat Bs := by
      fun_prop
    have h0 := budget_boolAnd (budget_natEq hc (budget_const 1))
      (budget_boolOr (budget_boolAnd (budget_natEq hu hx) (budget_natEq hv hy))
        (pushPopSurfBool_dyn_inSpace M' cSpace hn hu hx hy hv hb1 hb2))
    have hComp : ComputableInSpace (fun a =>
        let dc := c a - bOffAndQComp (S a) (R a)
        let pc := dc % bS6 (S a)
        decide (dc / bS6 (S a) + 1 = (g a - bOffOrQ (S a) (R a)) / bS4 (S a)) &&
          (decide ((pc / bS2 (S a)) / bS2 (S a) =
            ((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) / bS2 (S a)) &&
          decide (pc % bS2 (S a) = ((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) % bS2 (S a))))
        encIn encBool Bs := by
      have h1 : ComputableInSpace (fun a => (c a - bOffAndQComp (S a) (R a)) / bS6 (S a) + 1)
          encIn encNat Bs := by fun_prop
      have h2 : ComputableInSpace (fun a =>
          (((c a - bOffAndQComp (S a) (R a)) % bS6 (S a)) / bS2 (S a)) / bS2 (S a))
          encIn encNat Bs := by fun_prop
      have h3 : ComputableInSpace (fun a =>
          ((c a - bOffAndQComp (S a) (R a)) % bS6 (S a)) % bS2 (S a)) encIn encNat Bs := by
        fun_prop
      exact budget_boolAnd (budget_natEq h1 hr)
        (budget_boolAnd (budget_natEq h2 huv) (budget_natEq h3 hxy))
    have hLeftRight (off : α → ℕ) (hoff : ComputableInSpace off encIn encNat Bs) :
        ComputableInSpace (fun a =>
          let dc := c a - off a
          let pc := dc % bS5 (S a)
          let uwvx := pc / S a
          let vxc := uwvx % bS2 (S a)
          decide (dc / bS5 (S a) + 1 = (g a - bOffOrQ (S a) (R a)) / bS4 (S a)) &&
            (decide ((uwvx / bS2 (S a)) / S a =
              (((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) / bS2 (S a)) / S a) &&
            (decide (vxc / S a =
              (((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) / bS2 (S a)) % S a) &&
            (decide (vxc % S a =
              (((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) % bS2 (S a)) / S a) &&
            decide (pc % S a =
              (((g a - bOffOrQ (S a) (R a)) % bS4 (S a)) % bS2 (S a)) % S a)))))
          encIn encBool Bs := by
      have h1 : ComputableInSpace (fun a => (c a - off a) / bS5 (S a) + 1)
          encIn encNat Bs := by fun_prop
      have h2 : ComputableInSpace (fun a =>
          ((((c a - off a) % bS5 (S a)) / S a) / bS2 (S a)) / S a) encIn encNat Bs := by fun_prop
      have h3 : ComputableInSpace (fun a =>
          ((((c a - off a) % bS5 (S a)) / S a) % bS2 (S a)) / S a) encIn encNat Bs := by fun_prop
      have h4 : ComputableInSpace (fun a =>
          ((((c a - off a) % bS5 (S a)) / S a) % bS2 (S a)) % S a) encIn encNat Bs := by fun_prop
      have h5 : ComputableInSpace (fun a => ((c a - off a) % bS5 (S a)) % S a)
          encIn encNat Bs := by fun_prop
      exact budget_boolAnd (budget_natEq h1 hr)
        (budget_boolAnd (budget_natEq h2 hu)
          (budget_boolAnd (budget_natEq h3 hv)
            (budget_boolAnd (budget_natEq h4 hx) (budget_natEq h5 hy))))
    refine (budget_ite (budget_natEq hr (budget_const 0)) h0
      (budget_ite (budget_inRange hC hL hc) hComp
      (budget_ite (budget_inRange hL hRi hc) (hLeftRight _ hL)
      (budget_ite (budget_inRange hRi hA hc) (hLeftRight _ hRi)
        (budget_const false))))).of_enc_eq fun a => ?_
    congr 1
    simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.decide_and]
  -- Branch 3: `g = bOffOutput`
  have hOut : ComputableInSpace (fun a =>
      decide (bOffAndAccept (S a) (R a) ≤ c a ∧ c a < bOffOutput (S a) (R a)) &&
        acceptSurfBool (k := k) (StackSym := StackSym) (State' := State')
          (n a) (cSpace * (Nat.log2 (n a) + 1)) (c a - bOffAndAccept (S a) (R a)))
      encIn encBool Bs :=
    budget_boolAnd (budget_inRange hA hO hc)
      (acceptSurfBool_inSpace (k := k) (StackSym := StackSym) (State' := State')
        cSpace hn (budget_natSub hc hA))
  refine (budget_ite (budget_inRange (budget_const 2) hQ hg) hOrP
    (budget_ite (budget_inRange hQ hP hg) hOrQ
    (budget_ite (budget_natEq hg hO) hOut (budget_const false)))).of_enc_eq fun a => ?_
  unfold orChildBool bOffOrP
  simp only [decide_eq_true_eq]

end InSpace

end Cslib.Complexity.LogCFL.BalancedEncoding
