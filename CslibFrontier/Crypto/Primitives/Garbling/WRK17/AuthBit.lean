/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF

/-!
# WRK '17 Authenticated Bits and IT-MAC Algebra

Information-theoretic message authentication codes (IT-MACs) over a characteristic-`2` ring `F`
for two-party authenticated garbling ([WangRanellucciKatz2017]; [NielsenNordholtOrlandiBurra2012])
together with the Free-XOR wire-label encoding ([KolesnikovSchneider2008]).

Each authenticated bit `[r]` (`AuthBit F`) secret-shares a Boolean `r = rA ⊕ rB` between Garbler
`A` and Evaluator `B` using global MAC keys `(ΔA, ΔB)` satisfying:

* `macA = keyB + (if rA then ΔB else 0)` (authenticating `A`'s share `rA` to `B`), and
* `macB = keyA + (if rB then ΔA else 0)` (authenticating `B`'s share `rB` to `A`).

Linear operations (`AuthBit.zero`, `AuthBit.xor`, `AuthBit.scale`, `AuthBit.xorConst`) preserve
validity without interaction. Re-keying Evaluator `B`'s global key via `AuthBit.rekeyB` adjusts
`keyB` while holding `A`'s entire view `(rA, macA, keyA)` and `B`'s `(rB, macB)` fixed, modeling a
uniform `ΔB` hidden from a malicious garbler. Any forged opening `rA' ≠ rA` pins `ΔB` uniquely to
`macA' + macA` (`open_forge_iff`), yielding exact forgery probability `1 / |F|`
(`open_forge_prob_eq`).

## Main definitions

* `Cslib.Crypto.Garbling.WRK17.label`: Free-XOR wire label `L0 + (if b then ΔA else 0)`.
* `Cslib.Crypto.Garbling.WRK17.Opening`: a claimed bit opening `(bit, mac)`.
* `Cslib.Crypto.Garbling.WRK17.AuthBit`: two-party authenticated bit `[r]` with `Valid`, `secret`,
  `zero`, `xor`, `scale`, `xorConst`, `mkValid`, and `rekeyB`.

## Main results

* `Cslib.Crypto.Garbling.WRK17.label_add`: Free-XOR linearity of wire labels.
* `Cslib.Crypto.Garbling.WRK17.AuthBit.xor_valid`,
  `Cslib.Crypto.Garbling.WRK17.AuthBit.scale_valid`,
  `Cslib.Crypto.Garbling.WRK17.AuthBit.xorConst_valid`,
  `Cslib.Crypto.Garbling.WRK17.AuthBit.rekeyB_valid`: IT-MAC algebraic closure and re-keying.
* `Cslib.Crypto.Garbling.WRK17.open_forge_iff`,
  `Cslib.Crypto.Garbling.WRK17.open_forge_prob_eq`: exact single-bit IT-MAC unforgeability
  `1 / |F|`.

## References

* [X. Wang, S. Ranellucci, J. Katz, *Authenticated Garbling and Efficient Maliciously Secure
  Two-Party Computation*][WangRanellucciKatz2017]
* [J. B. Nielsen, P. S. Nordholt, C. Orlandi, S. S. Burra, *A New Approach to Practical
  Active-Secure Two-Party Computation*][NielsenNordholtOrlandiBurra2012]
* [V. Kolesnikov, T. Schneider, *Improved Garbled Circuit: Free XOR Gates and
  Applications*][KolesnikovSchneider2008]
-/

@[expose] public section

namespace Cslib.Crypto.Garbling.WRK17

open Probability
open scoped ENNReal

/-! ### Characteristic-2 Helpers and Free-XOR Labels -/

/-- Conditional offset distributes over Boolean XOR in characteristic `2`. -/
theorem ite_xor {F : Type*} [Ring F] [CharP F 2] (Δ : F) (a b : Bool) :
    (if a ^^ b then Δ else 0) = (if a then Δ else 0) + (if b then Δ else 0) := by
  cases a <;> cases b <;> simp [CharTwo.add_self_eq_zero]

/-- Free-XOR wire label `L_{w, b} = L_{w, 0} + (if b then ΔA else 0)` in `F`. -/
def label {F : Type*} [Add F] [Zero F] (L0 ΔA : F) (b : Bool) : F :=
  L0 + if b then ΔA else 0

/-- **Free-XOR linearity**: adding two wire labels adds their zero-labels and XORs their bits. -/
theorem label_add {F : Type*} [Ring F] [CharP F 2] (L0u L0v ΔA : F) (zu zv : Bool) :
    label L0u ΔA zu + label L0v ΔA zv = label (L0u + L0v) ΔA (zu ^^ zv) := by
  simp only [label, ite_xor]
  rw [add_add_add_comm]

/-! ### Authenticated Bits and Openings -/

/-- A claimed opening `(bit, mac)` of one party's authenticated bit share. -/
@[ext]
structure Opening (F : Type*) where
  /-- Claimed Boolean share value. -/
  bit : Bool
  /-- Claimed IT-MAC tag authenticating `bit`. -/
  mac : F
  deriving DecidableEq

/-- A two-party authenticated bit `[r]` over a characteristic-`2` ring `F`
([NielsenNordholtOrlandiBurra2012]; [WangRanellucciKatz2017]). Garbler `A` holds
`(rA, macA, keyA)` and Evaluator `B` holds `(rB, macB, keyB)`. -/
@[ext]
structure AuthBit (F : Type*) where
  /-- Garbler `A`'s Boolean share `rA`. -/
  rA : Bool
  /-- Evaluator `B`'s Boolean share `rB`. -/
  rB : Bool
  /-- Garbler `A`'s IT-MAC tag authenticating `rA` under `B`'s global key `ΔB`. -/
  macA : F
  /-- Garbler `A`'s local MAC key authenticating `B`'s share `rB`. -/
  keyA : F
  /-- Evaluator `B`'s IT-MAC tag authenticating `rB` under `A`'s global key `ΔA`. -/
  macB : F
  /-- Evaluator `B`'s local MAC key authenticating `A`'s share `rA`. -/
  keyB : F
  deriving DecidableEq

/-- Evaluator `B`'s IT-MAC verification check on a claimed opening `o` against an authenticated bit
`x` and global key `ΔB`. -/
def Opening.verifies {F : Type*} [Add F] [Zero F] (o : Opening F) (x : AuthBit F) (ΔB : F) :
    Prop :=
  o.mac = x.keyB + if o.bit then ΔB else 0

instance {F : Type*} [Add F] [Zero F] [DecidableEq F] (o : Opening F) (x : AuthBit F) (ΔB : F) :
    Decidable (o.verifies x ΔB) :=
  inferInstanceAs (Decidable (o.mac = x.keyB + if o.bit then ΔB else 0))

namespace AuthBit

/-- The secret Boolean value `r = rA ⊕ rB` authenticated by `x`. -/
def secret {F : Type*} (x : AuthBit F) : Bool :=
  x.rA ^^ x.rB

/-- Garbler `A`'s honest opening `(rA, macA)` of its share of `x`. -/
def openA {F : Type*} (x : AuthBit F) : Opening F :=
  ⟨x.rA, x.macA⟩

/-- Two-party IT-MAC validity invariant under global keys `(ΔA, ΔB)`. -/
structure Valid {F : Type*} [Add F] [Zero F] (x : AuthBit F) (ΔA ΔB : F) : Prop where
  /-- Garbler `A`'s tag authenticates `rA` under Evaluator `B`'s key `(keyB, ΔB)`. -/
  macA_eq : x.macA = x.keyB + if x.rA then ΔB else 0
  /-- Evaluator `B`'s tag authenticates `rB` under Garbler `A`'s key `(keyA, ΔA)`. -/
  macB_eq : x.macB = x.keyA + if x.rB then ΔA else 0

/-- Garbler `A`'s honest opening of a valid authenticated bit always passes verification. -/
theorem Valid.openA_verifies {F : Type*} [Add F] [Zero F] {x : AuthBit F} {ΔA ΔB : F}
    (hx : x.Valid ΔA ΔB) : x.openA.verifies x ΔB :=
  hx.macA_eq

/-- The identically zero authenticated bit `[0]`. -/
def zero {F : Type*} [Zero F] : AuthBit F :=
  ⟨false, false, 0, 0, 0, 0⟩

/-- Local XOR of two authenticated bits `[x ⊕ y]`. -/
def xor {F : Type*} [Add F] (x y : AuthBit F) : AuthBit F :=
  ⟨x.rA ^^ y.rA, x.rB ^^ y.rB, x.macA + y.macA, x.keyA + y.keyA,
    x.macB + y.macB, x.keyB + y.keyB⟩

/-- Local scalar multiplication of an authenticated bit by a public bit `c`: `[c ∧ x]`. -/
def scale {F : Type*} [Zero F] (c : Bool) (x : AuthBit F) : AuthBit F :=
  if c then x else zero

/-- Local XOR of a public constant bit `c` into `[x]` (flipped on `A`'s share, with `B` shifting
`keyB` by `c · ΔB`). -/
def xorConst {F : Type*} [Add F] [Zero F] (ΔB : F) (c : Bool) (x : AuthBit F) : AuthBit F :=
  ⟨x.rA ^^ c, x.rB, x.macA, x.keyA, x.macB, x.keyB + if c then ΔB else 0⟩

/-- Construct a valid authenticated bit from shares `(rA, rB)` and Garbler `A`'s `(macA, keyA)`. -/
def mkValid {F : Type*} [Add F] [Zero F] (ΔA ΔB : F) (rA rB : Bool) (macA keyA : F) :
    AuthBit F :=
  ⟨rA, rB, macA, keyA, keyA + (if rB then ΔA else 0), macA + (if rA then ΔB else 0)⟩

/-- Re-key Evaluator `B`'s global key to `ΔB'` while keeping Garbler `A`'s view `(rA, macA, keyA)`
and `B`'s `(rB, macB)` unchanged. -/
def rekeyB {F : Type*} [Add F] [Zero F] (x : AuthBit F) (ΔB' : F) : AuthBit F :=
  ⟨x.rA, x.rB, x.macA, x.keyA, x.macB, x.macA + (if x.rA then ΔB' else 0)⟩

@[simp]
theorem secret_zero {F : Type*} [Zero F] : (zero (F := F)).secret = false := rfl

@[simp]
theorem secret_xor {F : Type*} [Add F] (x y : AuthBit F) :
    (x.xor y).secret = (x.secret ^^ y.secret) := by
  simp only [secret, xor]
  cases x.rA <;> cases x.rB <;> cases y.rA <;> cases y.rB <;> rfl

@[simp]
theorem secret_scale {F : Type*} [Zero F] (c : Bool) (x : AuthBit F) :
    (x.scale c).secret = (c && x.secret) := by
  cases c <;> rfl

@[simp]
theorem secret_xorConst {F : Type*} [Add F] [Zero F] (ΔB : F) (c : Bool) (x : AuthBit F) :
    (x.xorConst ΔB c).secret = (x.secret ^^ c) := by
  simp only [secret, xorConst]
  cases x.rA <;> cases x.rB <;> cases c <;> rfl

@[simp]
theorem secret_mkValid {F : Type*} [Add F] [Zero F] (ΔA ΔB : F) (rA rB : Bool)
    (macA keyA : F) : (mkValid ΔA ΔB rA rB macA keyA).secret = (rA ^^ rB) := rfl

@[simp]
theorem secret_rekeyB {F : Type*} [Add F] [Zero F] (x : AuthBit F) (ΔB' : F) :
    (x.rekeyB ΔB').secret = x.secret := rfl

theorem zero_valid {F : Type*} [AddZeroClass F] (ΔA ΔB : F) : (zero (F := F)).Valid ΔA ΔB :=
  ⟨by simp [zero], by simp [zero]⟩

theorem xor_valid {F : Type*} [Ring F] [CharP F 2] {ΔA ΔB : F} {x y : AuthBit F}
    (hx : x.Valid ΔA ΔB) (hy : y.Valid ΔA ΔB) : (x.xor y).Valid ΔA ΔB :=
  ⟨by simp only [xor, ite_xor, hx.macA_eq, hy.macA_eq, add_add_add_comm],
   by simp only [xor, ite_xor, hx.macB_eq, hy.macB_eq, add_add_add_comm]⟩

theorem scale_valid {F : Type*} [AddZeroClass F] {ΔA ΔB : F} (c : Bool) {x : AuthBit F}
    (hx : x.Valid ΔA ΔB) : (x.scale c).Valid ΔA ΔB := by
  cases c with
  | false => exact zero_valid ΔA ΔB
  | true => exact hx

theorem xorConst_valid {F : Type*} [Ring F] [CharP F 2] {ΔA ΔB : F} (c : Bool) {x : AuthBit F}
    (hx : x.Valid ΔA ΔB) : (x.xorConst ΔB c).Valid ΔA ΔB := by
  refine ⟨?_, hx.macB_eq⟩
  have hA := hx.macA_eq
  cases h : x.rA <;> cases c <;>
    simp [xorConst, h, hA, add_assoc, CharTwo.add_self_eq_zero]

theorem mkValid_valid {F : Type*} [Ring F] [CharP F 2] (ΔA ΔB : F) (rA rB : Bool)
    (macA keyA : F) : (mkValid ΔA ΔB rA rB macA keyA).Valid ΔA ΔB := by
  refine ⟨?_, rfl⟩
  cases rA <;> simp [mkValid, add_assoc, CharTwo.add_self_eq_zero]

theorem rekeyB_valid {F : Type*} [Ring F] [CharP F 2] {ΔA ΔB : F} {x : AuthBit F}
    (hx : x.Valid ΔA ΔB) (ΔB' : F) : (x.rekeyB ΔB').Valid ΔA ΔB' := by
  refine ⟨?_, hx.macB_eq⟩
  cases h : x.rA <;> simp [rekeyB, h, add_assoc, CharTwo.add_self_eq_zero]

theorem rekeyB_xor {F : Type*} [Ring F] [CharP F 2] (x y : AuthBit F) (ΔB' : F) :
    (x.xor y).rekeyB ΔB' = (x.rekeyB ΔB').xor (y.rekeyB ΔB') := by
  ext <;> try rfl
  change (x.macA + y.macA) + (if x.rA ^^ y.rA then ΔB' else 0) =
    (x.macA + if x.rA then ΔB' else 0) + (y.macA + if y.rA then ΔB' else 0)
  rw [ite_xor, add_add_add_comm]

theorem rekeyB_scale {F : Type*} [AddZeroClass F] (c : Bool) (x : AuthBit F) (ΔB' : F) :
    (x.scale c).rekeyB ΔB' = (x.rekeyB ΔB').scale c := by
  cases c <;> simp [scale, rekeyB, zero]

theorem rekeyB_xorConst {F : Type*} [Ring F] [CharP F 2] (ΔB ΔB' : F) (c : Bool)
    (x : AuthBit F) :
    (x.xorConst ΔB c).rekeyB ΔB' = (x.rekeyB ΔB').xorConst ΔB' c := by
  rcases x with ⟨rAx, _, _, _, _, _⟩
  ext <;> cases rAx <;> cases c <;>
    simp [rekeyB, xorConst, add_assoc, CharTwo.add_self_eq_zero]

end AuthBit

/-! ### Exact IT-MAC Unforgeability (`1 / |F|`) -/

/-- **Single-bit IT-MAC unforgeability**: in a characteristic-`2` ring `F`, a forged opening
`(rA', macA')` with `rA' ≠ rA` passes verification iff `ΔB = macA' + macA`. -/
theorem open_forge_iff {F : Type*} [Ring F] [CharP F 2]
    {rA rA' : Bool} {macA keyB macA' ΔB : F}
    (hvalid : macA = keyB + if rA then ΔB else 0) (hne : rA' ≠ rA) :
    (macA' = keyB + if rA' then ΔB else 0) ↔ ΔB = macA' + macA := by
  cases rA <;> cases rA'
  · exact absurd rfl hne
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hvalid
    simp only [↓reduceIte, hvalid]
    rw [eq_comm, add_comm keyB, CharTwo.add_eq_iff_eq_add]
  · simp only [↓reduceIte] at hvalid
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [hvalid, eq_comm (a := ΔB), ← add_assoc, CharTwo.add_eq_iff_eq_add,
      CharTwo.add_self_eq_zero, CharTwo.add_eq_zero]
  · exact absurd rfl hne

/-- `Opening.verifies` form of `open_forge_iff` under `AuthBit.rekeyB`. Holds for any
`x : AuthBit F` because `x.rekeyB ΔB'` directly satisfies the `A → B` MAC equation under `ΔB'`. -/
theorem Opening.verifies_rekeyB_forge_iff {F : Type*} [Ring F] [CharP F 2]
    {x : AuthBit F} {ΔB' : F} {o : Opening F} (hne : o.bit ≠ x.rA) :
    o.verifies (x.rekeyB ΔB') ΔB' ↔ ΔB' = o.mac + x.macA := by
  have hvalid : (x.rekeyB ΔB').macA =
      (x.rekeyB ΔB').keyB + if (x.rekeyB ΔB').rA then ΔB' else 0 := by
    cases h : x.rA <;> simp [AuthBit.rekeyB, h, add_assoc, CharTwo.add_self_eq_zero]
  exact open_forge_iff hvalid hne

/-- **Exact single-bit IT-MAC forgery probability**: over any finite characteristic-`2` ring `F`,
for a uniform global key `Δ` with `key(Δ)` satisfying the IT-MAC relation, any forged opening
`r' ≠ r` is accepted with probability exactly `1 / |F|`. Applies symmetrically to both `A → B`
openings (uniform `ΔB`) and `B → A` openings (uniform `ΔA`). -/
theorem open_forge_prob_eq {F : Type*} [Ring F] [Fintype F] [CharP F 2]
    (rA : Bool) (macA : F) (keyB : F → F)
    (hvalid : ∀ ΔB : F, macA = keyB ΔB + if rA then ΔB else 0)
    (rA' : Bool) (macA' : F) (hne : rA' ≠ rA) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {ΔB : F | macA' = keyB ΔB + if rA' then ΔB else 0} =
      1 / (Fintype.card F : ℝ≥0∞) := by
  have heq : {ΔB : F | macA' = keyB ΔB + if rA' then ΔB else 0} = {macA' + macA} := by
    ext ΔB
    exact open_forge_iff (hvalid ΔB) hne
  rw [heq, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div]

end Cslib.Crypto.Garbling.WRK17
