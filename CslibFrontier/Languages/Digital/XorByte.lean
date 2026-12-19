/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Bytes with `xor` as addition

Hardware models keep bytes as natural numbers below `256` and combine shares with `xor`. Masking
arguments are stated over a finite additive group. `Cslib.Digital.XByte` is the bridge: the
bytes `[0, 256)` with `xor` as addition (the additive group of `GF(2)^8`), with

* `Cslib.Digital.XByte.bv`: the byte as a natural number; `bv (a + b) = bv a ^^^ bv b` holds
  by definition (`Cslib.Digital.XByte.bv_add`), and `bv` is a bijection onto `[0, 256)`
  (`Cslib.Digital.XByte.equiv`);
* `Cslib.Digital.XByte.ofLt`: a natural number below `256` as a byte;
  `Cslib.Digital.XByte.ofMod`: one modulo `256`;
* `Cslib.Digital.XByte.addEquivOf`: a `xor`-linear map of natural numbers that maps bytes
  to bytes and has an inverse on bytes, as an additive automorphism. GF(2)-linear layers of a
  datapath (field multiplication by a constant, basis changes) become additive maps this way, so
  their action on shares is `map_add`.

`Cslib.Crypto.UOV.F256` (a `BinaryField 8`) is the field with these bytes as its
additive group, but noncomputably; `XByte` keeps every operation a kernel computation on natural
numbers, so share equations of a netlist are checked by `decide`.
-/

@[expose] public section

namespace Cslib.Digital

/-- A byte with `xor` as addition: the additive group of `GF(2)^8`, on `[0, 256)`. -/
@[ext]
structure XByte where
  /-- The byte. -/
  val : Fin 256
  deriving DecidableEq

namespace XByte

/-- The byte as a natural number. -/
def bv (b : XByte) : ℕ := b.val.val

/-- Bytes are `Fin 256`. -/
def equiv : XByte ≃ Fin 256 where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype XByte := Fintype.ofEquiv _ equiv.symm

theorem bv_lt (b : XByte) : b.bv < 256 := b.val.isLt

theorem bv_eq_equiv (b : XByte) : b.bv = (equiv b).val := rfl

theorem bv_injective : Function.Injective bv := fun _ _ h => XByte.ext (Fin.ext h)

theorem bv_inj {a b : XByte} : a.bv = b.bv ↔ a = b := bv_injective.eq_iff

theorem xor_lt {a b : ℕ} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

/-- A natural number below `256` as a byte. -/
def ofLt (n : ℕ) (h : n < 256) : XByte := ⟨⟨n, h⟩⟩

@[simp] theorem bv_ofLt (n : ℕ) (h : n < 256) : (ofLt n h).bv = n := rfl

/-- A natural number modulo `256` as a byte. -/
def ofMod (n : ℕ) : XByte := ofLt (n % 256) (Nat.mod_lt _ (by decide))

theorem bv_ofMod {n : ℕ} (h : n < 256) : (ofMod n).bv = n := Nat.mod_eq_of_lt h

instance : Add XByte := ⟨fun a b => ofLt (a.bv ^^^ b.bv) (xor_lt a.bv_lt b.bv_lt)⟩

instance : Zero XByte := ⟨⟨0⟩⟩

instance : Neg XByte := ⟨id⟩

instance : Sub XByte := ⟨fun a b => a + b⟩

/-- **`xor` is the addition.** -/
@[simp] theorem bv_add (a b : XByte) : (a + b).bv = a.bv ^^^ b.bv := rfl

@[simp] theorem bv_zero : (0 : XByte).bv = 0 := rfl

@[simp] theorem bv_neg (a : XByte) : (-a).bv = a.bv := rfl

instance : AddCommGroup XByte where
  add_assoc a b c := bv_injective (Nat.xor_assoc _ _ _)
  zero_add a := bv_injective (Nat.zero_xor _)
  add_zero a := bv_injective (Nat.xor_zero _)
  add_comm a b := bv_injective (Nat.xor_comm _ _)
  neg_add_cancel a := bv_injective (Nat.xor_self _)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Nonempty XByte := ⟨0⟩

/-- **A `xor`-linear map of bytes with an inverse is an additive automorphism**: `f` and `g`
map `[0, 256)` into itself and are inverse there, and `f` turns `xor` into `xor`. -/
def addEquivOf (f g : ℕ → ℕ) (hf : ∀ a < 256, f a < 256) (hg : ∀ a < 256, g a < 256)
    (hgf : ∀ a < 256, g (f a) = a) (hfg : ∀ a < 256, f (g a) = a)
    (hadd : ∀ a b, f (a ^^^ b) = f a ^^^ f b) : XByte ≃+ XByte where
  toFun b := ofLt (f b.bv) (hf _ b.bv_lt)
  invFun b := ofLt (g b.bv) (hg _ b.bv_lt)
  left_inv b := bv_injective (hgf _ b.bv_lt)
  right_inv b := bv_injective (hfg _ b.bv_lt)
  map_add' a b := bv_injective (hadd a.bv b.bv)

@[simp] theorem bv_addEquivOf (f g : ℕ → ℕ) (hf : ∀ a < 256, f a < 256)
    (hg : ∀ a < 256, g a < 256) (hgf : ∀ a < 256, g (f a) = a) (hfg : ∀ a < 256, f (g a) = a)
    (hadd : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (b : XByte) :
    (addEquivOf f g hf hg hgf hfg hadd b).bv = f b.bv := rfl

end XByte

/-! Clients. -/

/-- `xor` of bytes, by evaluation. -/
private example : XByte.ofLt 0x53 (by decide) + XByte.ofLt 0xCA (by decide) =
    XByte.ofLt 0x99 (by decide) := by decide

/-- Two-share masking of a byte: the shares `x + m` and `m` recombine to `x`. -/
private example (x m : XByte) : (x + m) + m = x :=
  XByte.bv_injective (by simp [Nat.xor_assoc, Nat.xor_self])

/-- An additive automorphism from a `xor`-linear map: the identity on bytes. -/
private example (b : XByte) :
    (XByte.addEquivOf (fun a => a) (fun a => a) (fun _ h => h) (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) b) = b := rfl

end Cslib.Digital
