/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.GaloisRingArithmetic.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Arithmetic modulo a number and a monic polynomial, on coefficient lists

The coefficient rings of the contraction algorithm of [OpenAI2026ETH] (Appendix D.4.1, p. 57) are
`A_p = (ℤ / 2 ^ p)[U] / (f)` for a monic `f ∈ ℤ[U]` of degree `e`. An element is represented in the
basis `1, U, …, U ^ (e - 1)` by its list of coordinates, each an integer residue modulo `2 ^ p`.
The monic polynomial is given by the list `fl` of its coefficients below the leading one
(`GaloisRingArith.monicOf`), so `e` is the length of `fl`. With `f` irreducible modulo `2`, `A_p` is
the Galois ring `(ℤ / 2 ^ p)[U] / (f)`; nothing here needs irreducibility.

The value of a coefficient list `c` is `∑ i < e, c i U ^ i` in `A_p` (`GaloisRingArith.val`).

Multiplication works in the same way in `(ℤ / n)[U] / (f)` for every modulus `n`
(`GaloisRingArith.ModRing`, `GaloisRingArith.modVal`, `GaloisRingArith.mulMod`), for instance in a
finite field given by its characteristic and a monic irreducible polynomial. For positive `n` it is
correct and, with `n` in binary, polynomial-time (`GaloisRingArith.modVal_mulMod`,
`GaloisRingArith.computableInPolyTime_mulMod`). A reduced coefficient list is determined by its
value, and for nonzero `n` every element is the value of one (`GaloisRingArith.eq_of_modVal_eq`,
`GaloisRingArith.exists_modVal_eq`). The operations on `A_p` are the case `n = 2 ^ p`.

* **Addition** (`GaloisRingArith.add`) adds coordinates modulo `2 ^ p`.
* **Multiplication by `U`** (`GaloisRingArith.mulX`) shifts the coordinates up and subtracts the top
  coordinate times `f`, reducing `U ^ e = -∑ i < e, fl i U ^ i`.
* **Multiplication** (`GaloisRingArith.mul`) is shift-and-add: `c d = ∑ i < e, c i (U ^ i d)`,
  accumulating `c i` times the current `U ^ i d` and multiplying it by `U`, `e` times.
* **Powers** (`GaloisRingArith.pow`) `c ^ k` take `k` multiplications from `GaloisRingArith.one`,
  with `k` in unary. In the source the exponents of the mode substitutions are below the
  precision (Appendix D.4.6, p. 63), so they are polynomial.
* **Inversion** (`GaloisRingArith.inv`) starts from the seed `x ^ (2 ^ e - 2)`, a product of `e - 1`
  repeated squares (`GaloisRingArith.seed`), and takes `p` Newton steps `y ↦ y (2 - x y)`, each
  squaring the defect `x y - 1` (`GaloisRingArith.val_mul_newton`). When the seed inverts `x`
  modulo `2`, the result is the inverse (`GaloisRingArith.val_mul_inv`). In a Galois ring, with
  `f` irreducible modulo `2`, this holds for every unit, since the residue field has `2 ^ e`
  elements; that bridge is not made here.

Each operation is correct (`GaloisRingArith.val_add`, `GaloisRingArith.val_mulX`,
`GaloisRingArith.val_mul`) and polynomial-time, with the precision `p` in unary and the
coordinates and the coefficients of `f` in binary (`GaloisRingArith.computableInPolyTime_add`,
`GaloisRingArith.computableInPolyTime_mul`). Their outputs are reduced, with `e` coordinates below
`2 ^ p` (`GaloisRingArith.length_mul`, `GaloisRingArith.lt_of_mem_mul`). These are the
polynomial-time arithmetic claims of Appendix D.4.1 for addition and multiplication, in the case
`ℓ = 1` of the source, where `A = O` has no `V`-coordinates, together with the inversion of units
by inversion modulo two and Newton lifting that the source names (Appendix D.4.1, p. 58).

## Main definitions (re-exported from `GaloisRingArithmetic.Basic`)

* `Cslib.GaloisRingArith.monicOf`: the monic polynomial with given lower coefficients.
* `Cslib.GaloisRingArith.val`, `Cslib.GaloisRingArith.modVal`: the value of a coefficient list.
* `Cslib.GaloisRingArith.addSmulMod`, `Cslib.GaloisRingArith.mulXMod`,
  `Cslib.GaloisRingArith.mulMod`, `Cslib.GaloisRingArith.prodMod`: adding a multiple,
  multiplication by `U`, multiplication and products of lists modulo `n`.
* `Cslib.GaloisRingArith.add`, `Cslib.GaloisRingArith.mulX`, `Cslib.GaloisRingArith.mul`,
  `Cslib.GaloisRingArith.one`, `Cslib.GaloisRingArith.pow`, `Cslib.GaloisRingArith.neg`,
  `Cslib.GaloisRingArith.sub`: addition, multiplication by `U`, multiplication, the unit, powers,
  negation and subtraction.
* `Cslib.GaloisRingArith.seed`, `Cslib.GaloisRingArith.newton`, `Cslib.GaloisRingArith.inv`:
  inversion.

## Main results

* `Cslib.GaloisRingArith.val_add`, `Cslib.GaloisRingArith.val_mulX`,
  `Cslib.GaloisRingArith.val_mul`, `Cslib.GaloisRingArith.val_one`,
  `Cslib.GaloisRingArith.val_pow`, `Cslib.GaloisRingArith.val_neg`,
  `Cslib.GaloisRingArith.val_sub`, `Cslib.GaloisRingArith.val_seed`,
  `Cslib.GaloisRingArith.val_mul_inv`: correctness.
* `Cslib.GaloisRingArith.modVal_mulMod`, `Cslib.GaloisRingArith.modVal_prodMod`,
  `Cslib.GaloisRingArith.coeff_modByMonicHom_modVal`, `Cslib.GaloisRingArith.eq_of_modVal_eq`,
  `Cslib.GaloisRingArith.exists_modVal_eq`: products and coordinates modulo `n`.
* `Cslib.GaloisRingArith.computableInPolyTime_mulMod`,
  `Cslib.GaloisRingArith.computableInPolyTime_prodMod`: polynomial time with the modulus in binary.
* `Cslib.GaloisRingArith.computableInPolyTime_add`,
  `Cslib.GaloisRingArith.computableInPolyTime_mulX`,
  `Cslib.GaloisRingArith.computableInPolyTime_mul`,
  `Cslib.GaloisRingArith.computableInPolyTime_pow`,
  `Cslib.GaloisRingArith.computableInPolyTime_inv`: polynomial time.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.4.1 (p. 57).
-/


public section

namespace Cslib.GaloisRingArith

/-! ### Polynomial time -/

section PolyTime

open Turing.MultiTapeTM

variable {α : Type} {encIn : α ↪ List Bool}

/-- Reduction modulo `2 ^ p`, with `p` in unary. -/
@[fun_prop]
theorem computableInPolyTime_mod_two_pow {x p : α → ℕ}
    (hx : ComputableInPolyTime x encIn encNat) (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun a => x a % 2 ^ p a) encIn encNat :=
  ComputableInPolyTime.binary_mod.comp (hx.prod (ComputableInPolyTime.binary_two_pow.comp hp))

/-- A coordinate, at a unary index. -/
theorem computableInPolyTime_getD {c : α → List ℕ} {i : α → ℕ}
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => (c a).getD (i a) 0) encIn encNat :=
  (ComputableInPolyTime.listGetD (encA := encNat) 0).comp (hc.prod hi)

/-- Tabulating `e` coordinates, for a unary `e`. -/
theorem computableInPolyTime_tabulate {n : α → ℕ} {g : α → ℕ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime (fun q : α × ℕ => g q.1 q.2) (encProd encIn encUnary) encNat) :
    ComputableInPolyTime (fun x => (List.range (n x)).map (g x)) encIn (encList encNat) :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) hg

/-- **Addition is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_add {p : α → ℕ} {fl c d : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hd : ComputableInPolyTime d encIn (encList encNat)) :
    ComputableInPolyTime (fun x => add (p x) (fl x) (c x) (d x)) encIn (encList encNat) := by
  have h1 := ComputableInPolyTime.fst encIn encUnary
  have h2 := ComputableInPolyTime.snd encIn encUnary
  exact computableInPolyTime_tabulate hfl.length_list'
    (computableInPolyTime_mod_two_pow (ComputableInPolyTime.binary_add.comp
      ((computableInPolyTime_getD (hc.comp h1) h2).prod
        (computableInPolyTime_getD (hd.comp h1) h2))) (hp.comp h1))

/-- **Adding a multiple modulo `n` is polynomial-time**, with the modulus in binary. -/
@[fun_prop]
theorem computableInPolyTime_addSmulMod {n k : α → ℕ} {fl c d : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encNat)
    (hd : ComputableInPolyTime d encIn (encList encNat)) :
    ComputableInPolyTime (fun x => addSmulMod (n x) (fl x) (c x) (k x) (d x)) encIn
      (encList encNat) := by
  have h1 := ComputableInPolyTime.fst encIn encUnary
  have h2 := ComputableInPolyTime.snd encIn encUnary
  exact computableInPolyTime_tabulate hfl.length_list'
    (ComputableInPolyTime.binary_mod.comp ((ComputableInPolyTime.binary_add.comp
      ((computableInPolyTime_getD (hc.comp h1) h2).prod
        (ComputableInPolyTime.binary_mul' (hk.comp h1)
          (computableInPolyTime_getD (hd.comp h1) h2)))).prod (hn.comp h1)))

/-- **Adding a multiple is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_addSmul {p k : α → ℕ} {fl c d : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encNat)
    (hd : ComputableInPolyTime d encIn (encList encNat)) :
    ComputableInPolyTime (fun x => addSmul (p x) (fl x) (c x) (k x) (d x)) encIn
      (encList encNat) :=
  computableInPolyTime_addSmulMod (ComputableInPolyTime.binary_two_pow.comp hp) hfl hc hk hd

/-- **Multiplication by `U` modulo `n` is polynomial-time**, with the modulus in binary. -/
@[fun_prop]
theorem computableInPolyTime_mulXMod {n : α → ℕ} {fl c : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encNat)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat)) :
    ComputableInPolyTime (fun x => mulXMod (n x) (fl x) (c x)) encIn (encList encNat) := by
  have h1 := ComputableInPolyTime.fst encIn encUnary
  have h2 := ComputableInPolyTime.snd encIn encUnary
  have hshift := computableInPolyTime_getD
    (ComputableInPolyTime.cons' (ComputableInPolyTime.const 0) (hc.comp h1)) h2
  have htop := computableInPolyTime_getD (hc.comp h1)
    (ComputableInPolyTime.unary_sub' (hfl.comp h1).length_list'
      (ComputableInPolyTime.const 1))
  have hsub := ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.binary_mul' htop (computableInPolyTime_getD (hfl.comp h1) h2)).prod
      (hn.comp h1))
  exact computableInPolyTime_tabulate hfl.length_list'
    (ComputableInPolyTime.binary_mod.comp ((ComputableInPolyTime.binary_add.comp (hshift.prod
      (ComputableInPolyTime.binary_sub' (hn.comp h1) hsub))).prod (hn.comp h1)))

/-- **Multiplication by `U` is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_mulX {p : α → ℕ} {fl c : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat)) :
    ComputableInPolyTime (fun x => mulX (p x) (fl x) (c x)) encIn (encList encNat) :=
  computableInPolyTime_mulXMod (ComputableInPolyTime.binary_two_pow.comp hp) hfl hc

/-- A reduced coefficient list, with `e` coordinates below `2 ^ p`, is at most
`e (2 p + 1)` long in binary. -/
theorem length_encList_le {p e : ℕ} {c : List ℕ} (hlen : c.length = e)
    (hlt : ∀ x ∈ c, x < 2 ^ p) : (encList encNat c).length ≤ e * (2 * p + 1) := by
  rw [length_encList]
  calc (c.map fun x => 2 * (encNat x).length + 1).sum
      ≤ (c.map fun x => 2 * (encNat x).length + 1).length • (2 * p + 1) :=
        List.sum_le_length_nsmul _ _ fun n hn => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
          have : (encNat x).length ≤ p := by
            change x.bits.length ≤ p
            rw [Nat.size_eq_bits_len] at *
            exact (Nat.size_eq_bits_len x ▸ Nat.size_le.mpr (hlt x hx))
          omega
    _ = e * (2 * p + 1) := by rw [List.length_map, hlen, smul_eq_mul]

/-- The zero element is polynomial-time. -/
theorem computableInPolyTime_zero {fl : α → List ℕ}
    (hfl : ComputableInPolyTime fl encIn (encList encNat)) :
    ComputableInPolyTime (fun x => zero (fl x)) encIn (encList encNat) :=
  computableInPolyTime_tabulate (g := fun _ _ => 0) hfl.length_list' (ComputableInPolyTime.const 0)

/-- The unit is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_one {fl : α → List ℕ}
    (hfl : ComputableInPolyTime fl encIn (encList encNat)) :
    ComputableInPolyTime (fun x => one (fl x)) encIn (encList encNat) := by
  have h2 := ComputableInPolyTime.snd encIn encUnary
  refine computableInPolyTime_tabulate (g := fun _ i => if i = 0 then 1 else 0)
    hfl.length_list' ?_
  refine (ComputableInPolyTime.ite (encMid := encNat) (c := fun q : α × ℕ => q.2 == 0)
    ((ComputableInPolyTime.beq (h2) (ComputableInPolyTime.const 0)))
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0)).of_enc_eq fun q => ?_
  by_cases h : q.2 = 0 <;> simp [h]

/-- The length `e (2 p + 1)` of a reduced coefficient list is polynomially bounded. -/
theorem polyBounded_reducedLength {p : α → ℕ} {fl : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat)) :
    PolyBounded (fun x => (encIn x).length) (fun x => (fl x).length * (2 * p x + 1)) := by
  growth_poly

/-- The length bound shared by the folds below: a pair of reduced lists. -/
private theorem polyBounded_reduced {p : α → ℕ} {fl : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat)) :
    PolyBounded (fun x => (encIn x).length)
      (fun x => 3 * ((fl x).length * (2 * p x + 1)) + 1) := by
  growth_poly

/-- **Multiplication modulo a positive `n` is polynomial-time**, with the modulus in binary.
Every intermediate pair is reduced after its first step, so its length is bounded by the length of
the modulus and the degree. -/
theorem computableInPolyTime_mulMod {n : α → ℕ} {fl c d : α → List ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (h0 : ∀ x, 0 < n x)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hd : ComputableInPolyTime d encIn (encList encNat)) :
    ComputableInPolyTime (fun x => mulMod (n x) (fl x) (c x) (d x)) encIn (encList encNat) := by
  let encS := encProd (encList encNat) (encList encNat)
  have hinit : ComputableInPolyTime (fun x => (d x, zero (fl x))) encIn encS :=
    hd.prod (computableInPolyTime_zero hfl)
  have hrange : ComputableInPolyTime (fun x => List.range (fl x).length) encIn
      (encList encUnary) :=
    ComputableInPolyTime.range.comp hfl.length_list'
  -- The step, on the input, the state and the unary index.
  have hstep : ComputableInPolyTime
      (fun q : (α × (List ℕ × List ℕ)) × ℕ => mulStepMod (n q.1.1) (fl q.1.1) (c q.1.1) q.1.2 q.2)
      (encProd (encProd encIn encS) encUnary) encS := by
    have hq := ComputableInPolyTime.fst (encProd encIn encS) encUnary
    have hx := hq.fst'
    have hs := hq.snd'
    have hi := ComputableInPolyTime.snd (encProd encIn encS) encUnary
    have hcur := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hs
    have hacc := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hs
    exact (computableInPolyTime_mulXMod (hn.comp hx) (hfl.comp hx) hcur).prod
      (computableInPolyTime_addSmulMod (hn.comp hx) (hfl.comp hx) hacc
        (computableInPolyTime_getD (hc.comp hx) hi) hcur)
  -- Every step's output is reduced, hence of bounded length.
  have hgrowth := polyBounded_reduced (p := fun x => (n x).size)
    (ComputableInPolyTime.binary_size.comp hn) hfl
  have hfold := ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary)
    (step := fun x s i => mulStepMod (n x) (fl x) (c x) s i) hinit
    ⟨hrange, hstep, inferInstance, inferInstance⟩ ⟨hgrowth, fun x s i _ => ?_⟩
  · exact (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hfold
  · have hcur := length_encList_le (p := (n x).size) (length_mulXMod (n x) (fl x) s.1)
      fun _ h => (lt_of_mem_mulXMod (h0 x) h).trans (Nat.lt_size_self _)
    have hacc := length_encList_le (p := (n x).size)
      (length_addSmulMod (n x) (fl x) s.2 ((c x).getD i 0) s.1)
      fun _ h => (lt_of_mem_addSmulMod (h0 x) h).trans (Nat.lt_size_self _)
    enc_len [mulStepMod, encS]

/-- **Multiplication is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_mul {p : α → ℕ} {fl c d : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hd : ComputableInPolyTime d encIn (encList encNat)) :
    ComputableInPolyTime (fun x => mul (p x) (fl x) (c x) (d x)) encIn (encList encNat) :=
  computableInPolyTime_mulMod (ComputableInPolyTime.binary_two_pow.comp hp)
    (fun _ => Nat.two_pow_pos _) hfl hc hd

/-- **Products modulo a positive `n` are polynomial-time**, with the modulus in binary. -/
theorem computableInPolyTime_prodMod {n : α → ℕ} {fl : α → List ℕ} {l : α → List (List ℕ)}
    (hn : ComputableInPolyTime n encIn encNat) (h0 : ∀ x, 0 < n x)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hl : ComputableInPolyTime l encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => prodMod (n x) (fl x) (l x)) encIn (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun q : (α × List ℕ) × List ℕ => mulMod (n q.1.1) (fl q.1.1) q.1.2 q.2)
      (encProd (encProd encIn (encList encNat)) (encList encNat)) (encList encNat) := by
    have hq := ComputableInPolyTime.fst (encProd encIn (encList encNat)) (encList encNat)
    have hx := (ComputableInPolyTime.fst encIn (encList encNat)).comp hq
    have hacc := (ComputableInPolyTime.snd encIn (encList encNat)).comp hq
    exact computableInPolyTime_mulMod (hn.comp hx) (fun _ => h0 _) (hfl.comp hx) hacc
      (ComputableInPolyTime.snd _ _)
  have hgrowth := polyBounded_reduced (p := fun x => (n x).size)
    (ComputableInPolyTime.binary_size.comp hn) hfl
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encList encNat) (encL := encList (encList encNat))
    (step := fun x acc a => mulMod (n x) (fl x) acc a) (computableInPolyTime_one hfl)
    ⟨hl, hstep, inferInstance, inferInstance⟩
    ⟨hgrowth, fun x acc a _ => by
      have := length_encList_le (p := (n x).size) (length_mulMod (n x) (fl x) acc a)
        fun _ h => (lt_of_mem_mulMod (h0 x) h).trans (Nat.lt_size_self _)
      omega⟩

/-- **Powers are polynomial-time**, with the precision and the exponent in unary. -/
@[fun_prop]
theorem computableInPolyTime_pow {p k : α → ℕ} {fl c : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => pow (p x) (fl x) (c x) (k x)) encIn (encList encNat) := by
  have hone := computableInPolyTime_one hfl
  have hstep : ComputableInPolyTime (fun q : (α × List ℕ) × ℕ => mul (p q.1.1) (fl q.1.1) q.1.2
      (c q.1.1)) (encProd (encProd encIn (encList encNat)) encUnary) (encList encNat) := by
    have hq := ComputableInPolyTime.fst (encProd encIn (encList encNat)) encUnary
    have hx := (ComputableInPolyTime.fst encIn (encList encNat)).comp hq
    have hacc := (ComputableInPolyTime.snd encIn (encList encNat)).comp hq
    exact computableInPolyTime_mul (hp.comp hx) (hfl.comp hx) hacc (hc.comp hx)
  have hgrowth := polyBounded_reduced hp hfl
  have hfold := ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary)
    (step := fun x acc _ => mul (p x) (fl x) acc (c x)) hone
    ⟨ComputableInPolyTime.range.comp hk, hstep, inferInstance, inferInstance⟩
    ⟨hgrowth, fun x acc _ _ => ?_⟩
  · exact hfold
  · have := length_encList_le (length_mul (p x) (fl x) acc (c x)) fun _ h => lt_of_mem_mul h
    omega

/-- **Negation is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_neg {p : α → ℕ} {fl c : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat)) :
    ComputableInPolyTime (fun x => neg (p x) (fl x) (c x)) encIn (encList encNat) := by
  have h1 := ComputableInPolyTime.fst encIn encUnary
  have h2 := ComputableInPolyTime.snd encIn encUnary
  exact computableInPolyTime_tabulate hfl.length_list'
    (computableInPolyTime_mod_two_pow (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_two_pow.comp (hp.comp h1))
      (computableInPolyTime_mod_two_pow (computableInPolyTime_getD (hc.comp h1) h2)
        (hp.comp h1))) (hp.comp h1))

/-- **Subtraction is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_sub {p : α → ℕ} {fl c d : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hd : ComputableInPolyTime d encIn (encList encNat)) :
    ComputableInPolyTime (fun x => sub (p x) (fl x) (c x) (d x)) encIn (encList encNat) :=
  computableInPolyTime_add hp hfl hc (computableInPolyTime_neg hp hfl hd)

/-- **A Newton step is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_newton {p : α → ℕ} {fl x y : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hx : ComputableInPolyTime x encIn (encList encNat))
    (hy : ComputableInPolyTime y encIn (encList encNat)) :
    ComputableInPolyTime (fun a => newton (p a) (fl a) (x a) (y a)) encIn (encList encNat) :=
  computableInPolyTime_mul hp hfl hy (computableInPolyTime_sub hp hfl
    (computableInPolyTime_add hp hfl (computableInPolyTime_one hfl)
      (computableInPolyTime_one hfl)) (computableInPolyTime_mul hp hfl hx hy))

/-- **The seed of inversion is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_seed {p : α → ℕ} {fl x : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hx : ComputableInPolyTime x encIn (encList encNat)) :
    ComputableInPolyTime (fun a => seed (p a) (fl a) (x a)) encIn (encList encNat) := by
  let encS := encProd (encList encNat) (encList encNat)
  have hstep : ComputableInPolyTime
      (fun q : (α × (List ℕ × List ℕ)) × ℕ => seedStep (p q.1.1) (fl q.1.1) q.1.2)
      (encProd (encProd encIn encS) encUnary) encS := by
    have hq := ComputableInPolyTime.fst (encProd encIn encS) encUnary
    have hp' := hp.comp hq.fst'
    have hfl' := hfl.comp hq.fst'
    have hs := hq.snd'
    have hsq := computableInPolyTime_mul hp' hfl' hs.fst' hs.fst'
    exact hsq.prod (computableInPolyTime_mul hp' hfl' hs.snd' hsq)
  have hfold := ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary)
    (step := fun a s _ => seedStep (p a) (fl a) s)
    (hx.prod (computableInPolyTime_one hfl))
    ⟨ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_sub' hfl.length_list'
      (ComputableInPolyTime.const 1)), hstep, inferInstance, inferInstance⟩
    ⟨polyBounded_reduced hp hfl, fun a s _ _ => ?_⟩
  · exact hfold.snd'
  · have h1 := length_encList_le (length_mul (p a) (fl a) s.1 s.1) fun _ h => lt_of_mem_mul h
    have h2 := length_encList_le (length_mul (p a) (fl a) s.2 (mul (p a) (fl a) s.1 s.1))
      fun _ h => lt_of_mem_mul h
    enc_len [seedStep]

/-- **Inversion is polynomial-time**, with the precision in unary. -/
@[fun_prop]
theorem computableInPolyTime_inv {p : α → ℕ} {fl x : α → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hx : ComputableInPolyTime x encIn (encList encNat)) :
    ComputableInPolyTime (fun a => inv (p a) (fl a) (x a)) encIn (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun q : (α × List ℕ) × ℕ => newton (p q.1.1) (fl q.1.1) (x q.1.1) q.1.2)
      (encProd (encProd encIn (encList encNat)) encUnary) (encList encNat) := by
    have hq := ComputableInPolyTime.fst (encProd encIn (encList encNat)) encUnary
    have ha := (ComputableInPolyTime.fst encIn (encList encNat)).comp hq
    have hy := (ComputableInPolyTime.snd encIn (encList encNat)).comp hq
    exact computableInPolyTime_newton (hp.comp ha) (hfl.comp ha) (hx.comp ha) hy
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary)
    (step := fun a y _ => newton (p a) (fl a) (x a) y) (computableInPolyTime_seed hp hfl hx)
    ⟨ComputableInPolyTime.range.comp hp, hstep, inferInstance, inferInstance⟩
    ⟨polyBounded_reduced hp hfl, fun a y _ _ => by
      have := length_encList_le (length_mul (p a) (fl a) y
        (sub (p a) (fl a) (add (p a) (fl a) (one (fl a)) (one (fl a))) (mul (p a) (fl a) (x a) y)))
        fun _ h => lt_of_mem_mul h
      simp only [newton]
      omega⟩

end PolyTime

end Cslib.GaloisRingArith
