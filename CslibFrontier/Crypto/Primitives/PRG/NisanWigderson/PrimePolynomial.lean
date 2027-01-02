/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.BitPolynomial
public import CslibFrontier.Foundations.Data.Nat.Radix.Digit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BaseDigits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomialCount
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Explicit `GF(p^e)` Nisan-Wigderson polynomial design for every prime `p`

Generalizes `CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.BitPolynomial` from `p = 2` to
every prime `p` (`[Fact p.Prime]`), matching [CarmosinoImpagliazzoKabanetsKolokolova2016, Section
3.1, Theorem 3.6, pp. 10:11-10:13]:

1. **Extension degree (`primeFieldDegree p n`):** `max 1 (Nat.clog p n)`, guaranteeing
   `n ≤ p ^ e ≤ p * n` (for `1 ≤ n`) and `e ≤ n`.
2. **Computable minimal irreducible modulus (`leastIrreducibleMod p e`):** encodes monic degree-`e`
   polynomials over `ZMod p` by base-`p` codes `code < p ^ e` via `Cslib.Radix.baseDigits`, tests
   irreducibility by trial division against monic divisors of degree `1 ≤ d ≤ e / 2` using Horner
   modular reduction, and selects the least irreducible code (`leastIrreducibleCodeMod p e`).
3. **Explicit field `PrimeExtField p e`:** `AdjoinRoot (leastIrreducibleMod p e)` with its power
   basis `PrimeExtField.basis`, additive coordinate equivalence
   `PrimeExtField.equivVec : PrimeExtField p e ≃+ (Fin e → ZMod p)`, and explicit numbering
   `PrimeExtField.equivFin : PrimeExtField p e ≃ Fin (p ^ e)`.
4. **All-prime NW design (`Design.primePolynomial p n ℓ`) and polynomial-time cell lookup:**
   instantiates `Design.bitPolynomial` with `seedLength ≤ p * n ^ 2` and overlap `≤ ℓ - 1`, and
   certifies `ComputableInPolyTime` Horner evaluation (`primePolyBlockCell`) agreeing with the
   sorted block cells of `Design.primePolynomial p n ℓ`.

## Main definitions

* `Cslib.Crypto.PRG.NisanWigderson.primeFieldDegree`: extension degree `max 1 ⌈log_p n⌉`.
* `Cslib.Crypto.PRG.NisanWigderson.monicPolyMod`,
  `Cslib.Crypto.PRG.NisanWigderson.isIrreducibleCodeMod`,
  `Cslib.Crypto.PRG.NisanWigderson.leastIrreducibleCodeMod`,
  `Cslib.Crypto.PRG.NisanWigderson.leastIrreducibleMod`: base-`p` monic polynomial coding,
  trial-division irreducibility test, and lexicographically least monic irreducible polynomial.
* `Cslib.Crypto.PRG.NisanWigderson.PrimeExtField`: explicit field `GF(p^e)` with `basis`,
  `equivVec`, and `equivFin`.
* `Cslib.Crypto.PRG.NisanWigderson.primeFieldPoints`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.primePolynomial`: all-prime bit-indexed NW design.
* `Cslib.Crypto.PRG.NisanWigderson.primePolyBlockCell`: polynomial-time row-indexed cell evaluator
  for `Design.primePolynomial`.

## Main results

* `Cslib.Crypto.PRG.NisanWigderson.le_pow_primeFieldDegree`,
  `Cslib.Crypto.PRG.NisanWigderson.pow_primeFieldDegree_le`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.seedLength_primePolynomial_le`: size bounds
  `n ≤ p ^ e ≤ p * n` and `n * p ^ e ≤ p * n ^ 2`.
* `Cslib.Crypto.PRG.NisanWigderson.isIrreducibleCodeMod_iff`,
  `Cslib.Crypto.PRG.NisanWigderson.irreducible_leastIrreducibleMod`,
  `Cslib.Crypto.PRG.NisanWigderson.natDegree_leastIrreducibleMod`,
  `Cslib.Crypto.PRG.NisanWigderson.leastIrreducibleCodeMod_minimal`: exact correctness and
  minimality of trial-division irreducible modulus search.
* `Cslib.Crypto.PRG.NisanWigderson.PrimeExtField.equivVec_bitPoly`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.mem_block_primePolynomial_iff`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.restrict_primePolynomial`: linear `ZMod p` coordinate
  characterization of `Design.primePolynomial` for `AC⁰[p]` circuits.
* `Cslib.Crypto.PRG.NisanWigderson.primePolyBlockCell_eq`,
  `Cslib.Crypto.PRG.NisanWigderson.computableInPolyTime_primePolyBlockCell`: exact block-cell
  bridge and multi-tape polynomial-time certificate.

## Notation

Registers scoped `grind` rules in `Cslib.Crypto.PRG.NisanWigderson` for `primeFieldDegree`,
`monicPolyMod`, `leastIrreducibleMod`, and `primePolyBlockCell`. Activate them with
`open scoped Cslib.Crypto.PRG.NisanWigderson`.

## References

* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning Algorithms from Natural
  Proofs*, CCC 2016][CarmosinoImpagliazzoKabanetsKolokolova2016], Section 3.1, Theorem 3.6,
  pp. 10:11-10:13.
* [N. Nisan, A. Wigderson, *Hardness vs Randomness*, JCSS 1994][NisanWigderson1994].
* Builds on `CslibFrontier.Foundations.Data.Nat.Radix.Digit` (Karn Seth),
  `CslibFrontier.Foundations.Data.Nat.Log` (Bolton Bailey),
  `CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomialCount` (The Tau Ceti
  contributors, Brandon Weeks),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BaseDigits`
  (Phillipp Schoppmann),
  `CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`
  (Erik Demaine), and `CslibFrontier.Foundations.Data.BitString.Binary` (Renfei Zhou).
-/

public section

namespace Cslib.Crypto.PRG.NisanWigderson

open Cslib Cslib.BitString Cslib.Radix Finset Polynomial
open Turing.MultiTapeTM

/-! ### Prime-field extension degree -/

/-- Extension degree `e = max 1 ⌈log_p n⌉` for `n` rows over `GF(p^e)`: the least positive `e`
with `n ≤ p ^ e`. -/
@[expose] def primeFieldDegree (p n : ℕ) : ℕ :=
  max 1 (Nat.clog p n)

/-- At `p = 2`, `primeFieldDegree` recovers `binaryFieldDegree`. -/
@[simp, scoped grind =]
theorem primeFieldDegree_two (n : ℕ) : primeFieldDegree 2 n = binaryFieldDegree n :=
  rfl

/-- `primeFieldDegree p n` is always positive. -/
theorem primeFieldDegree_pos (p n : ℕ) : 0 < primeFieldDegree p n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

scoped grind_pattern primeFieldDegree_pos => primeFieldDegree p n

/-- `primeFieldDegree p n` is always nonzero. -/
theorem primeFieldDegree_ne_zero (p n : ℕ) : primeFieldDegree p n ≠ 0 :=
  (primeFieldDegree_pos p n).ne'

/-- `GF(p^e)` has at least `n` elements whenever `1 < p`. -/
theorem le_pow_primeFieldDegree {p : ℕ} (hp : 1 < p) (n : ℕ) :
    n ≤ p ^ primeFieldDegree p n :=
  (Nat.le_pow_clog hp n).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

/-- `GF(p^e)` has at most `p * n` elements for `1 ≤ n` and `1 < p`. -/
theorem pow_primeFieldDegree_le {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) :
    p ^ primeFieldDegree p n ≤ p * n := by
  rcases hn.eq_or_lt with rfl | hn
  · simp [primeFieldDegree]
  · exact (congrArg (p ^ ·) (max_eq_right (Nat.clog_pos hp hn))).trans_le
      (Nat.pow_clog_le_mul hp (by omega))

/-- The degree `primeFieldDegree p n` is at most `n` for `1 ≤ n` and `1 < p`. -/
theorem primeFieldDegree_le_self {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) :
    primeFieldDegree p n ≤ n :=
  max_le hn (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp n)))

/-- `primeFieldDegree p n` is computable in polynomial time on unary `n`. -/
theorem computableInPolyTime_primeFieldDegree (p : ℕ) {α : Type} {input : α ↪ List Bool}
    {N : α → ℕ} (hN : ComputableInPolyTime N input encUnary) :
    ComputableInPolyTime (fun x => primeFieldDegree p (N x)) input encUnary := by
  have hclog := (ComputableInPolyTime.unary_clog_const p).comp hN
  unfold primeFieldDegree
  polytime

/-- `p ^ primeFieldDegree p n` is computable in polynomial time in unary for fixed `p`. -/
theorem computableInPolyTime_pow_primeFieldDegree (p : ℕ) {α : Type} {input : α ↪ List Bool}
    {N : α → ℕ} (hN : ComputableInPolyTime N input encUnary) :
    ComputableInPolyTime (fun x => p ^ primeFieldDegree p (N x)) input encUnary := by
  have heq : (fun x => p ^ primeFieldDegree p (N x)) =
      fun x => if Nat.clog p (N x) = 0 then p else p ^ Nat.clog p (N x) := funext fun x => by
    unfold primeFieldDegree
    rcases Nat.eq_zero_or_pos (Nat.clog p (N x)) with h | h
    · simp [h]
    · simp [h.ne', max_eq_right (Nat.succ_le_of_lt h)]
  rw [heq]
  have hclog := (ComputableInPolyTime.unary_clog_const p).comp hN
  have hpow := ComputableInPolyTime.unary_pow_clog_const hN p p
  polytime

/-! ### Base-`p` monic polynomials and modular coefficient arithmetic -/

/-- The monic degree-`d` polynomial over `ZMod p` whose `d` lower coefficients are the base-`p`
digits of `code`. -/
@[expose] noncomputable def monicPolyMod (p d code : ℕ) : (ZMod p)[X] :=
  ofNatCoeffList p (baseDigits p d code ++ [1])

/-- Every `monicPolyMod p d code` is monic of exact degree `d` when `ZMod p` is nontrivial. -/
private theorem monic_and_natDegree_monicPolyMod {p : ℕ} [Nontrivial (ZMod p)] (d code : ℕ) :
    (monicPolyMod p d code).Monic ∧ (monicPolyMod p d code).natDegree = d := by
  have hmap : ((baseDigits p d code ++ [1]).map (Nat.cast : ℕ → ZMod p)) =
      (baseDigits p d code).map (Nat.cast : ℕ → ZMod p) ++ [1] := by simp
  have h := monic_ofCoeffList_append_one ((baseDigits p d code).map (Nat.cast : ℕ → ZMod p))
  rw [monicPolyMod, ofNatCoeffList, hmap]
  simpa [length_baseDigits] using h

/-- `monicPolyMod p d code` is monic. -/
theorem monic_monicPolyMod {p : ℕ} [Nontrivial (ZMod p)] (d code : ℕ) :
    (monicPolyMod p d code).Monic :=
  (monic_and_natDegree_monicPolyMod d code).1

/-- `monicPolyMod p d code` has degree `d`. -/
@[simp, scoped grind =]
theorem natDegree_monicPolyMod {p : ℕ} [Nontrivial (ZMod p)] (d code : ℕ) :
    (monicPolyMod p d code).natDegree = d :=
  (monic_and_natDegree_monicPolyMod d code).2

private theorem coeff_ofNatCoeffList (p : ℕ) (l : List ℕ) (i : ℕ) :
    (ofNatCoeffList p l).coeff i = (l.getD i 0 : ZMod p) := by
  rw [ofNatCoeffList, coeff_ofCoeffList]
  simpa only [Nat.cast_zero] using List.getD_map (l := l) (n := i) (d := 0) (Nat.cast : ℕ → ZMod p)

/-- Every monic polynomial of degree `d` over `ZMod p` equals `monicPolyMod p d code` for some
`code < p ^ d`. -/
theorem exists_monicPolyMod_eq {p d : ℕ} [NeZero p] {g : (ZMod p)[X]}
    (hm : g.Monic) (hd : g.natDegree = d) :
    ∃ code < p ^ d, monicPolyMod p d code = g := by
  obtain ⟨code, hcode, hdig⟩ := exists_baseDigits_eq (B := p) (L := d)
    (fun i : Fin d => (g.coeff i.val).val) fun i => ZMod.val_lt _
  refine ⟨code, hcode, ?_⟩
  ext i
  rw [monicPolyMod, coeff_ofNatCoeffList]
  rcases lt_trichotomy i d with hi | rfl | hi
  · have hget : (baseDigits p d code ++ [1]).getD i 0 = (baseDigits p d code).getD i 0 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simpa [length_baseDigits] using hi)]
    rw [hget, hdig ⟨i, hi⟩, ZMod.natCast_zmod_val]
  · have hget : (baseDigits p i code ++ [1]).getD i 0 = 1 := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget, Nat.cast_one, ← hd, hm.coeff_natDegree]
  · have hget : (baseDigits p d code ++ [1]).getD i 0 = 0 :=
      List.getD_eq_default _ _ (by simp; omega)
    rw [hget, Nat.cast_zero, coeff_eq_zero_of_natDegree_lt (hd ▸ hi)]

/-- Multiplication by `X` modulo the monic polynomial with lower coefficients `gl` over `ZMod p`,
returning a coefficient list of length `gl.length` with entries `< p`. -/
private def mulXModP (p : ℕ) (gl r : List ℕ) : List ℕ :=
  (List.range gl.length).map fun i =>
    ((if i = 0 then 0 else r.getD (i - 1) 0) +
      (p - r.getD (gl.length - 1) 0 % p) * gl.getD i 0) % p

/-- Adding a constant `c` modulo `p` to a polynomial coefficient list (reducing every entry mod
`p`). -/
private def addConstModP (p c : ℕ) (r : List ℕ) : List ℕ :=
  (List.range r.length).map fun i =>
    if i = 0 then (r.getD 0 0 + c) % p else r.getD i 0 % p

/-- Adding `c * a` to `acc` coordinatewise modulo `p` on length `acc.length`. -/
private def addScaledModP (p c : ℕ) (a acc : List ℕ) : List ℕ :=
  (List.range acc.length).map fun i => (acc.getD i 0 + c * a.getD i 0) % p

/-- Horner remainder of `fl` modulo the monic polynomial with lower coefficients `gl` over
`ZMod p`. -/
private def remModP (p : ℕ) (gl fl : List ℕ) : List ℕ :=
  fl.reverse.foldl (fun acc c => addConstModP p c (mulXModP p gl acc))
    (List.replicate gl.length 0)

/-- Horner product of `a` and `b` modulo the monic polynomial with lower coefficients `gl` over
`ZMod p`. -/
private def mulModP (p : ℕ) (gl a b : List ℕ) : List ℕ :=
  b.reverse.foldl (fun acc c => addScaledModP p c a (mulXModP p gl acc))
    (List.replicate gl.length 0)

/-- Horner evaluation of the bit-coefficient polynomial `bits` at `x` modulo `gl` over `ZMod p`. -/
private def hornerBitPolyModP (p : ℕ) (gl x : List ℕ) (bits : List Bool) : List ℕ :=
  bits.reverse.foldl
    (fun acc b =>
      let shifted := mulModP p gl acc x
      if b then addConstModP p 1 shifted else shifted)
    (List.replicate gl.length 0)

@[local simp]
private theorem length_mulXModP (p : ℕ) (gl r : List ℕ) :
    (mulXModP p gl r).length = gl.length := by
  simp [mulXModP]

@[local simp]
private theorem length_addConstModP (p c : ℕ) (r : List ℕ) :
    (addConstModP p c r).length = r.length := by
  simp [addConstModP]

@[local simp]
private theorem length_addScaledModP (p c : ℕ) (a acc : List ℕ) :
    (addScaledModP p c a acc).length = acc.length := by
  simp [addScaledModP]

private theorem mem_addConstModP_lt {p : ℕ} (hp : 0 < p) (c : ℕ) (r : List ℕ) :
    ∀ a ∈ addConstModP p c r, a < p := by
  intro a ha
  simp only [addConstModP, List.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  split_ifs <;> exact Nat.mod_lt _ hp

private theorem mem_addScaledModP_lt {p : ℕ} (hp : 0 < p) (c : ℕ) (a acc : List ℕ) :
    ∀ x ∈ addScaledModP p c a acc, x < p := by
  intro x hx
  simp only [addScaledModP, List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact Nat.mod_lt _ hp

private theorem ofNatCoeffList_cons (p c : ℕ) (l : List ℕ) :
    ofNatCoeffList p (c :: l) = C (c : ZMod p) + X * ofNatCoeffList p l := by
  simp [ofNatCoeffList, ofCoeffList_cons]

private theorem ofNatCoeffList_mulXModP {p : ℕ} [NeZero p] {gl r : List ℕ}
    (hgl : 0 < gl.length) (hr : r.length = gl.length) :
    ofNatCoeffList p (mulXModP p gl r) =
      X * ofNatCoeffList p r -
        C (r.getD (gl.length - 1) 0 : ZMod p) * ofNatCoeffList p (gl ++ [1]) := by
  ext i
  rw [coeff_ofNatCoeffList, coeff_sub, coeff_C_mul, coeff_ofNatCoeffList]
  rcases lt_trichotomy i gl.length with hi | rfl | hi
  · have hget : (mulXModP p gl r).getD i 0 =
        ((if i = 0 then 0 else r.getD (i - 1) 0) +
          (p - r.getD (gl.length - 1) 0 % p) * gl.getD i 0) % p := by
      simp [mulXModP, List.getD_eq_getElem?_getD, hi]
    have hgl_i : (gl ++ [1]).getD i 0 = gl.getD i 0 := by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hi]
    rw [hget, hgl_i, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_sub_mod_eq_neg]
    cases i with
    | zero => simp [sub_eq_add_neg]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        coeff_X_mul, coeff_ofNatCoeffList]
      ring
  · have h1 : (mulXModP p gl r).getD gl.length 0 = 0 := List.getD_eq_default _ _ (by simp)
    have h2 : (gl ++ [1]).getD gl.length 0 = 1 := by simp [List.getD_eq_getElem?_getD]
    obtain ⟨d, hd⟩ : ∃ d, gl.length = d + 1 := ⟨gl.length - 1, by omega⟩
    rw [h1, h2, Nat.cast_zero, Nat.cast_one, mul_one, hd, coeff_X_mul, coeff_ofNatCoeffList,
      Nat.add_sub_cancel, sub_self]
  · have h1 : (mulXModP p gl r).getD i 0 = 0 := List.getD_eq_default _ _ (by simp; omega)
    have h2 : (gl ++ [1]).getD i 0 = 0 := List.getD_eq_default _ _ (by simp; omega)
    cases i with
    | zero => omega
    | succ k =>
      rw [h1, h2, coeff_X_mul, coeff_ofNatCoeffList, List.getD_eq_default _ _ (by omega)]
      simp

private theorem ofNatCoeffList_addConstModP {p : ℕ} (c : ℕ) {r : List ℕ} (hr : 0 < r.length) :
    ofNatCoeffList p (addConstModP p c r) = ofNatCoeffList p r + C (c : ZMod p) := by
  ext i
  rw [coeff_ofNatCoeffList, coeff_add, coeff_ofNatCoeffList, coeff_C]
  by_cases hi : i < r.length
  · rw [show (addConstModP p c r).getD i 0 =
        if i = 0 then (r.getD 0 0 + c) % p else r.getD i 0 % p by
      simp [addConstModP, List.getD_eq_getElem?_getD, hi]]
    cases i <;> simp [ZMod.natCast_mod]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    simp [show i ≠ 0 by omega]

private theorem ofNatCoeffList_addScaledModP {p : ℕ} (c : ℕ) {a acc : List ℕ}
    (h : a.length ≤ acc.length) :
    ofNatCoeffList p (addScaledModP p c a acc) =
      ofNatCoeffList p acc + C (c : ZMod p) * ofNatCoeffList p a := by
  ext i
  rw [coeff_ofNatCoeffList, coeff_add, coeff_C_mul, coeff_ofNatCoeffList, coeff_ofNatCoeffList]
  by_cases hi : i < acc.length
  · rw [show (addScaledModP p c a acc).getD i 0 = (acc.getD i 0 + c * a.getD i 0) % p by
      simp [addScaledModP, List.getD_eq_getElem?_getD, hi],
      ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]
    simp

private theorem remModP_spec {p : ℕ} [NeZero p] {gl : List ℕ} (hgl : 0 < gl.length) (fl : List ℕ) :
    (remModP p gl fl).length = gl.length ∧ (∀ a ∈ remModP p gl fl, a < p) ∧
      AdjoinRoot.mk (ofNatCoeffList p (gl ++ [1])) (ofNatCoeffList p (remModP p gl fl)) =
        AdjoinRoot.mk (ofNatCoeffList p (gl ++ [1])) (ofNatCoeffList p fl) := by
  induction fl with
  | nil =>
    exact ⟨by simp [remModP], by simp [remModP, NeZero.pos p],
      by simp [remModP, ofNatCoeffList]⟩
  | cons c fl ih =>
    obtain ⟨hlen, _, hmk⟩ := ih
    rw [show remModP p gl (c :: fl) = addConstModP p c (mulXModP p gl (remModP p gl fl)) by
      simp [remModP, List.reverse_cons, List.foldl_append]]
    refine ⟨by simp, mem_addConstModP_lt (NeZero.pos p) _ _, ?_⟩
    rw [ofNatCoeffList_addConstModP c (by simpa using hgl),
      ofNatCoeffList_mulXModP hgl hlen, ofNatCoeffList_cons]
    simp only [map_add, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, hmk]
    ring

private theorem remModP_any_ne_zero_iff {p : ℕ} [Fact p.Prime] {gl : List ℕ} (hgl : 0 < gl.length)
    (fl : List ℕ) :
    (remModP p gl fl).any (· != 0) = true ↔
      ¬ ofNatCoeffList p (gl ++ [1]) ∣ ofNatCoeffList p fl := by
  obtain ⟨hlen, hlt, hmk⟩ := remModP_spec (p := p) hgl fl
  have hmon : (ofNatCoeffList p (gl ++ [1])).Monic ∧
      (ofNatCoeffList p (gl ++ [1])).natDegree = gl.length := by
    rw [ofNatCoeffList, List.map_append, List.map_singleton, Nat.cast_one]
    simpa using monic_ofCoeffList_append_one (gl.map (Nat.cast : ℕ → ZMod p))
  have hdeg : (ofNatCoeffList p (remModP p gl fl)).degree <
      (ofNatCoeffList p (gl ++ [1])).degree := by
    rw [degree_eq_natDegree hmon.1.ne_zero, hmon.2, ← hlen]
    simpa [ofNatCoeffList] using
      degree_ofCoeffList_lt ((remModP p gl fl).map (Nat.cast : ℕ → ZMod p))
  have hrem : ofNatCoeffList p (remModP p gl fl) =
      ofNatCoeffList p fl %ₘ ofNatCoeffList p (gl ++ [1]) := by
    simpa only [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hmon.1).2 hdeg] using
      congrArg (AdjoinRoot.modByMonicHom hmon.1) hmk
  rw [← modByMonic_eq_zero_iff_dvd hmon.1, ← hrem]
  simp only [List.any_eq_true, bne_iff_ne, ne_eq]
  refine ⟨fun ⟨a, ha, ha0⟩ hzero => ?_, fun hne => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hc := congrArg (·.coeff i) hzero
    rw [coeff_ofNatCoeffList, List.getD_eq_getElem _ _ hi, coeff_zero] at hc
    exact ha0 ((ZMod.val_natCast_of_lt (hlt _ ha)).symm.trans (by simp [hc]))
  · by_contra hall
    push Not at hall
    apply hne
    ext i
    rw [coeff_ofNatCoeffList, coeff_zero]
    by_cases hi : i < (remModP p gl fl).length
    · rw [List.getD_eq_getElem _ _ hi, hall _ (List.getElem_mem hi), Nat.cast_zero]
    · rw [List.getD_eq_default _ _ (by omega), Nat.cast_zero]

private theorem mulModP_spec {p : ℕ} [NeZero p] {gl a : List ℕ}
    (hgl : 0 < gl.length) (ha : a.length ≤ gl.length) (b : List ℕ) :
    (mulModP p gl a b).length = gl.length ∧ (∀ x ∈ mulModP p gl a b, x < p) ∧
      AdjoinRoot.mk (ofNatCoeffList p (gl ++ [1])) (ofNatCoeffList p (mulModP p gl a b)) =
        AdjoinRoot.mk (ofNatCoeffList p (gl ++ [1]))
          (ofNatCoeffList p a * ofNatCoeffList p b) := by
  induction b with
  | nil =>
    exact ⟨by simp [mulModP], by simp [mulModP, NeZero.pos p],
      by simp [mulModP, ofNatCoeffList]⟩
  | cons c b ih =>
    obtain ⟨hlen, _, hmk⟩ := ih
    rw [show mulModP p gl a (c :: b) =
        addScaledModP p c a (mulXModP p gl (mulModP p gl a b)) by
      simp [mulModP, List.reverse_cons, List.foldl_append]]
    refine ⟨by simp, mem_addScaledModP_lt (NeZero.pos p) _ _ _, ?_⟩
    rw [ofNatCoeffList_addScaledModP c (by simpa using ha),
      ofNatCoeffList_mulXModP hgl hlen, ofNatCoeffList_cons]
    simp only [map_add, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, hmk]
    ring

private theorem hornerBitPolyModP_spec {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} {gl x : List ℕ}
    (hg : g = ofNatCoeffList p (gl ++ [1])) (hgl : 0 < gl.length)
    (bits : List Bool) :
    (hornerBitPolyModP p gl x bits).length = gl.length ∧
      (∀ a ∈ hornerBitPolyModP p gl x bits, a < p) ∧
      AdjoinRoot.mk g (ofNatCoeffList p (hornerBitPolyModP p gl x bits)) =
        ∑ t ∈ Finset.range bits.length,
          if bits.getD t false then (AdjoinRoot.mk g (ofNatCoeffList p x)) ^ t else 0 := by
  subst hg
  set α := AdjoinRoot.mk (ofNatCoeffList p (gl ++ [1])) (ofNatCoeffList p x)
  induction bits with
  | nil =>
    refine ⟨by simp [hornerBitPolyModP], by simp [hornerBitPolyModP, NeZero.pos p], ?_⟩
    simp only [hornerBitPolyModP, List.reverse_nil, List.foldl_nil, List.length_nil,
      Finset.range_zero, Finset.sum_empty]
    rw [show ofNatCoeffList p (List.replicate gl.length 0) = 0 by
      simp [ofNatCoeffList, List.map_replicate], map_zero]
  | cons b bits ih =>
    obtain ⟨hlen, _, hmk⟩ := ih
    obtain ⟨hmlen, hmlt, hmmk⟩ := mulModP_spec (p := p) hgl (le_of_eq hlen) x
    have hstep : hornerBitPolyModP p gl x (b :: bits) =
        if b then addConstModP p 1 (mulModP p gl (hornerBitPolyModP p gl x bits) x)
        else mulModP p gl (hornerBitPolyModP p gl x bits) x := by
      simp [hornerBitPolyModP, List.reverse_cons, List.foldl_append]
    have hsum :
        (∑ t ∈ Finset.range (b :: bits).length,
          if (b :: bits).getD t false then α ^ t else 0) =
          (if b then 1 else 0) +
            (∑ t ∈ Finset.range bits.length, if bits.getD t false then α ^ t else 0) * α := by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [pow_zero, List.getD_cons_zero, List.getD_cons_succ, Finset.sum_mul, ite_mul,
        zero_mul, pow_succ, add_comm]
    rw [hstep]
    cases b with
    | false =>
      refine ⟨hmlen, hmlt, ?_⟩
      rw [ite_eq_right Bool.false_ne_true, hmmk, map_mul, hmk, hsum]
      simp [α]
    | true =>
      refine ⟨by simpa using hmlen, mem_addConstModP_lt (NeZero.pos p) 1 _, ?_⟩
      rw [ite_eq_left rfl, ofNatCoeffList_addConstModP 1 (by omega), map_add, hmmk, map_mul, hmk,
        hsum]
      simp [add_comm, α]

/-! ### Trial-division irreducibility search and `leastIrreducibleMod` -/

/-- Bounded power `min (p ^ d) bound`, staying at most `bound` at every step for unary polytime. -/
private def powCap (p bound d : ℕ) : ℕ :=
  (List.range d).foldl (fun acc _ => min (acc * p) bound) (min 1 bound)

private theorem powCap_eq_pow {p bound d : ℕ} (hp : 0 < p) (h : p ^ d ≤ bound) :
    powCap p bound d = p ^ d := by
  induction d with
  | zero =>
    have h1 : 1 ≤ bound := by simpa using h
    simp [powCap, min_eq_left h1]
  | succ d ih =>
    have hprev : p ^ d ≤ bound :=
      (Nat.le_mul_of_pos_right _ hp).trans (by rwa [pow_succ] at h)
    rw [powCap, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change min (powCap p bound d * p) bound = p ^ (d + 1)
    rw [ih hprev, ← pow_succ, min_eq_left h]

/-- Bounded base-`p` Horner decoding `min (Nat.ofDigits p l) bound`. -/
private def ofDigitsCap (p bound : ℕ) (l : List ℕ) : ℕ :=
  l.reverse.foldl (fun acc d => min (d + p * acc) bound) 0

private theorem ofDigitsCap_replicate_zero (p bound k : ℕ) :
    ofDigitsCap p bound (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ofDigitsCap, List.reverse_replicate, List.replicate_succ, List.foldl_cons]
    simpa [ofDigitsCap, List.reverse_replicate] using ih

private theorem ofDigitsCap_eq_ofDigits {p bound : ℕ} (l : List ℕ)
    (hl : ∀ a ∈ l, a < p) (hb : p ^ l.length ≤ bound) :
    ofDigitsCap p bound l = Nat.ofDigits p l := by
  induction l with
  | nil => simp [ofDigitsCap]
  | cons a l ih =>
    have hl' : ∀ x ∈ l, x < p := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hp : 0 < p := Nat.zero_lt_of_lt (hl a List.mem_cons_self)
    have hb' : p ^ l.length ≤ bound :=
      (Nat.le_mul_of_pos_right _ hp).trans (by simpa [List.length_cons, pow_succ] using hb)
    have hle : a + p * Nat.ofDigits p l ≤ bound := by
      simpa [Nat.ofDigits_cons] using
        (Nat.ofDigits_lt_base_pow_length_of_pos (a :: l) hl).le.trans hb
    rw [ofDigitsCap, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change min (a + p * ofDigitsCap p bound l) bound = a + p * Nat.ofDigits p l
    rw [ih hl' hb', min_eq_left hle]

/-- Trial-division irreducibility test with explicit unary search cap `bound` (used with
`bound = p ^ e`). -/
private def isIrreducibleCodeModAux (p bound e code : ℕ) : Bool :=
  decide (1 ≤ e) &&
    (List.range (e / 2)).all fun d0 =>
      let d := d0 + 1
      (List.range (powCap p bound d)).all fun divCode =>
        (remModP p (baseDigits p d divCode) (baseDigits p e code ++ [1])).any (· != 0)

/-- Trial-division irreducibility test for the monic degree-`e` polynomial `monicPolyMod p e code`
over `ZMod p`. -/
def isIrreducibleCodeMod (p e code : ℕ) : Bool :=
  isIrreducibleCodeModAux p (p ^ e) e code

/-- Trial division decides irreducibility of `monicPolyMod p e code` for every prime `p`. -/
theorem isIrreducibleCodeMod_iff {p : ℕ} [Fact p.Prime] (e code : ℕ) :
    isIrreducibleCodeMod p e code = true ↔ Irreducible (monicPolyMod p e code) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  unfold isIrreducibleCodeMod isIrreducibleCodeModAux
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [Nat.not_le_of_lt Nat.zero_lt_one, false_and, false_iff]
    have hmap : ((baseDigits p 0 code ++ [1]).map (Nat.cast : ℕ → ZMod p)) = [1] := by
      rw [baseDigits_zero, List.nil_append, List.map_singleton, Nat.cast_one]
    have hone : monicPolyMod p 0 code = 1 := by
      rw [monicPolyMod, ofNatCoeffList, hmap, ofCoeffList_singleton, map_one]
    rw [hone]
    exact not_irreducible_one
  have hmon := monic_monicPolyMod (p := p) e code
  have hdeg : (monicPolyMod p e code).natDegree = e := natDegree_monicPolyMod e code
  rw [irreducible_iff_lt_natDegree_lt hmon.ne_zero
    (not_isUnit_of_natDegree_pos _ (by omega)), hdeg]
  have he1 : 1 ≤ e := he
  simp only [he1, true_and]
  constructor
  · intro h q hq hdq hdvd
    rw [Finset.mem_Ioc] at hdq
    obtain ⟨divCode, hdivCode, hq_eq⟩ := exists_monicPolyMod_eq hq rfl
    rw [← hq_eq] at hdvd
    have hpow : p ^ q.natDegree ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    have htest := h (q.natDegree - 1) (by omega) divCode
    rw [show q.natDegree - 1 + 1 = q.natDegree by omega, powCap_eq_pow (by omega) hpow] at htest
    have hrem := (remModP_any_ne_zero_iff (p := p)
      (by simp [length_baseDigits]; omega) _).1 (htest hdivCode)
    exact hrem hdvd
  · intro h d0 hd0 divCode hdivCode
    have hpow : p ^ (d0 + 1) ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    rw [powCap_eq_pow (by omega) hpow] at hdivCode
    rw [remModP_any_ne_zero_iff (p := p) (by simp [length_baseDigits])]
    exact h (monicPolyMod p (d0 + 1) divCode) (monic_monicPolyMod (d0 + 1) divCode)
      (Finset.mem_Ioc.mpr ⟨by simp, by simp; omega⟩)

/-- Bounded search for the least irreducible monic polynomial code of degree `e` below `bound`. -/
private def leastIrreducibleCodeModAux (p bound e : ℕ) : ℕ :=
  ((List.range bound).find? (isIrreducibleCodeModAux p bound e)).getD 0

/-- The least base-`p` code `< p ^ e` of a monic irreducible degree-`e` polynomial over
`ZMod p`. -/
def leastIrreducibleCodeMod (p e : ℕ) : ℕ :=
  leastIrreducibleCodeModAux p (p ^ e) e

private theorem exists_monic_irreducible_mod {p : ℕ} [Fact p.Prime] {e : ℕ} (he : e ≠ 0) :
    ∃ g : (ZMod p)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = e := by
  have hpow := Nat.one_lt_pow he (Fact.out : p.Prime).one_lt
  have hcount := (Nat.totient_pos.mpr (Nat.sub_pos_of_lt hpow)).ne'
  rw [← Nat.card_zmod p, totient_eq_mul_ncard_isPrimitivePolynomial (ZMod p)
    (Nat.pos_of_ne_zero he)] at hcount
  obtain ⟨g, hg, hd⟩ := Set.nonempty_of_ncard_ne_zero (right_ne_zero_of_mul hcount)
  exact ⟨g, hg.monic, hg.irreducible, hd⟩

private theorem find?_leastIrreducibleCodeMod_spec {p : ℕ} [Fact p.Prime] {e : ℕ} (he : e ≠ 0) :
    ∃ c < p ^ e,
      (List.range (p ^ e)).find? (isIrreducibleCodeModAux p (p ^ e) e) = some c ∧
      Irreducible (monicPolyMod p e c) ∧
      ∀ c' < c, ¬ Irreducible (monicPolyMod p e c') := by
  obtain ⟨g, hmon, hirr, hdeg⟩ := exists_monic_irreducible_mod (p := p) he
  obtain ⟨c0, hc0, rfl⟩ := exists_monicPolyMod_eq hmon hdeg
  have hsome : ∃ c, (List.range (p ^ e)).find? (isIrreducibleCodeModAux p (p ^ e) e) = some c := by
    cases hf : (List.range (p ^ e)).find? (isIrreducibleCodeModAux p (p ^ e) e) with
    | some c => exact ⟨c, rfl⟩
    | none =>
      have hnone := List.find?_eq_none.mp hf c0 (List.mem_range.mpr hc0)
      exact (hnone ((isIrreducibleCodeMod_iff e c0).mpr hirr)).elim
  obtain ⟨c, hc⟩ := hsome
  rw [List.find?_eq_some_iff_getElem] at hc
  obtain ⟨hpred, idx, hidx, hget, hmin⟩ := hc
  have hidx_lt : idx < p ^ e := by simpa using hidx
  have hceq : c = idx := by simpa [List.getElem_range] using hget.symm
  subst hceq
  refine ⟨c, hidx_lt, ?_, (isIrreducibleCodeMod_iff e c).mp hpred, fun c' hc' hirr' => ?_⟩
  · exact List.find?_eq_some_iff_getElem.mpr ⟨hpred, c, hidx, hget, hmin⟩
  · have hfalse := hmin c' hc'
    simp only [List.getElem_range, Bool.not_eq_true'] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans ((isIrreducibleCodeMod_iff e c').mpr hirr'))

/-- For `e ≠ 0`, `leastIrreducibleCodeMod p e < p ^ e`. -/
theorem leastIrreducibleCodeMod_lt {p : ℕ} [Fact p.Prime] {e : ℕ} (he : e ≠ 0) :
    leastIrreducibleCodeMod p e < p ^ e := by
  obtain ⟨c, hc, hfind, -, -⟩ := find?_leastIrreducibleCodeMod_spec (p := p) he
  simpa [leastIrreducibleCodeMod, leastIrreducibleCodeModAux, hfind] using hc

/-- For `e ≠ 0`, `monicPolyMod p e (leastIrreducibleCodeMod p e)` is irreducible. -/
theorem irreducible_monicPolyMod_leastIrreducibleCodeMod {p : ℕ} [Fact p.Prime] {e : ℕ}
    (he : e ≠ 0) : Irreducible (monicPolyMod p e (leastIrreducibleCodeMod p e)) := by
  obtain ⟨c, -, hfind, hirr, -⟩ := find?_leastIrreducibleCodeMod_spec (p := p) he
  simpa [leastIrreducibleCodeMod, leastIrreducibleCodeModAux, hfind] using hirr

/-- Minimality: no code smaller than `leastIrreducibleCodeMod p e` yields an irreducible monic
degree-`e` polynomial over `ZMod p`. -/
theorem leastIrreducibleCodeMod_minimal {p : ℕ} [Fact p.Prime] {e : ℕ} (he : e ≠ 0)
    {c : ℕ} (hc : c < leastIrreducibleCodeMod p e) : ¬ Irreducible (monicPolyMod p e c) := by
  obtain ⟨c0, -, hfind, -, hmin⟩ := find?_leastIrreducibleCodeMod_spec (p := p) he
  rw [leastIrreducibleCodeMod, leastIrreducibleCodeModAux, hfind, Option.getD_some] at hc
  exact hmin c hc

/-- The lexicographically least monic irreducible degree-`e` polynomial over `ZMod p`
(`X` when `e = 0`). -/
@[expose] noncomputable def leastIrreducibleMod (p e : ℕ) : (ZMod p)[X] :=
  if e = 0 then X else monicPolyMod p e (leastIrreducibleCodeMod p e)

/-- At `e = 0`, `leastIrreducibleMod p 0` is `X`. -/
@[simp, scoped grind =]
theorem leastIrreducibleMod_zero (p : ℕ) : leastIrreducibleMod p 0 = X :=
  rfl

/-- `leastIrreducibleMod p e` is monic for every degree `e`. -/
theorem monic_leastIrreducibleMod {p : ℕ} [Nontrivial (ZMod p)] (e : ℕ) :
    (leastIrreducibleMod p e).Monic := by
  rcases eq_or_ne e 0 with rfl | he
  · exact monic_X
  · simp [leastIrreducibleMod, he, monic_monicPolyMod]

/-- `leastIrreducibleMod p e` is irreducible for every degree `e`. -/
theorem irreducible_leastIrreducibleMod {p : ℕ} [Fact p.Prime] (e : ℕ) :
    Irreducible (leastIrreducibleMod p e) := by
  rcases eq_or_ne e 0 with rfl | he
  · exact irreducible_X
  · simp [leastIrreducibleMod, he, irreducible_monicPolyMod_leastIrreducibleCodeMod he]

/-- For `e ≠ 0`, `leastIrreducibleMod p e` has degree `e`. -/
@[simp, scoped grind =]
theorem natDegree_leastIrreducibleMod {p : ℕ} [Nontrivial (ZMod p)] {e : ℕ} (he : e ≠ 0) :
    (leastIrreducibleMod p e).natDegree = e := by
  simp [leastIrreducibleMod, he, natDegree_monicPolyMod]

/-! ### Explicit finite extension field `PrimeExtField p e` -/

/-- Explicit finite field `GF(p^e) = (ZMod p)[X] / (leastIrreducibleMod p e)`. -/
abbrev PrimeExtField (p e : ℕ) : Type :=
  AdjoinRoot (leastIrreducibleMod p e)

namespace PrimeExtField

variable (p : ℕ) [Fact p.Prime]

instance (e : ℕ) : Fact (Irreducible (leastIrreducibleMod p e)) :=
  ⟨irreducible_leastIrreducibleMod e⟩

/-- `PrimeExtField p e` is a field. -/
noncomputable instance (e : ℕ) : Field (PrimeExtField p e) :=
  AdjoinRoot.instField

/-- `PrimeExtField p e` is finite via its power basis coordinates. -/
noncomputable instance (e : ℕ) : Fintype (PrimeExtField p e) :=
  Fintype.ofEquiv _
    (AdjoinRoot.powerBasisAux' (monic_leastIrreducibleMod (p := p) e)).equivFun.toEquiv.symm

/-- Classical decidable equality on `PrimeExtField p e`. -/
noncomputable instance (e : ℕ) : DecidableEq (PrimeExtField p e) :=
  Classical.decEq _

/-- `PrimeExtField p e` has characteristic `p`. -/
instance (e : ℕ) : CharP (PrimeExtField p e) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeExtField p e)).injective p

/-- Power basis `1, α, ..., α ^ (e - 1)` of `PrimeExtField p e` over `ZMod p`. -/
noncomputable def basis {e : ℕ} (he : e ≠ 0) :
    Module.Basis (Fin e) (ZMod p) (PrimeExtField p e) :=
  (AdjoinRoot.powerBasisAux' (monic_leastIrreducibleMod (p := p) e)).reindex
    (finCongr (natDegree_leastIrreducibleMod he))

/-- Basis vector `i` is `α ^ i`. -/
theorem basis_apply {e : ℕ} (he : e ≠ 0) (i : Fin e) :
    basis p he i = AdjoinRoot.root (leastIrreducibleMod p e) ^ (i : ℕ) := by
  rw [basis, Module.Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' (monic_leastIrreducibleMod (p := p) e)).basis_eq_pow
    ((finCongr (natDegree_leastIrreducibleMod he)).symm i)

/-- Additive coordinate equivalence `PrimeExtField p e ≃+ (Fin e → ZMod p)` in the power basis. -/
noncomputable def equivVec {e : ℕ} (he : e ≠ 0) :
    PrimeExtField p e ≃+ (Fin e → ZMod p) :=
  (basis p he).repr.toAddEquiv.trans
    (Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p) (Fin e)).toAddEquiv

/-- For a polynomial `f` of degree `< e`, the coordinates of `AdjoinRoot.mk _ f` are its
coefficients. -/
theorem equivVec_mk {e : ℕ} (he : e ≠ 0) {f : (ZMod p)[X]} (hf : f.degree < e) (c : Fin e) :
    equivVec p he (AdjoinRoot.mk (leastIrreducibleMod p e) f) c = f.coeff c := by
  have hdeg : f.degree < (leastIrreducibleMod p e).degree := by
    rwa [degree_eq_natDegree (irreducible_leastIrreducibleMod (p := p) e).ne_zero,
      natDegree_leastIrreducibleMod he]
  change (basis p he).repr (AdjoinRoot.mk (leastIrreducibleMod p e) f) c = f.coeff c
  rw [basis, Module.Basis.repr_reindex_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (monic_leastIrreducibleMod (p := p) e)).2
      hdeg]
  rfl

private def zmodEquivFin : ZMod p ≃ Fin p where
  toFun a := ⟨a.val, a.val_lt⟩
  invFun i := (i.val : ZMod p)
  left_inv a := ZMod.natCast_zmod_val a
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- Explicit numbering `PrimeExtField p e ≃ Fin (p ^ e)` by little-endian base-`p` power-basis
coordinates. -/
noncomputable def equivFin {e : ℕ} (he : e ≠ 0) : PrimeExtField p e ≃ Fin (p ^ e) :=
  (equivVec p he).toEquiv.trans
    ((Equiv.piCongrRight fun _ => zmodEquivFin p).trans finFunctionFinEquiv)

/-- `PrimeExtField p e` has cardinality `p ^ e`. -/
theorem card {e : ℕ} (he : e ≠ 0) : Fintype.card (PrimeExtField p e) = p ^ e := by
  rw [Fintype.card_congr (equivFin p he), Fintype.card_fin]

/-- Base-`p` digit `c` of `equivFin p he x` is `(equivVec p he x c).val`. -/
theorem val_equivVec_eq_digit {e : ℕ} (he : e ≠ 0) (x : PrimeExtField p e) (c : Fin e) :
    (equivVec p he x c).val = ((equivFin p he x).val / p ^ c.val) % p := by
  have h := finFunctionFinEquiv_symm_apply_val
    (finFunctionFinEquiv fun j : Fin e => zmodEquivFin p (equivVec p he x j)) c
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- For a coordinate list `l` of length `e` with entries `< p`, `equivFin` of
`AdjoinRoot.mk _ (ofNatCoeffList p l)` is `Nat.ofDigits p l`. -/
theorem val_equivFin_mk_ofNatCoeffList {e : ℕ} (he : e ≠ 0) {l : List ℕ}
    (hlen : l.length = e) (hlt : ∀ a ∈ l, a < p) :
    (equivFin p he (AdjoinRoot.mk (leastIrreducibleMod p e) (ofNatCoeffList p l))).val =
      Nat.ofDigits p l := by
  have hdeg : (ofNatCoeffList p l).degree < e := by
    rw [← hlen, ofNatCoeffList]
    simpa using degree_ofCoeffList_lt (l.map (Nat.cast : ℕ → ZMod p))
  change (finFunctionFinEquiv fun j : Fin e =>
      zmodEquivFin p (equivVec p he
        (AdjoinRoot.mk (leastIrreducibleMod p e) (ofNatCoeffList p l)) j)).val =
    Nat.ofDigits p l
  rw [finFunctionFinEquiv_apply, ← Nat.ofDigits_ofFn_eq_sum]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  have hi' : i < e := by simpa using hi
  rw [List.getElem_ofFn]
  change (equivVec p he (AdjoinRoot.mk (leastIrreducibleMod p e) (ofNatCoeffList p l))
    ⟨i, hi'⟩).val = l[i]
  rw [equivVec_mk p he hdeg ⟨i, hi'⟩, coeff_ofNatCoeffList,
    List.getD_eq_getElem _ _ (by omega)]
  exact ZMod.val_natCast_of_lt (hlt _ (List.getElem_mem (by omega)))

/-- For `m : Fin (p ^ e)`, `(equivFin p he).symm m` is the quotient class of
`ofNatCoeffList p (baseDigits p e m.val)`. -/
theorem equivFin_symm_eq_mk_baseDigits {e : ℕ} (he : e ≠ 0) (m : Fin (p ^ e)) :
    (equivFin p he).symm m =
      AdjoinRoot.mk (leastIrreducibleMod p e) (ofNatCoeffList p (baseDigits p e m.val)) := by
  apply (equivFin p he).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [val_equivFin_mk_ofNatCoeffList p he (length_baseDigits p e m.val)
    (mem_baseDigits_lt (NeZero.pos p) e m.val)]
  have hlt := Nat.ofDigits_lt_base_pow_length_of_pos (baseDigits p e m.val)
    (mem_baseDigits_lt (NeZero.pos p) e m.val)
  rw [length_baseDigits] at hlt
  symm
  refine Nat.eq_of_div_pow_mod_eq hlt m.isLt fun i hi => ?_
  rw [← digit_eq_div_pow_mod, digit_ofDigits _ (mem_baseDigits_lt (NeZero.pos p) e m.val)
    i (by simpa using hi)]
  have hgd := getD_baseDigits (B := p) (L := e) (idx := m.val) hi
  rwa [List.getD_eq_getElem _ _ (by simpa using hi)] at hgd

/-- Each coordinate `c` of `bitPoly i x` in `PrimeExtField p e` is a `ZMod p`-linear combination of
the bits of `i` [CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 3.6, p. 10:12]. -/
theorem equivVec_bitPoly {e ℓ : ℕ} (he : e ≠ 0) (i : BitString ℓ) (x : PrimeExtField p e)
    (c : Fin e) :
    equivVec p he (bitPoly i x) c =
      ∑ t : Fin ℓ, if i t then equivVec p he (x ^ (t : ℕ)) c else 0 := by
  rw [bitPoly, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp

end PrimeExtField

/-! ### All-prime bit-indexed polynomial NW design -/

/-- The `n` distinct evaluation points `r_0, ..., r_{n-1}` in
`PrimeExtField p (primeFieldDegree p n)`. -/
noncomputable def primeFieldPoints (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fin n ↪ PrimeExtField p (primeFieldDegree p n) :=
  (Fin.castLEEmb (le_pow_primeFieldDegree (Fact.out : p.Prime).one_lt n)).trans
    (PrimeExtField.equivFin p (primeFieldDegree_ne_zero p n)).symm.toEmbedding

/-- The point `primeFieldPoints p n j` has base-`p` polynomial representative `baseDigits p e j`. -/
theorem primeFieldPoints_apply (p : ℕ) [Fact p.Prime] (n : ℕ) (j : Fin n) :
    primeFieldPoints p n j =
      AdjoinRoot.mk (leastIrreducibleMod p (primeFieldDegree p n))
        (ofNatCoeffList p (baseDigits p (primeFieldDegree p n) j.val)) := by
  unfold primeFieldPoints
  exact PrimeExtField.equivFin_symm_eq_mk_baseDigits p (primeFieldDegree_ne_zero p n)
    (Fin.castLE (le_pow_primeFieldDegree (Fact.out : p.Prime).one_lt n) j)

/-- **The bit-indexed polynomial design over `GF(p^e)`** for every prime `p`
[CarmosinoImpagliazzoKabanetsKolokolova2016, Section 3.1, Theorem 3.6, pp. 10:11-10:13]: an
`(n * p ^ e, n, ℓ - 1)`-design with `2 ^ ℓ` blocks and `e = primeFieldDegree p n`. -/
noncomputable def Design.primePolynomial (p : ℕ) [Fact p.Prime] (n ℓ : ℕ) :
    Design (n * p ^ primeFieldDegree p n) n (ℓ - 1) (2 ^ ℓ) :=
  .bitPolynomial ℓ (primeFieldPoints p n)
    (PrimeExtField.equivFin p (primeFieldDegree_ne_zero p n))

/-- Unfolding `Design.primePolynomial` to `Design.bitPolynomial`. -/
theorem Design.primePolynomial_eq (p : ℕ) [Fact p.Prime] (n ℓ : ℕ) :
    Design.primePolynomial p n ℓ =
      .bitPolynomial ℓ (primeFieldPoints p n)
        (PrimeExtField.equivFin p (primeFieldDegree_ne_zero p n)) := by
  unfold Design.primePolynomial
  rfl

/-- **Block membership test for `Design.primePolynomial`**
[CarmosinoImpagliazzoKabanetsKolokolova2016, Theorem 3.6, p. 10:12]: cell `(j, v)` lies in block
`i` iff each base-`p` digit `c` of `v` equals the `ZMod p`-linear combination of `i` determined by
row `j`. -/
theorem Design.mem_block_primePolynomial_iff (p : ℕ) [Fact p.Prime] {n ℓ : ℕ}
    (i : BitString ℓ) (j : Fin n) (v : Fin (p ^ primeFieldDegree p n)) :
    finProdFinEquiv (j, v) ∈ (Design.primePolynomial p n ℓ).block (BitString.equivFin ℓ i) ↔
      ∀ c : Fin (primeFieldDegree p n),
        ((v.val / p ^ c.val % p : ℕ) : ZMod p) =
          ∑ t : Fin ℓ,
            if i t then
              PrimeExtField.equivVec p (primeFieldDegree_ne_zero p n)
                (primeFieldPoints p n j ^ (t : ℕ)) c
            else 0 := by
  have he := primeFieldDegree_ne_zero p n
  rw [Design.primePolynomial, Design.block_bitPolynomial, Equiv.symm_apply_apply, mem_bitPolyBlock]
  simp only [Equiv.symm_apply_apply]
  rw [← (PrimeExtField.equivFin p he).symm.injective.eq_iff, Equiv.symm_apply_apply,
    ← (PrimeExtField.equivVec p he).injective.eq_iff, funext_iff]
  refine forall_congr' fun c => ?_
  rw [PrimeExtField.equivVec_bitPoly p he]
  have hdig : PrimeExtField.equivVec p he ((PrimeExtField.equivFin p he).symm v) c =
      ((v.val / p ^ c.val % p : ℕ) : ZMod p) := by
    have h := PrimeExtField.val_equivVec_eq_digit p he ((PrimeExtField.equivFin p he).symm v) c
    rw [Equiv.apply_symm_apply] at h
    rw [← ZMod.natCast_zmod_val (PrimeExtField.equivVec p he _ c), h]
  rw [hdig]

/-- **Reading a seed in block `i` of `Design.primePolynomial`**: row `j` reads the unique column
`v` whose base-`p` digits match the `ZMod p`-linear sums of `i`. -/
theorem Design.restrict_primePolynomial (p : ℕ) [Fact p.Prime] {α : Type*} {n ℓ : ℕ}
    (i : BitString ℓ) (z : Fin (n * p ^ primeFieldDegree p n) → α) (j : Fin n)
    (v : Fin (p ^ primeFieldDegree p n))
    (hv : ∀ c : Fin (primeFieldDegree p n),
      ((v.val / p ^ c.val % p : ℕ) : ZMod p) =
        ∑ t : Fin ℓ,
          if i t then
            PrimeExtField.equivVec p (primeFieldDegree_ne_zero p n)
              (primeFieldPoints p n j ^ (t : ℕ)) c
          else 0) :
    (Design.primePolynomial p n ℓ).restrict (BitString.equivFin ℓ i) z j =
      z (finProdFinEquiv (j, v)) := by
  have h := (Design.mem_block_primePolynomial_iff p i j v).2 hv
  simp only [Design.primePolynomial, Design.block_bitPolynomial, mem_bitPolyBlock,
    Equiv.symm_apply_apply] at h
  rw [Design.primePolynomial, Design.restrict_bitPolynomial, Equiv.symm_apply_apply, ← h]

/-- **Seed length bound**: `Design.primePolynomial p n ℓ` has seed length at most `p * n ^ 2`. -/
theorem Design.seedLength_primePolynomial_le {p : ℕ} (hp : 1 < p) (n : ℕ) :
    n * p ^ primeFieldDegree p n ≤ p * n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.mul_le_mul_left n (pow_primeFieldDegree_le hp hn)).trans_eq (by ring)

/-! ### Computable block-cell lookup -/

/-- Computable row-indexed cell lookup for `Design.primePolynomial p n ℓ` via base-`p` Horner
evaluation over `PrimeExtField p (primeFieldDegree p n)`. -/
def primePolyBlockCell (p n ℓ i r : ℕ) : ℕ :=
  let e := primeFieldDegree p n
  let q := p ^ e
  let gl := baseDigits p e (leastIrreducibleCodeModAux p q e)
  let xj := baseDigits p e r
  let col := ofDigitsCap p q (hornerBitPolyModP p gl xj (lowBits ℓ i))
  col + q * r

/-- At `ℓ = 0`, `primePolyBlockCell` selects column `0` in row `r`. -/
@[simp, scoped grind =]
theorem primePolyBlockCell_zero (p n i r : ℕ) :
    primePolyBlockCell p n 0 i r = p ^ primeFieldDegree p n * r := by
  simp only [primePolyBlockCell, lowBits, List.range_zero, List.map_nil, hornerBitPolyModP,
    List.reverse_nil, List.foldl_nil, length_baseDigits, ofDigitsCap_replicate_zero, zero_add]

/-- `primePolyBlockCell` agrees with the sorted cells of `Design.primePolynomial p n ℓ`. -/
theorem primePolyBlockCell_eq (p : ℕ) [Fact p.Prime] (n ℓ : ℕ)
    (i : Fin (2 ^ ℓ)) (r : Fin n) :
    primePolyBlockCell p n ℓ i.val r.val =
      (((Design.primePolynomial p n ℓ).block i).orderEmbOfFin
        ((Design.primePolynomial p n ℓ).card_block i) r).val := by
  set e := primeFieldDegree p n
  have he : e ≠ 0 := primeFieldDegree_ne_zero p n
  have hord := congrArg Fin.val (Design.restrict_bitPolynomial
    (r := primeFieldPoints p n) (num := PrimeExtField.equivFin p he) i id r)
  simp only [Design.restrict_apply, id_eq] at hord
  rw [Design.primePolynomial_eq, hord, finProdFinEquiv_apply_val]
  set gl := baseDigits p e (leastIrreducibleCodeMod p e)
  set xj := baseDigits p e r.val
  have hgl_len : gl.length = e := length_baseDigits p e _
  have hmod : leastIrreducibleMod p e = ofNatCoeffList p (gl ++ [1]) := by
    simp [leastIrreducibleMod, he, monicPolyMod, gl]
  obtain ⟨hlen, hlt, hmk⟩ := hornerBitPolyModP_spec (p := p) (g := leastIrreducibleMod p e)
    (gl := gl) (x := xj) hmod (by omega) (lowBits ℓ i.val)
  change ofDigitsCap p (p ^ e) (hornerBitPolyModP p gl xj (lowBits ℓ i.val)) + p ^ e * r.val = _
  rw [ofDigitsCap_eq_ofDigits _ hlt (by rw [hlen, hgl_len]),
    ← PrimeExtField.val_equivFin_mk_ofNatCoeffList p he (hlen.trans hgl_len) hlt]
  congr 3
  rw [hmk, length_lowBits, bitPoly, Finset.sum_range]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [lowBits_eq_ofFn_equivFin_symm ℓ i, List.getD_eq_getElem _ _ (by simp),
    List.getElem_ofFn, primeFieldPoints_apply p n r]

/-! ### Multi-tape polynomial-time certificates for fixed prime `p` -/

section PolyTime

open Turing.MultiTapeTM.ComputableInPolyTime

private theorem computableInPolyTime_mulXModP (p : ℕ) :
    ComputableInPolyTime (fun q : List ℕ × List ℕ => mulXModP p q.1 q.2)
      (encProd (encList encUnary) (encList encUnary)) (encList encUnary) := by
  unfold mulXModP
  refine mapWith (encA := encUnary) (encB := encUnary)
    (f := fun q : (List ℕ × List ℕ) × ℕ =>
      ((if q.2 = 0 then 0 else q.1.2.getD (q.2 - 1) 0) +
        (p - q.1.2.getD (q.1.1.length - 1) 0 % p) * q.1.1.getD q.2 0) % p)
    ?_ (by polytime) (by polytime)
  have hprev := listGetDWithInput (encIn := encProd (encProd (encList encUnary) (encList encUnary))
    encUnary) (list := fun q : (List ℕ × List ℕ) × ℕ => q.1.2) (index := fun q => q.2 - 1)
    (by polytime) (by polytime) 0
  have htop := listGetDWithInput (encIn := encProd (encProd (encList encUnary) (encList encUnary))
    encUnary) (list := fun q : (List ℕ × List ℕ) × ℕ => q.1.2)
    (index := fun q => q.1.1.length - 1) (by polytime) (by polytime) 0
  have hgi := listGetDWithInput (encIn := encProd (encProd (encList encUnary) (encList encUnary))
    encUnary) (list := fun q : (List ℕ × List ℕ) × ℕ => q.1.1) (index := fun q => q.2)
    (by polytime) (by polytime) 0
  polytime

private theorem computableInPolyTime_addConstModP (p : ℕ) :
    ComputableInPolyTime (fun q : ℕ × List ℕ => addConstModP p q.1 q.2)
      (encProd encUnary (encList encUnary)) (encList encUnary) := by
  unfold addConstModP
  refine mapWith (encA := encUnary) (encB := encUnary)
    (f := fun q : (ℕ × List ℕ) × ℕ =>
      if q.2 = 0 then (q.1.2.getD 0 0 + q.1.1) % p else q.1.2.getD q.2 0 % p)
    ?_ (by polytime) (by polytime)
  have hr0 := listGetDWithInput (encIn := encProd (encProd encUnary (encList encUnary)) encUnary)
    (list := fun q : (ℕ × List ℕ) × ℕ => q.1.2) (index := fun _ => 0)
    (by polytime) (by polytime) 0
  have hri := listGetDWithInput (encIn := encProd (encProd encUnary (encList encUnary)) encUnary)
    (list := fun q : (ℕ × List ℕ) × ℕ => q.1.2) (index := fun q => q.2)
    (by polytime) (by polytime) 0
  polytime

private theorem computableInPolyTime_addScaledModP (p : ℕ) :
    ComputableInPolyTime (fun q : (ℕ × List ℕ) × List ℕ => addScaledModP p q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encUnary)) (encList encUnary)) (encList encUnary) := by
  unfold addScaledModP
  refine mapWith (encA := encUnary) (encB := encUnary)
    (f := fun q : ((ℕ × List ℕ) × List ℕ) × ℕ =>
      (q.1.2.getD q.2 0 + q.1.1.1 * q.1.1.2.getD q.2 0) % p)
    ?_ (by polytime) (by polytime)
  have hacc := listGetDWithInput (encIn := encProd (encProd (encProd encUnary (encList encUnary))
    (encList encUnary)) encUnary) (list := fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.2)
    (index := fun q => q.2) (by polytime) (by polytime) 0
  have ha := listGetDWithInput (encIn := encProd (encProd (encProd encUnary (encList encUnary))
    (encList encUnary)) encUnary) (list := fun q : ((ℕ × List ℕ) × List ℕ) × ℕ => q.1.1.2)
    (index := fun q => q.2) (by polytime) (by polytime) 0
  polytime

private theorem computableInPolyTime_replicateZero :
    ComputableInPolyTime (fun n : ℕ => List.replicate n 0) encUnary (encList encUnary) := by
  rw [show (fun n : ℕ => List.replicate n 0) = fun n => (List.range n).map fun _ => 0 from
    funext fun n => by simp]
  exact (map (const 0)).comp range

private theorem computableInPolyTime_remModP {p : ℕ} (hp : 0 < p) :
    ComputableInPolyTime (fun q : List ℕ × List ℕ => remModP p q.1 q.2)
      (encProd (encList encUnary) (encList encUnary)) (encList encUnary) := by
  unfold remModP
  have hmulX := computableInPolyTime_mulXModP p
  have haddC := computableInPolyTime_addConstModP p
  have hrep := computableInPolyTime_replicateZero
  refine foldlWith_inv (encA := encUnary) (encB := encList encUnary)
    (encL := encList encUnary) (encP := encList encUnary)
    (step := fun par acc c => addConstModP p c (mulXModP p par acc))
    (by polytime) (listReverseWithInput (by polytime)) (by polytime) (by polytime)
    (inv := fun q acc => acc.length = q.1.length ∧ ∀ a ∈ acc, a < p)
    (fun _ => ⟨List.length_replicate, by simp [hp]⟩)
    (fun _ _ _ _ _ => ⟨by simp, mem_addConstModP_lt hp _ _⟩)
    (size := fun q => q.1.length * (2 * p + 1)) (by growth_poly)
    (fun _ _ h => length_encList_unary_le h.1.le fun a ha => (h.2 a ha).le)

private theorem computableInPolyTime_mulModP {p : ℕ} (hp : 0 < p) :
    ComputableInPolyTime (fun q : (List ℕ × List ℕ) × List ℕ => mulModP p q.1.1 q.1.2 q.2)
      (encProd (encProd (encList encUnary) (encList encUnary)) (encList encUnary))
      (encList encUnary) := by
  unfold mulModP
  have hmulX := computableInPolyTime_mulXModP p
  have haddS := computableInPolyTime_addScaledModP p
  have hrep := computableInPolyTime_replicateZero
  refine foldlWith_inv (encA := encUnary) (encB := encList encUnary)
    (encL := encList encUnary) (encP := encProd (encList encUnary) (encList encUnary))
    (step := fun par acc c => addScaledModP p c par.2 (mulXModP p par.1 acc))
    (by polytime) (listReverseWithInput (by polytime)) (by polytime) (by polytime)
    (inv := fun q acc => acc.length = q.1.1.length ∧ ∀ a ∈ acc, a < p)
    (fun _ => ⟨List.length_replicate, by simp [hp]⟩)
    (fun _ _ _ _ _ => ⟨by simp, mem_addScaledModP_lt hp _ _ _⟩)
    (size := fun q => q.1.1.length * (2 * p + 1)) (by growth_poly)
    (fun _ _ h => length_encList_unary_le h.1.le fun a ha => (h.2 a ha).le)

private theorem mulModP_length_and_lt {p : ℕ} (hp : 0 < p) (gl a b : List ℕ) :
    (mulModP p gl a b).length = gl.length ∧ ∀ x ∈ mulModP p gl a b, x < p := by
  have hfold : ∀ (l acc : List ℕ), acc.length = gl.length → (∀ x ∈ acc, x < p) →
      (l.foldl (fun acc c => addScaledModP p c a (mulXModP p gl acc)) acc).length = gl.length ∧
      ∀ x ∈ l.foldl (fun acc c => addScaledModP p c a (mulXModP p gl acc)) acc, x < p := by
    intro l
    induction l with
    | nil => exact fun _ h1 h2 => ⟨h1, h2⟩
    | cons c l ih => exact fun _ _ _ => ih _ (by simp) (mem_addScaledModP_lt hp c a _)
  exact hfold b.reverse (List.replicate gl.length 0) List.length_replicate (by simp [hp])

private theorem computableInPolyTime_hornerBitPolyModP {p : ℕ} (hp : 0 < p) :
    ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × List Bool => hornerBitPolyModP p q.1.1 q.1.2 q.2)
      (encProd (encProd (encList encUnary) (encList encUnary)) encBits) (encList encUnary) := by
  unfold hornerBitPolyModP
  have hmul := computableInPolyTime_mulModP hp
  have haddC := computableInPolyTime_addConstModP p
  have hrep := computableInPolyTime_replicateZero
  refine foldlWith_inv (encA := encBool) (encB := encList encUnary)
    (encL := encList encBool) (encP := encProd (encList encUnary) (encList encUnary))
    (step := fun par acc b =>
      if b then addConstModP p 1 (mulModP p par.1 acc par.2) else mulModP p par.1 acc par.2)
    (by polytime) (listReverseWithInput (bitsToList.comp (by polytime)))
    (by polytime) (by polytime)
    (inv := fun q acc => acc.length = q.1.1.length ∧ ∀ a ∈ acc, a < p)
    (fun _ => ⟨List.length_replicate, by simp [hp]⟩)
    (fun q acc b _ _ => by
      obtain ⟨hmlen, hmlt⟩ := mulModP_length_and_lt hp q.1.1 acc q.1.2
      cases b with
      | false => exact ⟨hmlen, hmlt⟩
      | true => exact ⟨by simpa using hmlen, mem_addConstModP_lt hp 1 _⟩)
    (size := fun q => q.1.1.length * (2 * p + 1)) (by growth_poly)
    (fun _ _ h => length_encList_unary_le h.1.le fun a ha => (h.2 a ha).le)

private theorem computableInPolyTime_powCap (p : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => powCap p q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  unfold powCap
  refine foldlWith_inv (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (encP := encUnary) (step := fun par acc _ => min (acc * p) par)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (inv := fun q acc => acc ≤ q.1) (fun _ => min_le_right _ _)
    (fun q acc _ _ _ => min_le_right (acc * p) q.1)
    (size := fun q => q.1) (by growth_poly) (fun _ acc h => by simpa [encUnary_apply] using h)

private theorem computableInPolyTime_ofDigitsCap (p : ℕ) :
    ComputableInPolyTime (fun q : ℕ × List ℕ => ofDigitsCap p q.1 q.2)
      (encProd encUnary (encList encUnary)) encUnary := by
  unfold ofDigitsCap
  refine foldlWith_inv (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (encP := encUnary) (step := fun par acc d => min (d + p * acc) par)
    (by polytime) (listReverseWithInput (by polytime)) (by polytime) (by polytime)
    (inv := fun q acc => acc ≤ q.1) (fun _ => Nat.zero_le _)
    (fun q acc d _ _ => min_le_right (d + p * acc) q.1)
    (size := fun q => q.1) (by growth_poly) (fun _ acc h => by simpa [encUnary_apply] using h)

private theorem computableInPolyTime_isIrreducibleCodeModAux {p : ℕ} (hp : 0 < p) :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => isIrreducibleCodeModAux p q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encBool := by
  let encIn := encProd (encProd encUnary encUnary) encUnary
  let encD := encProd encIn encUnary
  let encDiv := encProd encD encUnary
  have hrem_test : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (remModP p (Cslib.Radix.baseDigits p (q.1.2 + 1) q.2)
          (Cslib.Radix.baseDigits p q.1.1.1.2 q.1.1.2 ++ [1])).any (· != 0)) encDiv encBool := by
    have hgl : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => Cslib.Radix.baseDigits p (q.1.2 + 1) q.2)
        encDiv (encList encUnary) := baseDigits_unary p (by polytime) (by polytime)
    have hfl0 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => Cslib.Radix.baseDigits p q.1.1.1.2 q.1.1.2)
        encDiv (encList encUnary) := baseDigits_unary p (by polytime) (by polytime)
    have hfl : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => Cslib.Radix.baseDigits p q.1.1.1.2 q.1.1.2 ++ [1])
        encDiv (encList encUnary) := by realize_ppt
    have hrem := (computableInPolyTime_remModP hp).comp (hgl.prod hfl)
    refine anyWithInput hrem ?_
    exact (bool_not.comp (unary_decide_eq (snd _ _) (const 0))).of_enc_eq fun x => by
      cases h : x.2 <;> simp [h]
  have hpowC := computableInPolyTime_powCap p
  have hinner : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        (List.range (powCap p q.1.1.1 (q.2 + 1))).all fun divCode =>
          (remModP p (Cslib.Radix.baseDigits p (q.2 + 1) divCode)
            (Cslib.Radix.baseDigits p q.1.1.2 q.1.2 ++ [1])).any (· != 0)) encD encBool :=
    allWith hrem_test (by polytime) (by polytime)
  have houter : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        (List.range (q.1.2 / 2)).all fun d0 =>
          (List.range (powCap p q.1.1 (d0 + 1))).all fun divCode =>
            (remModP p (Cslib.Radix.baseDigits p (d0 + 1) divCode)
              (Cslib.Radix.baseDigits p q.1.2 q.2 ++ [1])).any (· != 0)) encIn encBool :=
    allWith hinner (by polytime) (by polytime)
  unfold isIrreducibleCodeModAux
  polytime

private theorem computableInPolyTime_leastIrreducibleCodeModAux {p : ℕ} (hp : 0 < p) :
    ComputableInPolyTime (fun q : ℕ × ℕ => leastIrreducibleCodeModAux p q.1 q.2)
      (encProd encUnary encUnary) encUnary := by
  have hfind : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range q.1).find? (isIrreducibleCodeModAux p q.1 q.2))
      (encProd encUnary encUnary) (encSilentOption encUnary) :=
    findWithInput (by polytime) (computableInPolyTime_isIrreducibleCodeModAux hp)
  exact (optionGetD encUnary).comp (hfind.prod (by polytime))

/-- Finding the least irreducible degree-`primeFieldDegree p n` polynomial code over `ZMod p` runs
in polynomial time in unary `n` for every nonzero modulus `p`. -/
theorem computableInPolyTime_leastIrreducibleCodeMod (p : ℕ) [NeZero p] :
    ComputableInPolyTime (fun n : ℕ => leastIrreducibleCodeMod p (primeFieldDegree p n))
      encUnary encUnary :=
  (computableInPolyTime_leastIrreducibleCodeModAux (NeZero.pos p)).comp
    ((computableInPolyTime_pow_primeFieldDegree p id').prod
      (computableInPolyTime_primeFieldDegree p id'))

/-- Row-indexed cell lookup of `Design.primePolynomial p n ℓ` is computable in polynomial time in
unary `(((n, m), i), r)` at `ℓ = Nat.log 2 m`, for every nonzero modulus `p`. -/
theorem computableInPolyTime_primePolyBlockCell (p : ℕ) [NeZero p] :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        primePolyBlockCell p q.1.1.1 (Nat.log 2 q.1.1.2) q.1.2 q.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encUnary := by
  let encQ := encProd (encProd (encProd encUnary encUnary) encUnary) encUnary
  have he := computableInPolyTime_primeFieldDegree p (input := encQ)
    (N := fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) (by polytime)
  have hq := computableInPolyTime_pow_primeFieldDegree p (input := encQ)
    (N := fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) (by polytime)
  have hcode : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        leastIrreducibleCodeModAux p (p ^ primeFieldDegree p q.1.1.1)
          (primeFieldDegree p q.1.1.1)) encQ encUnary :=
    (computableInPolyTime_leastIrreducibleCodeModAux (NeZero.pos p)).comp (hq.prod he)
  have hgl := baseDigits_unary p he hcode
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) encQ encUnary := by polytime
  have hxj := baseDigits_unary p he hr
  have hℓ : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => Nat.log 2 q.1.1.2)
      encQ encUnary := binary_log_two.comp (unary_to_binary.comp (by polytime))
  have hbits : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => lowBits (Nat.log 2 q.1.1.2) q.1.2) encQ encBits := by
    realize_ppt
  have hhorner := (computableInPolyTime_hornerBitPolyModP (NeZero.pos p)).comp
    ((hgl.prod hxj).prod hbits)
  have hcol := (computableInPolyTime_ofDigitsCap p).comp (hq.prod hhorner)
  exact unary_add' hcol (unary_mul' hq hr)

end PolyTime

/-! ### Non-vacuity and boundary witnesses -/

private example : primeFieldDegree 3 10 = 3 := by decide

private example : leastIrreducibleCodeMod 3 2 = 1 := by decide

private example : leastIrreducibleCodeMod 5 2 = 2 := by decide

private example : primePolyBlockCell 3 4 2 0 2 = 18 := by decide

end Cslib.Crypto.PRG.NisanWigderson
