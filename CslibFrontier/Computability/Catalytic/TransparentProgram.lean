/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transparent catalytic register programs and exact `ZMod (2 ^ m)` matrix powering

This module formalizes the algebraic transparent register-program layer of Buhrman, Cleve,
Koucký, Loff, and Speelman [BuhrmanCleveKouckyLoffSpeelman2014] (building on Ben-Or and Cleve
[BenOrCleve1992]):

1. **Reversible transparent register programs (`TransparentStep`, `TransparentProgram`)** over any
   (not necessarily commutative) ring `[Ring R]` with read-only input variables indexed by `ι`:
   instructions add a constant (`addConst`), add/subtract an input variable (`addInput`), or
   add/subtract a product of two source registers (`addMul`), with `dst ≠ a` and `dst ≠ b` stored
   on `addMul` so every program has a syntactic inverse `invert P` satisfying
   `exec (invert P) inp (exec P inp S) = S` for arbitrary input assignments `inp : ι → R` and
   initial catalytic register contents `S`.
2. **8-step noncommutative commutator (`commutatorMul`)**: given transparent programs uniformly
   adding `u inp` to `a` and `v inp` to `b` (`a ≠ b`, `dst ≠ a`, `dst ≠ b`, restoring all other
   registers), `commutatorMul dst a b sign ha hb P Q` has length
   `4 + 2 * P.length + 2 * Q.length`, adds `±(u inp * v inp)` to `dst` for every input `inp`, and
   restores every other register (including `a` and `b`).
3. **Uniform matrix-level transparent squaring (`matPowProgram`)**: over any `[Ring R]` (in
   particular `Matrix (Fin n) (Fin n) (ZMod (2 ^ m))`), a single input-independent program
   `matPowProgram d : TransparentProgram (2 * d + 1) Unit R` adds `A ^ (2 ^ d)` into register `0`
   for all inputs `A : R` and catalytic states `S` (`∃ P, ∀ A S`), using `2 * d + 1` registers
   (invariant `dst = 0 ∨ 2 * k < dst` decreasing top-down from `d` to `0`) and exact length
   `3 * L(d) + 4 = 7 * 4 ^ d` (`≤ 3 * 4 ^ d`), avoiding `(4 n) ^ d` blowup.
4. **Iterative `O(d)`-bit stack machine (`MatPowFrame`, `matPowIterStep`)**: eliminates recursion
   with a stack of at most `d + 1` frames (`whichTarget : Bool`, `sign : Bool`, `phase : Fin 9`),
   terminating in exactly `4 ^ (d + 1) - 3` matrix-level transitions with the same semantics.
5. **Prime-free exact `ZMod (2 ^ m)` directed reachability & bitwise arithmetic**:
   * For `n ≥ 1`, `d := Nat.clog 2 n`, `m := 2 * n * d + 1`, and `reflAdjMat adj`,
     `(reflAdjMat adj ^ (2 ^ d)) u v < 2 ^ m` in `ℕ`, so non-vanishing in `ZMod (2 ^ m)`
     characterizes `Relation.ReflTransGen` exactly.
   * Bitwise ripple-carry / ripple-borrow (`rippleAddBit`, `rippleSubBit`, `addMulBits`) implements
     `dst ← dst ± a * b` in `ZMod (2 ^ m)` strictly via single-bit flips.
   * **1-clean-bit zero test** (`zmod_ne_zero_iff_exists_testBit_add_ne`) and
     **1-clean-carry-bit streaming LSB-to-MSB extractor** (`extractBit_zmod_add`).
6. **Uniform De Morgan formula compiler (`ofBooleanFormula`)**: compiles any
   `Formula Boolean.signature n` of depth `d` into a single input-independent transparent program
   `ofBooleanFormula φ : TransparentProgram (2 * d + 1) (Fin n) (ZMod 2)` that computes `φ(x)` for
   all inputs `x` and all initial catalytic states `S` (the Ben-Or–Cleve quantifier order
   `∃ P, ∀ x S`), with length `≤ 4 * 4 ^ d` (bound `3 * L + 5 ≤ 11 * 4 ^ d`). Unlike
   Ben-Or–Cleve [BenOrCleve1992], which uses `3` registers, this commutator construction uses
   `2 * d + 1` single-bit registers.

This file contains the algebraic and stack-machine core; compiling into a native `MultiTapeTM` to
prove `NL ⊆ CL` lives in a downstream catalytic-space complexity module.

## References

* [M. Ben-Or and R. Cleve, *Computing Algebraic Formulas Using a Constant Number of Registers*,
  SIAM J. Comput. 21(1), pp. 54–58, 1992][BenOrCleve1992]
* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Catalytic

/-! ### Reversible transparent register programs over an arbitrary ring -/

/-- Sign coefficient `true ↦ 1`, `false ↦ -1` in any ring `R`. -/
@[expose] def signedOne {R : Type*} [Ring R] (sign : Bool) : R :=
  if sign then 1 else -1

@[simp] theorem signedOne_true {R : Type*} [Ring R] : signedOne (R := R) true = 1 := rfl

@[simp] theorem signedOne_false {R : Type*} [Ring R] : signedOne (R := R) false = -1 := rfl

theorem signedOne_not {R : Type*} [Ring R] (sign : Bool) :
    signedOne (R := R) (!sign) = -signedOne sign := by
  cases sign <;> simp [signedOne]

/-- A single unconditionally invertible catalytic register instruction on `r` registers over `R`
with read-only input variables indexed by `ι`. Distinctness `dst ≠ a` and `dst ≠ b` is carried in
`addMul` so every instruction is bijective for every input assignment. -/
inductive TransparentStep (r : ℕ) (ι : Type*) (R : Type*) where
  /-- Add a constant `c` to register `dst`. -/
  | addConst (dst : Fin r) (c : R)
  /-- Add `signedOne sign * inp idx` to register `dst`. -/
  | addInput (dst : Fin r) (idx : ι) (sign : Bool)
  /-- Add `signedOne sign * (S a * S b)` to register `dst`, with `dst ≠ a` and `dst ≠ b`. -/
  | addMul (dst a b : Fin r) (sign : Bool) (ha : dst ≠ a) (hb : dst ≠ b)

/-- A straight-line transparent register program on `r` registers over `R` with input variables
indexed by `ι`. -/
abbrev TransparentProgram (r : ℕ) (ι : Type*) (R : Type*) := List (TransparentStep r ι R)

namespace TransparentStep

variable {r : ℕ} {ι : Type*} {R : Type*} [Ring R]

/-- Execute one transparent step on input assignment `inp : ι → R` and register file
`S : Fin r → R`. -/
@[expose] def exec : TransparentStep r ι R → (ι → R) → (Fin r → R) → (Fin r → R)
  | .addConst dst c, _, S => Function.update S dst (S dst + c)
  | .addInput dst idx sign, inp, S =>
      Function.update S dst (S dst + signedOne sign * inp idx)
  | .addMul dst a b sign _ _, _, S =>
      Function.update S dst (S dst + signedOne sign * (S a * S b))

/-- Syntactic inverse of a single transparent step. -/
@[expose] def invert : TransparentStep r ι R → TransparentStep r ι R
  | .addConst dst c => .addConst dst (-c)
  | .addInput dst idx sign => .addInput dst idx (!sign)
  | .addMul dst a b sign ha hb => .addMul dst a b (!sign) ha hb

@[simp] theorem exec_invert_exec (st : TransparentStep r ι R) (inp : ι → R) (S : Fin r → R) :
    st.invert.exec inp (st.exec inp S) = S := by
  cases st with
  | addConst dst c =>
    funext i
    by_cases hi : i = dst
    · subst hi; simp [exec, invert, add_assoc]
    · simp [exec, invert, Function.update_of_ne hi]
  | addInput dst idx sign =>
    funext i
    by_cases hi : i = dst
    · subst hi
      simp only [exec, invert, Function.update_self, signedOne_not, neg_mul, add_neg_cancel_right]
    · simp [exec, invert, Function.update_of_ne hi]
  | addMul dst a b sign ha hb =>
    funext i
    by_cases hi : i = dst
    · subst hi
      simp only [exec, invert, Function.update_self, Function.update_of_ne ha.symm,
        Function.update_of_ne hb.symm, signedOne_not, neg_mul, add_neg_cancel_right]
    · simp [exec, invert, Function.update_of_ne hi]

@[simp] theorem exec_exec_invert (st : TransparentStep r ι R) (inp : ι → R) (S : Fin r → R) :
    st.exec inp (st.invert.exec inp S) = S := by
  cases st with
  | addConst dst c =>
    funext i
    by_cases hi : i = dst
    · subst hi; simp [exec, invert, add_assoc]
    · simp [exec, invert, Function.update_of_ne hi]
  | addInput dst idx sign =>
    funext i
    by_cases hi : i = dst
    · subst hi
      simp only [exec, invert, Function.update_self, signedOne_not, neg_mul, neg_add_cancel_right]
    · simp [exec, invert, Function.update_of_ne hi]
  | addMul dst a b sign ha hb =>
    funext i
    by_cases hi : i = dst
    · subst hi
      simp only [exec, invert, Function.update_self, Function.update_of_ne ha.symm,
        Function.update_of_ne hb.symm, signedOne_not, neg_mul, neg_add_cancel_right]
    · simp [exec, invert, Function.update_of_ne hi]

end TransparentStep

namespace TransparentProgram

variable {r : ℕ} {ι : Type*} {R : Type*} [Ring R]

/-- Execute a list of transparent instructions in order on input assignment `inp : ι → R`. -/
@[expose] def exec : TransparentProgram r ι R → (ι → R) → (Fin r → R) → (Fin r → R)
  | [], _, S => S
  | st :: P, inp, S => exec P inp (st.exec inp S)

@[simp] theorem exec_nil (inp : ι → R) (S : Fin r → R) :
    exec ([] : TransparentProgram r ι R) inp S = S := rfl

@[simp] theorem exec_cons (st : TransparentStep r ι R) (P : TransparentProgram r ι R)
    (inp : ι → R) (S : Fin r → R) : exec (st :: P) inp S = exec P inp (st.exec inp S) := rfl

@[simp] theorem exec_append (P Q : TransparentProgram r ι R) (inp : ι → R) (S : Fin r → R) :
    exec (P ++ Q) inp S = exec Q inp (exec P inp S) := by
  induction P generalizing S with
  | nil => rfl
  | cons st P ih => exact ih (st.exec inp S)

/-- Syntactic inverse of a transparent program. -/
@[expose] def invert (P : TransparentProgram r ι R) : TransparentProgram r ι R :=
  (P.map TransparentStep.invert).reverse

@[simp] theorem length_invert (P : TransparentProgram r ι R) :
    (invert P).length = P.length := by
  simp [invert]

@[simp] theorem exec_invert_exec (P : TransparentProgram r ι R) (inp : ι → R) (S : Fin r → R) :
    exec (invert P) inp (exec P inp S) = S := by
  induction P generalizing S with
  | nil => rfl
  | cons st P ih =>
    simp only [invert, List.map_cons, List.reverse_cons, exec_append, exec_cons, exec_nil]
    change st.invert.exec inp (exec (invert P) inp (exec P inp (st.exec inp S))) = S
    rw [ih (st.exec inp S), st.exec_invert_exec]

@[simp] theorem exec_exec_invert (P : TransparentProgram r ι R) (inp : ι → R) (S : Fin r → R) :
    exec P inp (exec (invert P) inp S) = S := by
  induction P generalizing S with
  | nil => rfl
  | cons st P ih =>
    simp only [invert, List.map_cons, List.reverse_cons, exec_append, exec_cons, exec_nil]
    change exec P inp (st.exec inp (st.invert.exec inp (exec (invert P) inp S))) = S
    rw [st.exec_exec_invert, ih S]

/-- `P` transparently computes `f : (ι → R) → R` into register `dst`: for every input assignment
`inp : ι → R` and every initial catalytic register state `S : Fin r → R`, `P` adds `f inp` into
register `dst` while restoring every other register to its exact arbitrary initial value `S i`. -/
@[expose] def ComputesTransparently (P : TransparentProgram r ι R) (dst : Fin r)
    (f : (ι → R) → R) : Prop :=
  ∀ (inp : ι → R) (S : Fin r → R), exec P inp S = Function.update S dst (S dst + f inp)

theorem computesTransparently_addConst (dst : Fin r) (c : R) :
    ComputesTransparently (ι := ι) [.addConst dst c] dst (fun _ => c) := fun _ _ => rfl

theorem computesTransparently_addInput (dst : Fin r) (idx : ι) (sign : Bool) :
    ComputesTransparently (R := R) [.addInput dst idx sign] dst
      (fun inp => signedOne sign * inp idx) := fun _ _ => rfl

theorem computesTransparently_invert {P : TransparentProgram r ι R} {dst : Fin r}
    {f : (ι → R) → R} (hP : ComputesTransparently P dst f) :
    ComputesTransparently (invert P) dst (fun inp => -f inp) := fun inp S => by
  have h1 := exec_invert_exec P inp (Function.update S dst (S dst + -f inp))
  rw [hP] at h1
  have h2 : Function.update (Function.update S dst (S dst + -f inp)) dst
      (Function.update S dst (S dst + -f inp) dst + f inp) = S := by
    funext i
    by_cases hi : i = dst
    · subst hi; simp [add_assoc]
    · simp [Function.update_of_ne hi]
  rw [h2] at h1
  exact h1

theorem computesTransparently_append {P Q : TransparentProgram r ι R} {dst : Fin r}
    {u v : (ι → R) → R} (hP : ComputesTransparently P dst u)
    (hQ : ComputesTransparently Q dst v) :
    ComputesTransparently (P ++ Q) dst (fun inp => u inp + v inp) := fun inp S => by
  rw [exec_append, hP, hQ]
  funext i
  by_cases hi : i = dst
  · subst hi; simp [add_assoc]
  · simp [Function.update_of_ne hi]

/-- The 8-step noncommutative commutator multiplying `u inp` (added into `a` by `P`) and `v inp`
(added into `b` by `Q`) into `dst` with sign `sign`, restoring `a`, `b`, and all other registers
uniformly for every input `inp`. -/
@[expose] def commutatorMul (dst a b : Fin r) (sign : Bool)
    (ha : dst ≠ a) (hb : dst ≠ b)
    (P Q : TransparentProgram r ι R) : TransparentProgram r ι R :=
  [.addMul dst a b sign ha hb] ++ P ++
  [.addMul dst a b (!sign) ha hb] ++ Q ++
  [.addMul dst a b sign ha hb] ++ invert P ++
  [.addMul dst a b (!sign) ha hb] ++ invert Q

theorem length_commutatorMul (dst a b : Fin r) (sign : Bool)
    (ha : dst ≠ a) (hb : dst ≠ b) (P Q : TransparentProgram r ι R) :
    (commutatorMul dst a b sign ha hb P Q).length = 4 + 2 * P.length + 2 * Q.length := by
  simp only [commutatorMul, List.length_append, List.length_singleton, length_invert]
  omega

/-- Noncommutative ring commutator identity:
`t + s*(x*y) - s*((x+u)*y) + s*((x+u)*(y+v)) - s*(x*(y+v)) = t + s*(u*v)`. -/
private theorem noncomm_commutator_id (t s x y u v : R) :
    t + s * (x * y) + -(s * ((x + u) * y)) + s * ((x + u) * (y + v)) + -(s * (x * (y + v))) =
      t + s * (u * v) := by
  have h1 : (x + u) * y = x * y + u * y := add_mul x u y
  have h2 : (x + u) * (y + v) = x * y + x * v + u * y + u * v := by
    rw [add_mul, mul_add, mul_add]; abel
  have h3 : x * (y + v) = x * y + x * v := mul_add x y v
  rw [h1, h2, h3, mul_add, mul_add, mul_add, mul_add]
  abel

/-- Correctness and exact catalytic restoration of `commutatorMul` over any `[Ring R]`.
Requires `a ≠ b` (when `a = b`, the commutator produces `u * v + v * u`). -/
theorem computesTransparently_commutatorMul {dst a b : Fin r} {sign : Bool}
    (ha : dst ≠ a) (hb : dst ≠ b) (hab : a ≠ b)
    {P Q : TransparentProgram r ι R} {u v : (ι → R) → R}
    (hP : ComputesTransparently P a u) (hQ : ComputesTransparently Q b v) :
    ComputesTransparently (commutatorMul dst a b sign ha hb P Q) dst
      (fun inp => signedOne sign * (u inp * v inp)) := fun inp S => by
  have hPi := computesTransparently_invert hP
  have hQi := computesTransparently_invert hQ
  simp only [commutatorMul, exec_append, exec_cons, exec_nil, TransparentStep.exec]
  rw [hP, hQ, hPi, hQi]
  funext i
  by_cases hid : i = dst
  · subst hid
    simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne ha.symm,
      Function.update_of_ne hb.symm, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_self, add_neg_cancel_right, signedOne_not, neg_mul]
    exact noncomm_commutator_id (S i) (signedOne sign) (S a) (S b) (u inp) (v inp)
  · by_cases hia : i = a
    · subst hia
      simp [Function.update_of_ne hid, Function.update_of_ne hab, add_assoc]
    · by_cases hib : i = b
      · subst hib
        simp [Function.update_of_ne hid, Function.update_of_ne hab.symm, add_assoc]
      · simp [Function.update_of_ne hid, Function.update_of_ne hia, Function.update_of_ne hib]

/-! ### Uniform matrix-level transparent squaring (`O(4 ^ d)` steps, `2 * d + 1` registers) -/

/-- Recursive input-independent transparent repeated-squaring program adding
`signedOne sign * (inp () ^ (2 ^ k))` into register `dst` for every input `inp : Unit → R`,
using auxiliary registers `1, …, 2 * k` (invariant `dst = 0 ∨ 2 * k < dst` decreasing top-down
from `d` to `0`). -/
@[expose] def matPowProgramAux {r : ℕ} :
    (k : ℕ) → (hk : 2 * k < r) → (dst : Fin r) → (dst.val = 0 ∨ 2 * k < dst.val) →
    Bool → TransparentProgram r Unit R
  | 0, _, dst, _, sign => [.addInput dst () sign]
  | k + 1, hk, dst, hdst, sign =>
    let a : Fin r := ⟨2 * k + 1, by omega⟩
    let b : Fin r := ⟨2 * k + 2, by omega⟩
    have ha : dst ≠ a := fun h => by
      have hv : dst.val = 2 * k + 1 := congrArg Fin.val h; omega
    have hb : dst ≠ b := fun h => by
      have hv : dst.val = 2 * k + 2 := congrArg Fin.val h; omega
    let P := matPowProgramAux k (by omega) a (Or.inr (by dsimp only [a]; omega)) true
    let Q := matPowProgramAux k (by omega) b (Or.inr (by dsimp only [b]; omega)) true
    commutatorMul dst a b sign ha hb P Q

theorem three_mul_length_matPowProgramAux {r : ℕ} :
    ∀ (k : ℕ) (hk : 2 * k < r) (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * k < dst.val) (sign : Bool),
      3 * (matPowProgramAux (R := R) k hk dst hdst sign).length + 4 = 7 * 4 ^ k
  | 0, _, _, _, _ => by simp [matPowProgramAux]
  | k + 1, hk, dst, hdst, sign => by
    simp only [matPowProgramAux, length_commutatorMul]
    have ih1 := three_mul_length_matPowProgramAux (r := r) k (by omega)
      ⟨2 * k + 1, by omega⟩ (Or.inr (by dsimp only; omega)) true
    have ih2 := three_mul_length_matPowProgramAux (r := r) k (by omega)
      ⟨2 * k + 2, by omega⟩ (Or.inr (by dsimp only; omega)) true
    rw [pow_succ]; omega

theorem computesTransparently_matPowProgramAux {r : ℕ} :
    ∀ (k : ℕ) (hk : 2 * k < r) (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * k < dst.val) (sign : Bool),
      ComputesTransparently (matPowProgramAux (R := R) k hk dst hdst sign) dst
        (fun inp => signedOne sign * inp () ^ (2 ^ k))
  | 0, _, dst, _, sign => by
    simpa [matPowProgramAux] using computesTransparently_addInput (R := R) dst () sign
  | k + 1, hk, dst, hdst, sign => by
    simp only [matPowProgramAux]
    have hP := computesTransparently_matPowProgramAux (r := r) k (by omega)
      ⟨2 * k + 1, by omega⟩ (Or.inr (by dsimp only; omega)) true
    have hQ := computesTransparently_matPowProgramAux (r := r) k (by omega)
      ⟨2 * k + 2, by omega⟩ (Or.inr (by dsimp only; omega)) true
    simp only [signedOne_true, one_mul] at hP hQ
    have hab : (⟨2 * k + 1, by omega⟩ : Fin r) ≠ ⟨2 * k + 2, by omega⟩ := fun h => by
      have hv : 2 * k + 1 = 2 * k + 2 := congrArg Fin.val h; omega
    have hc := computesTransparently_commutatorMul (sign := sign)
      (ha := fun h => by have hv : dst.val = 2 * k + 1 := congrArg Fin.val h; omega)
      (hb := fun h => by have hv : dst.val = 2 * k + 2 := congrArg Fin.val h; omega)
      hab hP hQ
    have hfn : (fun inp : Unit → R => signedOne sign * (inp () ^ 2 ^ k * inp () ^ 2 ^ k)) =
        (fun inp : Unit → R => signedOne sign * inp () ^ 2 ^ (k + 1)) := by
      funext inp
      rw [← pow_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ]; omega]
    rwa [hfn] at hc

/-- Uniform (input-independent) top-level transparent repeated-squaring program on `2 * d + 1`
catalytic registers over `R` (`∃ P, ∀ A S`): for every input `A : R` (supplied as `inp : Unit → R`)
and initial catalytic state `S`, it adds `A ^ (2 ^ d)` into register `0` while restoring all other
registers (in particular, for `R = Matrix (Fin n) (Fin n) (ZMod (2 ^ m))`). -/
@[expose] def matPowProgram (d : ℕ) : TransparentProgram (2 * d + 1) Unit R :=
  matPowProgramAux (R := R) d (Nat.lt_succ_self (2 * d)) (0 : Fin (2 * d + 1)) (Or.inl rfl) true

theorem length_matPowProgram_le (d : ℕ) :
    (matPowProgram (R := R) d).length ≤ 3 * 4 ^ d := by
  have h := three_mul_length_matPowProgramAux (R := R) d (Nat.lt_succ_self (2 * d))
    (0 : Fin (2 * d + 1)) (Or.inl rfl) true
  change 3 * (matPowProgram (R := R) d).length + 4 = 7 * 4 ^ d at h
  omega

theorem computesTransparently_matPowProgram (d : ℕ) :
    ComputesTransparently (matPowProgram (R := R) d) (0 : Fin (2 * d + 1))
      (fun inp => inp () ^ (2 ^ d)) := by
  have h := computesTransparently_matPowProgramAux (R := R) d (Nat.lt_succ_self (2 * d))
    (0 : Fin (2 * d + 1)) (Or.inl rfl) true
  simpa [matPowProgram] using h

end TransparentProgram

/-! ### Explicit `O(d)`-bit iterative stack machine for `matPowProgram` -/

/-- One stack frame of the iterative matrix-powering machine (`1 + 1 + 4 = 6` bits). -/
structure MatPowFrame where
  /-- `false` targets `2 * level + 1`; `true` targets `2 * level + 2` (ignored at root). -/
  whichTarget : Bool
  /-- `true` adds `+A ^ (2 ^ level)`, `false` subtracts `-A ^ (2 ^ level)`. -/
  sign : Bool
  /-- Next phase (`0..8`) of the 8-step commutator plus pop (`8`). -/
  phase : Fin 9
  deriving DecidableEq

/-- Target register index for a frame at level `d - restLen` with enclosing stack `rest`. -/
@[expose] def matPowTarget (d : ℕ) (restLen : ℕ) (whichTarget : Bool) : Fin (2 * d + 1) :=
  if _h0 : restLen = 0 then ⟨0, by omega⟩
  else if _hle : restLen ≤ d then
    if whichTarget then ⟨2 * (d - restLen) + 2, by omega⟩
    else ⟨2 * (d - restLen) + 1, by omega⟩
  else ⟨0, by omega⟩

/-- One step of the iterative catalytic powering machine on `(stack, registers)`. -/
@[expose] def matPowIterStep {R : Type*} [Ring R] (A : R) (d : ℕ) :
    List MatPowFrame × (Fin (2 * d + 1) → R) →
      List MatPowFrame × (Fin (2 * d + 1) → R)
  | ([], S) => ([], S)
  | (f :: rest, S) =>
    let dst := matPowTarget d rest.length f.whichTarget
    match hk : d - rest.length with
    | 0 => (rest, Function.update S dst (S dst + signedOne f.sign * A))
    | k' + 1 =>
      let a : Fin (2 * d + 1) := ⟨2 * k' + 1, by omega⟩
      let b : Fin (2 * d + 1) := ⟨2 * k' + 2, by omega⟩
      match f.phase with
      | ⟨0, _⟩ =>
        ({ f with phase := ⟨1, by decide⟩ } :: rest,
          Function.update S dst (S dst + signedOne f.sign * (S a * S b)))
      | ⟨1, _⟩ =>
        (⟨false, true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨2, by decide⟩ } :: rest, S)
      | ⟨2, _⟩ =>
        ({ f with phase := ⟨3, by decide⟩ } :: rest,
          Function.update S dst (S dst + signedOne (!f.sign) * (S a * S b)))
      | ⟨3, _⟩ =>
        (⟨true, true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨4, by decide⟩ } :: rest, S)
      | ⟨4, _⟩ =>
        ({ f with phase := ⟨5, by decide⟩ } :: rest,
          Function.update S dst (S dst + signedOne f.sign * (S a * S b)))
      | ⟨5, _⟩ =>
        (⟨false, false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨6, by decide⟩ } :: rest, S)
      | ⟨6, _⟩ =>
        ({ f with phase := ⟨7, by decide⟩ } :: rest,
          Function.update S dst (S dst + signedOne (!f.sign) * (S a * S b)))
      | ⟨7, _⟩ =>
        (⟨true, false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨8, by decide⟩ } :: rest, S)
      | ⟨8, _⟩ => (rest, S)

/-- Exact step count `4 ^ (k + 1) - 3` executed by one level-`k` call of `matPowIterStep`. -/
@[expose] def matPowIterSteps (k : ℕ) : ℕ := 4 ^ (k + 1) - 3

theorem matPowIterSteps_zero : matPowIterSteps 0 = 1 := rfl

theorem matPowIterSteps_succ (k : ℕ) :
    matPowIterSteps (k + 1) = 4 * matPowIterSteps k + 9 := by
  simp only [matPowIterSteps]
  have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  rw [show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ]
  omega

theorem matPowIterSteps_le (k : ℕ) : matPowIterSteps k ≤ 4 * 4 ^ k := by
  simp only [matPowIterSteps, pow_succ']
  omega

private theorem matPowTarget_disjoint {d restLen k' : ℕ} (wT : Bool)
    (hle : restLen ≤ d) (hk : d - restLen = k' + 1) :
    matPowTarget d restLen wT ≠ ⟨2 * k' + 1, by omega⟩ ∧
    matPowTarget d restLen wT ≠ ⟨2 * k' + 2, by omega⟩ := by
  simp only [matPowTarget]
  split_ifs with h0 hle' <;> constructor <;> intro h <;>
    have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega

private theorem matPowIterStep_eq_zero {R : Type*} [Ring R] (A : R) (d : ℕ)
    (f : MatPowFrame) (rest : List MatPowFrame) (S : Fin (2 * d + 1) → R)
    (hk : d - rest.length = 0) :
    matPowIterStep A d (f :: rest, S) =
      (rest, Function.update S (matPowTarget d rest.length f.whichTarget)
        (S (matPowTarget d rest.length f.whichTarget) + signedOne f.sign * A)) := by
  unfold matPowIterStep; dsimp only; split
  · rfl
  · omega

private theorem matPowIterStep_eq_succ {R : Type*} [Ring R] (A : R) (d k' : ℕ)
    (f : MatPowFrame) (rest : List MatPowFrame) (S : Fin (2 * d + 1) → R)
    (hk : d - rest.length = k' + 1) :
    matPowIterStep A d (f :: rest, S) =
      let dst := matPowTarget d rest.length f.whichTarget
      let a : Fin (2 * d + 1) := ⟨2 * k' + 1, by omega⟩
      let b : Fin (2 * d + 1) := ⟨2 * k' + 2, by omega⟩
      match f.phase with
      | ⟨0, _⟩ =>
        ({ f with phase := ⟨1, by decide⟩ } :: rest,
          Function.update S dst (S dst + signedOne f.sign * (S a * S b)))
      | ⟨1, _⟩ =>
        (⟨false, true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨2, by decide⟩ } :: rest, S)
      | ⟨2, _⟩ =>
        ({ f with phase := ⟨3, by decide⟩ } :: rest,
          Function.update S dst (S dst + signedOne (!f.sign) * (S a * S b)))
      | ⟨3, _⟩ =>
        (⟨true, true, ⟨0, by decide⟩⟩ :: { f with phase := ⟨4, by decide⟩ } :: rest, S)
      | ⟨4, _⟩ =>
        ({ f with phase := ⟨5, by decide⟩ } :: rest,
          Function.update S dst (S dst + signedOne f.sign * (S a * S b)))
      | ⟨5, _⟩ =>
        (⟨false, false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨6, by decide⟩ } :: rest, S)
      | ⟨6, _⟩ =>
        ({ f with phase := ⟨7, by decide⟩ } :: rest,
          Function.update S dst (S dst + signedOne (!f.sign) * (S a * S b)))
      | ⟨7, _⟩ =>
        (⟨true, false, ⟨0, by decide⟩⟩ :: { f with phase := ⟨8, by decide⟩ } :: rest, S)
      | ⟨8, _⟩ => (rest, S) := by
  unfold matPowIterStep; dsimp only; split
  · omega
  · rename_i k'' heq
    have hkeq : k'' = k' := by omega
    subst hkeq; rfl

private theorem matPowIterStep_run_level {R : Type*} [Ring R] (A : R) (d : ℕ) :
    ∀ (k : ℕ) (rest : List MatPowFrame) (hle : rest.length ≤ d) (hk : d - rest.length = k)
      (wT sign : Bool) (S : Fin (2 * d + 1) → R),
      (matPowIterStep A d)^[matPowIterSteps k] (⟨wT, sign, ⟨0, by decide⟩⟩ :: rest, S) =
        (rest, Function.update S (matPowTarget d rest.length wT)
          (S (matPowTarget d rest.length wT) + signedOne sign * A ^ (2 ^ k)))
  | 0, rest, _, hk, wT, sign, S => by
    rw [matPowIterSteps_zero, Function.iterate_one, matPowIterStep_eq_zero A d _ rest S hk]
    simp
  | k + 1, rest, hle, hk, wT, sign, S => by
    set dst := matPowTarget d rest.length wT
    set a : Fin (2 * d + 1) := ⟨2 * k + 1, by omega⟩
    set b : Fin (2 * d + 1) := ⟨2 * k + 2, by omega⟩
    have hdisj := matPowTarget_disjoint wT hle hk
    have ha : dst ≠ a := hdisj.1
    have hb : dst ≠ b := hdisj.2
    have hab : a ≠ b := fun h => by
      have hv : 2 * k + 1 = 2 * k + 2 := congrArg Fin.val h; omega
    have hlen1 : rest.length + 1 ≤ d := by omega
    have hsub1 : d - (rest.length + 1) = k := by omega
    have hta : matPowTarget d (rest.length + 1) false = a := by
      simp [matPowTarget, hlen1, hsub1, a]
    have htb : matPowTarget d (rest.length + 1) true = b := by
      simp [matPowTarget, hlen1, hsub1, b]
    have hsplit : matPowIterSteps (k + 1) =
        1 + matPowIterSteps k + 1 + 1 + matPowIterSteps k +
        1 + 1 + matPowIterSteps k + 1 + 1 + matPowIterSteps k + 1 + 1 := by
      rw [matPowIterSteps_succ]; omega
    rw [hsplit]
    rw [Function.iterate_add_apply (matPowIterStep A d) _ 1, Function.iterate_one,
      matPowIterStep_eq_succ A d k _ rest S hk]
    dsimp only
    set S1 := Function.update S dst (S dst + signedOne sign * (S a * S b))
    rw [Function.iterate_add_apply (matPowIterStep A d) _ 1, Function.iterate_one,
      matPowIterStep_eq_succ A d k _ rest S1 hk]
    dsimp only
    rw [Function.iterate_add_apply (matPowIterStep A d) _ (matPowIterSteps k)]
    rw [matPowIterStep_run_level A d k ({ whichTarget := wT, sign := sign, phase := ⟨2, by decide⟩ }
      :: rest) hlen1 hsub1 false true S1]
    simp only [List.length_cons, hta, signedOne_true, one_mul]
    set S2 := Function.update S1 a (S1 a + A ^ (2 ^ k))
    rw [Function.iterate_add_apply (matPowIterStep A d) _ 1, Function.iterate_one,
      matPowIterStep_eq_succ A d k _ rest S2 hk]
    dsimp only
    set S3 := Function.update S2 dst (S2 dst + signedOne (!sign) * (S2 a * S2 b))
    rw [Function.iterate_add_apply (matPowIterStep A d) _ 1, Function.iterate_one,
      matPowIterStep_eq_succ A d k _ rest S3 hk]
    dsimp only
    rw [Function.iterate_add_apply (matPowIterStep A d) _ (matPowIterSteps k)]
    rw [matPowIterStep_run_level A d k ({ whichTarget := wT, sign := sign, phase := ⟨4, by decide⟩ }
      :: rest) hlen1 hsub1 true true S3]
    simp only [List.length_cons, htb, signedOne_true, one_mul]
    set S4 := Function.update S3 b (S3 b + A ^ (2 ^ k))
    rw [Function.iterate_add_apply (matPowIterStep A d) _ 1, Function.iterate_one,
      matPowIterStep_eq_succ A d k _ rest S4 hk]
    dsimp only
    set S5 := Function.update S4 dst (S4 dst + signedOne sign * (S4 a * S4 b))
    rw [Function.iterate_add_apply (matPowIterStep A d) _ 1, Function.iterate_one,
      matPowIterStep_eq_succ A d k _ rest S5 hk]
    dsimp only
    rw [Function.iterate_add_apply (matPowIterStep A d) _ (matPowIterSteps k)]
    rw [matPowIterStep_run_level A d k ({ whichTarget := wT, sign := sign, phase := ⟨6, by decide⟩ }
      :: rest) hlen1 hsub1 false false S5]
    simp only [List.length_cons, hta, signedOne_false, neg_mul, one_mul]
    set S6 := Function.update S5 a (S5 a + -(A ^ (2 ^ k)))
    rw [Function.iterate_add_apply (matPowIterStep A d) _ 1, Function.iterate_one,
      matPowIterStep_eq_succ A d k _ rest S6 hk]
    dsimp only
    set S7 := Function.update S6 dst (S6 dst + signedOne (!sign) * (S6 a * S6 b))
    rw [Function.iterate_add_apply (matPowIterStep A d) _ 1, Function.iterate_one,
      matPowIterStep_eq_succ A d k _ rest S7 hk]
    dsimp only
    rw [Function.iterate_add_apply (matPowIterStep A d) _ (matPowIterSteps k)]
    rw [matPowIterStep_run_level A d k ({ whichTarget := wT, sign := sign, phase := ⟨8, by decide⟩ }
      :: rest) hlen1 hsub1 true false S7]
    simp only [List.length_cons, htb, signedOne_false, neg_mul, one_mul]
    set S8 := Function.update S7 b (S7 b + -(A ^ (2 ^ k)))
    rw [Function.iterate_one, matPowIterStep_eq_succ A d k _ rest S8 hk]
    dsimp only
    congr 1
    funext i
    have hpow : A ^ (2 ^ (k + 1)) = A ^ (2 ^ k) * A ^ (2 ^ k) := by
      rw [← pow_add, pow_succ]; congr 1; omega
    rw [hpow]
    dsimp only [S8, S7, S6, S5, S4, S3, S2, S1]
    by_cases hid : i = dst
    · subst hid
      simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne ha.symm,
        Function.update_of_ne hb.symm, Function.update_of_ne hab, Function.update_of_ne hab.symm,
        Function.update_self, add_neg_cancel_right, signedOne_not, neg_mul]
      exact TransparentProgram.noncomm_commutator_id (S dst) (signedOne sign) (S a) (S b)
        (A ^ (2 ^ k)) (A ^ (2 ^ k))
    · by_cases hia : i = a
      · subst hia
        simp [Function.update_of_ne hid, Function.update_of_ne hab, add_assoc]
      · by_cases hib : i = b
        · subst hib
          simp [Function.update_of_ne hid, Function.update_of_ne hab.symm, add_assoc]
        · simp [Function.update_of_ne hid, Function.update_of_ne hia, Function.update_of_ne hib]

/-- Exact specification of the top-level iterative matrix-powering stack machine: in
`4 ^ (d + 1) - 3` steps it empties the stack, adds `signedOne sign * A ^ (2 ^ d)` into register `0`,
and restores all `2 * d` auxiliary registers. -/
theorem matPowIterStep_spec {R : Type*} [Ring R] (A : R) (d : ℕ) (sign : Bool)
    (S : Fin (2 * d + 1) → R) :
    (matPowIterStep A d)^[matPowIterSteps d] ([⟨false, sign, ⟨0, by decide⟩⟩], S) =
      ([], Function.update S (0 : Fin (2 * d + 1))
        (S (0 : Fin (2 * d + 1)) + signedOne sign * A ^ (2 ^ d))) := by
  have h := matPowIterStep_run_level A d d [] (Nat.zero_le d) (Nat.sub_zero d) false sign S
  have ht : matPowTarget d 0 false = (0 : Fin (2 * d + 1)) := rfl
  simpa only [List.length_nil, ht] using h

/-- Stack height never exceeds `d + 1` along any prefix of the iterative run. -/
theorem matPowIterStep_stack_le {R : Type*} [Ring R] (A : R) (d : ℕ) :
    ∀ t : ℕ, ∀ st : List MatPowFrame, st.length ≤ d + 1 →
      ∀ S : Fin (2 * d + 1) → R,
        ((matPowIterStep A d)^[t] (st, S)).1.length ≤ d + 1
  | 0, _, hst, _ => hst
  | t + 1, [], _, S => by
    rw [Function.iterate_succ_apply]
    exact matPowIterStep_stack_le A d t [] (Nat.zero_le _) S
  | t + 1, f :: rest, hst, S => by
    rw [Function.iterate_succ_apply]
    refine matPowIterStep_stack_le A d t _ ?_ _
    split
    · dsimp only; simp only [List.length_cons] at hst; omega
    · rcases f with ⟨wT, sgn, ⟨ph, hph⟩⟩
      interval_cases ph <;> dsimp only <;> simp only [List.length_cons] at hst ⊢ <;> omega

/-! ### Generic base-`B` frame-stack encoding -/

/-- Base-`B` encoding of a frame stack into a single natural number (`0` represents `[]`, shifting
each frame code `enc f` by `+ 1` so pushing a `0`-coded frame onto `[]` remains nonzero). -/
@[expose] def encodeStackBase {α : Type*} (B : ℕ) (enc : α → ℕ) : List α → ℕ
  | [] => 0
  | f :: rest => encodeStackBase B enc rest * B + (enc f + 1)

theorem encodeStackBase_nil {α : Type*} (B : ℕ) (enc : α → ℕ) :
    encodeStackBase B enc [] = 0 := rfl

theorem encodeStackBase_cons {α : Type*} (B : ℕ) (enc : α → ℕ) (f : α) (rest : List α) :
    encodeStackBase B enc (f :: rest) = encodeStackBase B enc rest * B + (enc f + 1) := rfl

theorem encodeStackBase_cons_pos {α : Type*} (B : ℕ) (enc : α → ℕ) (f : α) (rest : List α) :
    0 < encodeStackBase B enc (f :: rest) := by
  simp [encodeStackBase]

theorem encodeStackBase_cons_mod {α : Type*} {B : ℕ} {enc : α → ℕ} {f : α}
    (hf : enc f + 1 < B) (rest : List α) :
    encodeStackBase B enc (f :: rest) % B - 1 = enc f := by
  simp only [encodeStackBase]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hf]
  omega

theorem encodeStackBase_cons_div {α : Type*} {B : ℕ} {enc : α → ℕ} {f : α}
    (hf : enc f + 1 < B) (rest : List α) :
    encodeStackBase B enc (f :: rest) / B = encodeStackBase B enc rest := by
  simp only [encodeStackBase]
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hf, Nat.add_zero]

theorem encodeStackBase_injective {α : Type*} {B : ℕ} {enc : α → ℕ}
    (hB : ∀ f, enc f + 1 < B) (hinj : Function.Injective enc) :
    Function.Injective (encodeStackBase B enc) := by
  intro s₁
  induction s₁ with
  | nil =>
    intro s₂ h
    cases s₂ with
    | nil => rfl
    | cons f rest => exact absurd h.symm (Nat.ne_of_gt (encodeStackBase_cons_pos B enc f rest))
  | cons f₁ rest₁ ih =>
    intro s₂ h
    cases s₂ with
    | nil => exact absurd h (Nat.ne_of_gt (encodeStackBase_cons_pos B enc f₁ rest₁))
    | cons f₂ rest₂ =>
      have hdiv : encodeStackBase B enc rest₁ = encodeStackBase B enc rest₂ := by
        have := congrArg (· / B) h
        rwa [encodeStackBase_cons_div (hB f₁), encodeStackBase_cons_div (hB f₂)] at this
      have hmod : enc f₁ = enc f₂ := by
        have := congrArg (fun n => n % B - 1) h
        rwa [encodeStackBase_cons_mod (hB f₁), encodeStackBase_cons_mod (hB f₂)] at this
      rw [hinj hmod, ih hdiv]

theorem encodeStackBase_lt_pow {α : Type*} {B : ℕ} {enc : α → ℕ}
    (hB : ∀ f, enc f + 1 < B) :
    ∀ stk : List α, encodeStackBase B enc stk < B ^ stk.length
  | [] => by simp [encodeStackBase]
  | f :: rest => by
    have ih := encodeStackBase_lt_pow hB rest
    have hf := hB f
    simp only [encodeStackBase, List.length_cons, pow_succ]
    nlinarith

/-! ### Prime-free exact `ZMod (2 ^ m)` directed graph reachability -/

/-- Reflexive `0/1` adjacency matrix of `adj : Fin n → Fin n → Bool` over any semiring `R`. -/
@[expose] def reflAdjMat {n : ℕ} {R : Type*} [Zero R] [One R]
    (adj : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun u v => if u = v ∨ adj u v = true then 1 else 0

/-- Bit width `2 * n * ⌈log₂ n⌉ + 1` guaranteeing zero wraparound in `(reflAdjMat adj) ^ (2 ^ d)`
over `ZMod (2 ^ m)`. -/
@[expose] def reachBitWidth (n : ℕ) : ℕ :=
  2 * n * Nat.clog 2 n + 1

theorem reflAdjMat_pow_le {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ (L : ℕ) (_ : 1 ≤ L) (u v : Fin n),
      (reflAdjMat (R := ℕ) adj ^ L) u v ≤ n ^ (L - 1)
  | 0, hL, _, _ => absurd hL (by decide)
  | 1, _, u, v => by
    simp only [pow_one, reflAdjMat, Matrix.of_apply, Nat.sub_self, pow_zero]
    split_ifs <;> decide
  | L + 2, _, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    calc ∑ w : Fin n, (reflAdjMat (R := ℕ) adj ^ (L + 1)) u w * reflAdjMat (R := ℕ) adj w v
        ≤ ∑ _w : Fin n, n ^ L * 1 := by
          refine Finset.sum_le_sum fun w _ => Nat.mul_le_mul
            (reflAdjMat_pow_le adj (L + 1) (by omega) u w) ?_
          simp only [reflAdjMat, Matrix.of_apply]; split_ifs <;> decide
      _ = n ^ (L + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            pow_succ']

theorem reflAdjMat_pow_two_clog_lt {n : ℕ} (hn : 1 ≤ n) (adj : Fin n → Fin n → Bool)
    (u v : Fin n) :
    (reflAdjMat (R := ℕ) adj ^ (2 ^ Nat.clog 2 n)) u v < 2 ^ reachBitWidth n := by
  have hLpos : 1 ≤ 2 ^ Nat.clog 2 n := Nat.one_le_pow _ _ (by decide)
  have hLle : 2 ^ Nat.clog 2 n ≤ 2 * n := by
    rcases eq_or_ne n 1 with rfl | hne
    · simp
    · have hgt : 1 < n := by omega
      have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hgt
      have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 hgt
      have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      omega
  have hnle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  calc (reflAdjMat (R := ℕ) adj ^ (2 ^ Nat.clog 2 n)) u v
      ≤ n ^ (2 ^ Nat.clog 2 n - 1) := reflAdjMat_pow_le adj _ hLpos u v
    _ ≤ n ^ (2 * n) := Nat.pow_le_pow_right hn (by omega)
    _ ≤ (2 ^ Nat.clog 2 n) ^ (2 * n) := Nat.pow_le_pow_left hnle (2 * n)
    _ = 2 ^ (2 * n * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ reachBitWidth n := by
        simp only [reachBitWidth]
        exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

private theorem reflAdjMat_pow_pos_iff_relatesWithinSteps {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ (L : ℕ) (u v : Fin n),
      0 < (reflAdjMat (R := ℕ) adj ^ L) u v ↔
        Relation.RelatesWithinSteps (fun a b => adj a b = true) u v L
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply]
    constructor
    · intro h
      split_ifs at h with heq
      · subst heq; exact .refl _
      · exact absurd h (by decide)
    · intro h
      have heq : u = v := by simpa using h
      subst heq; simp
  | L + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
      Relation.RelatesWithinSteps.succ_iff]
    constructor
    · rintro ⟨w, _, hpos⟩
      have h1 : 0 < (reflAdjMat (R := ℕ) adj ^ L) u w := Nat.pos_of_mul_pos_right hpos
      have h2 : 0 < reflAdjMat (R := ℕ) adj w v := Nat.pos_of_mul_pos_left hpos
      refine ⟨w, (reflAdjMat_pow_pos_iff_relatesWithinSteps adj L u w).mp h1, ?_⟩
      simp only [reflAdjMat, Matrix.of_apply] at h2
      split_ifs at h2 with hedge
      · exact hedge.elim (fun h => h ▸ .refl) fun h => .single h
      · exact absurd h2 (by decide)
    · rintro ⟨w, hw1, hw2⟩
      refine ⟨w, Finset.mem_univ w, Nat.mul_pos
        ((reflAdjMat_pow_pos_iff_relatesWithinSteps adj L u w).mpr hw1) ?_⟩
      cases hw2 with
      | refl => simp [reflAdjMat]
      | single h => simp [reflAdjMat, h]

private theorem map_reflAdjMat_pow {n m : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ (L : ℕ) (u v : Fin n),
      (reflAdjMat (R := ZMod m) adj ^ L) u v =
        ((reflAdjMat (R := ℕ) adj ^ L) u v : ZMod m)
  | 0, u, v => by
    simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | L + 1, u, v => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_reflAdjMat_pow adj L u w, Nat.cast_mul]
    congr 1
    simp only [reflAdjMat, Matrix.of_apply]; split_ifs <;> simp

/-- **Exact prime-free `ZMod (2 ^ m)` directed reachability**: for `n ≥ 1`, `d = ⌈log₂ n⌉`, and
`m = 2 * n * d + 1`, entry `(s, t)` of `(reflAdjMat adj) ^ (2 ^ d)` over `ZMod (2 ^ m)` is nonzero
iff `t` is reachable from `s` in `adj`. -/
theorem reflAdjMat_zmod_pow_ne_zero_iff {n : ℕ} (hn : 1 ≤ n) (adj : Fin n → Fin n → Bool)
    (s t : Fin n) :
    (reflAdjMat (R := ZMod (2 ^ reachBitWidth n)) adj ^ (2 ^ Nat.clog 2 n)) s t ≠ 0 ↔
      Relation.ReflTransGen (fun a b => adj a b = true) s t := by
  rw [map_reflAdjMat_pow, Ne, ZMod.natCast_eq_zero_iff]
  have hlt := reflAdjMat_pow_two_clog_lt hn adj s t
  have hiff : ¬ 2 ^ reachBitWidth n ∣ (reflAdjMat (R := ℕ) adj ^ (2 ^ Nat.clog 2 n)) s t ↔
      0 < (reflAdjMat (R := ℕ) adj ^ (2 ^ Nat.clog 2 n)) s t := by
    constructor
    · intro hnd; exact Nat.pos_of_ne_zero fun h0 => hnd (h0 ▸ dvd_zero _)
    · intro hpos hdvd; exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hlt)
  rw [hiff, reflAdjMat_pow_pos_iff_relatesWithinSteps]
  have hr := Relation.reflTransGen_iff_relatesWithinSteps_two_pow_clog
    (r := fun a b : Fin n => adj a b = true) (a := s) (b := t)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hr
  exact hr.symm

/-! ### Bitwise `ZMod (2 ^ m)` ripple-carry/borrow and 1-carry-bit extraction -/

/-- Interpret an `m`-bit vector `bits : Fin m → Bool` (LSB first) as an element of
`ZMod (2 ^ m)`. -/
@[expose] def ofBits {m : ℕ} (bits : Fin m → Bool) : ZMod (2 ^ m) :=
  ∑ i : Fin m, if bits i then (2 ^ i.val : ZMod (2 ^ m)) else 0

/-- Extract the `m`-bit LSB-first representation of `x : ZMod (2 ^ m)`. -/
@[expose] def toBits {m : ℕ} (x : ZMod (2 ^ m)) : Fin m → Bool :=
  fun i => x.val.testBit i.val

private theorem sum_testBit_two_pow :
    ∀ (m x : ℕ), (∑ i : Fin m, if x.testBit i.val then 2 ^ i.val else 0) = x % 2 ^ m
  | 0, x => by simp [Nat.mod_one]
  | m + 1, x => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sum_testBit_two_pow m x]
    have hmod : x % 2 ^ (m + 1) = x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2) := by
      rw [pow_succ, Nat.mod_mul]
    rw [hmod, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ m) with h0 | h1
    · simp [h0]
    · simp [h1]

@[simp] theorem ofBits_toBits {m : ℕ} (x : ZMod (2 ^ m)) : ofBits (toBits x) = x := by
  have : NeZero (2 ^ m) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos m)⟩
  have hcast : ofBits (toBits x) =
      ((∑ i : Fin m, if x.val.testBit i.val then 2 ^ i.val else 0 : ℕ) : ZMod (2 ^ m)) := by
    simp only [ofBits, toBits, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h <;> simp [h]
  rw [hcast, sum_testBit_two_pow, Nat.mod_eq_of_lt (ZMod.val_lt x), ZMod.natCast_zmod_val]

/-- Injectivity of `ofBits : (Fin m → Bool) → ZMod (2 ^ m)` via finite cardinality. -/
theorem ofBits_injective {m : ℕ} : Function.Injective (@ofBits m) := by
  have hsurj : Function.Surjective (@ofBits m) := fun x => ⟨toBits x, ofBits_toBits x⟩
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  exact ((Fintype.bijective_iff_surjective_and_card (@ofBits m)).mpr
    ⟨hsurj, by simp [ZMod.card]⟩).1

/-- Left inverse of `ofBits`: `toBits (ofBits bits) = bits`. -/
@[simp] theorem toBits_ofBits {m : ℕ} (bits : Fin m → Bool) :
    toBits (ofBits bits) = bits :=
  ofBits_injective (ofBits_toBits (ofBits bits))

private theorem ofBits_update_flip {m : ℕ} (bits : Fin m → Bool) (idx : Fin m) :
    ofBits (Function.update bits idx (!bits idx)) =
      ofBits bits +
        if bits idx then -(2 ^ idx.val : ZMod (2 ^ m)) else (2 ^ idx.val : ZMod (2 ^ m)) := by
  let f : Fin m → ZMod (2 ^ m) := fun i => if bits i then (2 ^ i.val : ZMod (2 ^ m)) else 0
  let g : Fin m → ZMod (2 ^ m) :=
    fun i => if Function.update bits idx (!bits idx) i then (2 ^ i.val : ZMod (2 ^ m)) else 0
  have hrest : ∑ i ∈ Finset.univ.erase idx, g i = ∑ i ∈ Finset.univ.erase idx, f i :=
    Finset.sum_congr rfl fun i hi => by
      simp only [f, g, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  change ∑ i : Fin m, g i = (∑ i : Fin m, f i) + _
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ idx),
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ idx), hrest]
  cases hb : bits idx <;> simp [f, g, hb] <;> ring

/-- Ripple-carry increment starting at bit index `p` (flips bits strictly by single-bit
negation). -/
@[expose] def rippleAddBit (m : ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | p, bits =>
    if hp : p < m then
      let b := bits ⟨p, hp⟩
      let bits' := Function.update bits ⟨p, hp⟩ (!b)
      if b then rippleAddBit m (p + 1) bits' else bits'
    else bits
  termination_by p => m - p

theorem ofBits_rippleAddBit (m : ℕ) :
    ∀ (p : ℕ) (bits : Fin m → Bool),
      ofBits (rippleAddBit m p bits) = ofBits bits + (2 ^ p : ZMod (2 ^ m)) := by
  intro p
  induction hrem : m - p generalizing p with
  | zero =>
    intro bits
    have hge : m ≤ p := by omega
    rw [rippleAddBit]
    simp only [show ¬p < m by omega, ↓reduceDIte]
    have hz : (2 ^ p : ZMod (2 ^ m)) = 0 := by
      rw [show (2 ^ p : ZMod (2 ^ m)) = ((2 ^ p : ℕ) : ZMod (2 ^ m)) by simp,
        ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow 2 hge
    rw [hz, add_zero]
  | succ r ih =>
    intro bits
    have hp : p < m := by omega
    rw [rippleAddBit]
    simp only [hp, ↓reduceDIte]
    set idx : Fin m := ⟨p, hp⟩
    cases hb : bits idx with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf := ofBits_update_flip bits idx
      simpa [hb, idx] using hf
    | true =>
      simp only [↓reduceIte]
      rw [ih (p + 1) (by omega), ← hb, ofBits_update_flip bits idx]
      simp only [hb, ↓reduceIte, idx, pow_succ]
      ring

/-- Ripple-borrow decrement starting at bit index `p` (strictly single-bit flips). -/
@[expose] def rippleSubBit (m : ℕ) : ℕ → (Fin m → Bool) → (Fin m → Bool)
  | p, bits =>
    if hp : p < m then
      let b := bits ⟨p, hp⟩
      let bits' := Function.update bits ⟨p, hp⟩ (!b)
      if b then bits' else rippleSubBit m (p + 1) bits'
    else bits
  termination_by p => m - p

theorem ofBits_rippleSubBit (m : ℕ) :
    ∀ (p : ℕ) (bits : Fin m → Bool),
      ofBits (rippleSubBit m p bits) = ofBits bits - (2 ^ p : ZMod (2 ^ m)) := by
  intro p
  induction hrem : m - p generalizing p with
  | zero =>
    intro bits
    have hge : m ≤ p := by omega
    rw [rippleSubBit]
    simp only [show ¬p < m by omega, ↓reduceDIte]
    have hz : (2 ^ p : ZMod (2 ^ m)) = 0 := by
      rw [show (2 ^ p : ZMod (2 ^ m)) = ((2 ^ p : ℕ) : ZMod (2 ^ m)) by simp,
        ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow 2 hge
    rw [hz, sub_zero]
  | succ r ih =>
    intro bits
    have hp : p < m := by omega
    rw [rippleSubBit]
    simp only [hp, ↓reduceDIte]
    set idx : Fin m := ⟨p, hp⟩
    cases hb : bits idx with
    | true =>
      simp only [↓reduceIte]
      have hf := ofBits_update_flip bits idx
      simpa [hb, idx, sub_eq_add_neg] using hf
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (p + 1) (by omega), ← hb, ofBits_update_flip bits idx]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, idx, pow_succ]
      ring

/-- Schoolbook bitwise multiply-accumulate `dst ← dst + signedOne sign * (a * b)` in `ZMod (2 ^ m)`,
modifying `dst` purely via `rippleAddBit` / `rippleSubBit`. -/
@[expose] def addMulBits (m : ℕ) (sign : Bool) (a b dst : Fin m → Bool) : Fin m → Bool :=
  (List.finRange m).foldl (fun acc i =>
    (List.finRange m).foldl (fun acc' j =>
      if a i && b j then
        if sign then rippleAddBit m (i.val + j.val) acc'
        else rippleSubBit m (i.val + j.val) acc'
      else acc') acc) dst

private theorem ofBits_foldl_inner {m : ℕ} (sign : Bool) (a b : Fin m → Bool) (i : Fin m) :
    ∀ (l : List (Fin m)) (acc : Fin m → Bool),
      ofBits (l.foldl (fun acc' j =>
        if a i && b j then
          if sign then rippleAddBit m (i.val + j.val) acc'
          else rippleSubBit m (i.val + j.val) acc'
        else acc') acc) =
      ofBits acc + (l.map fun j =>
        if a i && b j then signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0).sum
  | [], acc => by simp
  | j :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ofBits_foldl_inner sign a b i l]
    cases ha : a i <;> cases hb : b j <;> cases sign <;>
      simp [ofBits_rippleAddBit, ofBits_rippleSubBit, sub_eq_add_neg, add_assoc]

private theorem ofBits_foldl_outer {m : ℕ} (sign : Bool) (a b : Fin m → Bool) :
    ∀ (l : List (Fin m)) (acc : Fin m → Bool),
      ofBits (l.foldl (fun acc i =>
        (List.finRange m).foldl (fun acc' j =>
          if a i && b j then
            if sign then rippleAddBit m (i.val + j.val) acc'
            else rippleSubBit m (i.val + j.val) acc'
          else acc') acc) acc) =
      ofBits acc + (l.map fun i =>
        ∑ j : Fin m,
          if a i && b j then signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0).sum
  | [], acc => by simp
  | i :: l, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ofBits_foldl_outer sign a b l, ofBits_foldl_inner]
    have hsum : ((List.finRange m).map fun j =>
        if a i && b j then signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0).sum =
        ∑ j : Fin m,
          if a i && b j then signedOne sign * (2 ^ (i.val + j.val) : ZMod (2 ^ m)) else 0 := by
      rw [← Fin.sum_univ_def]
    rw [hsum, add_assoc]

theorem ofBits_addMulBits {m : ℕ} (sign : Bool) (a b dst : Fin m → Bool) :
    ofBits (addMulBits m sign a b dst) =
      ofBits dst + signedOne sign * (ofBits a * ofBits b) := by
  rw [addMulBits, ofBits_foldl_outer, ← Fin.sum_univ_def]
  congr 1
  simp only [ofBits]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases a i <;> cases b j <;> simp [pow_add]

/-- **1-clean-bit zero test in `ZMod (2 ^ m)`**: `x ≠ 0` iff some bit of `τ + x` differs from
`τ`. -/
theorem zmod_ne_zero_iff_exists_testBit_add_ne {m : ℕ} (τ x : ZMod (2 ^ m)) :
    x ≠ 0 ↔ ∃ i : Fin m, (τ + x).val.testBit i.val ≠ τ.val.testBit i.val := by
  constructor
  · intro hx
    by_contra hall
    push Not at hall
    have htb : toBits (τ + x) = toBits τ := funext hall
    have heq : τ + x = τ := by rw [← ofBits_toBits (τ + x), htb, ofBits_toBits]
    exact hx (add_left_cancel (a := τ) (by simpa using heq))
  · rintro ⟨i, hi⟩ h0
    subst h0
    simp at hi

/-- Carry bit tracked when streaming `x` from LSB to MSB given only single-bit probes of `τ` and
`s = τ + x` (`1` clean carry bit total). -/
@[expose] def extractCarry (τ s : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 =>
    let c := extractCarry τ s i
    let ti := τ.testBit i
    let xi := s.testBit i ^^ ti ^^ c
    (ti && xi) || (ti && c) || (xi && c)

/-- Recovered bit `i` of `x` from single-bit probes of `τ` and `s = τ + x`. -/
@[expose] def extractBit (τ s : ℕ) (i : ℕ) : Bool :=
  s.testBit i ^^ τ.testBit i ^^ extractCarry τ s i

private theorem add_div_two_pow_eq (τ x i : ℕ) :
    (τ + x) / 2 ^ i =
      τ / 2 ^ i + x / 2 ^ i + if 2 ^ i ≤ τ % 2 ^ i + x % 2 ^ i then 1 else 0 := by
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hltτ : τ % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hltx : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hc : (τ % 2 ^ i + x % 2 ^ i) / 2 ^ i =
      if 2 ^ i ≤ τ % 2 ^ i + x % 2 ^ i then 1 else 0 := by
    split_ifs with h
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  have hdiv := Nat.div_add_mod τ (2 ^ i)
  have hdiv' := Nat.div_add_mod x (2 ^ i)
  have hdiv'' := Nat.div_add_mod (τ % 2 ^ i + x % 2 ^ i) (2 ^ i)
  have hrem : (τ % 2 ^ i + x % 2 ^ i) % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have heq : τ + x =
      2 ^ i * (τ / 2 ^ i + x / 2 ^ i + (τ % 2 ^ i + x % 2 ^ i) / 2 ^ i) +
      (τ % 2 ^ i + x % 2 ^ i) % 2 ^ i := by linarith
  rw [heq, Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, add_zero, hc]

private theorem testBit_eq_decide_div_mod (a i : ℕ) :
    a.testBit i = decide (a / 2 ^ i % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with h | h <;> simp [h]

private theorem extractCarry_add (τ x : ℕ) :
    ∀ i : ℕ, extractCarry τ (τ + x) i = decide (2 ^ i ≤ τ % 2 ^ i + x % 2 ^ i)
  | 0 => by simp [extractCarry, Nat.mod_one]
  | i + 1 => by
    rw [extractCarry, extractCarry_add τ x i]
    have hτ : τ % 2 ^ (i + 1) = τ % 2 ^ i + 2 ^ i * (τ / 2 ^ i % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hx : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (x / 2 ^ i % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hltτ : τ % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have hltx : x % 2 ^ i < 2 ^ i := Nat.mod_lt _ (Nat.two_pow_pos i)
    rw [testBit_eq_decide_div_mod (τ + x) i, testBit_eq_decide_div_mod τ i,
      add_div_two_pow_eq τ x i, hτ, hx, pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (τ / 2 ^ i) with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h1 | h1 <;>
    by_cases hc : 2 ^ i ≤ τ % 2 ^ i + x % 2 ^ i <;>
    simp [Nat.add_mod, h0, h1, hc] <;> omega

private theorem extractCarry_mod_eq {m τ s : ℕ} :
    ∀ i ≤ m, extractCarry τ (s % 2 ^ m) i = extractCarry τ s i
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [extractCarry, extractCarry_mod_eq (m := m) i (by omega), Nat.testBit_mod_two_pow,
      show i < m by omega, decide_true, Bool.true_and]

/-- **1-clean-carry-bit streaming extraction**: for arbitrary `τ, x : ZMod (2 ^ m)` and every bit
`i : Fin m`, `extractBit τ.val (τ + x).val i.val = x.val.testBit i.val`. -/
theorem extractBit_zmod_add {m : ℕ} (τ x : ZMod (2 ^ m)) (i : Fin m) :
    extractBit τ.val (τ + x).val i.val = x.val.testBit i.val := by
  have : NeZero (2 ^ m) := ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos m)⟩
  rw [ZMod.val_add, extractBit, extractCarry_mod_eq i.val (Nat.le_of_lt i.isLt),
    Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and, extractCarry_add,
    testBit_eq_decide_div_mod (τ.val + x.val) i.val, testBit_eq_decide_div_mod τ.val i.val,
    testBit_eq_decide_div_mod x.val i.val, add_div_two_pow_eq τ.val x.val i.val]
  rcases Nat.mod_two_eq_zero_or_one (τ.val / 2 ^ i.val) with h0 | h0 <;>
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i.val) with h1 | h1 <;>
  by_cases hc : 2 ^ i.val ≤ τ.val % 2 ^ i.val + x.val % 2 ^ i.val <;>
  simp [Nat.add_mod, h0, h1, hc]

/-! ### Uniform De Morgan formula compiler over `ZMod 2` (after Ben-Or–Cleve / BCKLS) -/

/-- Convert `b : Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Decode `z : ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def zmod2ToBool (z : ZMod 2) : Bool :=
  z.val == 1

@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  cases b <;> rfl

@[simp] theorem boolToZMod2_zmod2ToBool (z : ZMod 2) : boolToZMod2 (zmod2ToBool z) = z := by
  rcases z with ⟨v, hv⟩
  interval_cases v <;> rfl

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

open Cslib.Circuits in
private theorem depth_arg_lt {σ : Signature} {n : ℕ} {op : σ.Op}
    (args : Fin (σ.Arity op) → Formula σ n) (j : Fin (σ.Arity op)) :
    (args j).depth < (Formula.gate op args).depth :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (args i).depth) (Finset.mem_univ j))

open Cslib.Circuits in
/-- Compile a De Morgan formula `φ : Formula Boolean.signature n` (with parity flag `neg`) into a
uniform (input-independent) `ZMod 2` transparent register program on `r > 2 * φ.depth` single-bit
registers. -/
@[expose] def ofBooleanFormulaAux {n r : ℕ} :
    (φ : Formula Boolean.signature n) → (hφ : 2 * φ.depth < r) →
    (dst : Fin r) → (dst.val = 0 ∨ 2 * φ.depth < dst.val) →
    Bool → TransparentProgram r (Fin n) (ZMod 2)
  | .input i, _, dst, _, neg =>
    if neg then [.addConst dst 1, .addInput dst i true] else [.addInput dst i true]
  | .gate (.const b) _, _, dst, _, neg =>
    [.addConst dst (boolToZMod2 (b ^^ neg))]
  | .gate .not args, hφ, dst, hdst, neg =>
    have hd0 : (args 0).depth < (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).depth :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin 1 => (args i).depth) (Finset.mem_univ 0))
    ofBooleanFormulaAux (args 0) (by omega) dst
      (hdst.elim Or.inl fun h => Or.inr (by omega)) (!neg)
  | .gate .and args, hφ, dst, hdst, neg =>
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).depth = k + 1 := rfl
    let a : Fin r := ⟨2 * k + 1, by omega⟩
    let b : Fin r := ⟨2 * k + 2, by omega⟩
    have ha : dst ≠ a := fun h => by
      have hv : dst.val = 2 * k + 1 := congrArg Fin.val h; omega
    have hb : dst ≠ b := fun h => by
      have hv : dst.val = 2 * k + 2 := congrArg Fin.val h; omega
    let P := ofBooleanFormulaAux (args 0) (by omega) a (Or.inr (by dsimp only [a]; omega)) false
    let Q := ofBooleanFormulaAux (args 1) (by omega) b (Or.inr (by dsimp only [b]; omega)) false
    let core := TransparentProgram.commutatorMul dst a b true ha hb P Q
    if neg then .addConst dst 1 :: core else core
  | .gate .or args, hφ, dst, hdst, neg =>
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).depth = k + 1 := rfl
    let a : Fin r := ⟨2 * k + 1, by omega⟩
    let b : Fin r := ⟨2 * k + 2, by omega⟩
    have ha : dst ≠ a := fun h => by
      have hv : dst.val = 2 * k + 1 := congrArg Fin.val h; omega
    have hb : dst ≠ b := fun h => by
      have hv : dst.val = 2 * k + 2 := congrArg Fin.val h; omega
    let P := ofBooleanFormulaAux (args 0) (by omega) a (Or.inr (by dsimp only [a]; omega)) true
    let Q := ofBooleanFormulaAux (args 1) (by omega) b (Or.inr (by dsimp only [b]; omega)) true
    let core := TransparentProgram.commutatorMul dst a b true ha hb P Q
    if neg then core else .addConst dst 1 :: core

open Cslib.Circuits in
theorem three_mul_length_ofBooleanFormulaAux {n r : ℕ} :
    ∀ (φ : Formula Boolean.signature n) (hφ : 2 * φ.depth < r)
      (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * φ.depth < dst.val) (neg : Bool),
      3 * (ofBooleanFormulaAux φ hφ dst hdst neg).length + 5 ≤ 11 * 4 ^ φ.depth
  | .input _, _, _, _, neg => by
    cases neg <;> simp [ofBooleanFormulaAux, Formula.depth]
  | .gate (.const _) _, _, _, _, _ => by simp [ofBooleanFormulaAux, Formula.depth]
  | .gate .not args, hφ, dst, hdst, neg => by
    have hd0 : (args 0).depth < (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).depth :=
      depth_arg_lt args 0
    have ih := three_mul_length_ofBooleanFormulaAux (r := r) (args 0) (by omega) dst
      (hdst.elim Or.inl fun h => Or.inr (by omega)) (!neg)
    have hpow : 4 ^ (args 0).depth ≤
        4 ^ (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).depth :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hd0)
    simp only [ofBooleanFormulaAux]
    omega
  | .gate .and args, hφ, dst, hdst, neg => by
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).depth = k + 1 := rfl
    have ih0 := three_mul_length_ofBooleanFormulaAux (r := r) (args 0) (by omega)
      ⟨2 * k + 1, by omega⟩ (Or.inr (by dsimp only; omega)) false
    have ih1 := three_mul_length_ofBooleanFormulaAux (r := r) (args 1) (by omega)
      ⟨2 * k + 2, by omega⟩ (Or.inr (by dsimp only; omega)) false
    have hp0 : 4 ^ (args 0).depth ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hd0
    have hp1 : 4 ^ (args 1).depth ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hd1
    have hpk : 4 ^ (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).depth =
        4 * 4 ^ k := by rw [hdepth, pow_succ']
    dsimp only [ofBooleanFormulaAux]
    dsimp only [k] at ih0 ih1 hp0 hp1 hpk
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
      TransparentProgram.length_commutatorMul] <;> omega
  | .gate .or args, hφ, dst, hdst, neg => by
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).depth = k + 1 := rfl
    have ih0 := three_mul_length_ofBooleanFormulaAux (r := r) (args 0) (by omega)
      ⟨2 * k + 1, by omega⟩ (Or.inr (by dsimp only; omega)) true
    have ih1 := three_mul_length_ofBooleanFormulaAux (r := r) (args 1) (by omega)
      ⟨2 * k + 2, by omega⟩ (Or.inr (by dsimp only; omega)) true
    have hp0 : 4 ^ (args 0).depth ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hd0
    have hp1 : 4 ^ (args 1).depth ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hd1
    have hpk : 4 ^ (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).depth =
        4 * 4 ^ k := by rw [hdepth, pow_succ']
    dsimp only [ofBooleanFormulaAux]
    dsimp only [k] at ih0 ih1 hp0 hp1 hpk
    cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
      TransparentProgram.length_commutatorMul] <;> omega

open Cslib.Circuits in
theorem computesTransparently_ofBooleanFormulaAux {n r : ℕ} :
    ∀ (φ : Formula Boolean.signature n) (hφ : 2 * φ.depth < r)
      (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * φ.depth < dst.val) (neg : Bool),
      TransparentProgram.ComputesTransparently (ofBooleanFormulaAux φ hφ dst hdst neg) dst
        (fun inp => boolToZMod2
          (φ.eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) ^^ neg))
  | .input i, _, dst, _, neg => by
    cases neg
    · have h := TransparentProgram.computesTransparently_addInput (R := ZMod 2) dst i true
      have hfn : (fun inp : Fin n → ZMod 2 => signedOne (R := ZMod 2) true * inp i) =
          (fun inp : Fin n → ZMod 2 => boolToZMod2
            ((Formula.input i).eval Boolean.interpretation
              (fun j => zmod2ToBool (inp j)) ^^ false)) := by
        funext inp
        simp [Formula.eval]
      rwa [hfn] at h
    · have h := TransparentProgram.computesTransparently_append
        (TransparentProgram.computesTransparently_addConst (ι := Fin n) dst (1 : ZMod 2))
        (TransparentProgram.computesTransparently_addInput (R := ZMod 2) dst i true)
      have hfn : (fun inp : Fin n → ZMod 2 => (1 : ZMod 2) + signedOne true * inp i) =
          (fun inp : Fin n → ZMod 2 => boolToZMod2
            ((Formula.input i).eval Boolean.interpretation
              (fun j => zmod2ToBool (inp j)) ^^ true)) := by
        funext inp
        simp only [Formula.eval, signedOne_true, one_mul, boolToZMod2_xor,
          boolToZMod2_zmod2ToBool, add_comm]
        rfl
      rw [hfn] at h
      simpa only [ofBooleanFormulaAux, ↓reduceIte, List.singleton_append] using h
  | .gate (.const b) _, _, dst, _, neg =>
    TransparentProgram.computesTransparently_addConst dst (boolToZMod2 (b ^^ neg))
  | .gate .not args, hφ, dst, hdst, neg => by
    have hd0 : (args 0).depth < (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).depth :=
      depth_arg_lt args 0
    have ih := computesTransparently_ofBooleanFormulaAux (r := r) (args 0) (by omega) dst
      (hdst.elim Or.inl fun h => Or.inr (by omega)) (!neg)
    have hfn : (fun inp : Fin n → ZMod 2 => boolToZMod2
          ((args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) ^^ !neg)) =
        (fun inp : Fin n → ZMod 2 => boolToZMod2
          ((Formula.gate (σ := Boolean.signature) Boolean.Op.not args).eval
            Boolean.interpretation (fun j => zmod2ToBool (inp j)) ^^ neg)) := by
      funext inp
      simp only [Formula.eval, Boolean.interpretation]
      cases (args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) <;>
        cases neg <;> rfl
    rwa [hfn] at ih
  | .gate .and args, hφ, dst, hdst, neg => by
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.and args).depth = k + 1 := rfl
    have ih0 := computesTransparently_ofBooleanFormulaAux (r := r) (args 0) (by omega)
      ⟨2 * k + 1, by omega⟩ (Or.inr (by dsimp only; omega)) false
    have ih1 := computesTransparently_ofBooleanFormulaAux (r := r) (args 1) (by omega)
      ⟨2 * k + 2, by omega⟩ (Or.inr (by dsimp only; omega)) false
    have hab : (⟨2 * k + 1, by omega⟩ : Fin r) ≠ ⟨2 * k + 2, by omega⟩ := fun h => by
      have hv : 2 * k + 1 = 2 * k + 2 := congrArg Fin.val h; omega
    have hcore := TransparentProgram.computesTransparently_commutatorMul (sign := true)
      (ha := fun h => by have hv : dst.val = 2 * k + 1 := congrArg Fin.val h; omega)
      (hb := fun h => by have hv : dst.val = 2 * k + 2 := congrArg Fin.val h; omega)
      hab ih0 ih1
    simp only [signedOne_true, one_mul, Bool.xor_false, ← boolToZMod2_and] at hcore
    cases neg
    · simpa only [ofBooleanFormulaAux, Formula.eval, Boolean.interpretation, Bool.xor_false,
        Bool.false_eq_true, ↓reduceIte] using hcore
    · have h1 := TransparentProgram.computesTransparently_append
        (TransparentProgram.computesTransparently_addConst (ι := Fin n) dst (1 : ZMod 2)) hcore
      have hfn : (fun inp : Fin n → ZMod 2 => (1 : ZMod 2) + boolToZMod2
            ((args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) &&
              (args 1).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)))) =
          (fun inp : Fin n → ZMod 2 => boolToZMod2
            (((args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) &&
              (args 1).eval Boolean.interpretation (fun j => zmod2ToBool (inp j))) ^^
                true)) := by
        funext inp
        rw [boolToZMod2_xor, add_comm]; rfl
      rw [hfn] at h1
      simpa only [ofBooleanFormulaAux, Formula.eval, Boolean.interpretation, Bool.xor_false,
        Bool.false_eq_true, ↓reduceIte, List.singleton_append] using h1
  | .gate .or args, hφ, dst, hdst, neg => by
    let k := Finset.univ.sup fun i : Fin 2 => (args i).depth
    have hd0 : (args 0).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (0 : Fin 2))
    have hd1 : (args 1).depth ≤ k :=
      Finset.le_sup (f := fun i : Fin 2 => (args i).depth) (Finset.mem_univ (1 : Fin 2))
    have hdepth : (Formula.gate (σ := Boolean.signature) Boolean.Op.or args).depth = k + 1 := rfl
    have ih0 := computesTransparently_ofBooleanFormulaAux (r := r) (args 0) (by omega)
      ⟨2 * k + 1, by omega⟩ (Or.inr (by dsimp only; omega)) true
    have ih1 := computesTransparently_ofBooleanFormulaAux (r := r) (args 1) (by omega)
      ⟨2 * k + 2, by omega⟩ (Or.inr (by dsimp only; omega)) true
    have hab : (⟨2 * k + 1, by omega⟩ : Fin r) ≠ ⟨2 * k + 2, by omega⟩ := fun h => by
      have hv : 2 * k + 1 = 2 * k + 2 := congrArg Fin.val h; omega
    have hcore := TransparentProgram.computesTransparently_commutatorMul (sign := true)
      (ha := fun h => by have hv : dst.val = 2 * k + 1 := congrArg Fin.val h; omega)
      (hb := fun h => by have hv : dst.val = 2 * k + 2 := congrArg Fin.val h; omega)
      hab ih0 ih1
    simp only [signedOne_true, one_mul, ← boolToZMod2_and] at hcore
    cases neg
    · have h1 := TransparentProgram.computesTransparently_append
        (TransparentProgram.computesTransparently_addConst (ι := Fin n) dst (1 : ZMod 2)) hcore
      have hfn : (fun inp : Fin n → ZMod 2 => (1 : ZMod 2) + boolToZMod2
            (((args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) ^^ true) &&
              ((args 1).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) ^^ true))) =
          (fun inp : Fin n → ZMod 2 => boolToZMod2
            ((args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) ||
              (args 1).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)))) := by
        funext inp
        cases (args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) <;>
        cases (args 1).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) <;> decide
      rw [hfn] at h1
      simpa only [ofBooleanFormulaAux, Formula.eval, Boolean.interpretation, Bool.xor_false,
        Bool.false_eq_true, ↓reduceIte, List.singleton_append] using h1
    · have hfn : (fun inp : Fin n → ZMod 2 => boolToZMod2
            (((args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) ^^ true) &&
              ((args 1).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) ^^ true))) =
          (fun inp : Fin n → ZMod 2 => boolToZMod2
            (((args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) ||
              (args 1).eval Boolean.interpretation (fun j => zmod2ToBool (inp j))) ^^ true)) := by
        funext inp
        cases (args 0).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) <;>
        cases (args 1).eval Boolean.interpretation (fun j => zmod2ToBool (inp j)) <;> decide
      rw [hfn] at hcore
      exact hcore

open Cslib.Circuits in
/-- Compile a De Morgan formula `φ : Formula Boolean.signature n` into a single input-independent
transparent `ZMod 2` program on `2 * φ.depth + 1` single-bit registers (`∃ P, ∀ x S`): for every
input assignment `inp : Fin n → ZMod 2` and initial catalytic state `S`, it adds
`boolToZMod2 (φ.eval Boolean.interpretation (fun j => zmod2ToBool (inp j)))` to register `0` while
restoring all other registers. Unlike Ben-Or–Cleve [BenOrCleve1992] (`3` registers), this
commutator construction uses `2 * φ.depth + 1` registers. -/
@[expose] def ofBooleanFormula {n : ℕ} (φ : Formula Boolean.signature n) :
    TransparentProgram (2 * φ.depth + 1) (Fin n) (ZMod 2) :=
  ofBooleanFormulaAux φ (Nat.lt_succ_self (2 * φ.depth)) (0 : Fin (2 * φ.depth + 1)) (Or.inl rfl)
    false

open Cslib.Circuits in
theorem length_ofBooleanFormula_le {n : ℕ} (φ : Formula Boolean.signature n) :
    (ofBooleanFormula φ).length ≤ 4 * 4 ^ φ.depth := by
  have h := three_mul_length_ofBooleanFormulaAux φ (Nat.lt_succ_self (2 * φ.depth))
    (0 : Fin (2 * φ.depth + 1)) (Or.inl rfl) false
  change 3 * (ofBooleanFormula φ).length + 5 ≤ 11 * 4 ^ φ.depth at h
  omega

open Cslib.Circuits in
theorem computesTransparently_ofBooleanFormula {n : ℕ} (φ : Formula Boolean.signature n) :
    TransparentProgram.ComputesTransparently (ofBooleanFormula φ) (0 : Fin (2 * φ.depth + 1))
      (fun inp => boolToZMod2 (φ.eval Boolean.interpretation (fun j => zmod2ToBool (inp j)))) := by
  have h := computesTransparently_ofBooleanFormulaAux φ (Nat.lt_succ_self (2 * φ.depth))
    (0 : Fin (2 * φ.depth + 1)) (Or.inl rfl) false
  simpa [ofBooleanFormula] using h

end Cslib.Catalytic
