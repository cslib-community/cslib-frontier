/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Abel

/-!
# Reversible Transparent Register Programs and Commutator Squaring

Core algebraic transparent register-program layer of Buhrman, Cleve, Koucký, Loff, and Speelman
[BuhrmanCleveKouckyLoffSpeelman2014] (building on Ben-Or and Cleve [BenOrCleve1992]):

* `Cslib.Catalytic.signedOne`: sign coefficient `true ↦ 1`, `false ↦ -1` in any ring `R`.
* `Cslib.Catalytic.TransparentStep`, `Cslib.Catalytic.TransparentProgram`: unconditionally
  invertible straight-line register programs over any (not necessarily commutative) `[Ring R]` with
  syntactic inverse `invert` and exact cancellation (`exec_invert_exec`, `exec_exec_invert`).
* `Cslib.Catalytic.TransparentProgram.commutatorMul`: 8-step noncommutative commutator multiplying
  two transparently computed subprograms while restoring all auxiliary registers.
* `Cslib.Catalytic.TransparentProgram.matPowProgram`: uniform input-independent repeated-squaring
  program on `2 * d + 1` catalytic registers (`length ≤ 3 * 4 ^ d`).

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
    · subst hi
      simp [exec, invert, add_assoc]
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

private theorem invert_invert (st : TransparentStep r ι R) : st.invert.invert = st := by
  cases st <;> simp [invert]

@[simp] theorem exec_exec_invert (st : TransparentStep r ι R) (inp : ι → R) (S : Fin r → R) :
    st.exec inp (st.invert.exec inp S) = S := by
  simpa [invert_invert] using exec_invert_exec st.invert inp S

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
    · subst hi
      simp [add_assoc]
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
  · subst hi
    simp [add_assoc]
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
    rw [add_mul, mul_add, mul_add]
    abel
  have h3 : x * (y + v) = x * y + x * v := mul_add x y v
  rw [h1, h2, h3, mul_add, mul_add, mul_add, mul_add]
  abel

/-- Eight-step commutator update sequence on a register file `S`, shared by
`computesTransparently_commutatorMul` and `matPowIterStep_run_level`. -/
theorem commutator_updates_eq {dst a b : Fin r}
    (ha : dst ≠ a) (hb : dst ≠ b) (hab : a ≠ b) (sign : Bool) (S : Fin r → R) (u v : R) :
    let S1 := Function.update S dst (S dst + signedOne sign * (S a * S b))
    let S2 := Function.update S1 a (S1 a + u)
    let S3 := Function.update S2 dst (S2 dst + signedOne (!sign) * (S2 a * S2 b))
    let S4 := Function.update S3 b (S3 b + v)
    let S5 := Function.update S4 dst (S4 dst + signedOne sign * (S4 a * S4 b))
    let S6 := Function.update S5 a (S5 a + -u)
    let S7 := Function.update S6 dst (S6 dst + signedOne (!sign) * (S6 a * S6 b))
    Function.update S7 b (S7 b + -v) =
      Function.update S dst (S dst + signedOne sign * (u * v)) := by
  intro S1 S2 S3 S4 S5 S6 S7
  funext i
  dsimp only [S7, S6, S5, S4, S3, S2, S1]
  by_cases hid : i = dst
  · subst hid
    simp only [Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne ha.symm,
      Function.update_of_ne hb.symm, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_self, add_neg_cancel_right, signedOne_not, neg_mul]
    exact noncomm_commutator_id (S i) (signedOne sign) (S a) (S b) u v
  · by_cases hia : i = a
    · subst hia
      simp [Function.update_of_ne hid, Function.update_of_ne hab, add_assoc]
    · by_cases hib : i = b
      · subst hib
        simp [Function.update_of_ne hid, Function.update_of_ne hab.symm, add_assoc]
      · simp [Function.update_of_ne hid, Function.update_of_ne hia, Function.update_of_ne hib]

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
  exact commutator_updates_eq ha hb hab sign S (u inp) (v inp)

/-- Register-pair specialization of `computesTransparently_commutatorMul` for the top-down
allocation invariant `dst = 0 ∨ 2 * (k + 1) < dst` with scratch registers `2 * k + 1, 2 * k + 2`. -/
theorem computesTransparently_commutatorMul_pair {k : ℕ}
    (hk : 2 * (k + 1) < r) (dst : Fin r) (hdst : dst.val = 0 ∨ 2 * (k + 1) < dst.val)
    (sign : Bool) {P Q : TransparentProgram r ι R} {u v : (ι → R) → R}
    (hP : ComputesTransparently P ⟨2 * k + 1, by omega⟩ u)
    (hQ : ComputesTransparently Q ⟨2 * k + 2, by omega⟩ v) :
    ComputesTransparently
      (commutatorMul dst ⟨2 * k + 1, by omega⟩ ⟨2 * k + 2, by omega⟩ sign
        (fun h => by have hv : dst.val = 2 * k + 1 := congrArg Fin.val h; omega)
        (fun h => by have hv : dst.val = 2 * k + 2 := congrArg Fin.val h; omega) P Q)
      dst (fun inp => signedOne sign * (u inp * v inp)) :=
  computesTransparently_commutatorMul _ _
    (fun h => by have hv : 2 * k + 1 = 2 * k + 2 := congrArg Fin.val h; omega) hP hQ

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
      have hv : dst.val = 2 * k + 1 := congrArg Fin.val h
      omega
    have hb : dst ≠ b := fun h => by
      have hv : dst.val = 2 * k + 2 := congrArg Fin.val h
      omega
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
    rw [pow_succ]
    omega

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
    have hc := computesTransparently_commutatorMul_pair hk dst hdst sign hP hQ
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

end Cslib.Catalytic
