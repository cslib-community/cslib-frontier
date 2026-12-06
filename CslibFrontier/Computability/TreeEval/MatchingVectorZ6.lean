/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Basic
public import CslibFrontier.Computability.TreeEval.MatchingVectorZ6.Codec
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Catalytic Tree Evaluation over `ZMod 6` via Matching Vectors

Implements and proves unconditional correctness and exact bit-for-bit catalytic tape restoration
for composite-modulus `ZMod 6` matching-vector catalytic Tree Evaluation (Henzinger–Pyne–Ragavan,
ECCC TR26-022), using the graph-optimal `22`-call fused CRT walk (`(16, 6)` left/right split).

At each internal node of a binary `Cslib.TreeEval.Tree ℓ h`, the evaluator uses three `D`-coordinate
`ZMod 6` registers (`Fin 3 → Reg D`) and an `S₆ = {1, 3, 4}` matching-vector family
`F : MVFamilyZ6 D ℓ`. Lifting via Chinese Remainder Theorem into computable
`F4 = 𝔽₂[ω] / (ω² + ω + 1)` (characteristic `2`) and `ZMod 3` (characteristic `3`), `fusedWalk`
executes a 6-call Phase-1 normalizing pass followed by the 16-step Phase-2 Hamiltonian walk
`p2Walk` (`22` recursive child calls per node, `22 ^ h` leaf visits), unmasking the gate output
while restoring all three catalytic registers identically (`mvStep_eq`, `mvProc_eq`). Composing
with the disjoint-union binary tape codec (`enterReg` / `exitReg`) yields unconditional exact
evaluation and zero-bit tape corruption on arbitrary binary tapes (`z6Binary_eq`).

This module also provides the general CRT product construction (`MVFamilyZ6.ofCRT`) and an explicit
infinite superlinear family `MVFamilyZ6.quadratic` of `D²` matching vectors in `ZMod 6 ^ D` for
every `2 ^ ℓ ≤ D * D`. Scope note: this file proves exact algebraic register-level and binary-tape
functional correctness and exact `22 ^ h` leaf-visit count; multi-tape Turing-machine streaming
lowering is separate.

## Main definitions

* `Cslib.TreeEval.MVZ6.F4`, `Cslib.TreeEval.MVZ6.om4`: computable `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)` and
  powers of `ω`.
* `Cslib.TreeEval.MVZ6.MVFamilyZ6`: an `S₆ = {1, 3, 4}` matching-vector family over `ZMod 6 ^ D`.
* `Cslib.TreeEval.MVZ6.Channel`, `Cslib.TreeEval.MVZ6.chS`, `Cslib.TreeEval.MVZ6.shiftR`,
  `Cslib.TreeEval.MVZ6.qOff`, `Cslib.TreeEval.MVZ6.qOf`: CRT channels and query offsets.
* `Cslib.TreeEval.MVZ6.w4`, `Cslib.TreeEval.MVZ6.w3`: CRT unmasking kernels over `F4` and `ZMod 3`.
* `Cslib.TreeEval.MVZ6.p2Walk`, `Cslib.TreeEval.MVZ6.fusedWalk`: the optimal 22-call fused CRT walk
  (`6` Phase-1 + `16` Phase-2 steps).
* `Cslib.TreeEval.MVZ6.mvStep`, `Cslib.TreeEval.MVZ6.mvNode`, `Cslib.TreeEval.MVZ6.mvProc`,
  `Cslib.TreeEval.MVZ6.mvCalls`, `Cslib.TreeEval.MVZ6.z6Binary`: the catalytic TreeEval procedure
  and end-to-end binary-tape wrapper.
* `Cslib.TreeEval.MVZ6.MVFamilyZ6.ofCRT`, `Cslib.TreeEval.MVZ6.MVFamilyZ6.quadratic`: general CRT
  product and infinite `K = D²` superlinear matching-vector families over `ZMod 6`.

## Main results

* `Cslib.TreeEval.MVZ6.sum_w4_crt`, `Cslib.TreeEval.MVZ6.sum_w3_crt`: exact CRT unmasking
  identities over `F4` and `ZMod 3`.
* `Cslib.TreeEval.MVZ6.mvStep_eq`: polymorphic self-normalized CRT matching-vector unmasking.
* `Cslib.TreeEval.MVZ6.mvProc_eq`: exact 3-register catalytic evaluation of any `Tree ℓ h`.
* `Cslib.TreeEval.MVZ6.z6Binary_eq`: unconditional end-to-end binary-tape catalytic TreeEval with
  zero bit corruption and exact `22 ^ h` leaf-visit count.

## References

* [J. Cook and I. Mertz, *Tree Evaluation is in Space O(log n · log log n)*][CookMertz2024]
* [O. Goldreich, *On the Cook–Mertz Tree Evaluation procedure*][Goldreich2024TreeEval]
* [V. Grolmusz, *A Note on Set Systems with No Union of Cardinality 0 Modulo m*][Grolmusz2003]
-/

public section

namespace Cslib.TreeEval.MVZ6

/-- Lightweight computable finite field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)` used to keep the CRT kernels
and evaluator kernel-reducible without importing `noncomputable` `BinaryField`/`GaloisField` or
propositional-IPS modules. -/
structure F4 where
  /-- Constant coefficient over `ZMod 2`. -/
  re : ZMod 2
  /-- Linear (`ω`) coefficient over `ZMod 2`. -/
  im : ZMod 2

instance : DecidableEq F4 := fun ⟨a0, a1⟩ ⟨b0, b1⟩ =>
  if h0 : a0 = b0 then
    if h1 : a1 = b1 then isTrue (by subst h0; subst h1; rfl)
    else isFalse (fun h => h1 (congrArg F4.im h))
  else isFalse (fun h => h0 (congrArg F4.re h))

instance : Fintype F4 where
  elems := ⟨([F4.mk 0 0, F4.mk 0 1, F4.mk 1 0, F4.mk 1 1] : List F4), by decide⟩
  complete := fun ⟨a, b⟩ => by
    fin_cases a <;> fin_cases b <;> decide

instance : CommSemiring F4 :=
  let a : F4 → F4 → F4 := fun x y => ⟨x.re + y.re, x.im + y.im⟩
  let m : F4 → F4 → F4 := fun x y =>
    ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩
  let z : F4 := ⟨0, 0⟩
  let o : F4 := ⟨1, 0⟩
  { zero := z
    one := o
    add := a
    mul := m
    nsmul := fun n x => Nat.rec z (fun _ r => a r x) n
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    npow := fun n x => Nat.rec o (fun _ r => m r x) n
    npow_zero := fun _ => rfl
    npow_succ := fun _ _ => rfl
    add_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ =>
      (by simp only [a]; congr 1 <;> ring : a (a _ _) _ = a _ (a _ _))
    zero_add := fun ⟨_, _⟩ => (by simp only [a, z]; congr 1 <;> ring : a z _ = _)
    add_zero := fun ⟨_, _⟩ => (by simp only [a, z]; congr 1 <;> ring : a _ z = _)
    add_comm := fun ⟨_, _⟩ ⟨_, _⟩ => (by simp only [a]; congr 1 <;> ring : a _ _ = a _ _)
    mul_assoc := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ =>
      (by simp only [m]; congr 1 <;> ring : m (m _ _) _ = m _ (m _ _))
    one_mul := fun ⟨_, _⟩ => (by simp only [m, o]; congr 1 <;> ring : m o _ = _)
    mul_one := fun ⟨_, _⟩ => (by simp only [m, o]; congr 1 <;> ring : m _ o = _)
    mul_comm := fun ⟨_, _⟩ ⟨_, _⟩ => (by simp only [m]; congr 1 <;> ring : m _ _ = m _ _)
    left_distrib := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ =>
      (by simp only [a, m]; congr 1 <;> ring : m _ (a _ _) = a (m _ _) (m _ _))
    right_distrib := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ =>
      (by simp only [a, m]; congr 1 <;> ring : m (a _ _) _ = a (m _ _) (m _ _))
    zero_mul := fun ⟨_, _⟩ => (by simp only [m, z]; congr 1 <;> ring : m z _ = z)
    mul_zero := fun ⟨_, _⟩ => (by simp [m, z] : m _ z = z) }

/-- Power `ω ^ k` in `F4 = 𝔽₂[ω] / (ω² + ω + 1)`. -/
@[expose] def om4 (k : ℕ) : F4 :=
  match k % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨1, 1⟩

/-- Three-register catalytic state over `ZMod 6 ^ D`. -/
abbrev St (D : ℕ) : Type := Fin 3 → Reg D

/-- CRT query pair indexing the four offsets `{0, 3, 4, 1} ⊆ ZMod 6`. -/
abbrev Q2 : Type := Bool × Bool

/-- CRT channel selector: `mod2` lifts to `F4` (char `2`), `mod3` lifts to `ZMod 3` (char `3`). -/
inductive Channel where
  /-- Characteristic-`2` CRT channel (`3 • ·` in `ZMod 6`, unmasked over `F4`). -/
  | mod2
  /-- Characteristic-`3` CRT channel (`4 • ·` in `ZMod 6`, unmasked over `ZMod 3`). -/
  | mod3

/-- Catalytic register-update operation parameterized by CRT channel and scalar multiplier. -/
abbrev Op (D : ℕ) : Type := Channel → ZMod 6 → St D → St D

variable {D ℓ c₃ : ℕ}

/-- Inner product over `ZMod 6 ^ D`. -/
abbrev dotZ6 (x y : Reg D) : ZMod 6 := ∑ j, x j * y j

/-- An `S₆ = {1, 3, 4}` matching-vector family over `ZMod 6 ^ D` indexing `ℓ`-bit strings. -/
structure MVFamilyZ6 (D ℓ : ℕ) where
  /-- Left matching vectors. -/
  u : BitString ℓ → Reg D
  /-- Right matching vectors. -/
  v : BitString ℓ → Reg D
  /-- Matching pairs are orthogonal modulo `6`. -/
  diag : ∀ x, dotZ6 (u x) (v x) = 0
  /-- Distinct pairs have inner product in `S₆ = {1, 3, 4}`. -/
  off : ∀ x y, x ≠ y → dotZ6 (u x) (v y) ∈ ([1, 3, 4] : List (ZMod 6))

/-- CRT channel shift: `3 * s` for `.mod2` and `4 * s` for `.mod3`. -/
@[expose] def chS : Channel → ZMod 6 → ZMod 6
  | .mod2, s => 3 * s
  | .mod3, s => 4 * s

/-- Additive catalytic register shift on register `r` by `chS c k • u`. -/
@[expose] def shiftR (r : Fin 3) (u : Reg D) : Op D :=
  fun c k S => Function.update S r (S r + chS c k • u)

/-- CRT offset `qOff (b₂, b₃) = 3 * b₂ + 4 * b₃ ∈ {0, 3, 4, 1} ⊆ ZMod 6`. -/
@[expose] def qOff (q : Q2) : ZMod 6 :=
  (if q.1 then 3 else 0) + (if q.2 then 4 else 0)

/-- Inverse CRT pair for elements of `{0, 1, 3, 4} ⊆ ZMod 6`. -/
@[expose] def qOf (c : ZMod 6) : Q2 :=
  (c.val % 2 == 1, c.val % 3 == 1)

/-- Characteristic-`2` CRT unmasking kernel over `F4`. -/
@[expose] def w4 (k : ZMod 6) (q : Q2) : F4 :=
  if (k.val % 2 == 1) == q.1 then om4 (k.val + (!q.2).toNat) else 0

/-- Characteristic-`3` CRT unmasking kernel over `ZMod 3`. -/
@[expose] def w3 (k : ZMod 6) (q : Q2) : ZMod 3 :=
  (-1) ^ k.val * if q.2 then -(k.val : ZMod 3) else k.val + 1

/-- Exact `F4` CRT indicator identity on `{0, 1, 3, 4}`. -/
theorem sum_w4_crt : ∀ τ z : ZMod 6, z ∈ ([0, 1, 3, 4] : List (ZMod 6)) →
    ∑ q, w4 (τ + qOff q * z) q = if z = 0 then om4 (τ.val % 3 + 2) else 0 := by
  decide

/-- Exact `ZMod 3` CRT indicator identity on `{0, 1, 3, 4}`. -/
theorem sum_w3_crt : ∀ τ z : ZMod 6, z ∈ ([0, 1, 3, 4] : List (ZMod 6)) →
    ∑ q, w3 (τ + qOff q * z) q = if z = 0 then (if τ.val % 2 = 0 then 2 else 1) else 0 := by
  decide

/-- 16-step Phase-2 Hamiltonian walk on `Q2 × Q2`, starting at `(4, 4)` and returning to `(0, 0)`
with `(13, 3)` Phase-2 moves (`(16, 6)` total calls/node after Phase 1). -/
@[expose] def p2Walk : List (Bool × Channel × ZMod 6) :=
  let r k e := [(false, .mod2, 1), (false, .mod3, k), (false, .mod2, 1), e]
  r 2 (true, .mod2, 1) ++ r 1 (true, .mod3, 2) ++ r 2 (true, .mod2, 1) ++ r 1 (false, .mod3, 2)

/-- Optimal 22-call fused CRT walk (`6` Phase-1 calls + `16` Phase-2 calls, `(16, 6)` split). -/
@[expose] def fusedWalk {P M : Type} [AddCommMonoid P] [AddCommMonoid M]
    (pl pr : Op D) (r0 r1 : Fin 3) (f : Q2 → Reg D → P) (δ : P → P → Q2 → Q2 → Reg D → Reg D → M)
    (S : St D) : St D × M :=
  let ph (o : Op D) (r : Fin 3) (S : St D) : P × St D :=
    let A := o .mod2 1 S
    let B := o .mod3 1 A
    let C := o .mod2 1 B
    (f (qOf 0) (S r) + f (qOf 3) (A r) + f (qOf 1) (B r) + f (qOf 4) (C r), C)
  let (a0, S1) := ph pl r0 S
  let (a1, S2) := ph pr r1 S1
  match p2Walk.foldl
      (fun ((st, m), c0, c1) (sd, c, s) =>
        ((if sd then pr c s st else pl c s st,
          m + δ a0 a1 (qOf c0) (qOf c1) (st r0) (st r1)),
         if sd then c0 else c0 + chS c s,
         if sd then c1 + chS c s else c1))
      ((S2, 0), 4, 4) with
  | (res, _, _) => res

private def stAt (S : St D) (r0 r1 : Fin 3) (u0 u1 : Reg D) (c0 c1 : ZMod 6) : St D :=
  Function.update (Function.update S r0 (S r0 + c0 • u0)) r1 (S r1 + c1 • u1)

private theorem stAt_zero (S : St D) (r0 r1 : Fin 3) (u0 u1 : Reg D) :
    stAt S r0 r1 u0 u1 0 0 = S := by
  funext r j
  by_cases h1 : r = r1
  · subst h1
    by_cases h0 : r = r0
    · subst h0
      simp [stAt]
    · simp [stAt]
  · by_cases h0 : r = r0
    · subst h0
      simp [stAt, h1]
    · simp [stAt, h0, h1]

private theorem stAt_r0 (S : St D) {r0 r1 : Fin 3} (hr : r0 ≠ r1)
    (u0 u1 : Reg D) (c0 c1 : ZMod 6) :
    stAt S r0 r1 u0 u1 c0 c1 r0 = S r0 + c0 • u0 := by
  simp [stAt, hr]

private theorem stAt_r1 (S : St D) (r0 r1 : Fin 3)
    (u0 u1 : Reg D) (c0 c1 : ZMod 6) :
    stAt S r0 r1 u0 u1 c0 c1 r1 = S r1 + c1 • u1 := by
  simp [stAt]

private theorem shiftR_left (S : St D) {r0 r1 : Fin 3} (hr : r0 ≠ r1)
    (u0 u1 : Reg D) (c0 c1 : ZMod 6) (c : Channel) (k : ZMod 6) :
    shiftR r0 u0 c k (stAt S r0 r1 u0 u1 c0 c1) = stAt S r0 r1 u0 u1 (c0 + chS c k) c1 := by
  funext r j
  by_cases h0 : r = r0
  · subst h0
    simp only [shiftR, stAt, Function.update_self, Function.update_of_ne hr, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · by_cases h1 : r = r1
    · subst h1
      simp only [shiftR, stAt, Function.update_of_ne h0, Function.update_self]
    · simp only [shiftR, stAt, Function.update_of_ne h0, Function.update_of_ne h1]

private theorem shiftR_right (S : St D) {r0 r1 : Fin 3} (hr : r0 ≠ r1)
    (u0 u1 : Reg D) (c0 c1 : ZMod 6) (c : Channel) (k : ZMod 6) :
    shiftR r1 u1 c k (stAt S r0 r1 u0 u1 c0 c1) = stAt S r0 r1 u0 u1 c0 (c1 + chS c k) := by
  funext r j
  by_cases h1 : r = r1
  · subst h1
    simp only [shiftR, stAt, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · by_cases h0 : r = r0
    · subst h0
      simp only [shiftR, stAt, Function.update_of_ne h1, Function.update_self]
    · simp only [shiftR, stAt, Function.update_of_ne h1, Function.update_of_ne h0]

private theorem sum_q2 {α : Type} [AddCommMonoid α] (f : Q2 → α) :
    ∑ q : Q2, f q = f (false, false) + f (true, false) + f (true, true) + f (false, true) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ac_rfl

private theorem sum_q2_qOff {α : Type} [AddCommMonoid α] (S : Reg D) (u : Reg D)
    (p : Q2 → Reg D → α) :
    ∑ q : Q2, p q (S + qOff q • u) =
      p (false, false) (S + (0 : ZMod 6) • u) + p (true, false) (S + (3 : ZMod 6) • u) +
      p (true, true) (S + (1 : ZMod 6) • u) + p (false, true) (S + (4 : ZMod 6) • u) := by
  have h34 : (3 : ZMod 6) + 4 = 1 := by decide
  rw [sum_q2]
  simp only [qOff, Bool.false_eq_true, ↓reduceIte, add_zero, zero_add, h34]

private theorem sum_q2_pair {α : Type} [AddCommMonoid α] (F : Q2 → Q2 → α) :
    ∑ a : Q2, ∑ b : Q2, F a b =
      F (false, false) (false, false) + F (true, false) (false, false) +
      F (true, true) (false, false) + F (false, true) (false, false) +
      F (false, false) (true, false) + F (true, false) (true, false) +
      F (true, true) (true, false) + F (false, true) (true, false) +
      F (false, false) (true, true) + F (true, false) (true, true) +
      F (true, true) (true, true) + F (false, true) (true, true) +
      F (false, false) (false, true) + F (true, false) (false, true) +
      F (true, true) (false, true) + F (false, true) (false, true) := by
  simp only [sum_q2]
  ac_rfl

private theorem fusedWalk_shiftR {P M : Type} [AddCommMonoid P] [AddCommMonoid M]
    {r0 r1 : Fin 3} (hr : r0 ≠ r1) (u0 u1 : Reg D) (p : Q2 → Reg D → P)
    (δ : P → P → Q2 → Q2 → Reg D → Reg D → M) (S : St D) :
    let f r u q := S r + qOff q • u
    fusedWalk (shiftR r0 u0) (shiftR r1 u1) r0 r1 p δ S =
      (S, ∑ a, ∑ b,
        δ (∑ q, p q (f r0 u0 q)) (∑ q, p q (f r1 u1 q)) a b (f r0 u0 a) (f r1 u1 b)) := by
  dsimp only [fusedWalk]
  have hS0 : S = stAt S r0 r1 u0 u1 0 0 := (stAt_zero S r0 r1 u0 u1).symm
  conv_lhs => rw [hS0]
  simp only [p2Walk, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    Bool.false_eq_true, ↓reduceIte, shiftR_left _ hr, shiftR_right _ hr, stAt_r0 _ hr, stAt_r1, chS]
  have hm1 : (3 : ZMod 6) * 1 = 3 := by decide
  have hm2 : (4 : ZMod 6) * 1 = 4 := by decide
  have hm3 : (4 : ZMod 6) * 2 = 2 := by decide
  have ha1 : (0 : ZMod 6) + 3 = 3 := by decide
  have ha2 : (3 : ZMod 6) + 4 = 1 := by decide
  have ha3 : (1 : ZMod 6) + 3 = 4 := by decide
  have ha4 : (4 : ZMod 6) + 3 = 1 := by decide
  have ha5 : (1 : ZMod 6) + 2 = 3 := by decide
  have ha6 : (3 : ZMod 6) + 3 = 0 := by decide
  have ha7 : (4 : ZMod 6) + 2 = 0 := by decide
  have hq0 : qOf 0 = (false, false) := by decide
  have hq1 : qOf 1 = (true, true) := by decide
  have hq3 : qOf 3 = (true, false) := by decide
  have hq4 : qOf 4 = (false, true) := by decide
  simp only [hm1, hm2, hm3, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hq0, hq1, hq3, hq4, stAt_zero]
  refine Prod.ext rfl ?_
  rw [sum_q2_qOff, sum_q2_qOff, sum_q2_pair]
  simp only [qOff, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, ha2]
  ac_rfl

private theorem sum_q2_swap {R ι : Type} [CommSemiring R] [Fintype ι]
    (f g : Q2 → ι → R) (c : ι → ι → R) :
    ∑ a, ∑ b, ∑ x, ∑ y, f a x * g b y * c x y =
      ∑ x, ∑ y, (∑ a, f a x) * (∑ b, g b y) * c x y := by
  trans ∑ a, ∑ x, ∑ b, ∑ y, f a x * g b y * c x y
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  trans ∑ a, ∑ y, ∑ b, f a x * g b y * c x y
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Polymorphic self-normalized CRT matching-vector evaluation step over any `CommSemiring R`. -/
@[expose] def mvStep {R : Type} [CommSemiring R] {ι : ℕ} (F : MVFamilyZ6 D ℓ)
    (pl pr : Op D) (r0 r1 : Fin 3) (w : ZMod 6 → Q2 → R) (inv : R → R) (emb : ZMod 6 → R)
    (proj : R →+ ZMod 6) (g : BitString ℓ → BitString ℓ → Reg ι) (S : St D) : St D × Reg ι :=
  fusedWalk pl pr r0 r1 (fun q R => ∑ a, w (dotZ6 R (F.v a)) q) (fun a b p q U V j => proj
    (inv (a * b) * ∑ x, ∑ y, w (dotZ6 U (F.v x)) p * w (dotZ6 V (F.v y)) q * emb (g x y j))) S

/-- **Polymorphic Self-Normalized CRT Matching-Vector Unmasking (`F4` and `ZMod 3`):**
running `mvStep` on shifted children recovers `proj (emb (g x0 x1 j))` and restores `S`. -/
theorem mvStep_eq {R : Type} [CommSemiring R] {ι : ℕ} (F : MVFamilyZ6 D ℓ)
    {r0 r1 : Fin 3} (hr : r0 ≠ r1) {x0 x1 : BitString ℓ} {w : ZMod 6 → Q2 → R} {α : ZMod 6 → R}
    {inv : R → R} {emb : ZMod 6 → R} {proj : R →+ ZMod 6}
    (hi : ∀ a b, inv (α a * α b) * (α a * α b) = 1) {g : BitString ℓ → BitString ℓ → Reg ι}
    {S : St D}
    (hw : ∀ τ z, z ∈ ([0, 1, 3, 4] : List (ZMod 6)) →
      ∑ q, w (τ + qOff q * z) q = if z = 0 then α τ else 0) :
    mvStep F (shiftR r0 (F.u x0)) (shiftR r1 (F.u x1)) r0 r1 w inv emb proj g S =
      (S, fun j => proj (emb (g x0 x1 j))) := by
  rw [mvStep, fusedWalk_shiftR hr]
  refine Prod.ext rfl (funext fun j => ?_)
  have hmv (T : Reg D) (x a : BitString ℓ) :
      ∑ q, w (dotZ6 (T + qOff q • F.u x) (F.v a)) q =
        if a = x then α (dotZ6 T (F.v x)) else 0 := by
    simp only [dotZ6, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    split_ifs with e
    · subst e
      exact (hw _ _ (F.diag a ▸ .head _)).trans (ite_eq_left (F.diag a))
    · have h := F.off x a (Ne.symm e)
      exact (hw _ _ (.tail 0 h)).trans (ite_eq_right fun k => absurd (k ▸ h) (by decide))
  have hp1 (T : Reg D) (x : BitString ℓ) :
      ∑ q, ∑ a, w (dotZ6 (T + qOff q • F.u x) (F.v a)) q = α (dotZ6 T (F.v x)) := by
    rw [Finset.sum_comm]
    simp only [hmv, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [Finset.sum_apply, ← map_sum]
  simp only [hp1, ← Finset.mul_sum]
  rw [sum_q2_swap]
  simp only [hmv, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← mul_assoc, hi, one_mul]

/-- CRT node evaluator dispatching `.mod2` to `F4` and `.mod3` to `ZMod 3`. -/
@[expose] def mvNode {ι : ℕ} (F : MVFamilyZ6 D ℓ) : Channel → ZMod 6 → Op D → Op D →
    Fin 3 → Fin 3 → (BitString ℓ → BitString ℓ → Reg ι) → St D → St D × Reg ι
  | .mod2, s, pl, pr, r0, r1, g, S =>
      mvStep F pl pr r0 r1 w4 (fun x => x * x) (fun u => (u.val % 2 : ℕ))
        ⟨⟨(3 * s * ·.re.val), mul_zero _⟩, by revert s; decide⟩ g S
  | .mod3, s, pl, pr, r0, r1, g, S =>
      mvStep F pl pr r0 r1 w3 id (fun u => (u.val : ZMod 3))
        ⟨⟨(4 * s * ·.val), by simp⟩, by revert s; decide⟩ g S

private theorem mvNode_eq {ι : ℕ} (F : MVFamilyZ6 D ℓ) (c : Channel) (s : ZMod 6)
    (r0 r1 : Fin 3) (hr : r0 ≠ r1) {x0 x1 : BitString ℓ} {g : BitString ℓ → BitString ℓ → Reg ι}
    {S : St D} :
    mvNode F c s (shiftR r0 (F.u x0)) (shiftR r1 (F.u x1)) r0 r1 g S =
      (S, chS c s • g x0 x1) := by
  cases c with
  | mod2 =>
    rw [mvNode, mvStep_eq F hr (by decide) sum_w4_crt]
    congr 1
    funext j
    rw [Pi.smul_apply]
    generalize g x0 x1 j = u
    revert s u
    decide
  | mod3 =>
    rw [mvNode, mvStep_eq F hr (by decide) sum_w3_crt]
    congr 1
    funext j
    rw [Pi.smul_apply]
    generalize g x0 x1 j = u
    revert s u
    decide

/-- Three-register `ZMod 6` matching-vector catalytic TreeEval procedure. -/
@[expose] def mvProc (F : MVFamilyZ6 D ℓ) : {h : ℕ} → Tree ℓ h → Fin 3 → Op D
  | _, .leaf v, t => shiftR t (F.u v)
  | _, .node f l r, t => fun c s S =>
      let p :=
        mvNode F c s (mvProc F l (t + 1)) (mvProc F r (t + 2)) (t + 1) (t + 2) (F.u <| f · ·) S
      Function.update p.1 t (p.1 t + p.2)

/-- **Correctness of the 3-register `ZMod 6` matching-vector TreeEval procedure:**
for every tree `T`, target register `t`, CRT channel `c`, scalar `s`, and arbitrary initial
catalytic state `S`, `mvProc F T t` adds `chS c s • F.u T.eval` to register `t` and restores the
other two registers identically. -/
theorem mvProc_eq {h : ℕ} (F : MVFamilyZ6 D ℓ) (T : Tree ℓ h) (t : Fin 3) :
    mvProc F T t = shiftR t (F.u T.eval) := by
  induction T generalizing t with
  | leaf _ => rfl
  | node f l r il ir =>
    funext c s S
    simp only [mvProc, Tree.eval_node, il, ir,
      mvNode_eq F c s (t + 1) (t + 2) (by fin_cases t <;> decide)]
    rfl

/-- Exact leaf-visit count of the 22-call fused CRT TreeEval recursion. -/
@[expose] def mvCalls : {h : ℕ} → Tree ℓ h → ℕ
  | _, .leaf _ => 1
  | _, .node _ l r =>
      (3 + p2Walk.countP (!·.1)) * mvCalls l + (3 + p2Walk.countP (·.1)) * mvCalls r

/-- End-to-end binary-tape `ZMod 6` matching-vector catalytic TreeEval using the disjoint-union
binary codec (`enterReg` / `exitReg`). -/
@[expose] def z6Binary {h : ℕ} (F : MVFamilyZ6 D ℓ)
    (hTail : 2 ^ c₃ % 3 ^ D ≤ 2 ^ c₃ / 3 ^ D) (c : Channel) (T : Tree ℓ h)
    (tp : Fin 3 → BitString (D + c₃)) : BitString ℓ × (Fin 3 → BitString (D + c₃)) :=
  let st0 r := enterReg D c₃ hTail (tp r)
  let S0 r := (st0 r).reg
  let p : St D × Reg ℓ :=
    T.casesOn (fun v => (S0, fun i => chS c 1 * (v i).toNat))
      (fun f l r =>
        mvNode F c 1 (mvProc F l 1) (mvProc F r 2) 1 2 (fun a b i => (f a b i).toNat) S0)
  (fun i => decide (p.2 i ≠ 0), fun r => exitReg D c₃ (p.1 r) (st0 r).block (st0 r).inTail)

/-- **Unconditional End-to-End `ZMod 6` Matching-Vector Catalytic TreeEval (`TR26-022`):**
on every matching-vector family `F : MVFamilyZ6 D ℓ`, tail-admissible `c₃`, CRT channel `c`,
binary tree `T : Tree ℓ h`, and arbitrary 3-register binary catalytic tape `tp`, `z6Binary`
outputs `T.eval`, restores `tp` with zero bit corruption, and performs exactly `22 ^ h` leaf visits.
-/
theorem z6Binary_eq {h : ℕ} (F : MVFamilyZ6 D ℓ)
    (hTail : 2 ^ c₃ % 3 ^ D ≤ 2 ^ c₃ / 3 ^ D) (c : Channel) (T : Tree ℓ h)
    (tp : Fin 3 → BitString (D + c₃)) :
    z6Binary F hTail c T tp = (T.eval, tp) ∧ mvCalls T = 22 ^ h := by
  refine ⟨?_, ?_⟩
  · have hb (b : Bool) : decide (chS c 1 * (b.toNat : ZMod 6) ≠ 0) = b := by
      cases c <;> cases b <;> rfl
    cases T with
    | leaf v =>
      simp only [z6Binary, Tree.eval_leaf, hb, exitReg_enterReg]
    | node f l r =>
      simp only [z6Binary, Tree.eval_node, mvProc_eq, mvNode_eq F c 1 1 2 (by decide),
        Pi.smul_apply, smul_eq_mul, hb, exitReg_enterReg]
  · induction T with
    | leaf _ => rfl
    | node _ l r il ir =>
      simp only [mvCalls, il, ir]
      change 16 * 22 ^ _ + 6 * 22 ^ _ = _
      omega

private theorem crt_mul_zmod6_natCast (c : ZMod 6) (m n : ℕ)
    (hcm : c * (m : ZMod 6) = 0) :
    c * (n : ZMod 6) = c * ((n : ZMod m).val : ZMod 6) := by
  have hmod : n = m * (n / m) + (n : ZMod m).val := by
    rw [ZMod.val_natCast]
    exact (Nat.div_add_mod n m).symm
  conv_lhs => rw [hmod]
  push_cast
  calc c * (↑m * ↑(n / m) + ↑(n : ZMod m).val)
      = (c * ↑m) * ↑(n / m) + c * ↑(n : ZMod m).val := by ring
    _ = c * ↑(n : ZMod m).val := by rw [hcm, zero_mul, zero_add]

private theorem crt_dotZ6 {D : ℕ} (u₂ v₂ : Fin D → ZMod 2) (u₃ v₃ : Fin D → ZMod 3) :
    dotZ6 (fun j => (3 : ZMod 6) * ((u₂ j).val : ZMod 6) + 4 * ((u₃ j).val : ZMod 6))
      (fun j => (3 : ZMod 6) * ((v₂ j).val : ZMod 6) + 4 * ((v₃ j).val : ZMod 6)) =
    3 * ((∑ j, u₂ j * v₂ j).val : ZMod 6) + 4 * ((∑ j, u₃ j * v₃ j).val : ZMod 6) := by
  have h33 : (3 : ZMod 6) * 3 = 3 := by decide
  have h44 : (4 : ZMod 6) * 4 = 4 := by decide
  have h34 : (3 : ZMod 6) * 4 = 0 := by decide
  have hterm : ∀ j : Fin D,
      ((3 : ZMod 6) * ↑(u₂ j).val + 4 * ↑(u₃ j).val) *
        ((3 : ZMod 6) * ↑(v₂ j).val + 4 * ↑(v₃ j).val) =
      3 * (((u₂ j).val * (v₂ j).val : ℕ) : ZMod 6) +
        4 * (((u₃ j).val * (v₃ j).val : ℕ) : ZMod 6) := fun j => by
    push_cast
    calc ((3 : ZMod 6) * ↑(u₂ j).val + 4 * ↑(u₃ j).val) *
            ((3 : ZMod 6) * ↑(v₂ j).val + 4 * ↑(v₃ j).val)
        = ((3 : ZMod 6) * 3) * (↑(u₂ j).val * ↑(v₂ j).val) +
          ((3 : ZMod 6) * 4) * (↑(u₂ j).val * ↑(v₃ j).val + ↑(u₃ j).val * ↑(v₂ j).val) +
          ((4 : ZMod 6) * 4) * (↑(u₃ j).val * ↑(v₃ j).val) := by ring
      _ = 3 * (↑(u₂ j).val * ↑(v₂ j).val) + 4 * (↑(u₃ j).val * ↑(v₃ j).val) := by
          rw [h33, h34, h44, zero_mul, add_zero]
  simp_rw [dotZ6, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum]
  rw [crt_mul_zmod6_natCast 3 2 _ (by decide), crt_mul_zmod6_natCast 4 3 _ (by decide)]
  have h2 : ((∑ j : Fin D, (u₂ j).val * (v₂ j).val : ℕ) : ZMod 2) = ∑ j : Fin D, u₂ j * v₂ j := by
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  have h3 : ((∑ j : Fin D, (u₃ j).val * (v₃ j).val : ℕ) : ZMod 3) = ∑ j : Fin D, u₃ j * v₃ j := by
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h2, h3]

/-- **CRT Product Construction:** combining any `M₂`-vector matching family over `ZMod 2 ^ D` and
any `M₃`-vector matching family over `ZMod 3 ^ D` yields an `S₆ = {1, 3, 4}` matching-vector
family `MVFamilyZ6 D ℓ` whenever `2 ^ ℓ ≤ M₂ * M₃`. -/
@[expose] def MVFamilyZ6.ofCRT {D ℓ M₂ M₃ : ℕ} (hM : 2 ^ ℓ ≤ M₂ * M₃)
    (u₂ v₂ : Fin M₂ → Fin D → ZMod 2)
    (h₂_diag : ∀ a, ∑ j : Fin D, u₂ a j * v₂ a j = 0)
    (h₂_off : ∀ a a', a ≠ a' → ∑ j : Fin D, u₂ a j * v₂ a' j = 1)
    (u₃ v₃ : Fin M₃ → Fin D → ZMod 3)
    (h₃_diag : ∀ b, ∑ j : Fin D, u₃ b j * v₃ b j = 0)
    (h₃_off : ∀ b b', b ≠ b' → ∑ j : Fin D, u₃ b j * v₃ b' j = 1) :
    MVFamilyZ6 D ℓ :=
  have hpos : 0 < M₂ * M₃ := lt_of_lt_of_le (Nat.two_pow_pos ℓ) hM
  have hM₃ : 0 < M₃ := Nat.pos_of_mul_pos_left hpos
  let idx2 (x : BitString ℓ) : Fin M₂ :=
    ⟨(BitString.equivFin ℓ x).val / M₃,
      (Nat.div_lt_iff_lt_mul hM₃).mpr (lt_of_lt_of_le (BitString.equivFin ℓ x).isLt hM)⟩
  let idx3 (x : BitString ℓ) : Fin M₃ :=
    ⟨(BitString.equivFin ℓ x).val % M₃, Nat.mod_lt _ hM₃⟩
  { u := fun x j =>
      (3 : ZMod 6) * ((u₂ (idx2 x) j).val : ZMod 6) + 4 * ((u₃ (idx3 x) j).val : ZMod 6)
    v := fun x j =>
      (3 : ZMod 6) * ((v₂ (idx2 x) j).val : ZMod 6) + 4 * ((v₃ (idx3 x) j).val : ZMod 6)
    diag := fun x => by
      rw [crt_dotZ6, h₂_diag, h₃_diag]
      decide
    off := fun x y hxy => by
      rw [crt_dotZ6]
      have hne : idx2 x ≠ idx2 y ∨ idx3 x ≠ idx3 y := by
        by_contra h
        push Not at h
        have hval : (BitString.equivFin ℓ x).val = (BitString.equivFin ℓ y).val := by
          have hq := congrArg Fin.val h.1
          have hr := congrArg Fin.val h.2
          dsimp only [idx2, idx3] at hq hr
          rw [← Nat.div_add_mod (BitString.equivFin ℓ x).val M₃,
            ← Nat.div_add_mod (BitString.equivFin ℓ y).val M₃, hq, hr]
        exact hxy ((BitString.equivFin ℓ).injective (Fin.ext hval))
      rcases eq_or_ne (idx2 x) (idx2 y) with h2 | h2 <;>
        rcases eq_or_ne (idx3 x) (idx3 y) with h3 | h3
      · exact False.elim (hne.elim (fun h => h h2) (fun h => h h3))
      · rw [h2, h₂_diag, h₃_off _ _ h3]
        decide
      · rw [h3, h₂_off _ _ h2, h₃_diag]
        decide
      · rw [h₂_off _ _ h2, h₃_off _ _ h3]
        decide }

private theorem complement_basis_off {R : Type*} [Semiring R] {D : ℕ}
    (a a' : Fin D) (h : a ≠ a') :
    ∑ j : Fin D, (if a = j then (0 : R) else 1) * (if a' = j then 1 else 0) = 1 := by
  have hterm : ∀ j : Fin D,
      (if a = j then (0 : R) else 1) * (if a' = j then 1 else 0) =
        if j = a' then 1 else 0 := fun j => by
    by_cases hj : j = a'
    · subst hj
      simp [h]
    · simp [hj, Ne.symm hj]
  simp_rw [hterm]
  simp [Finset.sum_ite_eq']

/-- **Infinite Superlinear `ZMod 6` Matching-Vector Family (`K = D²`):**
for every `D, ℓ : ℕ` with `2 ^ ℓ ≤ D * D`, constructs an explicit `S₆ = {1, 3, 4}` family over
`ZMod 6 ^ D` via CRT product of complement-basis families over `ZMod 2 ^ D` and `ZMod 3 ^ D`. -/
@[expose] def MVFamilyZ6.quadratic {D ℓ : ℕ} (hD : 2 ^ ℓ ≤ D * D) : MVFamilyZ6 D ℓ :=
  MVFamilyZ6.ofCRT hD
    (fun i j => if i = j then 0 else (1 : ZMod 2))
    (fun i j => if i = j then (1 : ZMod 2) else 0)
    (fun a => by simp)
    (fun a a' h => by exact complement_basis_off a a' h)
    (fun i j => if i = j then 0 else (1 : ZMod 3))
    (fun i j => if i = j then (1 : ZMod 3) else 0)
    (fun b => by simp)
    (fun b b' h => by exact complement_basis_off b b' h)

end Cslib.TreeEval.MVZ6
