/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCalls
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsNums
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Tactic.Space

/-!
# The primitives on encoded lists of numbers in linear space

A primitive of a program with calls (`Turing.CounterProgram.WithCalls.Prim`) that is a function
of its first two arguments only is in space (`Turing.CounterProgram.WithCalls.Prim.InSpace`) for
every encoding of the input once that function is computed in space linear in the two encoded
arguments (`Turing.CounterProgram.WithCalls.Nums.inSpace_of_two`). This file shows this for the
functions on encoded lists of numbers (`Turing.CounterProgram.WithCalls.Nums`) and for pairing.

The base-`4` digits of an encoded list are read from the least significant one: the first number
of a list and the rest of the list by one pass that stops at the first digit below `2`, the code
of a number by one pass over its binary digits, and the list without its first `j` numbers by `j`
such passes. Pairing and unpairing use the binary arithmetic and the floor square root.

## Main results

* `Turing.CounterProgram.WithCalls.Nums.inSpace_of_two`: a primitive of two arguments, computed
  in linear space, is in space.
* `Turing.CounterProgram.WithCalls.Nums.cons_inSpace`, `nth_inSpace`, `drop_inSpace`,
  `pair_inSpace`, `unpair_inSpace`: the functions in linear space.
* `Turing.CounterProgram.WithCalls.Nums.inSpace_of_cons`, `inSpace_of_nth`, `inSpace_of_drop`,
  `inSpace_of_pair`, `inSpace_of_unpair`: primitives that compute them are in space.
-/

@[expose] public section

namespace Turing.CounterProgram.WithCalls.Nums

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

private theorem length_encNat_eq (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

private theorem idNat : ComputableInSpaceWithOutput (fun n : ℕ => n) encNat encNat
    (fun n => (encNat n).length) :=
  of_inO (ComputableInOWithOutput.of_eq (f := id) fun _ => rfl)

/-! ### Primitives of the arguments -/

/-- A primitive that is a function of its arguments, computed in space linear in the encoded
arguments, is computed on the words of every encoding. -/
theorem inSpace_of_args {α : Type} {q : Prim} {G : List ℕ → ℕ}
    (hG : ComputableInSpaceWithOutput G (encList encNat) encNat fun l => (encList encNat l).length)
    (hq : ∀ z, q.f z = G z.1) (encA : α ↪ List Bool) : q.InSpace encA := by
  unfold Prim.InSpace
  have h := hG.comp_logSpace (f := fun z : List ℕ × α => z.1)
    (ComputableInLogSpace.fst (encList encNat) encA)
  simp only [hq]
  exact h.weaken ⟨3, fun z => by
    have := log2_length_encProd_le (encList encNat) encA z
    dsimp only
    omega⟩

/-- A primitive that is a function of its first two arguments, computed in space linear in
them, is computed on the words of every encoding. -/
theorem inSpace_of_two {α : Type} {q : Prim} {F : ℕ × ℕ → ℕ}
    (hF : ComputableInSpaceWithOutput F (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length)
    (hq : ∀ z, q.f z = F (z.1.getD 0 0, z.1.getD 1 0)) (encA : α ↪ List Bool) :
    q.InSpace encA := by
  have hid : ComputableInSpaceWithOutput (fun l : List ℕ => l) (encList encNat) (encList encNat)
      fun l => (encList encNat l).length :=
    of_inO (ComputableInOWithOutput.of_eq (f := id) fun _ => rfl)
  exact inSpace_of_args (budget_comp_linear hF (budget_prod (budget_getD hid (budget_const 0))
    (budget_getD hid (budget_const 1)))) hq encA

/-! ### Pairing -/

/-- The budget of a function of two numbers: their encoded pair. -/
abbrev pairBudget : ℕ × ℕ → ℕ := fun p => (encProd encNat encNat p).length

/-- Pairing in space linear in the two numbers. -/
theorem pair_inSpace : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
    (encProd encNat encNat) encNat pairBudget := by
  have h1 := fst encNat encNat
  have h2 := snd encNat encNat
  convert budget_ite (budget_natLt h1 h2) (budget_natAdd (budget_natMul h2 h2) h1)
    (budget_natAdd (budget_natAdd (budget_natMul h1 h1) h1) h2) using 1
  funext p
  simp [Nat.pair]

/-- A component of unpairing, chosen by the second number, in linear space. -/
theorem unpair_inSpace : ComputableInSpaceWithOutput
    (fun p : ℕ × ℕ => if p.2 = 0 then (Nat.unpair p.1).1 else (Nat.unpair p.1).2)
    (encProd encNat encNat) encNat pairBudget := by
  have h1 := fst encNat encNat
  have h2 := snd encNat encNat
  have hs := budget_comp_linear natSqrt h1
  have hr := budget_natSub h1 (budget_natMul hs hs)
  have hc := budget_natLt hr hs
  convert budget_ite (budget_natEq h2 (budget_const 0)) (budget_ite hc hr hs)
    (budget_ite hc hs (budget_natSub hr hs)) using 1
  funext p
  simp only [Nat.unpair, decide_eq_true_eq]
  split_ifs <;> rfl

/-- **A pairing primitive is computed in linear space**: one whose value is `Nat.pair` of its
first two arguments. -/
theorem inSpace_of_pair {α : Type} {q : Prim}
    (hq : ∀ z, q.f z = Nat.pair (z.1.getD 0 0) (z.1.getD 1 0)) (encA : α ↪ List Bool) :
    q.InSpace encA :=
  inSpace_of_two pair_inSpace hq encA

/-- **An unpairing primitive is computed in linear space**: one whose value is the first
component of `Nat.unpair` of its first argument if its second argument is `0`, and else the
second component. -/
theorem inSpace_of_unpair {α : Type} {q : Prim}
    (hq : ∀ z, q.f z = if z.1.getD 1 0 = 0 then (Nat.unpair (z.1.getD 0 0)).1
      else (Nat.unpair (z.1.getD 0 0)).2) (encA : α ↪ List Bool) :
    q.InSpace encA :=
  inSpace_of_two unpair_inSpace hq encA

/-! ### The code of a number -/

private theorem size_eq_div {v : ℕ} (hv : v ≠ 0) : Nat.size v = Nat.size (v / 2) + 1 := by
  conv_lhs => rw [← Nat.bit_bodd_div2 v]
  rw [Nat.size_bit (by rwa [Nat.bit_bodd_div2]), Nat.div2_val]


private theorem size_lt_four_pow {a k : ℕ} (h : a < 4 ^ k) : a.size ≤ 2 * k :=
  Nat.size_le.mpr (by rw [pow_mul]; norm_num; exact h)

private theorem size_four_pow (k : ℕ) : (4 ^ k).size ≤ 2 * k + 1 :=
  Nat.size_le.mpr (by rw [pow_succ, pow_mul]; norm_num)

/-- One step of the code of a number, from its least significant binary digit: the rest of the
number, the code of the digits read so far, and the place value of the next base-`4` digit. -/
private def codeStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.1 / 2, s.2.1 + (2 + s.1 % 2) * s.2.2, 4 * s.2.2)

/-- The steps over the binary digits of `v` add the code of `v` at the place value `p`. -/
private theorem codeStep_iterate (v acc p : ℕ) :
    (codeStep^[Nat.size v] (v, acc, p)).2.1 = acc + p * code v := by
  induction v using Nat.strong_induction_on generalizing acc p with
  | _ v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simp [code_zero]
    · rw [size_eq_div hv.ne', Function.iterate_succ_apply]
      simp only [codeStep]
      rw [ih (v / 2) (by omega), code_pos hv.ne']
      ring

/-- The states of the code of `v` after `k` steps. -/
private theorem codeStep_bound (v k : ℕ) : (codeStep^[k] (v, 0, 1)).1 = v / 2 ^ k ∧
    (codeStep^[k] (v, 0, 1)).2.1 < 4 ^ k ∧ (codeStep^[k] (v, 0, 1)).2.2 = 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    simp only [codeStep, h1, h3]
    refine ⟨by rw [Nat.div_div_eq_div_mul, pow_succ], ?_, by rw [pow_succ]; ring⟩
    have := Nat.mod_lt (v / 2 ^ k) two_pos
    rw [pow_succ]
    nlinarith

/-- The code of a number in linear space. -/
theorem code_inSpace :
    ComputableInSpaceWithOutput code encNat encNat fun v => (encNat v).length := by
  have hit : ComputableInSpaceWithOutput (fun v => codeStep^[Nat.size v] (v, 0, 1)) encNat
      (encProd encNat (encProd encNat encNat)) fun v => (encNat v).length :=
    budget_iterate (B := fun v => 8 * ((encNat v).length + 1)) natSize
      (budget_prod idNat (budget_prod (budget_const 0) (budget_const 1))) (by space [codeStep])
      (fun v k hk => by
        obtain ⟨h1, h2, h3⟩ := codeStep_bound v k
        have e1 : (v / 2 ^ k).size ≤ v.size := Nat.size_le_size (Nat.div_le_self _ _)
        have e2 := size_lt_four_pow h2
        have e3 := size_four_pow k
        simp only [length_encProd, length_encNat_eq, h1, h3]
        omega)
      (linear_mul 8)
  convert fst' (snd' hit) using 1
  funext v
  rw [codeStep_iterate]
  ring

/-- A number in front of an encoded list, in linear space. -/
theorem cons_inSpace : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => cons p.1 p.2)
    (encProd encNat encNat) encNat pairBudget := by
  have h1 := fst encNat encNat
  have h2 := snd encNat encNat
  have hpow := budget_natPow_constBase 4 (budget_comp_linear natSize h1)
    (.of_le_linear 1 0 fun p => by
      simp only [length_encProd, length_encNat_eq]
      omega)
  convert budget_natAdd (budget_comp_linear code_inSpace h1)
    (budget_natMul hpow (budget_natAdd (budget_const 1)
      (budget_natMul (budget_const 4) h2))) using 1
  funext p
  simp [cons]

/-- **A `cons` primitive is computed in linear space**: one whose value is `cons` of its first
two arguments. -/
theorem inSpace_of_cons {α : Type} {q : Prim}
    (hq : ∀ z, q.f z = cons (z.1.getD 0 0) (z.1.getD 1 0)) (encA : α ↪ List Bool) :
    q.InSpace encA :=
  inSpace_of_two cons_inSpace hq encA

/-! ### The first number and the rest of a list -/

/-- One step of reading the first number of an encoded list, from its least significant base-`4`
digit: the rest of the digits, the binary digits of the first number read so far, their next
place value, and whether the digit `0` or `1` that ends the first number has been read. -/
private def hdStep (s : ℕ × ℕ × ℕ × Bool) : ℕ × ℕ × ℕ × Bool :=
  if s.2.2.2 then s
  else if 2 ≤ s.1 % 4 then (s.1 / 4, s.2.1 + (s.1 % 4 - 2) * s.2.2.1, 2 * s.2.2.1, false)
  else (s.1 / 4, s.2.1, s.2.2.1, true)

private theorem hdStep_stop (n : ℕ) {s : ℕ × ℕ × ℕ × Bool} (h : s.2.2.2 = true) :
    hdStep^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, show hdStep s = s by simp [hdStep, h], ih]

private theorem tl_of_le {E : ℕ} (h : 2 ≤ E % 4) : tl E = tl (E / 4) := by
  rw [tl]; simp [h]

private theorem tl_of_lt {E : ℕ} (h : ¬ 2 ≤ E % 4) : tl E = E / 4 := by rw [tl]; simp [h]

private theorem hd_of_le {E : ℕ} (h : 2 ≤ E % 4) : hd E = (E % 4 - 2) + 2 * hd (E / 4) := by
  rw [hd]; simp [h]

private theorem hd_of_lt {E : ℕ} (h : ¬ 2 ≤ E % 4) : hd E = 0 := by rw [hd]; simp [h]

/-- The steps over a list below `4 ^ n` read its first number and its rest. -/
private theorem hdStep_iterate (n : ℕ) : ∀ E acc pw, E < 4 ^ n →
    (hdStep^[n + 1] (E, acc, pw, false)).1 = tl E ∧
      (hdStep^[n + 1] (E, acc, pw, false)).2.1 = acc + pw * hd E := by
  induction n with
  | zero =>
    intro E acc pw hE
    obtain rfl : E = 0 := by simpa using hE
    have h0 : ¬ 2 ≤ 0 % 4 := by decide
    simp [hdStep, tl_of_lt h0, hd_of_lt h0]
  | succ n ih =>
    intro E acc pw hE
    rw [Function.iterate_succ_apply]
    by_cases hd2 : 2 ≤ E % 4
    · simp only [hdStep, Bool.false_eq_true, ↓reduceIte, hd2]
      obtain ⟨h1, h2⟩ := ih (E / 4) (acc + (E % 4 - 2) * pw) (2 * pw)
        (by rw [pow_succ] at hE; omega)
      refine ⟨by rw [h1, tl_of_le hd2], by rw [h2, hd_of_le hd2]; ring⟩
    · simp only [hdStep, Bool.false_eq_true, ↓reduceIte, hd2]
      rw [hdStep_stop _ rfl]
      exact ⟨(tl_of_lt hd2).symm, by rw [hd_of_lt hd2]; ring⟩

/-- The states of the reading of the first number after `k` steps. -/
private theorem hdStep_bound (E k : ℕ) : (hdStep^[k] (E, 0, 1, false)).1 ≤ E ∧
    (hdStep^[k] (E, 0, 1, false)).2.1 < (hdStep^[k] (E, 0, 1, false)).2.2.1 ∧
      (hdStep^[k] (E, 0, 1, false)).2.2.1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize hdStep^[k] (E, 0, 1, false) = s at ih ⊢
    obtain ⟨a, b, c, f⟩ := s
    obtain ⟨h1, h2, h3⟩ := ih
    simp only at h1 h2 h3
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    unfold hdStep
    split_ifs with hf hd2 <;> simp only
    · exact ⟨h1, h2, h3.trans (by omega)⟩
    · have : (a % 4 - 2) * c ≤ 1 * c := Nat.mul_le_mul_right c (by omega)
      refine ⟨(Nat.div_le_self a 4).trans h1, ?_, by omega⟩
      omega
    · exact ⟨(Nat.div_le_self a 4).trans h1, h2, h3.trans (by omega)⟩

private theorem lt_four_pow_size (E : ℕ) : E < 4 ^ E.size :=
  (Nat.lt_size_self E).trans_le (Nat.pow_le_pow_left (by norm_num) _)

private theorem hdRun_inSpace :
    ComputableInSpaceWithOutput (fun E => hdStep^[E.size + 1] (E, 0, 1, false))
    encNat (encProd encNat (encProd encNat (encProd encNat encBool)))
    fun E => (encNat E).length :=
  budget_iterate (B := fun E => 16 * ((encNat E).length + 1)) (budget_natSucc natSize)
    (budget_prod idNat (budget_prod (budget_const 0) (budget_prod (budget_const 1)
      (budget_const false)))) (by space [hdStep])
    (fun E k hk => by
      obtain ⟨h1, h2, h3⟩ := hdStep_bound E k
      have e1 := Nat.size_le_size h1
      have e3 : (hdStep^[k] (E, 0, 1, false)).2.2.1.size ≤ k + 1 :=
        Nat.size_le.mpr (by rw [pow_succ]; omega)
      have e2 : (hdStep^[k] (E, 0, 1, false)).2.1.size ≤ k + 1 :=
        (Nat.size_le_size h2.le).trans e3
      simp only [length_encProd, length_encNat_eq, encBool_apply, List.length_singleton]
      omega)
    (linear_mul 16)

/-- The first number of an encoded list in linear space. -/
theorem hd_inSpace :
    ComputableInSpaceWithOutput hd encNat encNat fun E => (encNat E).length := by
  convert fst' (snd' hdRun_inSpace) using 1
  funext E
  rw [(hdStep_iterate E.size E 0 1 (lt_four_pow_size E)).2]
  ring

/-- An encoded list without its first number in linear space. -/
theorem tl_inSpace :
    ComputableInSpaceWithOutput tl encNat encNat fun E => (encNat E).length := by
  convert fst' hdRun_inSpace using 1
  funext E
  rw [(hdStep_iterate E.size E 0 1 (lt_four_pow_size E)).1]

/-! ### Dropping numbers -/

private theorem drop_eq (j E : ℕ) : drop j E = tl^[j] E := by
  induction j generalizing E with
  | zero => rfl
  | succ j ih => rw [drop, ih, Function.iterate_succ_apply]

/-- An encoded list without its first `j` numbers in linear space. -/
theorem drop_inSpace : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => drop p.1 p.2)
    (encProd encNat encNat) encNat pairBudget := by
  convert budget_iterate (B := fun p : ℕ × ℕ => (encNat p.2).length) (fst encNat encNat)
    (snd encNat encNat) tl_inSpace (fun p k _ => by
      rw [length_encNat_eq, length_encNat_eq]
      refine Nat.size_le_size ?_
      clear * -
      induction k with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact (tl_le _).trans ih)
    (.of_le_linear 1 0 fun p => by simp only [length_encProd]; omega) using 1
  funext p
  exact drop_eq p.1 p.2

/-- The number `j` of an encoded list in linear space. -/
theorem nth_inSpace : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => nth p.1 p.2)
    (encProd encNat encNat) encNat pairBudget :=
  budget_comp_linear hd_inSpace drop_inSpace

/-- **A `drop` primitive is computed in linear space**: one whose value is `drop` of its first
two arguments. -/
theorem inSpace_of_drop {α : Type} {q : Prim}
    (hq : ∀ z, q.f z = drop (z.1.getD 0 0) (z.1.getD 1 0)) (encA : α ↪ List Bool) :
    q.InSpace encA :=
  inSpace_of_two drop_inSpace hq encA

/-- **An `nth` primitive is computed in linear space**: one whose value is `nth` of its first
two arguments. -/
theorem inSpace_of_nth {α : Type} {q : Prim}
    (hq : ∀ z, q.f z = nth (z.1.getD 0 0) (z.1.getD 1 0)) (encA : α ↪ List Bool) :
    q.InSpace encA :=
  inSpace_of_two nth_inSpace hq encA

end Turing.CounterProgram.WithCalls.Nums
