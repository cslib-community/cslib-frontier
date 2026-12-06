/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.DescribedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PacketEvaluator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen

/-!
# Coefficient extraction as a stack recursion

An entry of a packet tensor of the contraction algorithm of [OpenAI2026ETH] expands a product of
at most `L` affine row factors and keeps the coefficient of a mode monomial. The source evaluates
it in time `exp(O(L log s))` and polynomial space (§D.4.6, p. 63). This file gives that
evaluation as an instance of `Cslib.Algorithms.StackRecursion.Scheme`, on the coefficient lists
of `A_p = (ℤ / 2 ^ p)[U] / (f)`.

The data (`CoeffScheme.Terms`) are, at a context `x : C`, the precision `(p, fl)`, the list of
the (dense indices of the) modes, and the terms of the row factors: `term x r none` is the local
term of the row `r`, and `term x r (some k)` the coefficient of the mode `k`. A node of the
recursion is a context, the rows still to expand and the exponents still needed, as a dense list.
A node with rows `r :: rs` has `m + 1` children for `m` modes: the local term (`c = 0`), and the
mode `modes[c - 1]` with its exponent lowered (`c ≥ 1`); it adds the products of their values
with the terms of `r`, skipping the modes with exponent zero. A node without rows is a leaf: one
when every exponent is zero, else zero.

* `CoeffScheme.Terms.value` is the value the recursion computes, and
  `CoeffScheme.Terms.val_value` proves that its value in `A_p` is `TensorNetwork.listCoeff` along
  the modes, at the values of the terms.
* `CoeffScheme.Terms.eval_value`: the derivation has `CoeffScheme.count m L ≤ (m + 2) ^ L` nodes
  for `L` rows (`CoeffScheme.count_le`) and at most `L` open calls, with nodes whose rows are a
  suffix of the root's and whose exponents are below the root's, and reduced values.

So the run has `exp(O(L log m))` steps on a stack of at most `L + 1` frames of polynomial size:
the time and space of §D.4.6. With polynomial-time data (`CoeffScheme.Terms.PolyTime`: the
precision with `p` in unary, the modes and the terms), every component of the scheme is
polynomial-time (`CoeffScheme.Terms.scheme_polyTime`), and one native machine computes `value`
on every node (`CoeffScheme.Terms.valueCertificate`), within time `K (m + 2) ^ L Z ^ K` and space
`K Z ^ K` for `Z = n + m + Rv + 2`, where `n` is the length of the node and `Rv` bounds the
reduced coefficient lists (`CoeffScheme.Terms.valueCertificate_le`).

## Main definitions

* `Cslib.Circuits.Frontier.CoeffScheme.Terms`: the data of coefficient extraction.
* `Cslib.Circuits.Frontier.CoeffScheme.Terms.value`: its value.
* `Cslib.Circuits.Frontier.CoeffScheme.Terms.scheme`: the recursion scheme.
* `Cslib.Circuits.Frontier.CoeffScheme.Terms.valueCertificate`: one native machine for `value`.

## Main results

* `Cslib.Circuits.Frontier.CoeffScheme.Terms.val_value`: the value is `listCoeff`.
* `Cslib.Circuits.Frontier.CoeffScheme.Terms.eval_value`: the derivation, its nodes and height.
* `Cslib.Circuits.Frontier.CoeffScheme.count_le`: the node count.
* `Cslib.Circuits.Frontier.CoeffScheme.Terms.scheme_polyTime`: polynomial-time components.
* `Cslib.Circuits.Frontier.CoeffScheme.Terms.run_scheme`: the machine computes `value`.
* `Cslib.Circuits.Frontier.CoeffScheme.Terms.valueCertificate_le`: its time and space.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §D.4.6 (p. 63).
-/

@[expose] public section

namespace Cslib.Circuits.Frontier

namespace CoeffScheme

open Finset GaloisRingArith NativePacket Cslib.GenericRAM Cslib.Algorithms.StackRecursion

/-- **The data of coefficient extraction**: at a context `x : C`, the precision `(p, fl)` of the
coefficient lists, the list of the modes, and the terms of the row factors (`term x r none` the
local term of the row `r`, `term x r (some k)` the coefficient of the mode `k`). -/
structure Terms (C Rw : Type) where
  /-- The precision `(p, fl)`. -/
  prec : C → ℕ × List ℕ
  /-- The modes, as dense indices. -/
  modes : C → List ℕ
  /-- The terms of the row factors. -/
  term : C → Rw → Option ℕ → List ℕ

/-- A node: a context, the rows still to expand, and the exponents still needed, as a dense
list. -/
abbrev Node (C Rw : Type) := C × (List Rw × List ℕ)

/-- The context of a node. -/
abbrev Node.ctx {C Rw : Type} (x : Node C Rw) : C := x.1

/-- The rows still to expand at a node. -/
abbrev Node.rows {C Rw : Type} (x : Node C Rw) : List Rw := x.2.1

/-- The dense exponents still needed at a node. -/
abbrev Node.exps {C Rw : Type} (x : Node C Rw) : List ℕ := x.2.2

/-- The number of nodes of the derivation for `m` modes and `L` rows. -/
def count (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | L + 1 => (m + 1) * count m L + 1

/-- **At most `(m + 2) ^ L` nodes.** -/
theorem count_le (m : ℕ) : ∀ L, count m L ≤ (m + 2) ^ L
  | 0 => le_rfl
  | L + 1 => by
    have h := count_le m L
    have h1 := Nat.one_le_two_pow.trans (Nat.pow_le_pow_left (show 2 ≤ m + 2 by omega) L)
    rw [count, pow_succ]
    nlinarith

namespace Terms

variable {C Rw : Type} (S : Terms C Rw)

/-- The mode of child `c ≥ 1`: `modes[c - 1]`. -/
def modeOf (x : C) (c : ℕ) : ℕ := (S.modes x).getD (c - 1) 0

/-- The exponents of child `c`: unchanged for the local term `c = 0`, and with the exponent of
the mode `modeOf c` lowered by one for `c ≥ 1`. -/
def childExps (x : C) (γ : List ℕ) (c : ℕ) : List ℕ :=
  (List.range γ.length).map fun j =>
    if c ≠ 0 ∧ j = S.modeOf x c then γ.getD j 0 - 1 else γ.getD j 0

/-- The contribution of child `c` with value `y` at the row `r`: the local term times `y` for
`c = 0`; for `c ≥ 1`, zero when the mode has exponent zero, else its coefficient times `y`. -/
def contrib (x : C) (r : Rw) (γ : List ℕ) (c : ℕ) (y : List ℕ) : List ℕ :=
  if c = 0 then mul (S.prec x).1 (S.prec x).2 (S.term x r none) y
  else if γ.getD (S.modeOf x c) 0 = 0 then zero (S.prec x).2
  else mul (S.prec x).1 (S.prec x).2 (S.term x r (some (S.modeOf x c))) y

/-- The leaf: one when every mode has exponent zero, else zero. -/
def leafValue (x : C) (γ : List ℕ) : List ℕ :=
  if (S.modes x).all (fun k => γ.getD k 0 == 0) then one (S.prec x).2 else zero (S.prec x).2

/-- **The value of coefficient extraction**, as the recursion computes it: the sum over the
children of their contributions. -/
def value (x : C) : List Rw → List ℕ → List ℕ
  | [], γ => S.leafValue x γ
  | r :: rs, γ => (List.range ((S.modes x).length + 1)).foldl
      (fun s c => add (S.prec x).1 (S.prec x).2 s
        (S.contrib x r γ c (value x rs (S.childExps x γ c)))) (zero (S.prec x).2)

/-! ### Correctness -/

theorem length_childExps (x : C) (γ : List ℕ) (c : ℕ) : (S.childExps x γ c).length = γ.length := by
  simp [childExps]

theorem getD_childExps (x : C) (γ : List ℕ) (c j : ℕ) :
    (S.childExps x γ c).getD j 0 =
      if c ≠ 0 ∧ j = S.modeOf x c then γ.getD j 0 - 1 else γ.getD j 0 := by
  by_cases hj : j < γ.length
  · rw [childExps, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getElem_range]
  · rw [List.getD_eq_default _ _ (by simp [childExps]; omega),
      List.getD_eq_default _ _ (by omega)]
    split_ifs <;> simp

/-- The exponents of child `c ≥ 1` are those of the node with the exponent of its mode lowered. -/
theorem getD_childExps_succ (x : C) (γ : List ℕ) (c : ℕ) :
    (fun j => (S.childExps x γ (c + 1)).getD j 0) =
      Function.update (fun j => γ.getD j 0) (S.modeOf x (c + 1))
        (γ.getD (S.modeOf x (c + 1)) 0 - 1) := by
  funext j
  rw [getD_childExps]
  by_cases hj : j = S.modeOf x (c + 1)
  · subst hj; simp
  · simp [hj]

private theorem val_foldl_range_add {p : ℕ} {fl : List ℕ} (g : ℕ → List ℕ) (n : ℕ)
    (a : List ℕ) :
    val p fl ((List.range n).foldl (fun s c => add p fl s (g c)) a) =
      val p fl a + ∑ c ∈ range n, val p fl (g c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, val_add, ih,
      sum_range_succ, add_assoc]

private theorem sum_range_getD {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ l : List ℕ, ∑ c ∈ range l.length, f (l.getD c 0) = (l.map f).sum
  | [] => by simp
  | Z :: l => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, sum_range_getD f l]

/-- **The value is `listCoeff`**: along duplicate-free modes, the value in `A_p` of `value` is
`TensorNetwork.listCoeff` at the values of the terms and the exponents of the dense list. -/
theorem val_value (x : C) (hm : (S.modes x).Nodup) :
    ∀ (rows : List Rw) (γ : List ℕ),
      val (S.prec x).1 (S.prec x).2 (S.value x rows γ) =
        TensorNetwork.listCoeff (S.modes x).toFinset
          (rows.map fun r o => val (S.prec x).1 (S.prec x).2 (S.term x r o))
          (fun k => γ.getD k 0)
  | [], γ => by
    rw [value, leafValue, List.map_nil, TensorNetwork.listCoeff_nil]
    simp only [List.all_eq_true, beq_iff_eq, List.mem_toFinset]
    split_ifs
    · exact val_one
    · exact val_zero
  | r :: rs, γ => by
    rw [value, val_foldl_range_add, val_zero, zero_add, sum_range_succ', List.map_cons,
      TensorNetwork.listCoeff_cons, add_comm]
    congr 1
    · simp only [contrib, ↓reduceIte, val_mul, childExps, Ne, not_true_eq_false, false_and]
      rw [val_value x hm rs]
      congr 2 with j : 1
      by_cases hj : j < γ.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    · rw [List.sum_toFinset _ hm, ← sum_range_getD]
      refine sum_congr rfl fun c hc => ?_
      simp only [contrib, Nat.add_one_ne_zero, ↓reduceIte, modeOf, Nat.add_sub_cancel]
      split_ifs with h0
      · exact val_zero
      · rw [val_mul, val_value x hm rs, getD_childExps_succ S x γ c]
        rfl

/-! ### The recursion scheme -/

/-- **Coefficient extraction as a recursion scheme.** A node with rows has `m + 1` children,
counted by the accumulator, and adds their contributions at its first row; a node without rows
is a leaf. -/
def scheme : Scheme (Node C Rw) (ℕ × List ℕ) (List ℕ) where
  isLeaf x := x.rows.isEmpty
  leaf x := S.leafValue x.ctx x.exps
  start x := (0, zero (S.prec x.ctx).2)
  next x a :=
    if x.rows ≠ [] ∧ a.1 ≤ (S.modes x.ctx).length then
      some (x.ctx, (x.rows.tail, S.childExps x.ctx x.exps a.1))
    else none
  absorb x a y := (a.1 + 1, (x.rows.head?).elim a.2 fun r =>
    add (S.prec x.ctx).1 (S.prec x.ctx).2 a.2 (S.contrib x.ctx r x.exps a.1 y))
  finish _ a := a.2

/-- The invariant at the root `(x₀, (rows₀, γ₀))`: nodes keep the context, have a suffix of the
rows and exponents of the same length below those of the root; frames also have a counter at
most `m + 1` and a reduced value; values are reduced. -/
def invariant (x₀ : C) (rows₀ : List Rw) (γ₀ : List ℕ) :
    Invariant (Node C Rw) (ℕ × List ℕ) (List ℕ) :=
  ⟨fun x => x.ctx = x₀ ∧ x.rows <:+ rows₀ ∧ x.exps.length = γ₀.length ∧
      ∀ j, x.exps.getD j 0 ≤ γ₀.getD j 0,
    fun x a => (x.ctx = x₀ ∧ x.rows <:+ rows₀ ∧ x.exps.length = γ₀.length ∧
      ∀ j, x.exps.getD j 0 ≤ γ₀.getD j 0) ∧ a.1 ≤ (S.modes x₀).length + 1 ∧
      SumOps.galois.Reduced (S.prec x₀) a.2,
    fun y => SumOps.galois.Reduced (S.prec x₀) y⟩

/-- The leaf value is reduced. -/
theorem reduced_leafValue (x : C) (γ : List ℕ) :
    SumOps.galois.Reduced (S.prec x) (S.leafValue x γ) := by
  unfold leafValue
  split_ifs
  · exact SumOps.galois.reduced_one (S.prec x)
  · exact SumOps.galois.reduced_zero (S.prec x)

/-- **The derivation of coefficient extraction.** From a node whose rows are a suffix of the
root's and whose exponents are below the root's, the recursion computes `value`, with
`count m L` nodes for `L` rows and at most `L` open calls. -/
theorem eval_value (x₀ : C) (rows₀ : List Rw) (γ₀ : List ℕ) :
    ∀ (rows : List Rw) (γ : List ℕ), rows <:+ rows₀ → γ.length = γ₀.length →
      (∀ j, γ.getD j 0 ≤ γ₀.getD j 0) →
      ∃ h ≤ rows.length, S.scheme.Eval (S.invariant x₀ rows₀ γ₀) (x₀, (rows, γ))
        (S.value x₀ rows γ) (count (S.modes x₀).length rows.length) h
  | [], γ, hs, hl, hγ =>
    ⟨0, le_rfl, Scheme.Eval.leaf (R := S.scheme) ⟨rfl, hs, hl, hγ⟩ rfl
      (S.reduced_leafValue x₀ γ)⟩
  | r :: rs, γ, hs, hl, hγ => by
    set m := (S.modes x₀).length
    set acc : ℕ → ℕ × List ℕ := fun c => (c, (List.range c).foldl
      (fun s c => add (S.prec x₀).1 (S.prec x₀).2 s
        (S.contrib x₀ r γ c (S.value x₀ rs (S.childExps x₀ γ c)))) (zero (S.prec x₀).2))
    have hred (c : ℕ) : SumOps.galois.Reduced (S.prec x₀) (acc c).2 :=
      SumOps.galois.reduced_foldl (S.prec x₀) _ (SumOps.galois.reduced_add (S.prec x₀)) _ _
        (SumOps.galois.reduced_zero (S.prec x₀))
    have hchild (c : ℕ) := eval_value x₀ rows₀ γ₀ rs (S.childExps x₀ γ c)
      ((List.suffix_cons r rs).trans hs) (by rw [length_childExps, hl])
      (fun j => by have := hγ j; rw [getD_childExps]; split_ifs <;> omega)
    choose hgt hhgt heval using hchild
    have hnode : (S.invariant x₀ rows₀ γ₀).node (x₀, (r :: rs, γ)) := ⟨rfl, hs, hl, hγ⟩
    obtain ⟨h, hh, hloop⟩ := Scheme.Loop.counted (R := S.scheme)
      (I := S.invariant x₀ rows₀ γ₀) (x := (x₀, (r :: rs, γ))) (acc := acc)
      (child := fun c => (x₀, (rs, S.childExps x₀ γ c)))
      (val := fun c => S.value x₀ rs (S.childExps x₀ γ c))
      (nodes := fun _ => count m rs.length) (height := hgt) (m + 1) rs.length
      (fun c hc => by
        simp only [scheme, acc, Node.ctx, Node.rows, Node.exps, ne_eq, reduceCtorEq,
          not_false_eq_true, true_and, List.tail_cons, ite_eq_left_iff, not_le]
        omega)
      (by simp [scheme, acc, m])
      (fun c hc => by
        simp only [scheme, acc, Node.ctx, Node.rows, Node.exps, List.head?_cons, Option.elim_some,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil])
      (fun c _ => heval c)
      (fun c hc => ⟨hnode, by simp only [acc]; omega, hred c⟩)
      (fun c _ => hhgt c)
    have hstart : S.scheme.start (x₀, (r :: rs, γ)) = acc 0 := by simp [scheme, acc]
    rw [← hstart] at hloop
    refine ⟨h + 1, by simp only [List.length_cons]; omega, ?_⟩
    have := Scheme.Eval.call (R := S.scheme) (I := S.invariant x₀ rows₀ γ₀)
      (x := (x₀, (r :: rs, γ))) hnode rfl hloop (hred (m + 1))
    rw [sum_const, card_range, smul_eq_mul] at this
    exact this

/-- **The root**: from `(x, (rows, γ))`, the recursion computes `value x rows γ` with at most
`(m + 2) ^ L` nodes for `m` modes and `L` rows. -/
theorem eval_root (x : C) (rows : List Rw) (γ : List ℕ) :
    ∃ h ≤ rows.length, S.scheme.Eval (S.invariant x rows γ) (x, (rows, γ)) (S.value x rows γ)
      (count (S.modes x).length rows.length) h :=
  S.eval_value x rows γ rows γ (List.suffix_refl _) rfl fun _ => le_rfl


/-! ### Polynomial-time components -/

section PolyTime

open Turing.MultiTapeTM

variable {encC : C ↪ List Bool} {encRw : Rw ↪ List Bool}

/-- The encoding of a node: the context, the rows and the exponents in binary. -/
abbrev encNode (encC : C ↪ List Bool) (encRw : Rw ↪ List Bool) : Node C Rw ↪ List Bool :=
  encProd encC (encProd (encList encRw) (encList encNat))

/-- The encoding of an accumulator: the counter and the sum, in binary. -/
abbrev encAcc : ℕ × List ℕ ↪ List Bool := encProd encNat (encList encNat)

/-- **Polynomial-time data**: the precision with `p` in unary, the modes, and the terms. -/
structure PolyTime (encC : C ↪ List Bool) (encRw : Rw ↪ List Bool) : Prop where
  prec : ComputableInPolyTime S.prec encC (encProd encUnary (encList encNat))
  modes : ComputableInPolyTime S.modes encC (encList encNat)
  term : ComputableInPolyTime (fun z : C × Rw × Option ℕ => S.term z.1 z.2.1 z.2.2)
    (encProd encC (encProd encRw (encSilentOption encNat))) (encList encNat)

variable {S} (hS : S.PolyTime encC encRw)
include hS

section Lift

variable {α : Type} {encIn : α ↪ List Bool} {x : α → C}
  (hx : ComputableInPolyTime x encIn encC)
include hx

theorem precision_polyTime : ComputableInPolyTime (fun a => (S.prec (x a)).1) encIn encUnary := by
  have := hS.prec
  fun_prop

theorem coeffs_polyTime : ComputableInPolyTime (fun a => (S.prec (x a)).2) encIn
    (encList encNat) := by
  have := hS.prec
  fun_prop

theorem zero_polyTime : ComputableInPolyTime (fun a => zero (S.prec (x a)).2) encIn
    (encList encNat) := by
  have := hS.prec
  unfold zero
  fun_prop

theorem modeOf_polyTime {c : α → ℕ} (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun a => S.modeOf (x a) (c a)) encIn encNat :=
  ComputableInPolyTime.listGetD_binary 0 (by have := hS.modes; fun_prop) (by fun_prop)

attribute [local fun_prop] zero_polyTime modeOf_polyTime

theorem childExps_polyTime {γ : α → List ℕ} {c : α → ℕ}
    (hγ : ComputableInPolyTime γ encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun a => S.childExps (x a) (γ a) (c a)) encIn (encList encNat) := by
  have hmode : ComputableInPolyTime (fun p : α × ℕ => decide (p.2 = S.modeOf (x p.1) (c p.1)))
      (encProd encIn encUnary) encBool :=
    ComputableInPolyTime.decide_eq' (encB := encNat) (by fun_prop) (by fun_prop)
  unfold childExps
  fun_prop

theorem contrib_polyTime {r : α → Rw} {γ : α → List ℕ} {c : α → ℕ} {y : α → List ℕ}
    (hr : ComputableInPolyTime r encIn encRw)
    (hγ : ComputableInPolyTime γ encIn (encList encNat))
    (hc : ComputableInPolyTime c encIn encNat)
    (hy : ComputableInPolyTime y encIn (encList encNat)) :
    ComputableInPolyTime (fun a => S.contrib (x a) (r a) (γ a) (c a) (y a)) encIn
      (encList encNat) := by
  have := hS.prec
  have hterm {o : α → Option ℕ} (ho : ComputableInPolyTime o encIn (encSilentOption encNat)) :
      ComputableInPolyTime (fun a => S.term (x a) (r a) (o a)) encIn (encList encNat) :=
    hS.term.comp (g := fun a => (x a, r a, o a)) (by fun_prop)
  have hget : ComputableInPolyTime (fun a => (γ a).getD (S.modeOf (x a) (c a)) 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary 0 hγ (by fun_prop)
  have h0 : ComputableInPolyTime (fun a => S.term (x a) (r a) none) encIn (encList encNat) :=
    hterm (by fun_prop)
  have h1 : ComputableInPolyTime (fun a => S.term (x a) (r a) (some (S.modeOf (x a) (c a))))
      encIn (encList encNat) := hterm (by fun_prop)
  unfold contrib
  fun_prop

end Lift

attribute [local fun_prop] zero_polyTime childExps_polyTime contrib_polyTime

/-- The leaf is polynomial-time. -/
theorem leafValue_polyTime :
    ComputableInPolyTime (fun x : Node C Rw => S.leafValue x.1 x.2.2) (encNode encC encRw)
      (encList encNat) := by
  have := hS.prec
  have := hS.modes
  have hall : ComputableInPolyTime
      (fun x : Node C Rw => (S.modes x.1).all fun k => x.2.2.getD k 0 == 0)
      (encNode encC encRw) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop)
      (ComputableInPolyTime.beq
        (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by fun_prop) (by fun_prop))
        (ComputableInPolyTime.const 0))
  unfold leafValue
  fun_prop

/-- **The components of coefficient extraction are polynomial-time.** -/
theorem scheme_polyTime : S.scheme.PolyTime (encNode encC encRw) encAcc (encList encNat) where
  isLeaf := by dsimp only [scheme]; fun_prop
  start := by have := hS.prec; dsimp only [scheme]; fun_prop
  next := by
    have := hS.modes
    have hne : ComputableInPolyTime (fun p : Node C Rw × (ℕ × List ℕ) => decide (p.1.2.1 ≠ []))
        (encProd (encNode encC encRw) encAcc) encBool :=
      (by fun_prop : ComputableInPolyTime (fun p : Node C Rw × (ℕ × List ℕ) => !p.1.2.1.isEmpty)
        _ encBool).of_enc_eq fun p => by cases p.1.2.1 <;> rfl
    dsimp only [scheme]
    fun_prop
  absorb := by have := hS.prec; dsimp only [scheme]; fun_prop
  finish := by dsimp only [scheme]; fun_prop


/-! ### The native machine and its resources -/

/-- The number of steps: `2 (m + 2) ^ L` for `m` modes and `L` rows, at least the `2 N - 1`
steps of a derivation with `N ≤ (m + 2) ^ L` nodes. -/
def fuel (x : Node C Rw) : ℕ := 2 * ((S.modes x.ctx).length + 2) ^ x.rows.length

theorem fuel_polyTime : ComputableInPolyTime S.fuel (encNode encC encRw) encNat := by
  have := hS.modes
  unfold fuel
  fun_prop

/-- The leaf certificate. -/
noncomputable def leafCertificate :
    NativeCertificate S.scheme.leaf (encNode encC encRw) (encList encNat) :=
  NativeCertificate.ofPolyTime (leafValue_polyTime hS)

/-- **One native machine for coefficient extraction**, from polynomial-time data: the clocked
run of the scheme from the node itself. -/
noncomputable def runCertificate :
    NativeCertificate (S.scheme.run S.fuel id) (encNode encC encRw)
      (encSilentOption (encList encNat)) :=
  Scheme.certificate (scheme_polyTime hS) (leafCertificate hS)
    (NativeCertificate.ofPolyTime (fuel_polyTime hS))
    (NativeCertificate.ofPolyTime ComputableInPolyTime.id')

omit hS in
/-- **The machine computes `value`.** -/
theorem run_scheme (x : Node C Rw) :
    S.scheme.run S.fuel id x = some (S.value x.ctx x.rows x.exps) := by
  obtain ⟨h, -, he⟩ := S.eval_root x.ctx x.rows x.exps
  refine Scheme.run_eq_some he ?_
  have := count_le (S.modes x.ctx).length x.rows.length
  simp only [fuel]
  omega

/-- **Coefficient extraction, as a native certificate** for `value` on every node. -/
noncomputable def valueCertificate :
    NativeCertificate (fun x : Node C Rw => S.value x.ctx x.rows x.exps) (encNode encC encRw)
      (encList encNat) :=
  (NativeCertificate.post (runCertificate hS)
    (ComputableInDegree.getD (enc₁ := encList encNat) (enc := encSilentOption (encList encNat))
      []).inO_one).congr fun x => by simp [run_scheme]

@[simp] theorem valueCertificate_time :
    (valueCertificate hS).time = (runCertificate hS).time := rfl

@[simp] theorem valueCertificate_space :
    (valueCertificate hS).space = (runCertificate hS).space := rfl

omit hS in
private theorem sum_map_le_of_getD_le {g : ℕ → ℕ} (hg : Monotone g) :
    ∀ (γ γ₀ : List ℕ), γ.length = γ₀.length → (∀ j, γ.getD j 0 ≤ γ₀.getD j 0) →
      (γ.map g).sum ≤ (γ₀.map g).sum
  | [], [], _, _ => le_rfl
  | a :: γ, b :: γ₀, hl, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hg (by simpa using h 0))
      (sum_map_le_of_getD_le hg γ γ₀ (by simpa using hl) fun j => by simpa using h (j + 1))

omit hS in
/-- A node of the derivation from a root is at most as long as the root. -/
theorem length_encNode_le {x₀ : C} {rows₀ : List Rw} {γ₀ : List ℕ} {x : Node C Rw}
    (hx : (S.invariant x₀ rows₀ γ₀).node x) :
    (encNode encC encRw x).length ≤ (encNode encC encRw (x₀, (rows₀, γ₀))).length := by
  obtain ⟨hx₀, ⟨pre, hpre⟩, hl, hγ⟩ := hx
  obtain ⟨x', rs, γ⟩ := x
  simp only [Node.ctx, Node.rows, Node.exps] at hx₀ hpre hl hγ
  subst hx₀ hpre
  have h1 : (encList encRw rs).length ≤ (encList encRw (pre ++ rs)).length := by
    simp only [length_encList, List.map_append, List.sum_append]
    omega
  have h2 : (encList encNat γ).length ≤ (encList encNat γ₀).length := by
    simp only [length_encList]
    exact sum_map_le_of_getD_le (fun a b hab => by
      change 2 * a.bits.length + 1 ≤ 2 * b.bits.length + 1
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le_size hab)) 1) γ γ₀ hl hγ
  enc_len

/-- **The resources of coefficient extraction.** There is `K` such that on a node of length `n`
with `m` modes and `L` rows, if the reduced values of its precision are at most `Rv` bits long,
then with `Z = n + m + Rv + 2` the time is at most `K (m + 2) ^ L Z ^ K` and the space at most
`K Z ^ K`: time `exp(O(L log m))` times a polynomial, in polynomial space. -/
theorem valueCertificate_le :
    ∃ K : ℕ, ∀ (x : Node C Rw) (Rv : ℕ),
      (∀ y, SumOps.galois.Reduced (S.prec x.ctx) y → (encList encNat y).length ≤ Rv) →
      (valueCertificate hS).time x ≤ K * ((S.modes x.ctx).length + 2) ^ x.rows.length *
          ((encNode encC encRw x).length + (S.modes x.ctx).length + Rv + 2) ^ K ∧
        (valueCertificate hS).space x ≤
          K * ((encNode encC encRw x).length + (S.modes x.ctx).length + Rv + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := Scheme.certificate_le (scheme_polyTime hS) (leafCertificate hS)
  have hL := NativeCertificate.ofPolyTime_isPolynomial (leafValue_polyTime hS)
  have hF := NativeCertificate.ofPolyTime_isPolynomial (fuel_polyTime hS)
  have hR := NativeCertificate.ofPolyTime_isPolynomial
    (ComputableInPolyTime.id' (encIn := encNode encC encRw))
  obtain ⟨cl, dl, hlt⟩ := hL.1.exists_le
  obtain ⟨cl', dl', hls⟩ := hL.2.exists_le
  obtain ⟨cfr, dfr, hfr⟩ := ((hF.1.add hF.2).add (hR.1.add hR.2)).exists_le
  let poly (Z : ℕ) := cfr * Z ^ dfr + 2 * Z +
    3 * (K₀ * ((2 * Z) * (3 * Z + 1)) ^ K₀ + cl * Z ^ dl + (2 * Z ^ 2 + 1) ^ 2) +
    cl' * Z ^ dl' + 2 * Z ^ 2 + Z
  have hpoly : PolyBounded id poly := by growth_poly
  obtain ⟨K, hK⟩ := hpoly.exists_le_self_pow
  refine ⟨K, fun ⟨x₀, rows₀, γ₀⟩ Rv hRv => ?_⟩
  let n := (encNode encC encRw (x₀, (rows₀, γ₀))).length
  let m := (S.modes x₀).length
  let L := rows₀.length
  let Z := n + m + Rv + 2
  let P := (m + 2) ^ L
  have hLn : L ≤ n := by
    have := length_le_length_encList encRw rows₀
    enc_len [n, L]
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  obtain ⟨h, hh, he⟩ := S.eval_root x₀ rows₀ γ₀
  have hnode (x : Node C Rw) (hx : (S.invariant x₀ rows₀ γ₀).node x) :
      (encNode encC encRw x).length ≤ n := length_encNode_le (S := S) hx
  obtain ⟨htime, hspace⟩ := hK₀ (NativeCertificate.ofPolyTime (fuel_polyTime hS))
    (NativeCertificate.ofPolyTime ComputableInPolyTime.id') (S.invariant x₀ rows₀ γ₀) (3 * Z)
    (cl * Z ^ dl) (cl' * Z ^ dl')
    (fun x hx => ⟨(hnode x hx).trans (by omega), fun _ =>
      ⟨(hlt x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := hnode x hx; omega) _)),
        (hls x).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by have := hnode x hx; omega) _))⟩⟩)
    (fun x a ⟨hx, ha1, ha2⟩ => by
      have h1 := hnode x hx
      have h2 : (encNat a.1).length ≤ m + 2 :=
        Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow
          (ha1.trans_lt (by have := Nat.lt_two_pow_self (n := m + 2); omega))
      have h3 := hRv a.2 ha2
      rw [length_encProd, length_encProd (enc₁ := encNat) (enc₂ := encList encNat)]
      dsimp only
      omega)
    (fun y hy => by have := hRv y hy; omega)
    (x₀, (rows₀, γ₀)) _ _ _ he
  have hfuel : S.fuel (x₀, (rows₀, γ₀)) = 2 * P := rfl
  have hfuelLen : (encNat (S.fuel (x₀, (rows₀, γ₀)))).length ≤ 2 * Z ^ 2 := by
    have hpow : P < 2 ^ ((m + 2) * L + 1) :=
      calc P ≤ (2 ^ (m + 2)) ^ L := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ ((m + 2) * L) := (pow_mul _ _ _).symm
        _ < 2 ^ ((m + 2) * L + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h1 : S.fuel (x₀, (rows₀, γ₀)) < 2 ^ ((m + 2) * L + 2) := by rw [hfuel, pow_succ]; omega
    have h2 := Turing.MultiTapeTM.length_encNat_le_of_lt_two_pow h1
    have h3 : (m + 2) * L ≤ Z * Z := Nat.mul_le_mul (by omega) (by omega)
    have h4 : 4 ≤ Z * Z := Nat.mul_le_mul (show 2 ≤ Z by omega) (show 2 ≤ Z by omega)
    rw [sq]; omega
  have hstack : K₀ * ((h + 1) * (3 * Z + 1)) ^ K₀ ≤ K₀ * ((2 * Z) * (3 * Z + 1)) ^ K₀ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hclock : ((encNat (S.fuel (x₀, (rows₀, γ₀)))).length + 1) ^ 2 ≤ (2 * Z ^ 2 + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hfrZ := (hfr (x₀, (rows₀, γ₀))).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n + 1 ≤ Z by omega) _))
  have hbound : poly Z ≤ K * Z ^ K := hK Z (by dsimp only [id, Z]; omega)
  constructor
  · rw [valueCertificate_time]; unfold runCertificate
    have hstep : K₀ * ((h + 1) * (3 * Z + 1)) ^ K₀ + cl * Z ^ dl +
        ((encNat (S.fuel (x₀, (rows₀, γ₀)))).length + 1) ^ 2 ≤
        K₀ * ((2 * Z) * (3 * Z + 1)) ^ K₀ + cl * Z ^ dl + (2 * Z ^ 2 + 1) ^ 2 := by omega
    have hmul : (S.fuel (x₀, (rows₀, γ₀)) + 1) *
        (K₀ * ((h + 1) * (3 * Z + 1)) ^ K₀ + cl * Z ^ dl +
          ((encNat (S.fuel (x₀, (rows₀, γ₀)))).length + 1) ^ 2) ≤
        P * (3 * (K₀ * ((2 * Z) * (3 * Z + 1)) ^ K₀ + cl * Z ^ dl + (2 * Z ^ 2 + 1) ^ 2)) :=
      calc _ ≤ (3 * P) * _ := Nat.mul_le_mul (by rw [hfuel]; omega) hstep
        _ = _ := by ring
    have hpre : (NativeCertificate.ofPolyTime (fuel_polyTime hS)).time (x₀, (rows₀, γ₀)) +
        (NativeCertificate.ofPolyTime (ComputableInPolyTime.id' (encIn := encNode encC encRw))).time
          (x₀, (rows₀, γ₀)) + 2 * (encNode encC encRw (x₀, (rows₀, γ₀))).length ≤
        P * (cfr * Z ^ dfr + 2 * Z) :=
      (show _ ≤ cfr * Z ^ dfr + 2 * Z by omega).trans (Nat.le_mul_of_pos_left _ hP)
    calc _ ≤ P * (cfr * Z ^ dfr + 2 * Z) + P * (3 * (K₀ * ((2 * Z) * (3 * Z + 1)) ^ K₀ +
            cl * Z ^ dl + (2 * Z ^ 2 + 1) ^ 2)) := htime.trans (Nat.add_le_add hpre hmul)
      _ ≤ P * poly Z := by
          rw [← Nat.mul_add]
          exact Nat.mul_le_mul_left P (by dsimp only [poly]; omega)
      _ ≤ K * P * Z ^ K := (Nat.mul_le_mul_left P hbound).trans_eq (by ring)
  · rw [valueCertificate_space]; unfold runCertificate
    change _ ≤ K * Z ^ K
    dsimp only [poly] at hbound; omega

end PolyTime

end Terms

end CoeffScheme

end Cslib.Circuits.Frontier
