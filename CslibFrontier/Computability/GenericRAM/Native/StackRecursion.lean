/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Recursion.StackScheme
public import CslibFrontier.Computability.GenericRAM.Native.Combinators
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Envelope
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# Native Turing-machine certificates for explicit-stack recursion

The pure explicit-stack depth-first recursion scheme (`Cslib.Algorithms.StackRecursion.Scheme`,
`Invariant`, `State`, `Scheme.Loop`, `Scheme.Eval`, `Scheme.step`, `Scheme.run`) is defined
without any machine model in `CslibFrontier.Algorithms.Recursion.StackScheme`.

**The native certificate** (`Scheme.certificate`). The leaf step is an arbitrary native
certificate; the other components are polynomial-time (`Scheme.PolyTime`). One fixed machine runs
the stack machine for a natively computed number `fuel a` of steps (`NativeCertificate.iterate`)
and returns the register. When `2 * n - 1 ≤ fuel a` the result is `y` (`Scheme.run_eq_some`). If
every node, frame and value on the derivation has encoded length at most `F` and every leaf is
evaluated within time `TL` and space `SL`, the time is at most `fuel a + 1` times
`K ((h + 1) (F + 1)) ^ K + TL` and the workspace at most `K ((h + 1) (F + 1)) ^ K + SL`, up to
the cost of computing the fuel and the root and of the binary clock, for one constant `K` of the
scheme (`Scheme.certificate_le`). Only the stack is kept, so the workspace grows with the depth,
not with the number of nodes. The number of nodes of a recursion tree is bounded in
`CslibFrontier/Foundations/Data/Nat/RecursionTree.lean`.

This is the depth-first evaluation of the recursion in the proof of Theorem D.1 of
[OpenAI2026ETH] (Appendix D.4.7, p. 64), which keeps one sum over mode tuples and one product
over groups per stack level. The scheme is generic: the recursion of Appendix D.4 is one
instance, with its leaves evaluated by direct summation.

## Main definitions

* `Cslib.Algorithms.StackRecursion.Scheme.encState`: list-and-option encoding of stack states.
* `Cslib.Algorithms.StackRecursion.Scheme.PolyTime`: polynomial-time non-leaf components.
* `Cslib.Algorithms.StackRecursion.Scheme.stepCertificate`,
  `Cslib.Algorithms.StackRecursion.Scheme.leafCost`: one-step native certificate and pending-leaf
  cost.
* `Cslib.Algorithms.StackRecursion.Scheme.certificate`: one native machine for the clocked run.

## Main results

* `Cslib.Algorithms.StackRecursion.Scheme.exists_stepCertificate_le`: one step costs a polynomial
  in the state length plus the leaf certificate at a pending leaf.
* `Cslib.Algorithms.StackRecursion.Scheme.length_encState_le`: encoded length bound on good states.
* `Cslib.Algorithms.StackRecursion.Scheme.certificate_le`: time `fuel + 1` times a polynomial in
  `(h + 1) * (F + 1)` plus the leaf time, and workspace a polynomial plus the leaf space.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix D.4.7 (p. 64).
-/

public section

namespace Cslib.Algorithms.StackRecursion.Scheme

open Cslib.GenericRAM Turing.MultiTapeTM

variable {X A Y : Type}

/-! ### The native machine -/

section Native

/-- The encoding of a machine state: the framed list of open frames (each a framed `(node, acc)`
pair), then the framed optional pending node, then the optional returned value (`encSilentOption`
tags). -/
enc_structure encState (encX : X ↪ List Bool) (encA : A ↪ List Bool) (encY : Y ↪ List Bool) :
    State X A Y where
  stack : (encList (encProd encX encA)),
  pending : (encSilentOption encX),
  returned : (encSilentOption encY)

variable (R : Scheme X A Y) {encX : X ↪ List Bool} {encA : A ↪ List Bool} {encY : Y ↪ List Bool}

/-- **The polynomial-time components** of a scheme: everything but the leaf step. -/
structure PolyTime (encX : X ↪ List Bool) (encA : A ↪ List Bool) (encY : Y ↪ List Bool) :
    Prop where
  /-- The leaf test. -/
  isLeaf : ComputableInPolyTime R.isLeaf encX encBool
  /-- The initial accumulator. -/
  start : ComputableInPolyTime R.start encX encA
  /-- Child generation. -/
  next : ComputableInPolyTime (fun p : X × A => R.next p.1 p.2) (encProd encX encA)
    (encSilentOption encX)
  /-- Absorbing a child's value. -/
  absorb : ComputableInPolyTime (fun p : (X × A) × Y => R.absorb p.1.1 p.1.2 p.2)
    (encProd (encProd encX encA) encY) encA
  /-- The value of a call. -/
  finish : ComputableInPolyTime (fun p : X × A => R.finish p.1 p.2) (encProd encX encA) encY

/-- Whether the register holds a pending leaf. -/
private def isLeafCall (σ : State X A Y) : Bool := σ.pending.elim false R.isLeaf

/-- Evaluate a pending node as a leaf, keeping the stack. -/
private def leafStep (σ : State X A Y) : State X A Y :=
  ⟨σ.stack, none, σ.pending.elim none fun x => some (R.leaf x)⟩

/-- Every step but the evaluation of a leaf. -/
private def polyStep (σ : State X A Y) : State X A Y :=
  σ.pending.elim
    (σ.returned.elim σ fun y =>
      σ.stack.head?.elim σ fun f => R.resume f.1 (R.absorb f.1 f.2 y) σ.stack.tail)
    (fun x => R.resume x (R.start x) σ.stack)

/-- A step evaluates a leaf, or takes a polynomial-time step. -/
private theorem step_eq_ite (σ : State X A Y) :
    R.step σ = if isLeafCall R σ then leafStep R σ else polyStep R σ := by
  rcases σ with ⟨_ | ⟨⟨x, a⟩, st⟩, _ | c, _ | y⟩ <;>
    simp only [step, isLeafCall, leafStep, polyStep, Option.elim, List.head?, List.tail,
      Bool.false_eq_true, ite_false] <;> rfl

variable {R}

/-- Continuing a call is polynomial-time. -/
private theorem resume_polyTime (h : R.PolyTime encX encA encY) :
    ComputableInPolyTime (fun q : (X × A) × List (X × A) => R.resume q.1.1 q.1.2 q.2)
      (encProd (encProd encX encA) (encList (encProd encX encA))) (encState encX encA encY) := by
  have _ := h.next
  have _ := h.finish
  unfold resume
  option_match_to_elim
  polytime

/-- The leaf test on the register is polynomial-time. -/
private theorem isLeafCall_polyTime (h : R.PolyTime encX encA encY) :
    ComputableInPolyTime (isLeafCall R) (encState encX encA encY) encBool := by
  have _ := h.isLeaf
  polytime [isLeafCall]

/-- Every step but the evaluation of a leaf is polynomial-time. -/
private theorem polyStep_polyTime (h : R.PolyTime encX encA encY) :
    ComputableInPolyTime (polyStep R) (encState encX encA encY) (encState encX encA encY) := by
  have _ := resume_polyTime h
  have _ := h.start
  have _ := h.absorb
  have hreturn : ComputableInPolyTime
      (fun p : State X A Y × Y =>
        p.1.stack.head?.elim p.1 fun f => R.resume f.1 (R.absorb f.1 f.2 p.2) p.1.stack.tail)
      (encProd (encState encX encA encY) encY) (encState encX encA encY) :=
    ComputableInPolyTime.optionElimWithInput (encB := encProd encX encA)
      (by polytime) (by polytime) (by polytime)
  have hnoCall : ComputableInPolyTime
      (fun σ : State X A Y =>
        σ.returned.elim σ fun y =>
          σ.stack.head?.elim σ fun f => R.resume f.1 (R.absorb f.1 f.2 y) σ.stack.tail)
      (encState encX encA encY) (encState encX encA encY) :=
    ComputableInPolyTime.optionElimWithInput (encB := encY)
      (by polytime) (by polytime) hreturn
  exact ComputableInPolyTime.optionElimWithInput (encB := encX)
    (by polytime) hnoCall (by polytime)

end Native

section Certificate

variable {R : Scheme X A Y} {encX : X ↪ List Bool} {encA : A ↪ List Bool} {encY : Y ↪ List Bool}

variable (R) in
/-- **The leaf step**: the leaf certificate on the pending node, keeping the stack. -/
private def leafStepCertificate (leaf : NativeCertificate R.leaf encX encY) :
    NativeCertificate (leafStep R) (encState encX encA encY) (encState encX encA encY) :=
  NativeCertificate.post
    ((NativeCertificate.linear (encState_stack_inO encX encA encY)).prod
      ((NativeCertificate.const none).prod
        (NativeCertificate.option (value := State.pending) (fallback := fun _ => none)
          (body := fun p : State X A Y × X => some (R.leaf p.2))
          (NativeCertificate.linear (encState_pending_inO encX encA encY))
          (NativeCertificate.const none)
          (NativeCertificate.some (leaf.comp (NativeCertificate.payload _ encX))))))
    (encState_mk_deg encX encA encY).inO_one

/-- **One step of the machine**: the leaf certificate on a pending leaf, and a polynomial-time
step otherwise. -/
noncomputable def stepCertificate (h : R.PolyTime encX encA encY)
    (leaf : NativeCertificate R.leaf encX encY) :
    NativeCertificate R.step (encState encX encA encY) (encState encX encA encY) :=
  (NativeCertificate.branch (NativeCertificate.ofPolyTime (isLeafCall_polyTime h))
    (leafStepCertificate R leaf) (NativeCertificate.ofPolyTime (polyStep_polyTime h))).congr
    fun σ => (step_eq_ite R σ).symm

variable (R) in
/-- The leaf cost of a state: the leaf certificate's bound at a pending leaf, and zero
otherwise. -/
def leafCost (cost : X → ℕ) (σ : State X A Y) : ℕ :=
  σ.pending.elim 0 fun x => if R.isLeaf x then cost x else 0

/-- **The cost of one step**: a polynomial in the state length, plus the leaf certificate at a
pending leaf. -/
theorem exists_stepCertificate_le (h : R.PolyTime encX encA encY)
    (leaf : NativeCertificate R.leaf encX encY) :
    ∃ K : ℕ, ∀ σ : State X A Y,
      (stepCertificate h leaf).time σ ≤
          K * ((encState encX encA encY σ).length + 1) ^ K + R.leafCost leaf.time σ ∧
        (stepCertificate h leaf).space σ ≤
          K * ((encState encX encA encY σ).length + 1) ^ K + R.leafCost leaf.space σ := by
  have ht := NativeCertificate.ofPolyTime_isPolynomial (isLeafCall_polyTime h)
  have hp := NativeCertificate.ofPolyTime_isPolynomial (polyStep_polyTime h)
  -- Everything but the leaf certificate is polynomial in the state length.
  have hT := ((ht.1.add hp.1).add ((PolyBounded.const 8).mul PolyBounded.self)).add
    (PolyBounded.const 1)
  have hS := ((ht.2.add hp.2).add ((PolyBounded.const 8).mul PolyBounded.self)).add
    (PolyBounded.const 1)
  obtain ⟨KT, hKT⟩ := hT.exists_le_succ_pow
  obtain ⟨KS, hKS⟩ := hS.exists_le_succ_pow
  refine ⟨KT + KS, fun σ => ?_⟩
  have hT' := hKT (KT + KS) (Nat.le_add_right KT KS) σ
  have hS' := hKS (KT + KS) (Nat.le_add_left KS KT) σ
  simp only [stepCertificate, NativeCertificate.congr_time, NativeCertificate.congr_space,
    NativeCertificate.branch_time, NativeCertificate.branch_space]
  rcases σ with ⟨st, _ | x, v⟩
  · simp only [leafCost, isLeafCall, Option.elim, Bool.false_eq_true, ite_false, Nat.add_zero]
    constructor <;> omega
  · have hx := encState_pending_length_le encX encA encY ⟨st, some x, v⟩
    simp only [encSilentOption_some, List.length_cons] at hx
    cases hl : R.isLeaf x
    · simp only [leafCost, isLeafCall, Option.elim, hl, Bool.false_eq_true, ite_false, Nat.add_zero]
      constructor <;> omega
    · simp only [leafCost, isLeafCall, leafStepCertificate, hl, ite_true,
        NativeCertificate.post, NativeCertificate.prod, NativeCertificate.linear,
        NativeCertificate.const, NativeCertificate.option, NativeCertificate.some,
        NativeCertificate.comp, NativeCertificate.payload, Option.elim,
        length_encProd (enc₁ := encState encX encA encY)]
      constructor <;> omega

/-- **The native machine** for the clocked run: one fixed machine, from native certificates for
the fuel and the root. -/
noncomputable def certificate (h : R.PolyTime encX encA encY)
    (leaf : NativeCertificate R.leaf encX encY) {I : Type} {encIn : I ↪ List Bool}
    {fuel : I → ℕ} {root : I → X} (cn : NativeCertificate fuel encIn encNat)
    (croot : NativeCertificate root encIn encX) :
    NativeCertificate (R.run fuel root) encIn (encSilentOption encY) :=
  NativeCertificate.post
    (NativeCertificate.iterate cn
      (NativeCertificate.post
        ((NativeCertificate.const ([] : List (X × A))).prod
          ((NativeCertificate.some croot).prod (NativeCertificate.const (none : Option Y))))
        (encState_mk_deg encX encA encY).inO_one)
      (stepCertificate h leaf))
    (encState_returned_inO encX encA encY)

/-- A good state is at most `5 (H + 1) (F + 1)` long when the nodes, frames and values it holds
are at most `F` long. -/
theorem length_encState_le {Inv : Invariant X A Y} {H F : ℕ} {σ : State X A Y}
    (hσ : Good Inv H σ) (hnode : ∀ x, Inv.node x → (encX x).length ≤ F)
    (hframe : ∀ x a, Inv.frame x a → (encProd encX encA (x, a)).length ≤ F)
    (hvalue : ∀ y, Inv.value y → (encY y).length ≤ F) :
    (encState encX encA encY σ).length ≤ 5 * (H + 1) * (F + 1) := by
  obtain ⟨hlen, hfr, hreg⟩ := hσ
  have hstack : (encList (encProd encX encA) σ.stack).length ≤ H * (2 * F + 1) := by
    rw [length_encList]
    exact (List.sum_map_le_length_mul (c := 2 * F + 1) fun ⟨x, a⟩ hf => by
      have := hframe x a (hfr _ hf)
      omega).trans (Nat.mul_le_mul_right (2 * F + 1) hlen)
  rcases σ with ⟨st, p, r⟩
  rcases hreg with ⟨x, rfl, rfl, hx⟩ | ⟨y, rfl, rfl, hy⟩ <;>
    simp only [encState_apply, encStateFields, length_encProd, encSilentOption_some,
      encSilentOption_none, List.length_cons, List.length_nil] at hstack ⊢
  · nlinarith [hnode x hx]
  · nlinarith [hvalue y hy]

private theorem pow_absorb (K₀ z : ℕ) (hz : 1 ≤ z) :
    K₀ * (5 * z + 1) ^ K₀ + 5 * z ≤ (K₀ * 6 ^ K₀ + K₀ + 6) * z ^ (K₀ * 6 ^ K₀ + K₀ + 6) := by
  set K := K₀ * 6 ^ K₀ + K₀ + 6
  have h6 : (5 * z + 1) ^ K₀ ≤ 6 ^ K₀ * z ^ K := by
    calc (5 * z + 1) ^ K₀ ≤ (6 * z) ^ K₀ := Nat.pow_le_pow_left (by omega) _
      _ = 6 ^ K₀ * z ^ K₀ := Nat.mul_pow _ _ _
      _ ≤ 6 ^ K₀ * z ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (by omega))
  have hz' : z ≤ z ^ K := Nat.le_self_pow (by omega) z
  calc K₀ * (5 * z + 1) ^ K₀ + 5 * z ≤ K₀ * (6 ^ K₀ * z ^ K) + 5 * z ^ K := by gcongr
    _ = (K₀ * 6 ^ K₀ + 5) * z ^ K := by ring
    _ ≤ K * z ^ K := Nat.mul_le_mul_right _ (by omega)

/-- **The resources of the native machine.** There is one constant `K` such that, for any fuel
and root certificates, if the root has a derivation with `N` nodes and at most `H` open calls
whose nodes, frames and values are at most `F` long, and whose leaves are evaluated by the leaf
certificate within time `TL` and space `SL`, then the time is at most the cost of the fuel and the
root plus `fuel + 1` times `K ((H + 1) (F + 1)) ^ K + TL` (and the cost of the binary clock), and
the workspace is at most the cost of the fuel and the root plus `K ((H + 1) (F + 1)) ^ K + SL`.
The bounds hold for any fuel; with `2 * N - 1 ≤ fuel` the result is the value
(`run_eq_some`). -/
theorem certificate_le (h : R.PolyTime encX encA encY)
    (leaf : NativeCertificate R.leaf encX encY) :
    ∃ K : ℕ, ∀ {I : Type} {encIn : I ↪ List Bool} {fuel : I → ℕ} {root : I → X}
      (cn : NativeCertificate fuel encIn encNat) (croot : NativeCertificate root encIn encX)
      (Inv : Invariant X A Y) (F TL SL : ℕ),
      (∀ x, Inv.node x → (encX x).length ≤ F ∧
        (R.isLeaf x = true → leaf.time x ≤ TL ∧ leaf.space x ≤ SL)) →
      (∀ x a, Inv.frame x a → (encProd encX encA (x, a)).length ≤ F) →
      (∀ y, Inv.value y → (encY y).length ≤ F) →
      ∀ (a : I) (y : Y) (N H : ℕ), R.Eval Inv (root a) y N H →
        (certificate h leaf cn croot).time a ≤ cn.time a + croot.time a + 2 * (encIn a).length +
            (fuel a + 1) * (K * ((H + 1) * (F + 1)) ^ K + TL +
              ((encNat (fuel a)).length + 1) ^ 2) ∧
          (certificate h leaf cn croot).space a ≤ cn.space a + croot.space a +
            2 * (encIn a).length + K * ((H + 1) * (F + 1)) ^ K + SL +
              (encNat (fuel a)).length := by
  obtain ⟨K₀, hK₀⟩ := exists_stepCertificate_le h leaf
  refine ⟨K₀ * 6 ^ K₀ + K₀ + 6,
    fun {I encIn fuel root} cn croot Inv F TL SL hnode hframe hvalue a y N H he => ?_⟩
  set z := (H + 1) * (F + 1)
  have hz : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have habsorb := pow_absorb K₀ z hz
  -- Every state of the run is good, hence short, and pays the leaf bound only at a leaf.
  have hgood := he.good_iterate
  have hlen (j : ℕ) : (encState encX encA encY (R.step^[j] ⟨[], some (root a), none⟩)).length ≤
      5 * z := by
    simpa only [Nat.mul_assoc] using
      length_encState_le (hgood j) (fun x hx => (hnode x hx).1) hframe hvalue
  clear_value z
  have hcost (cost : X → ℕ) (B : ℕ)
      (hB : ∀ x, Inv.node x → R.isLeaf x = true → cost x ≤ B) (j : ℕ) :
      R.leafCost cost (R.step^[j] ⟨[], some (root a), none⟩) ≤ B := by
    obtain ⟨-, -, ⟨x, hp, -, hx⟩ | ⟨y', hp, -, -⟩⟩ := hgood j <;>
      simp only [leafCost, hp, Option.elim]
    · cases hl : R.isLeaf x <;> simp [hl, hB x hx]
    · exact Nat.zero_le _
  have hround (j : ℕ) :
      (stepCertificate h leaf).time (R.step^[j] ⟨[], some (root a), none⟩) ≤
          K₀ * (5 * z + 1) ^ K₀ + TL ∧
        (stepCertificate h leaf).space (R.step^[j] ⟨[], some (root a), none⟩) ≤
          K₀ * (5 * z + 1) ^ K₀ + SL := by
    obtain ⟨ht, hs⟩ := hK₀ (R.step^[j] ⟨[], some (root a), none⟩)
    have hp := Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen j) 1) K₀)
    have := hcost leaf.time TL (fun x hx hl => ((hnode x hx).2 hl).1) j
    have := hcost leaf.space SL (fun x hx hl => ((hnode x hx).2 hl).2) j
    constructor <;> omega
  have hmaxT := NativeCertificate.maxRoundTime_le (stepCertificate h leaf) (fuel a)
    ⟨[], some (root a), none⟩ (R := K₀ * (5 * z + 1) ^ K₀ + TL) fun j _ => (hround j).1
  have hmaxS := NativeCertificate.maxRoundSpace_le (stepCertificate h leaf) (fuel a)
    ⟨[], some (root a), none⟩ (Q := K₀ * (5 * z + 1) ^ K₀ + SL) fun j _ => (hround j).2
  have hmaxL := NativeCertificate.maxStateLength_le (encState encX encA encY) R.step
    (fuel a) ⟨[], some (root a), none⟩ (B := 5 * z) fun j _ => hlen j
  simp only [certificate, NativeCertificate.post_time, NativeCertificate.post_space,
    NativeCertificate.iterate_time, NativeCertificate.iterate_space,
    NativeCertificate.prod_time, NativeCertificate.prod_space, NativeCertificate.const_time,
    NativeCertificate.const_space, NativeCertificate.some_time, NativeCertificate.some_space]
  refine ⟨?_, by omega⟩
  have h := Nat.mul_le_mul_left (fuel a + 1) (Nat.add_le_add_right
    ((Nat.add_le_add hmaxT hmaxL).trans
      (by omega : _ ≤ (K₀ * 6 ^ K₀ + K₀ + 6) * z ^ (K₀ * 6 ^ K₀ + K₀ + 6) + TL))
    (((encNat (fuel a)).length + 1) ^ 2))
  omega

end Certificate

end Cslib.Algorithms.StackRecursion.Scheme
