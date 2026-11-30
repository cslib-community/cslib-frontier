/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Big-O Countdown Loops and Numeric-Value `O(n)` Root Corollaries

This module provides a bounded countdown loop combinator `natLoop` whose `ComputableInO`
certificate avoids materializing an index list of length `N`, keeping per-round overhead
independent of `N`, together with numeric-value `O(n)` corollaries of the polynomial-time
integer `r`-th root certificates in
`Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot`.

## Main definitions

* `Cslib.Computability.MultiTapeTM.natLoop`,
  `Cslib.Computability.MultiTapeTM.natLoopPrefix`: bounded countdown iteration and its
  `j`-step prefix.

## Main results

* `Cslib.Computability.MultiTapeTM.computableInO_iterateWhile`: Big-O lifting lemma for
  `iterateWhile`.
* `Cslib.Computability.MultiTapeTM.computableInO_natLoop`:
  `O((N + 1) * (R + B + |par| + log² N))` bounded countdown iteration.
* `Cslib.Computability.MultiTapeTM.computableInO_nthRoot`,
  `Cslib.Computability.MultiTapeTM.computableInO_rootCeil`: `O(n)` (numeric-value, not
  bit-length) Big-O corollaries of `ComputableInPolyTime.binary_nthRoot'` and
  `ComputableInPolyTime.binary_nthRootCeil`.
-/

public section

namespace Cslib.Computability.MultiTapeTM

open Turing Turing.MultiTapeTM

/-! ### : Bounded `ComputableInO` iteration without materialized lists -/

/-- Lift `ComputableTidilyInTimeAndSpace.iterateWhile` to `ComputableInO`. -/
theorem computableInO_iterateWhile {α : Type} {f : α → α} {enc : α ↪ List Bool}
    {Tf Sf r R Q B : α → ℕ}
    (hf : ComputableInO f enc enc Tf Sf)
    (hr : ∀ a, IsLeast {n | enc (f^[n + 1] a) = []} (r a))
    (hR : ∀ a, ∀ n ≤ r a, Tf (f^[n] a) ≤ R a)
    (hQ : ∀ a, ∀ n ≤ r a, Sf (f^[n] a) ≤ Q a)
    (hB : ∀ a, ∀ n ≤ r a, (enc (f^[n] a)).length ≤ B a) :
    ComputableInO (fun a => f^[r a] a) enc enc
      (fun a => (r a + 1) * (R a + B a + 1))
      (fun a => Q a + B a + 1) := by
  obtain ⟨cf, htidy, -⟩ := Internal.NormalForm.inO hf
  obtain ⟨ci, hit⟩ := ComputableTidilyInTimeAndSpace.iterateWhile htidy hr
  refine ComputableInO.of_bounds hit.computableInTimeAndSpace ((cf + ci + 1) * (ci + 1) + 1)
    (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · have hsupT : (Finset.Iic (r a)).sup (fun n => cf * (Tf (f^[n] a) + 1)) ≤ cf * (R a + 1) :=
      Finset.sup_le fun n hn => Nat.mul_le_mul_left cf
        (Nat.add_le_add_right (hR a n (Finset.mem_Iic.mp hn)) 1)
    have hsupL : (Finset.Iic (r a)).sup (fun n => (enc (f^[n] a)).length) ≤ B a :=
      Finset.sup_le fun n hn => hB a n (Finset.mem_Iic.mp hn)
    have hinner : (Finset.Iic (r a)).sup (fun n => cf * (Tf (f^[n] a) + 1)) +
        ci * ((Finset.Iic (r a)).sup (fun n => (enc (f^[n] a)).length) + 1) ≤
        (cf + ci) * (R a + B a + 1) := by
      have h1 := Nat.mul_le_mul_left ci (Nat.add_le_add_right hsupL 1)
      have e : (cf + ci) * (R a + B a + 1) =
          cf * (R a + 1) + cf * B a + ci * (B a + 1) + ci * R a := by ring
      omega
    calc (r a + 1) * ((Finset.Iic (r a)).sup (fun n => cf * (Tf (f^[n] a) + 1)) +
          ci * ((Finset.Iic (r a)).sup (fun n => (enc (f^[n] a)).length) + 1))
        ≤ (r a + 1) * ((cf + ci) * (R a + B a + 1)) := Nat.mul_le_mul_left _ hinner
      _ = (cf + ci) * ((r a + 1) * (R a + B a + 1)) := by ring
      _ ≤ ((cf + ci + 1) * (ci + 1) + 1) * ((r a + 1) * (R a + B a + 1) + 1) := by
        refine Nat.mul_le_mul ?_ (Nat.le_succ _)
        nlinarith
  · have hsupS : (Finset.Iic (r a)).sup (fun n => cf * (Sf (f^[n] a) + 1)) ≤ cf * (Q a + 1) :=
      Finset.sup_le fun n hn => Nat.mul_le_mul_left cf
        (Nat.add_le_add_right (hQ a n (Finset.mem_Iic.mp hn)) 1)
    have hsupL : (Finset.Iic (r a)).sup (fun n => (enc (f^[n] a)).length) ≤ B a :=
      Finset.sup_le fun n hn => hB a n (Finset.mem_Iic.mp hn)
    have hsum : (Finset.Iic (r a)).sup (fun n => cf * (Sf (f^[n] a) + 1)) +
        (Finset.Iic (r a)).sup (fun n => (enc (f^[n] a)).length) + 1 ≤
        (cf + 1) * (Q a + B a + 1) := by
      have e : (cf + 1) * (Q a + B a + 1) =
          cf * (Q a + 1) + cf * B a + Q a + B a + 1 := by ring
      omega
    calc ci * ((Finset.Iic (r a)).sup (fun n => cf * (Sf (f^[n] a) + 1)) +
          (Finset.Iic (r a)).sup (fun n => (enc (f^[n] a)).length) + 1)
        ≤ ci * ((cf + 1) * (Q a + B a + 1)) := Nat.mul_le_mul_left _ hsum
      _ ≤ ((cf + ci + 1) * (ci + 1) + 1) * (Q a + B a + 1 + 1) := by
        have h1 : ci * (cf + 1) ≤ (cf + ci + 1) * (ci + 1) + 1 := by nlinarith
        calc ci * ((cf + 1) * (Q a + B a + 1))
            = ci * (cf + 1) * (Q a + B a + 1) := by ring
          _ ≤ ((cf + ci + 1) * (ci + 1) + 1) * (Q a + B a + 1 + 1) :=
            Nat.mul_le_mul h1 (Nat.le_succ _)
  · have hlen := hB a (r a) le_rfl
    have h1 : B a ≤ Q a + B a + 1 + 1 := by omega
    exact hlen.trans (h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

/-- Countdown iteration: `natLoop step p N acc` runs `step p (N - 1)`, …, `step p 0`. -/
def natLoop {π β : Type*} (step : π → ℕ → β → β) (p : π) : ℕ → β → β
  | 0, acc => acc
  | n + 1, acc => natLoop step p n (step p n acc)

/-- Equation lemma for `natLoop` at `0`. -/
@[simp] theorem natLoop_zero {π β : Type*} (step : π → ℕ → β → β) (p : π) (acc : β) :
    natLoop step p 0 acc = acc := by
  rw [natLoop]

/-- Equation lemma for `natLoop` at `n + 1`. -/
@[simp] theorem natLoop_succ {π β : Type*} (step : π → ℕ → β → β) (p : π) (n : ℕ) (acc : β) :
    natLoop step p (n + 1) acc = natLoop step p n (step p n acc) := by
  rw [natLoop]

/-- Partial prefix after running `j ≤ N` steps of `natLoop step p N acc`. -/
def natLoopPrefix {π β : Type*} (step : π → ℕ → β → β) (p : π) (N : ℕ) : ℕ → β → β
  | 0, acc => acc
  | j + 1, acc => step p (N - 1 - j) (natLoopPrefix step p N j acc)

/-- Equation lemma for `natLoopPrefix` at `0`. -/
@[simp] theorem natLoopPrefix_zero {π β : Type*} (step : π → ℕ → β → β) (p : π) (N : ℕ) (acc : β) :
    natLoopPrefix step p N 0 acc = acc := by
  rw [natLoopPrefix]

/-- Equation lemma for `natLoopPrefix` at `j + 1`. -/
@[simp] theorem natLoopPrefix_succ {π β : Type*} (step : π → ℕ → β → β) (p : π) (N j : ℕ)
    (acc : β) :
    natLoopPrefix step p N (j + 1) acc = step p (N - 1 - j) (natLoopPrefix step p N j acc) := by
  rw [natLoopPrefix]

/-- `natLoopPrefix` agrees with `natLoop` after `N` steps. -/
theorem natLoop_eq_prefix {π β : Type*} (step : π → ℕ → β → β) (p : π) :
    ∀ (N : ℕ) (acc : β), natLoop step p N acc = natLoopPrefix step p N N acc := by
  intro N
  induction N with
  | zero => intro acc; simp
  | succ N ih =>
    intro acc
    have hshift : ∀ (j : ℕ) (a : β), j ≤ N →
        natLoopPrefix step p (N + 1) (j + 1) a = natLoopPrefix step p N j (step p N a) := by
      intro j
      induction j with
      | zero => intro a _; simp
      | succ j ihj =>
        intro a hj
        rw [natLoopPrefix_succ, ihj a (by omega), natLoopPrefix_succ]
        have hidx : N + 1 - 1 - (j + 1) = N - 1 - j := by omega
        rw [hidx]
    rw [natLoop_succ, ih, ← hshift N acc le_rfl]

private def loopTrans {π β : Type} (step : π → ℕ → β → β) :
    Option ((π × ℕ) × β) → Option ((π × ℕ) × β)
  | none => none
  | some ((p, k), acc) => if k = 0 then none else some ((p, k - 1), step p (k - 1) acc)

private theorem loopTrans_iterate {π β : Type} (step : π → ℕ → β → β) (p : π) (N : ℕ) (acc : β) :
    ∀ j ≤ N,
      (loopTrans step)^[j] (some ((p, N), acc)) =
        some ((p, N - j), natLoopPrefix step p N j acc) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hne : N - j ≠ 0 := by omega
    simp only [loopTrans, hne, ↓reduceIte, natLoopPrefix_succ]
    have h1 : N - j - 1 = N - (j + 1) := by omega
    have h2 : N - j - 1 = N - 1 - j := by omega
    rw [h1]
    congr 3

/-- **Bounded countdown loop in `ComputableInO`**, with zero materialized-list overhead:
time `O(Tp + Tc + Ti + (count + 1) * (R + B + |encP par| + |encNat count|² + 1))`
and space `O(Sp + Sc + Si + Q + B + |encP par| + |encNat count| + 1)`. -/
theorem computableInO_natLoop {γ π β : Type} [Inhabited π] [Inhabited β]
    {encIn : γ ↪ List Bool} {encP : π ↪ List Bool} {encB : β ↪ List Bool}
    {par : γ → π} {count : γ → ℕ} {init : γ → β} {step : π → ℕ → β → β}
    {Tp Tc Ti Sp Sc Si R Q B : γ → ℕ} {Ts Ss : (π × ℕ) × β → ℕ}
    (hpar : ComputableInO par encIn encP Tp Sp)
    (hcount : ComputableInO count encIn encNat Tc Sc)
    (hinit : ComputableInO init encIn encB Ti Si)
    (hstep : ComputableInO (fun q : (π × ℕ) × β => step q.1.1 q.1.2 q.2)
      (encPair (encPair encP encNat) encB) encB Ts Ss)
    (hR : ∀ x, ∀ j < count x,
      Ts ((par x, count x - 1 - j), natLoopPrefix step (par x) (count x) j (init x)) ≤ R x)
    (hQ : ∀ x, ∀ j < count x,
      Ss ((par x, count x - 1 - j), natLoopPrefix step (par x) (count x) j (init x)) ≤ Q x)
    (hB : ∀ x, ∀ j ≤ count x,
      (encB (natLoopPrefix step (par x) (count x) j (init x))).length ≤ B x) :
    ComputableInO (fun x => natLoop step (par x) (count x) (init x)) encIn encB
      (fun x => Tp x + Tc x + Ti x + (count x + 1) *
        (R x + B x + (encP (par x)).length + ((encNat (count x)).length + 1) ^ 2 + 1))
      (fun x => Sp x + Sc x + Si x + Q x + B x + (encP (par x)).length +
        (encNat (count x)).length + 1) := by
  let encS := encPair (encPair encP encNat) encB
  let encO := encOption encS
  let dflt : (π × ℕ) × β := ((default, 0), default)
  have hget := ComputableInO.optionGetD (enc := encS) dflt (ComputableInO.id' (encMid := encO))
  have hp := (ComputableInO.fst encP encNat).comp_linear
    ((ComputableInO.fst (encPair encP encNat) encB).comp_linear hget)
  have hk := (ComputableInO.snd encP encNat).comp_linear
    ((ComputableInO.fst (encPair encP encNat) encB).comp_linear hget)
  have hacc := (ComputableInO.snd (encPair encP encNat) encB).comp_linear hget
  have hpred := ComputableInO.natPred.comp' hk
  have harg := (hp.prod hpred).prod hacc
  have hnext := ComputableInO.some'.comp_linear
    (((hp.prod hpred).prod (hstep.comp' harg)))
  have hbody := (ComputableInO.natIsZero' hk).ite (ComputableInO.const none) hnext
  have htransRaw := (ComputableInO.optionIsNone (ComputableInO.id' (encMid := encO))).ite
    (ComputableInO.const none) hbody
  let Ttr (o : Option ((π × ℕ) × β)) : ℕ :=
    match o with
    | none => 1
    | some ((p, k), acc) =>
      (encO (some ((p, k), acc))).length + ((encNat k).length + 1) ^ 2 +
        if k = 0 then 0 else Ts ((p, k - 1), acc)
  let Str (o : Option ((π × ℕ) × β)) : ℕ :=
    match o with
    | none => 1
    | some ((p, k), acc) =>
      (encO (some ((p, k), acc))).length + (encNat k).length + 1 +
        if k = 0 then 0 else Ss ((p, k - 1), acc)
  have htrans : ComputableInO (loopTrans step) encO encO Ttr Str := by
    refine (htransRaw.of_enc_eq fun o => ?_).mono 8 (fun o => ?_) fun o => ?_
    · cases o with
      | none => rfl
      | some s =>
        rcases s with ⟨⟨p, k⟩, acc⟩
        simp [loopTrans, encO, encS]
    · cases o with
      | none => simp [Ttr, encO]
      | some s =>
        rcases s with ⟨⟨p, k⟩, acc⟩
        simp only [Ttr, Function.comp_apply, Option.isNone, Option.getD, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq]
        split_ifs <;> omega
    · cases o with
      | none => simp [Str, encO]
      | some s =>
        rcases s with ⟨⟨p, k⟩, acc⟩
        simp only [Str, Function.comp_apply, Option.isNone, Option.getD, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq]
        split_ifs <;> omega
  let initSt (x : γ) : Option ((π × ℕ) × β) := some ((par x, count x), init x)
  have hinitSt : ComputableInO initSt encIn encO
      (fun x => Tp x + Tc x + Ti x) (fun x => Sp x + Sc x + Si x) :=
    ComputableInO.some'.comp_linear ((hpar.prod hcount).prod hinit)
  have hrun := computableInO_iterateWhile (f := loopTrans step) (enc := encO) htrans
    (r := fun o => match o with | none => 0 | some ((_, N), _) => N)
    (R := fun o => match o with
      | none => 1
      | some ((p, N), acc) =>
        (2 * (2 * (encP p).length + 1 + (encNat N).length) + 1 +
          (Finset.Iic N).sup (fun j => (encB (natLoopPrefix step p N j acc)).length) + 1) +
        ((encNat N).length + 1) ^ 2 +
        (Finset.range N).sup (fun j => Ts ((p, N - 1 - j), natLoopPrefix step p N j acc)))
    (Q := fun o => match o with
      | none => 1
      | some ((p, N), acc) =>
        (2 * (2 * (encP p).length + 1 + (encNat N).length) + 1 +
          (Finset.Iic N).sup (fun j => (encB (natLoopPrefix step p N j acc)).length) + 1) +
        (encNat N).length + 1 +
        (Finset.range N).sup (fun j => Ss ((p, N - 1 - j), natLoopPrefix step p N j acc)))
    (B := fun o => match o with
      | none => 0
      | some ((p, N), acc) =>
        2 * (2 * (encP p).length + 1 + (encNat N).length) + 1 +
          (Finset.Iic N).sup (fun j => (encB (natLoopPrefix step p N j acc)).length) + 1)
    (fun o => by
      cases o with
      | none =>
        refine ⟨?_, fun _ _ => Nat.zero_le _⟩
        simp [loopTrans, encO]
      | some s =>
        rcases s with ⟨⟨p, N⟩, acc⟩
        refine ⟨?_, fun n hn => ?_⟩
        · dsimp only [Set.mem_ofPred_eq]
          rw [Function.iterate_succ_apply', loopTrans_iterate step p N acc N le_rfl]
          simp [loopTrans, encO]
        · by_contra hlt
          have hlt' : n < N := Nat.lt_of_not_ge hlt
          rw [Set.mem_ofPred_eq, loopTrans_iterate step p N acc (n + 1) (by omega)] at hn
          simp [encO, encOption] at hn)
    (fun o j hj => by
      cases o with
      | none =>
        have hj0 : j = 0 := Nat.le_zero.mp hj
        subst hj0
        simp [Ttr]
      | some s =>
        rcases s with ⟨⟨p, N⟩, acc⟩
        rw [loopTrans_iterate step p N acc j hj]
        dsimp only [Ttr]
        have hlenN : (encNat (N - j)).length ≤ (encNat N).length := by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le N j)
        have hlenB : (encB (natLoopPrefix step p N j acc)).length ≤
            (Finset.Iic N).sup (fun i => (encB (natLoopPrefix step p N i acc)).length) :=
          Finset.le_sup (f := fun i => (encB (natLoopPrefix step p N i acc)).length)
            (Finset.mem_Iic.mpr hj)
        have hlenO : (encO (some ((p, N - j), natLoopPrefix step p N j acc))).length ≤
            2 * (2 * (encP p).length + 1 + (encNat N).length) + 1 +
              (Finset.Iic N).sup (fun i => (encB (natLoopPrefix step p N i acc)).length) + 1 := by
          simp only [encO, encOption_some, List.length_cons, encS, length_encPair]
          omega
        have hpow : ((encNat (N - j)).length + 1) ^ 2 ≤ ((encNat N).length + 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hlenN 1) 2
        split_ifs with h0
        · omega
        · have hjlt : j < N := by omega
          have hTs : Ts ((p, N - j - 1), natLoopPrefix step p N j acc) ≤
              (Finset.range N).sup (fun i => Ts ((p, N - 1 - i),
                natLoopPrefix step p N i acc)) := by
            have hsub : N - j - 1 = N - 1 - j := by omega
            rw [hsub]
            exact Finset.le_sup (f := fun i => Ts ((p, N - 1 - i),
              natLoopPrefix step p N i acc)) (Finset.mem_range.mpr hjlt)
          omega)
    (fun o j hj => by
      cases o with
      | none =>
        have hj0 : j = 0 := Nat.le_zero.mp hj
        subst hj0
        simp [Str]
      | some s =>
        rcases s with ⟨⟨p, N⟩, acc⟩
        rw [loopTrans_iterate step p N acc j hj]
        dsimp only [Str]
        have hlenN : (encNat (N - j)).length ≤ (encNat N).length := by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le N j)
        have hlenB : (encB (natLoopPrefix step p N j acc)).length ≤
            (Finset.Iic N).sup (fun i => (encB (natLoopPrefix step p N i acc)).length) :=
          Finset.le_sup (f := fun i => (encB (natLoopPrefix step p N i acc)).length)
            (Finset.mem_Iic.mpr hj)
        have hlenO : (encO (some ((p, N - j), natLoopPrefix step p N j acc))).length ≤
            2 * (2 * (encP p).length + 1 + (encNat N).length) + 1 +
              (Finset.Iic N).sup (fun i => (encB (natLoopPrefix step p N i acc)).length) + 1 := by
          simp only [encO, encOption_some, List.length_cons, encS, length_encPair]
          omega
        split_ifs with h0
        · omega
        · have hjlt : j < N := by omega
          have hSs : Ss ((p, N - j - 1), natLoopPrefix step p N j acc) ≤
              (Finset.range N).sup (fun i => Ss ((p, N - 1 - i),
                natLoopPrefix step p N i acc)) := by
            have hsub : N - j - 1 = N - 1 - j := by omega
            rw [hsub]
            exact Finset.le_sup (f := fun i => Ss ((p, N - 1 - i),
              natLoopPrefix step p N i acc)) (Finset.mem_range.mpr hjlt)
          omega)
    (fun o j hj => by
      cases o with
      | none =>
        have hj0 : j = 0 := Nat.le_zero.mp hj
        subst hj0
        simp [encO]
      | some s =>
        rcases s with ⟨⟨p, N⟩, acc⟩
        rw [loopTrans_iterate step p N acc j hj]
        have hlenN : (encNat (N - j)).length ≤ (encNat N).length := by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le N j)
        have hlenB : (encB (natLoopPrefix step p N j acc)).length ≤
            (Finset.Iic N).sup (fun i => (encB (natLoopPrefix step p N i acc)).length) :=
          Finset.le_sup (f := fun i => (encB (natLoopPrefix step p N i acc)).length)
            (Finset.mem_Iic.mpr hj)
        simp only [encO, encOption_some, List.length_cons, encS, length_encPair]
        omega)
  have hout := (ComputableInO.snd (encPair encP encNat) encB).comp_linear
    ((ComputableInO.optionGetD (enc := encS) dflt (hrun.comp hinitSt)))
  refine (hout.of_enc_eq fun x => ?_).mono 16 (fun x => ?_) fun x => ?_
  · dsimp only [Function.comp_apply, initSt]
    rw [loopTrans_iterate step (par x) (count x) (init x) (count x) le_rfl]
    simp only [Option.getD_some, natLoop_eq_prefix]
  · dsimp only [Function.comp_apply, initSt]
    have hsupB : (Finset.Iic (count x)).sup
        (fun j => (encB (natLoopPrefix step (par x) (count x) j (init x))).length) ≤ B x :=
      Finset.sup_le fun j hj => hB x j (Finset.mem_Iic.mp hj)
    have hsupR : (Finset.range (count x)).sup
        (fun j => Ts ((par x, count x - 1 - j),
          natLoopPrefix step (par x) (count x) j (init x))) ≤ R x :=
      Finset.sup_le fun j hj => hR x j (Finset.mem_range.mp hj)
    have hlenNsq : (encNat (count x)).length ≤ ((encNat (count x)).length + 1) ^ 2 :=
      (Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)
    set M := R x + B x + (encP (par x)).length + ((encNat (count x)).length + 1) ^ 2 + 1
    have hinner :
        (2 * (2 * (encP (par x)).length + 1 + (encNat (count x)).length) + 1 +
          (Finset.Iic (count x)).sup
            (fun j => (encB (natLoopPrefix step (par x) (count x) j (init x))).length) + 1) +
        ((encNat (count x)).length + 1) ^ 2 +
        (Finset.range (count x)).sup
          (fun j => Ts ((par x, count x - 1 - j),
            natLoopPrefix step (par x) (count x) j (init x))) +
        (2 * (2 * (encP (par x)).length + 1 + (encNat (count x)).length) + 1 +
          (Finset.Iic (count x)).sup
            (fun j => (encB (natLoopPrefix step (par x) (count x) j (init x))).length) + 1) + 1 ≤
        16 * M := by
      omega
    have hmul := Nat.mul_le_mul_left (count x + 1) hinner
    have e1 : (count x + 1) * (16 * M) = 16 * ((count x + 1) * M) := by ring
    omega
  · dsimp only [Function.comp_apply, initSt]
    have hsupB : (Finset.Iic (count x)).sup
        (fun j => (encB (natLoopPrefix step (par x) (count x) j (init x))).length) ≤ B x :=
      Finset.sup_le fun j hj => hB x j (Finset.mem_Iic.mp hj)
    have hsupQ : (Finset.range (count x)).sup
        (fun j => Ss ((par x, count x - 1 - j),
          natLoopPrefix step (par x) (count x) j (init x))) ≤ Q x :=
      Finset.sup_le fun j hj => hQ x j (Finset.mem_range.mp hj)
    omega

/-! ### Numeric-value `O(n)` corollaries for integer `r`-th roots -/

/-- `Nat.nthRoot r` runs in time and space `O(n)` bounded by the **numeric value** `n`
(not the binary input bit length `|encNat n|`, which is `O(log n)`). This is a `nat_inO`
corollary of `ComputableInPolyTime.binary_nthRoot'`. -/
theorem computableInO_nthRoot (r : ℕ) :
    ComputableInO (Nat.nthRoot r) encNat encNat (fun n => n) (fun n => n) :=
  (ComputableInPolyTime.binary_nthRoot'
    (ComputableInPolyTime.const (encOut := encUnary) r) ComputableInPolyTime.id').nat_inO

/-- `Turing.MultiTapeTM.rootCeil r` runs in time and space `O(n)` bounded by the **numeric value**
`n` (not the binary input bit length `|encNat n|`). This is a `nat_inO` corollary of
`ComputableInPolyTime.binary_nthRootCeil`. -/
theorem computableInO_rootCeil (r : ℕ) :
    ComputableInO (Turing.MultiTapeTM.rootCeil r) encNat encNat (fun n => n) (fun n => n) :=
  (ComputableInPolyTime.binary_nthRootCeil r).nat_inO

end Cslib.Computability.MultiTapeTM
