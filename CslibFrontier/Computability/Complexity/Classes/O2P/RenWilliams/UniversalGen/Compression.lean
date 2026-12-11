/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WordConstant
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Circuit.Boolean.Simps
import Mathlib.Tactic.Ring

/-!
# Multiplexer Trees, Trivial Synthesis, and Korten GGM Compression Circuits

This module provides the small De Morgan circuit gadgets used to compress truth tables in the
Ren–Williams win-win tower:

## Main definitions

* `Cslib.Complexity.RenWilliams.rwBitMux`, `Cslib.Complexity.RenWilliams.rwMuxVecCircuit`:
  1-bit (`size = 4`) and `k`-bit parallel (`size = 4 * k`) 2-to-1 De Morgan multiplexers.
* `Cslib.Complexity.RenWilliams.rwMuxTreeCircuit`: depth-`p` binary lookup tree selecting entry
  `x : BitString p` from a `2 ^ p`-bit truth table.
* `Cslib.Complexity.RenWilliams.rwGGMTreeCircuit`: `t`-round GGM tree circuit iterating a
  length-doubling generator `G : Circuit signature n' (n' + n')` from a `root : BitString n'`.

## Main results

* `Cslib.Complexity.RenWilliams.size_rwMuxVecCircuit`,
  `Cslib.Complexity.RenWilliams.eval_rwMuxVecCircuit`: size and semantics of `rwMuxVecCircuit`.
* `Cslib.Complexity.RenWilliams.size_rwMuxTreeCircuit_le`,
  `Cslib.Complexity.RenWilliams.eval_rwMuxTreeCircuit`: size bound `≤ 4 * 2 ^ p - 4` and exact
  table-lookup semantics of `rwMuxTreeCircuit`.
* `Cslib.Complexity.RenWilliams.exists_circuit_trivial_of_truthTable`: every `k`-input Boolean
  function has a De Morgan circuit of size at most `4 * 2 ^ k + 2`.
* `Cslib.Complexity.RenWilliams.size_rwGGMTreeCircuit`,
  `Cslib.Complexity.RenWilliams.exists_circuit_of_ggm_layers`: GGM tree size and truth-table
  compression from `t` length-doubling layers.

## Implementation notes

The GGM leaf evaluation invariant is isolated in `eval_rwGGMTreeCircuit_of_layers` so that
`exists_circuit_of_ggm_layers` reduces directly to composing `rwMuxTreeCircuit p` with
`rwGGMTreeCircuit G (blocks t 0) t`. Bit-ordering follows `BitString.equivFin` (least-significant
bit at coordinate `0`).
-/

public section

namespace Cslib.Complexity.RenWilliams

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Bit and vector multiplexers -/

/-- Single-bit 2-to-1 De Morgan multiplexer circuit (`size = 4`). -/
@[expose] def rwBitMux : Circuit signature (1 + (1 + 1)) 1 :=
  let notSel : Circuit signature (1 + (1 + 1)) 1 :=
    (Circuit.oneGate (σ := signature) Op.not fun _ => (0 : Fin 1)).comp
      (Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (1 + 1) (0 : Fin 1))
  let loBranch : Circuit signature (1 + (1 + 1)) 1 :=
    (Circuit.oneGate (σ := signature) Op.and fun i : Fin 2 => i).comp
      (notSel.append (Circuit.wiring signature fun _ : Fin 1 =>
        Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 1))))
  let hiBranch : Circuit signature (1 + (1 + 1)) 1 :=
    (Circuit.oneGate (σ := signature) Op.and fun i : Fin 2 => i).comp
      ((Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (1 + 1) (0 : Fin 1)).append
        (Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1))))
  (Circuit.oneGate (σ := signature) Op.or fun i : Fin 2 => i).comp (loBranch.append hiBranch)

private theorem size_rwBitMux : rwBitMux.size = 4 := by
  simp [rwBitMux, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Circuit.size_oneGate]

private theorem eval_rwBitMux (sel lo hi : Bool) :
    rwBitMux.eval interpretation
      (Fin.append (fun _ : Fin 1 => sel)
        (Fin.append (fun _ : Fin 1 => lo) (fun _ : Fin 1 => hi))) 0 =
      if sel then hi else lo := by
  cases sel <;> cases lo <;> cases hi <;> decide

/-- `k`-bit parallel 2-to-1 multiplexer circuit (`size = 4 * k`). -/
@[expose] def rwMuxVecCircuit (k : ℕ) : Circuit signature (1 + (k + k)) k :=
  Circuit.pi fun j : Fin k =>
    rwBitMux.comp
      ((Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (k + k) (0 : Fin 1)).append
        ((Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd 1 (Fin.castAdd k j)).append
          (Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd 1 (Fin.natAdd k j))))

theorem size_rwMuxVecCircuit (k : ℕ) : (rwMuxVecCircuit k).size = 4 * k := by
  unfold rwMuxVecCircuit
  rw [Circuit.size_pi]
  simp [Circuit.size_comp, Circuit.size_append, size_rwBitMux, Nat.mul_comm]

theorem eval_rwMuxVecCircuit {k : ℕ} (sel : Bool) (lo hi : BitString k) :
    (rwMuxVecCircuit k).eval interpretation
      (Fin.append (fun _ : Fin 1 => sel) (Fin.append lo hi)) =
      if sel then hi else lo := by
  funext j
  unfold rwMuxVecCircuit
  rw [Circuit.eval_pi]
  dsimp only
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_wiring, Circuit.eval_wiring, Circuit.eval_wiring]
  have h1 : (Fin.append (fun _ : Fin 1 => sel) (Fin.append lo hi) ∘
      fun _ : Fin 1 => Fin.castAdd (k + k) 0) = fun _ => sel := by
    funext _
    simp [Fin.append_left]
  have h2 : (Fin.append (fun _ : Fin 1 => sel) (Fin.append lo hi) ∘
      fun _ : Fin 1 => Fin.natAdd 1 (Fin.castAdd k j)) = fun _ => lo j := by
    funext _
    simp [Fin.append_right, Fin.append_left]
  have h3 : (Fin.append (fun _ : Fin 1 => sel) (Fin.append lo hi) ∘
      fun _ : Fin 1 => Fin.natAdd 1 (Fin.natAdd k j)) = fun _ => hi j := by
    funext _
    simp only [Function.comp_apply, Fin.append_right]
  rw [h1, h2, h3, eval_rwBitMux]
  cases sel <;> rfl

/-! ### 2. Multiplexer lookup tree and trivial truth-table synthesis -/

private theorem two_mul_lt_pow_succ {p : ℕ} (j : Fin (2 ^ p)) : 2 * j.val < 2 ^ (p + 1) := by
  have hj := j.isLt
  rw [pow_succ']
  omega

private theorem two_mul_add_one_lt_pow_succ {p : ℕ} (j : Fin (2 ^ p)) :
    2 * j.val + 1 < 2 ^ (p + 1) := by
  have hj := j.isLt
  rw [pow_succ']
  omega

/-- Depth-`p` multiplexer lookup tree selecting entry `x` from a `2 ^ p`-bit table. -/
@[expose] def rwMuxTreeCircuit : (p : ℕ) → Circuit signature (p + 2 ^ p) 1
  | 0 => Circuit.wiring signature fun _ : Fin 1 => Fin.natAdd 0 (0 : Fin 1)
  | p + 1 =>
    let sel : Circuit signature ((p + 1) + 2 ^ (p + 1)) 1 :=
      Circuit.wiring signature fun _ : Fin 1 => Fin.castAdd (2 ^ (p + 1)) (0 : Fin (p + 1))
    let loIn : Circuit signature ((p + 1) + 2 ^ (p + 1)) (p + 2 ^ p) :=
      (Circuit.wiring signature fun i : Fin p => Fin.castAdd (2 ^ (p + 1)) i.succ).append
        (Circuit.wiring signature fun j : Fin (2 ^ p) =>
          Fin.natAdd (p + 1) ⟨2 * j.val, by
            have hj := j.isLt
            rw [pow_succ']
            omega⟩)
    let hiIn : Circuit signature ((p + 1) + 2 ^ (p + 1)) (p + 2 ^ p) :=
      (Circuit.wiring signature fun i : Fin p => Fin.castAdd (2 ^ (p + 1)) i.succ).append
        (Circuit.wiring signature fun j : Fin (2 ^ p) =>
          Fin.natAdd (p + 1) ⟨2 * j.val + 1, by
            have hj := j.isLt
            rw [pow_succ']
            omega⟩)
    rwBitMux.comp (sel.append (((rwMuxTreeCircuit p).comp loIn).append
      ((rwMuxTreeCircuit p).comp hiIn)))

theorem size_rwMuxTreeCircuit_le (p : ℕ) : (rwMuxTreeCircuit p).size + 4 ≤ 4 * 2 ^ p := by
  induction p with
  | zero => simp [rwMuxTreeCircuit]
  | succ p ih =>
    unfold rwMuxTreeCircuit
    simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, size_rwBitMux,
      add_zero, zero_add]
    rw [pow_succ']
    omega

theorem eval_rwMuxTreeCircuit : ∀ (p : ℕ) (x : BitString p) (tbl : BitString (2 ^ p)),
    (rwMuxTreeCircuit p).eval interpretation (Fin.append x tbl) 0 = tbl (BitString.equivFin p x)
  | 0, x, tbl => by
    unfold rwMuxTreeCircuit
    simp only [Circuit.eval_wiring]
    have h0 : BitString.equivFin 0 x = 0 :=
      Fin.ext (Nat.lt_one_iff.mp (BitString.equivFin 0 x).isLt)
    rw [h0]
    rfl
  | p + 1, x, tbl => by
    unfold rwMuxTreeCircuit
    simp only [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
    -- Simplify the selector and even/odd table-splitting wirings.
    have hsel : (Fin.append x tbl ∘ fun _ : Fin 1 => Fin.castAdd (2 ^ (p + 1)) 0) =
        fun _ : Fin 1 => x 0 := funext fun _ => Fin.append_left x tbl _
    have h1 : (Fin.append x tbl ∘ fun i : Fin p => Fin.castAdd (2 ^ (p + 1)) i.succ) =
        Fin.tail x := funext fun i => Fin.append_left x tbl i.succ
    have h2 : (Fin.append x tbl ∘ fun j : Fin (2 ^ p) =>
        Fin.natAdd (p + 1) ⟨2 * j.val, two_mul_lt_pow_succ j⟩) =
        fun j : Fin (2 ^ p) => tbl ⟨2 * j.val, two_mul_lt_pow_succ j⟩ :=
      funext fun j => Fin.append_right x tbl _
    have h3 : (Fin.append x tbl ∘ fun j : Fin (2 ^ p) =>
        Fin.natAdd (p + 1) ⟨2 * j.val + 1, two_mul_add_one_lt_pow_succ j⟩) =
        fun j : Fin (2 ^ p) => tbl ⟨2 * j.val + 1, two_mul_add_one_lt_pow_succ j⟩ :=
      funext fun j => Fin.append_right x tbl _
    rw [hsel, h1, h2, h3]
    -- Apply the inductive hypothesis on the even (`lo`) and odd (`hi`) half-tables.
    have hA : (rwMuxTreeCircuit p).eval interpretation
        (Fin.append (Fin.tail x)
          (fun j : Fin (2 ^ p) => tbl ⟨2 * j.val, two_mul_lt_pow_succ j⟩)) =
        fun _ => tbl ⟨2 * (BitString.equivFin p (Fin.tail x)).val,
          two_mul_lt_pow_succ (BitString.equivFin p (Fin.tail x))⟩ :=
      funext fun i => (Subsingleton.elim i 0).symm ▸
        eval_rwMuxTreeCircuit p (Fin.tail x) _
    have hB : (rwMuxTreeCircuit p).eval interpretation
        (Fin.append (Fin.tail x)
          (fun j : Fin (2 ^ p) => tbl ⟨2 * j.val + 1, two_mul_add_one_lt_pow_succ j⟩)) =
        fun _ => tbl ⟨2 * (BitString.equivFin p (Fin.tail x)).val + 1,
          two_mul_add_one_lt_pow_succ (BitString.equivFin p (Fin.tail x))⟩ :=
      funext fun i => (Subsingleton.elim i 0).symm ▸
        eval_rwMuxTreeCircuit p (Fin.tail x) _
    rw [hA, hB, eval_rwBitMux]
    have hval := BitString.val_equivFin_cons (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail] at hval
    cases hx0 : x 0 <;>
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine congrArg tbl (Fin.ext ?_)
        simp [hval, hx0, Nat.add_comm]

theorem exists_circuit_trivial_of_truthTable {k : ℕ} (f : BitString k → Bool) :
    ∃ C : Circuit signature k 1, C.size ≤ 4 * 2 ^ k + 2 ∧
      ∀ x, C.eval interpretation x 0 = f x := by
  let tbl : BitString (2 ^ k) := fun j => f ((BitString.equivFin k).symm j)
  let C : Circuit signature k 1 :=
    (rwMuxTreeCircuit k).comp ((Circuit.id signature k).append (wordConstCircuit k tbl))
  refine ⟨C, ?_, fun x => ?_⟩
  · simp only [C, Circuit.id, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      size_wordConstCircuit, zero_add]
    have hsz := size_rwMuxTreeCircuit_le k
    omega
  · simp only [C, Circuit.id, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
      eval_wordConstCircuit]
    change (rwMuxTreeCircuit k).eval interpretation (Fin.append x tbl) 0 = f x
    rw [eval_rwMuxTreeCircuit]
    simp [tbl]

/-! ### 3. Korten GGM compression circuit -/

section GGMTree

variable {n' : ℕ} (G : Circuit signature n' (n' + n')) (root : BitString n')

/-- GGM tree circuit evaluating `t` rounds of length-doubling generator `G` from `root`. -/
@[expose] def rwGGMTreeCircuit : (t : ℕ) → Circuit signature t n'
  | 0 => wordConstCircuit 0 root
  | t + 1 =>
    let sel : Circuit signature (t + 1) 1 := Circuit.wiring signature fun _ => (0 : Fin (t + 1))
    let tail : Circuit signature (t + 1) t := Circuit.wiring signature fun i : Fin t => i.succ
    (rwMuxVecCircuit n').comp (sel.append (G.comp ((rwGGMTreeCircuit t).comp tail)))

theorem size_rwGGMTreeCircuit :
    ∀ t : ℕ, (rwGGMTreeCircuit G root t).size = 2 + t * (G.size + 4 * n')
  | 0 => by simp [rwGGMTreeCircuit]
  | t + 1 => by
    unfold rwGGMTreeCircuit
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, Circuit.size_comp,
      Circuit.size_comp, Circuit.size_wiring, size_rwMuxVecCircuit, size_rwGGMTreeCircuit t]
    ring

end GGMTree

private theorem eval_rwGGMTreeCircuit_of_layers {p t : ℕ}
    (G : Circuit signature (2 ^ p) (2 ^ p + 2 ^ p))
    (blocks : (ℓ : ℕ) → ℕ → BitString (2 ^ p))
    (hstep : ∀ ℓ < t, ∀ k < 2 ^ (t - (ℓ + 1)),
      G.eval interpretation (blocks (ℓ + 1) k) =
        Fin.append (blocks ℓ (2 * k)) (blocks ℓ (2 * k + 1))) :
    ∀ r ≤ t, ∀ xH : BitString r,
      (rwGGMTreeCircuit G (blocks t 0) r).eval interpretation xH =
        blocks (t - r) (BitString.equivFin r xH).val := by
  intro r
  induction r with
  | zero =>
    intro _ xH
    simp only [rwGGMTreeCircuit, eval_wordConstCircuit, Nat.sub_zero]
    exact congrArg (blocks t) (Nat.lt_one_iff.mp (BitString.equivFin 0 xH).isLt).symm
  | succ r ih =>
    intro hr xH
    unfold rwGGMTreeCircuit
    rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_comp,
      Circuit.eval_wiring, Circuit.eval_wiring]
    change (rwMuxVecCircuit (2 ^ p)).eval interpretation
      (Fin.append (fun _ => xH 0) (G.eval interpretation
        ((rwGGMTreeCircuit G (blocks t 0) r).eval interpretation (Fin.tail xH)))) = _
    have htr : t - r = (t - (r + 1)) + 1 := by omega
    have hbound : (BitString.equivFin r (Fin.tail xH)).val < 2 ^ (t - (t - (r + 1) + 1)) := by
      have hsub : t - (t - (r + 1) + 1) = r := by omega
      rw [hsub]
      exact (BitString.equivFin r (Fin.tail xH)).isLt
    rw [ih (by omega) (Fin.tail xH), htr, hstep (t - (r + 1)) (by omega) _ hbound,
      eval_rwMuxVecCircuit]
    have hval := BitString.val_equivFin_cons (xH 0) (Fin.tail xH)
    rw [Fin.cons_self_tail] at hval
    cases hx0 : xH 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hval, hx0]
      simp
    | true =>
      simp only [↓reduceIte]
      rw [hval, hx0]
      simp [Nat.add_comm]

theorem exists_circuit_of_ggm_layers {p t : ℕ}
    (G : Circuit signature (2 ^ p) (2 ^ p + 2 ^ p))
    (blocks : (ℓ : ℕ) → ℕ → BitString (2 ^ p))
    (hstep : ∀ ℓ < t, ∀ k < 2 ^ (t - (ℓ + 1)),
      G.eval interpretation (blocks (ℓ + 1) k) =
        Fin.append (blocks ℓ (2 * k)) (blocks ℓ (2 * k + 1))) :
    ∃ C : Circuit signature (p + t) 1,
      C.size ≤ 2 + t * (G.size + 4 * 2 ^ p) + 4 * 2 ^ p ∧
      ∀ (xLow : BitString p) (xHigh : BitString t),
        C.eval interpretation (Fin.append xLow xHigh) 0 =
          blocks 0 (BitString.equivFin t xHigh).val (BitString.equivFin p xLow) := by
  let lowW : Circuit signature (p + t) p := Circuit.wiring signature (Fin.castAdd t)
  let highW : Circuit signature (p + t) t := Circuit.wiring signature (Fin.natAdd p)
  let C : Circuit signature (p + t) 1 :=
    (rwMuxTreeCircuit p).comp (lowW.append ((rwGGMTreeCircuit G (blocks t 0) t).comp highW))
  refine ⟨C, ?_, fun xLow xHigh => ?_⟩
  · simp only [C, lowW, highW, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
      size_rwGGMTreeCircuit, zero_add]
    have hsz := size_rwMuxTreeCircuit_le p
    omega
  · simp only [C, lowW, highW, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring]
    have hlow : Fin.append xLow xHigh ∘ Fin.castAdd t = xLow :=
      funext (Fin.append_left xLow xHigh)
    have hhigh : Fin.append xLow xHigh ∘ Fin.natAdd p = xHigh :=
      funext (Fin.append_right xLow xHigh)
    rw [hlow, hhigh, eval_rwMuxTreeCircuit,
      eval_rwGGMTreeCircuit_of_layers G blocks hstep t le_rfl xHigh, Nat.sub_self]

end Cslib.Complexity.RenWilliams
