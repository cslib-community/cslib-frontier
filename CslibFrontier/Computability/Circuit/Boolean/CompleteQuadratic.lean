/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate


public import CslibFrontier.Computability.Circuit.Boolean.NonconstantCost
public import CslibFrontier.Computability.Circuit.Boolean.Parity
public import CslibFrontier.Foundations.BooleanAnalysis.StandardExpansions

/-!
# Linear-size De Morgan circuits for AND, parity and the complete quadratic function

[O'Donnell, Exercise 4.13][ODonnell2014] counts inputs as nodes and does not allow constant
gates. We track all three functions together. A new true bit creates one new pair for each
previous true bit, so the old parity controls the change to the quadratic bit.

## Main results

* `Cslib.Circuits.Boolean.exists_computes_and_parity_completeQuadratic`: each function has a
  single-output circuit on at most `11 n` nodes, including the inputs.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Finset

variable {n g : ℕ}

private def pairsBit (s : Finset (Fin n)) (x : BitString n) : Bool :=
  decide (Odd (Nat.choose #{i ∈ s | x i = true} 2))

private theorem pairsBit_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (x : BitString n) :
    pairsBit (insert i s) x = (pairsBit s x ^^ (parityOn s x && x i)) := by
  have h : i ∉ s.filter (fun j => x j = true) := by simp [hi]
  unfold pairsBit parityOn
  rw [filter_insert]
  cases hx : x i with
  | false => simp
  | true =>
    simp only [ite_true, card_insert_of_notMem h, Bool.and_true]
    generalize #{j ∈ s | x j = true} = k
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    simp only [Nat.odd_iff]
    by_cases hk : k % 2 = 1
    · rw [decide_eq_true hk, Bool.xor_true, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    · rw [decide_eq_false hk, Bool.xor_false, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      omega

private theorem trace_and (p : Program signature n g) (u v : Wire n g) (x : BitString n) :
    (p.gate ⟨.and, ![u, v]⟩).trace interpretation x (.gate (Fin.last g)) =
      (p.trace interpretation x u && p.trace interpretation x v) := by
  rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
  rfl

private def liftFour (u : Wire n g) : Wire n (g + 4) :=
  u.castSucc.castSucc.castSucc.castSucc

private theorem trace_liftFour (p : Program signature n g) (u v w : Wire n g)
    (x : BitString n) :
    (p.appendXor u v).trace interpretation x (liftFour w) = p.trace interpretation x w := by
  simp only [Program.appendXor, liftFour, Program.trace_gate_castSucc]

private theorem exists_program (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∃ (g : ℕ) (p : Program signature n g) (a b c : Wire n g),
      g ≤ 10 * #s ∧ p.cost nonconstantCost = g ∧ ∀ x : BitString n,
        p.trace interpretation x a = decide (∀ i ∈ s, x i = true) ∧
        p.trace interpretation x b = parityOn s x ∧
        p.trace interpretation x c = pairsBit s x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    let p : Program signature n 1 := Program.empty.gate ⟨.not, ![.input i]⟩
    refine ⟨2, p.gate ⟨.and, ![.input i, .gate 0]⟩, .input i, .input i, .gate (Fin.last 1),
      by simp, rfl, fun x => ?_⟩
    have hn : p.trace interpretation x (.gate 0) = !x i := by
      change p.trace interpretation x (.gate (Fin.last 0)) = _
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      rfl
    rw [trace_and, hn]
    cases hx : x i <;> simp [pairsBit, filter_singleton, hx]
  | cons i s hi _ ih =>
    obtain ⟨g, p, a, b, c, hg, hp, ht⟩ := ih
    let q := p.gate ⟨.and, ![a, .input i]⟩
    let r := q.gate ⟨.and, ![b.castSucc, .input i]⟩
    let t := r.appendXor b.castSucc.castSucc (.input i)
    refine ⟨g + 10, t.appendXor (liftFour c.castSucc.castSucc)
      (liftFour (.gate (Fin.last (g + 1)))), liftFour (liftFour (Wire.gate (Fin.last g)).castSucc),
      liftFour (.gate (Fin.last (g + 5))), .gate (Fin.last (g + 9)),
      by rw [card_cons]; omega, ?_, fun x => ?_⟩
    · simp [t, r, q, Program.appendXor, hp]
    obtain ⟨ha, hb, hc⟩ := ht x
    rw [cons_eq_insert, parityOn_insert hi, pairsBit_insert hi]
    simp only [trace_liftFour, Program.trace_appendXor, t, r, q, Program.trace_gate_castSucc,
      trace_and, Program.trace_input, ha, hb, hc]
    simp [Bool.xor_comm, Bool.and_comm]

/-- **O'Donnell, Exercise 4.13**. AND, parity and the complete quadratic function each have
a De Morgan circuit of at most `11 n` nodes on `n > 0` inputs. The equality of nonconstant
cost and gate count rules out constant gates. -/
theorem exists_computes_and_parity_completeQuadratic (hn : 0 < n) (f : BooleanFunction n)
    (hf : f = (fun x => decide (∀ i, x i = true)) ∨ f = parity n ∨
      f = BitString.completeQuadratic n) :
    ∃ C : Circuit signature n 1, C.Computes interpretation (single f) ∧
      C.program.cost nonconstantCost = C.size ∧ n + C.size ≤ 11 * n := by
  obtain ⟨g, p, a, b, c, hg, hp, ht⟩ := exists_program (univ : Finset (Fin n))
    ⟨⟨0, hn⟩, mem_univ _⟩
  rw [card_univ, Fintype.card_fin] at hg
  have h : ∃ w, ∀ x, p.trace interpretation x w = f x := by
    rcases hf with rfl | rfl | rfl
    · exact ⟨a, fun x => by simpa using (ht x).1⟩
    · exact ⟨b, fun x => (ht x).2.1⟩
    · exact ⟨c, fun x => by
        simpa only [pairsBit, Nat.choose_two_right, BitString.completeQuadratic_apply]
          using (ht x).2.2⟩
  obtain ⟨w, hw⟩ := h
  exact ⟨⟨p, fun _ => w⟩, fun x => funext fun _ => hw x, hp, show n + g ≤ 11 * n by omega⟩

end Cslib.Circuits.Boolean
