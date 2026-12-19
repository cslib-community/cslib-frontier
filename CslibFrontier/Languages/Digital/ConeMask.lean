/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Signals whose combinational cone lies in a set of stable signals

For a set `C` of stable signals (inputs and flip-flop outputs) of a netlist, given as a bit mask,
`Cslib.Digital.Netlist.coneMask N C` is the bit mask of the signals whose combinational fan-in
(through gates, back to stable signals) lies in `C`: a stable signal is in it when it is in `C`, a
gate when all its operands are. One pass over the gates in order computes it, with one bit per
signal, so `decide +kernel` evaluates it on netlists of tens of thousands of gates. The closed
sets of `Cslib.Digital.Netlist.isClosed` are lists of signals, and a support certificate
(`Cslib.Digital.Netlist.supportCheck`) needs one bit per pair of signals. The pass can be cut
into pieces (`Cslib.Digital.Netlist.maskConeEval_append`), to check a long netlist in several
kernel reductions.

`Cslib.Digital.Netlist.reachMask N K` is the dual pass: the signals whose fan-in meets `K`.

**Soundness** (`Cslib.Digital.Netlist.getD_signals_eq_of_coneMask`): in one cycle, a signal of
`coneMask N C` has the same value for any two inputs and states that agree on `C`, so anything
that reads it in that cycle sees a function of the values of `C`. For a flip-flop in `C` whose
input `D` is in `coneMask N C`, its next value is a function of the values of `C`
(`Cslib.Digital.Netlist.step_eq_of_coneMask`).

## Main definitions

* `Cslib.Digital.Netlist.maskConeEval`, `Cslib.Digital.Netlist.maskReachEval`.
* `Cslib.Digital.Netlist.coneMask`, `Cslib.Digital.Netlist.reachMask`.

## Main results

* `Cslib.Digital.Netlist.getD_signals_eq_of_coneMask`, `Cslib.Digital.Netlist.step_eq_of_coneMask`.
* `Cslib.Digital.Netlist.maskConeEval_append`, `Cslib.Digital.Netlist.maskReachEval_append`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

open Cslib.Circuits (evalCode evalCodeStep)

/-- **The cone pass** over the gates `gs`, the first being signal `n`: a gate is added to the
mask `E` when all its operands are in it. Defined with the recursor of lists, for kernel
reduction; the tests on `n` and on the operands force them, so that the kernel evaluates as it
goes (as `Cslib.Digital.Netlist.evalLanes` with one lane). -/
def maskConeEval (gs : List (Op × List ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ E => E)
    (fun g _ ih n E =>
      cond (Nat.blt n 0) E
        (cond (g.2.all fun a => E.testBit a) (ih (n + 1) (E ||| 2 ^ n)) (ih (n + 1) E))) gs

/-- **The reach pass**: a gate is added when one of its operands is in the mask. -/
def maskReachEval (gs : List (Op × List ℕ)) : ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ E => E)
    (fun g _ ih n E =>
      cond (Nat.blt n 0) E
        (cond (g.2.any fun a => E.testBit a) (ih (n + 1) (E ||| 2 ^ n)) (ih (n + 1) E))) gs

theorem maskConeEval_cons (g : Op × List ℕ) (gs : List (Op × List ℕ)) (n E : ℕ) :
    maskConeEval (g :: gs) n E =
      maskConeEval gs (n + 1) (cond (g.2.all fun a => E.testBit a) (E ||| 2 ^ n) E) := by
  change cond (Nat.blt n 0) E _ = _
  rw [show Nat.blt n 0 = false from rfl, Bool.cond_false]
  cases g.2.all fun a => E.testBit a <;> rfl

theorem maskReachEval_cons (g : Op × List ℕ) (gs : List (Op × List ℕ)) (n E : ℕ) :
    maskReachEval (g :: gs) n E =
      maskReachEval gs (n + 1) (cond (g.2.any fun a => E.testBit a) (E ||| 2 ^ n) E) := by
  change cond (Nat.blt n 0) E _ = _
  rw [show Nat.blt n 0 = false from rfl, Bool.cond_false]
  cases g.2.any fun a => E.testBit a <;> rfl

/-- The cone pass in pieces (for checkpoints). -/
theorem maskConeEval_append : ∀ (a b : List (Op × List ℕ)) (n E : ℕ),
    maskConeEval (a ++ b) n E = maskConeEval b (n + a.length) (maskConeEval a n E)
  | [], _, _, _ => rfl
  | g :: a, b, n, E => by
    rw [List.cons_append, maskConeEval_cons, maskConeEval_cons, maskConeEval_append a b,
      List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

/-- The reach pass in pieces (for checkpoints). -/
theorem maskReachEval_append : ∀ (a b : List (Op × List ℕ)) (n E : ℕ),
    maskReachEval (a ++ b) n E = maskReachEval b (n + a.length) (maskReachEval a n E)
  | [], _, _, _ => rfl
  | g :: a, b, n, E => by
    rw [List.cons_append, maskReachEval_cons, maskReachEval_cons, maskReachEval_append a b,
      List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

variable (N : Netlist)

/-- **The signals whose combinational cone lies in the stable signals `C`** (a bit mask). -/
def coneMask (C : ℕ) : ℕ := maskConeEval N.gates (N.inputs + N.regs) (C % 2 ^ (N.inputs + N.regs))

/-- **The signals whose combinational cone meets the stable signals `K`** (a bit mask). -/
def reachMask (K : ℕ) : ℕ := maskReachEval N.gates (N.inputs + N.regs) (K % 2 ^ (N.inputs + N.regs))

/-- The cone pass keeps agreement: if two value lists agree on the mask and the mask has no bit
at or beyond the list length, they still agree on the mask after the gates. -/
private theorem getD_evalCode_coneEval :
    ∀ (gs : List (Op × List ℕ)) (E E' : List Bool) (m : ℕ), E.length = E'.length →
      (∀ j, m.testBit j = true → j < E.length) →
      (∀ j, m.testBit j = true → E.getD j false = E'.getD j false) →
      ∀ j, (maskConeEval gs E.length m).testBit j = true →
        (evalCode interpretation false E gs).getD j false =
          (evalCode interpretation false E' gs).getD j false
  | [], _, _, _, _, _, hE, j, hj => hE j hj
  | (op, args) :: gs, E, E', m, hlen, hlt, hE, j, hj => by
    let v := interpretation op fun a => args[a.val]?.elim false (E.getD · false)
    let v' := interpretation op fun a => args[a.val]?.elim false (E'.getD · false)
    let m' := cond (args.all fun a => m.testBit a) (m ||| 2 ^ E.length) m
    have hstep :
        maskConeEval ((op, args) :: gs) E.length m = maskConeEval gs (E ++ [v]).length m' := by
      rw [maskConeEval_cons]; simp [m']
    rw [hstep] at hj
    have hE1 : evalCode interpretation false E ((op, args) :: gs) =
        evalCode interpretation false (E ++ [v]) gs := rfl
    have hE1' : evalCode interpretation false E' ((op, args) :: gs) =
        evalCode interpretation false (E' ++ [v']) gs := rfl
    rw [hE1, hE1']
    refine getD_evalCode_coneEval gs _ _ m' (by simp [hlen]) (fun i hi => ?_) (fun i hi => ?_) j hj
    · simp only [m'] at hi
      cases hall : args.all (fun a => m.testBit a) <;>
        simp only [hall, Bool.cond_true, Bool.cond_false] at hi
      · have := hlt i hi; simp; omega
      · rw [Nat.testBit_or, Nat.testBit_two_pow] at hi
        rcases Bool.or_eq_true_iff.1 hi with h | h
        · have := hlt i h; simp; omega
        · simp at h; simp; omega
    · simp only [m'] at hi
      by_cases hall : args.all (fun a => m.testBit a) = true
      · simp only [hall, Bool.cond_true, Nat.testBit_or, Nat.testBit_two_pow] at hi
        rcases Bool.or_eq_true_iff.1 hi with h | h
        · have := hlt i h
          rw [List.getD_append _ _ _ _ this, List.getD_append _ _ _ _ (hlen ▸ this)]
          exact hE i h
        · simp only [decide_eq_true_eq] at h
          subst h
          rw [List.getD_append_right _ _ _ _ le_rfl, hlen, List.getD_append_right _ _ _ _ le_rfl]
          simp only [Nat.sub_self, List.getD_cons_zero, v, v']
          congr 1
          funext a
          rcases ha : args[a.val]? with _ | w
          · rfl
          · exact hE w (List.all_eq_true.1 hall w (List.mem_of_getElem? ha))
      · simp only [Bool.not_eq_true] at hall
        simp only [hall, Bool.cond_false] at hi
        have := hlt i hi
        rw [List.getD_append _ _ _ _ this, List.getD_append _ _ _ _ (hlen ▸ this)]
        exact hE i hi

variable {N}

/-- **Soundness of the cone mask**: a signal of `coneMask N C` has the same value in two cycles
whose inputs and states agree on `C`. -/
theorem getD_signals_eq_of_coneMask {C j : ℕ} (hj : (N.coneMask C).testBit j = true)
    {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, C.testBit i = true → u i = u' i)
    (hx : ∀ i : Fin N.regs, C.testBit (N.inputs + i) = true → x i = x' i) :
    (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  refine getD_evalCode_coneEval N.gates _ _ _ (by simp) (fun i hi => ?_) (fun i hi => ?_) j
    (by simpa [coneMask] using hj)
  · rw [Nat.testBit_mod_two_pow] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa using hi.1
  · rw [Nat.testBit_mod_two_pow] at hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    simp only [List.getD_ofFn_append]
    split_ifs with h1 h2
    · exact hu ⟨i, h1⟩ hi.2
    · exact hx ⟨i - N.inputs, h2⟩ (by rw [Nat.add_sub_cancel' (not_lt.1 h1)]; exact hi.2)
    · omega

/-- **A flip-flop transition in the cone**: if flip-flop `r` is in `C` and its input `D` is in
`coneMask N C`, its output and next value are the same in two cycles that agree on `C`. -/
theorem step_eq_of_coneMask {C : ℕ} {r : Fin N.regs} (hr : C.testBit (N.inputs + r) = true)
    (hD : (N.coneMask C).testBit (N.next.getD r 0) = true)
    {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, C.testBit i = true → u i = u' i)
    (hx : ∀ i : Fin N.regs, C.testBit (N.inputs + i) = true → x i = x' i) :
    x r = x' r ∧ N.step u x r = N.step u' x' r :=
  ⟨hx r hr, getD_signals_eq_of_coneMask hD hu hx⟩

/-! ### A client -/

/-- Two inputs, one flip-flop, `s₃ = s₀ ∧ s₁` and `s₄ = s₃ ⊕ s₂`; the flip-flop stores `s₄`. -/
private def demo : Netlist := ⟨2, [4], [(.and, [0, 1]), (.xor, [3, 2])]⟩

/-- The cone of the two inputs: they and the `AND` gate. -/
private example : demo.coneMask 0b011 = 0b01011 := by decide +kernel

/-- What the flip-flop output reaches: itself and the `XOR` gate. -/
private example : demo.reachMask 0b100 = 0b10100 := by decide +kernel

/-- The `AND` gate does not depend on the state. -/
private example (u : BitString 2) (x x' : BitString 1) :
    (demo.signals u x).getD 3 false = (demo.signals u x').getD 3 false :=
  getD_signals_eq_of_coneMask (C := 0b011) (by decide +kernel) (fun _ _ => rfl)
    (fun i h => by
      obtain ⟨k, hk⟩ := i
      obtain rfl : k = 0 := by change k < 1 at hk; omega
      exact absurd h (by change ¬ Nat.testBit 3 (2 + 0) = true; decide))

end Cslib.Digital.Netlist
