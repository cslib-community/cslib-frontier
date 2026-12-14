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
# Glitch-extended probes of a netlist, by a packed support certificate

In one clock cycle of a netlist (`Cslib.Digital.Netlist`), the **stable signals** are the inputs
and the flip-flop outputs, signals `0` to `inputs + regs - 1`: they hold their values for the
whole cycle, while a gate output may glitch, taking on the way any value computed from the stable
signals in its combinational fan-in. The *glitch-extended probe* of a signal (the robust probing
model of [FaustGrossoMerinoPaglialongaStandaert2018]) observes those stable signals: its
**support**. A flip-flop is probed with its *transition*: its output in this cycle
and its input `D`, the output in the next cycle; its probe is its own output and the support of
its input `D`.

The support is **syntactic**, the stable signals from which a path through gates leads to the
signal: the check forces the support of a gate to be exactly the union of its operands' supports
(`Cslib.Digital.Netlist.support_gate`) and that of a stable signal to be itself
(`Cslib.Digital.Netlist.support_stable`), so every stable signal in the combinational fan-in is in
it, also one that the signal's steady-state value does not depend on (in `g₀ = d ⊕ m`,
`g₁ = g₀ ⊕ m`, the support of `g₁` is `{d, m}` although `g₁ = d` once settled). This is the set a
glitch-extended probe observes; what the theorems below add is that, within a cycle, the values
of the signals are functions of their supports.

**The certificate.** The supports of all signals are given as one natural number `P`: with
`w = inputs + regs`, bits `w j` to `w j + w - 1` of `P` are the support of signal `j`, bit `k`
standing for stable signal `k` (`Cslib.Digital.Netlist.support`). The check
(`Cslib.Digital.Netlist.supportCheck`) is local: the support of a stable signal is itself, and the
support of a gate is the union (bitwise `or`) of the supports of its operands
(`Cslib.Digital.Netlist.gatesSupportCheck`). Every step is a shift, a remainder or an `or` of
natural numbers, which the kernel computes with GMP, so `decide +kernel` checks it on netlists of
thousands of gates in seconds. A search for the cones of all gates (`Cslib.Digital.Netlist.cone`)
or a list-valued pass over the gates builds quadratically many list terms instead.

**Soundness.** In one cycle, a signal's value depends only on the stable signals of its
support (`Cslib.Digital.Netlist.getD_signals_eq_of_supportCheck`); in particular a signal whose
support misses a set of stable signals, given as a bit mask `M`, does not depend on them
(`Cslib.Digital.Netlist.getD_signals_eq_of_support_and`). The theorems hold for any netlist; for
one that is not well formed (`Cslib.Digital.Netlist.WellFormed`), a forward read evaluates to
`false` while the support still counts the operand, which only enlarges the support.

## Main definitions

* `Cslib.Digital.Netlist.supportAt`, `Cslib.Digital.Netlist.support`,
  `Cslib.Digital.Netlist.ofLimbs` (the form of a generated certificate).
* `Cslib.Digital.Netlist.gatesSupportCheck`, `Cslib.Digital.Netlist.supportCheck`.

## Main results

* `Cslib.Digital.Netlist.support_stable`, `Cslib.Digital.Netlist.support_gate`: the support is the
  syntactic combinational cone.
* `Cslib.Digital.Netlist.getD_signals_eq_of_supportCheck`.
* `Cslib.Digital.Netlist.getD_signals_eq_of_support_and`.

## References

* [S. Faust, V. Grosso, S. Merino Del Pozo, C. Paglialonga, F.-X. Standaert, *Composable Masking
  Schemes in the Presence of Physical Defaults & the Robust Probing Model*
  ][FaustGrossoMerinoPaglialongaStandaert2018], TCHES 2018(3).
-/

@[expose] public section

namespace Cslib.Digital.Netlist

open Cslib.Circuits (evalCode evalCodeStep)

/-- The entry `i` of a packed certificate `P` with entries of `w` bits: bits `w i` to
`w i + w - 1` of `P`. -/
def supportAt (w P i : ℕ) : ℕ := (P >>> (w * i)) % 2 ^ w

/-- A natural number written as its 256-bit limbs, the least significant first: generated
certificates are written this way, in lines of bounded length. -/
def ofLimbs (ls : List ℕ) : ℕ := ls.foldr (fun l acc => acc <<< 256 ||| l) 0

/-- The local check of the gates `gs`, the first of which is signal `n`: the support `sup n` of
each gate is the union of the supports of its operands. -/
def gatesSupportCheck (sup : ℕ → ℕ) : ℕ → List (Op × List ℕ) → Bool
  | _, [] => true
  | n, g :: gs =>
    (sup n == g.2.foldl (fun acc a => acc ||| sup a) 0) && gatesSupportCheck sup (n + 1) gs

variable (N : Netlist)

/-- The **support** of signal `j` in the certificate `P`: bit `k` is set when stable signal `k`
(an input, or a flip-flop output) is in the combinational fan-in of signal `j`. -/
def support (P j : ℕ) : ℕ := supportAt (N.inputs + N.regs) P j

/-- **The certificate check**: the support of each stable signal is itself, and the support of
each gate is the union of the supports of its operands. -/
def supportCheck (P : ℕ) : Bool :=
  (List.range (N.inputs + N.regs)).all (fun i => N.support P i == 2 ^ i) &&
    gatesSupportCheck (N.support P) (N.inputs + N.regs) N.gates

/-- A bit of the union over the operands `args`, from the start `init`. -/
private theorem testBit_foldl_or (sup : ℕ → ℕ) (k : ℕ) :
    ∀ (args : List ℕ) (init : ℕ), (args.foldl (fun acc a => acc ||| sup a) init).testBit k =
      (init.testBit k || args.any fun a => (sup a).testBit k)
  | [], init => by simp
  | a :: args, init => by
    rw [List.foldl_cons, testBit_foldl_or sup k args, Nat.testBit_or, List.any_cons,
      Bool.or_assoc]

/-- The gates `gs`, starting at signal `E.length`, preserve agreement on supports: if two lists
of values agree at every signal whose support agrees, so do their evaluations. -/
private theorem getD_evalCode_eq (sup : ℕ → ℕ) (S S' : List Bool) :
    ∀ (gs : List (Op × List ℕ)) (E E' : List Bool), E.length = E'.length →
      gatesSupportCheck sup E.length gs = true →
      (∀ j, (∀ k, (sup j).testBit k → S.getD k false = S'.getD k false) →
        E.getD j false = E'.getD j false) →
      ∀ j, (∀ k, (sup j).testBit k → S.getD k false = S'.getD k false) →
        (evalCode interpretation false E gs).getD j false =
          (evalCode interpretation false E' gs).getD j false
  | [], _, _, _, _, hE => hE
  | (op, args) :: gs, E, E', hlen, hc, hE => by
    simp only [gatesSupportCheck, Bool.and_eq_true, beq_iff_eq] at hc
    refine getD_evalCode_eq sup S S' gs _ _ (by simp [evalCodeStep, hlen])
      (by simpa [evalCodeStep] using hc.2) fun j hj => ?_
    simp only [evalCodeStep, List.getD_append_singleton, ← hlen]
    split_ifs with h1 h2
    · exact hE j hj
    · subst h2
      congr 1
      funext a
      rcases h : args[a.val]? with _ | v
      · rfl
      · refine hE v fun k hk => hj k ?_
        rw [hc.1, testBit_foldl_or, Bool.or_eq_true_iff, List.any_eq_true]
        exact .inr ⟨v, List.mem_of_getElem? h, hk⟩
    · rfl

/-- The check of the gates gives the support of each gate. -/
private theorem gatesSupportCheck_getD {sup : ℕ → ℕ} :
    ∀ (gs : List (Op × List ℕ)) (n : ℕ), gatesSupportCheck sup n gs = true →
      ∀ j < gs.length, sup (n + j) = (gs.getD j (.not, [])).2.foldl (fun acc a => acc ||| sup a) 0
  | [], _, _, j, hj => absurd hj (by simp)
  | g :: gs, n, h, j, hj => by
    simp only [gatesSupportCheck, Bool.and_eq_true, beq_iff_eq] at h
    rcases j with _ | j
    · simpa using h.1
    · have := gatesSupportCheck_getD gs (n + 1) h.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

variable {N}

/-- **The support of a stable signal is itself** under a valid certificate. -/
theorem support_stable {P i : ℕ} (h : N.supportCheck P = true) (hi : i < N.inputs + N.regs) :
    N.support P i = 2 ^ i := by
  simp only [supportCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  exact h.1 i hi

/-- **The support of a gate is the union of its operands' supports** under a valid certificate:
the support of a signal is the set of stable signals from which a path through gates leads to
it. -/
theorem support_gate {P j : ℕ} (h : N.supportCheck P = true) (hj : j < N.gates.length) :
    N.support P (N.inputs + N.regs + j) =
      (N.gates.getD j (.not, [])).2.foldl (fun acc a => acc ||| N.support P a) 0 := by
  simp only [supportCheck, Bool.and_eq_true] at h
  exact gatesSupportCheck_getD N.gates _ h.2 j hj


/-- **One cycle**: under a valid certificate, the value of signal `j` depends only on the inputs
and flip-flop outputs in its support. -/
theorem getD_signals_eq_of_supportCheck {P : ℕ} (h : N.supportCheck P = true) {j : ℕ}
    {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, (N.support P j).testBit i → u i = u' i)
    (hx : ∀ i : Fin N.regs, (N.support P j).testBit (N.inputs + i) → x i = x' i) :
    (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  simp only [supportCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  have hagree : ∀ k, (N.support P j).testBit k →
      (List.ofFn u ++ List.ofFn x).getD k false = (List.ofFn u' ++ List.ofFn x').getD k false := by
    intro k hk
    simp only [List.getD_ofFn_append]
    split_ifs with h1 h2
    · exact hu ⟨k, h1⟩ hk
    · exact hx ⟨k - N.inputs, h2⟩ (by rwa [Nat.add_sub_cancel' (not_lt.1 h1)])
    · rfl
  refine getD_evalCode_eq (N.support P) _ _ N.gates _ _ (by simp) (by simpa using h.2)
    (fun i hi => ?_) j hagree
  by_cases hw : i < N.inputs + N.regs
  · exact hi i (by rw [h.1 i hw, Nat.testBit_two_pow_self])
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

/-- **Independence from a set of stable signals**: if the support of signal `j` misses the bit
mask `M`, its value is the same for any two inputs and states that agree outside `M`. -/
theorem getD_signals_eq_of_support_and {P M j : ℕ} (h : N.supportCheck P = true)
    (hM : N.support P j &&& M = 0) {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, M.testBit i = false → u i = u' i)
    (hx : ∀ i : Fin N.regs, M.testBit (N.inputs + i) = false → x i = x' i) :
    (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  have hdis : ∀ k, (N.support P j).testBit k → M.testBit k = false := fun k hk => by
    have := congrArg (Nat.testBit · k) hM
    simpa [Nat.testBit_and, hk] using this
  exact getD_signals_eq_of_supportCheck h (fun i hi => hu i (hdis i hi))
    fun i hi => hx i (hdis _ hi)

/-! Client: a masked `XOR` of three gates. -/

/-- The inputs `d` (signal `0`) and `m` (signal `1`), no flip-flops, and the gates
`g₀ = d ⊕ m` (signal `2`), `g₁ = g₀ ⊕ m` (signal `3`) and `g₂ = !m` (signal `4`). -/
private def maskedXor : Netlist := ⟨2, [], [(.xor, [0, 1]), (.xor, [2, 1]), (.not, [1])]⟩

/-- The certificate of the masked `XOR`, in one limb: the supports `{d}`, `{m}`, `{d, m}`,
`{d, m}` and `{m}` of signals `0` to `4`, two bits each (`0b10_11_11_10_01 = 761`). The support of
`g₁` is `{d, m}`, although `g₁ = d` once settled. -/
private example : maskedXor.supportCheck (ofLimbs [761]) = true := by decide +kernel

/-- One share: `g₂` reads only the mask `m`, so its value is the same for any two inputs with the
same mask, whatever `d` is. -/
private example {u u' : BitString 2} (x : BitString 0) (h : u 1 = u' 1) :
    (maskedXor.signals u x).getD 4 false = (maskedXor.signals u' x).getD 4 false :=
  getD_signals_eq_of_support_and (P := ofLimbs [761]) (M := 1) (by decide +kernel)
    (by decide +kernel) (fun i hi => by
      rcases i with ⟨_ | _ | n, hi'⟩
      · simp at hi
      · exact h
      · exact absurd hi' (by simp [maskedXor])) fun i => i.elim0

end Cslib.Digital.Netlist
