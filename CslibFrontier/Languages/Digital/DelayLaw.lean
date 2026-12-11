/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Cone
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import Mathlib.Probability.Distributions.Uniform

/-!
# The delay law of a slot selector

A random-delay block makes a *decision* at a cycle where its enable signal `e` is high: it reads
`k` bits of a random generator and then holds `e` low for a number of dummy cycles that depends
on them. Taking the decision at cycle `0` of a run, the *delay* (`Cslib.Digital.Netlist.delay`)
is `some d` when `e` is low for the `d` cycles after cycle `0` and high at cycle `d + 1`
(`Cslib.Digital.Netlist.delay_eq_some_iff`), and `none` if `e` is not high again by cycle
`bound`: a timeout is never a delay.

**The delay depends only on the inputs at the decision.** The generator keeps producing bits
while the selector counts, so the delay is a function of the inputs at cycle `0` alone only if
the selector ignores its inputs while `e` is low.
`Cslib.Digital.Netlist.ignoresInputs e bound r x` checks this by enumeration along the run with
the inputs `r` held: until `e` is high, `e` and the next state are the same under every input.
Then the delay of every input sequence starting with `r` is that of the constant sequence `r`
(`Cslib.Digital.Netlist.delay_eq_of_ignoresInputs`). The check runs on lists of bits
(`Cslib.Digital.Netlist.signalsList`, `Cslib.Digital.Netlist.nextList`) and evaluates the gates
once per cycle under `r` and once per cycle and input: `bound * (2^inputs + 1)` evaluations.

**The law.** For a map `seq` from `k` seed bits to input sequences, the delay law under a uniform
seed is the image of the uniform law on `k`-bit strings (`Cslib.Digital.Netlist.delayLaw`), a law
on `ℕ∞` that puts a timeout at its top. If the delays of the `2^k` seeds, enumerated in the order of
`Cslib.BitString.enum`, are `some 0, some 1, ..., some (2^k - 1)`, then the delay is uniform on
`{0, ..., 2^k - 1}` (`Cslib.Digital.Netlist.delayLaw_eq_uniform`), and every delay has
probability at most `2^{-k}` (`Cslib.Digital.Netlist.delayLaw_apply_le`): the maximum probability
of the delay, which governs the trace count of a single-sample attack, is `2^{-k}`. The uniformity
of the seed is an assumption about the generator, which is not part of the netlist.

## Main definitions

* `Cslib.Digital.Netlist.delay`, `Cslib.Digital.Netlist.ignoresInputs`,
  `Cslib.Digital.Netlist.delayLaw`.

## Main results

* `Cslib.Digital.Netlist.delay_eq_some_iff`, `Cslib.Digital.Netlist.delay_eq_none_iff`.
* `Cslib.Digital.Netlist.delay_eq_of_ignoresInputs`.
* `Cslib.Digital.Netlist.delayLaw_eq_uniform`, `Cslib.Digital.Netlist.delayLaw_apply_le`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Digital.Netlist

open Cslib.Circuits (evalCode)

variable (N : Netlist)

/-- **The delay** of the decision at cycle `0` of the run over `us` from `x`: `some d` if the
signal `e` is high again first at cycle `d + 1 ≤ bound`, and `none` if it is not high again by
cycle `bound`. -/
def delay (us : ℕ → BitString N.inputs) (x : BitString N.regs) (e bound : ℕ) : Option ℕ :=
  (List.range bound).find? fun d => N.value us x (d + 1) e

/-- The values of all signals in one cycle, from the inputs `u` and the state `y` as lists of
bits (`Cslib.Digital.Netlist.signals` on lists). -/
def signalsList (u y : List Bool) : List Bool :=
  evalCode interpretation false (u ++ y) N.gates

/-- The next state, from the values `s` of all signals in a cycle, as a list of bits. -/
def nextList (s : List Bool) : List Bool := N.next.map (s.getD · false)

/-- The check of `ignoresInputs` from the state `y`, for at most `n` cycles: under every input of
`us`, `e` has its value under `r`, and while it is low, so has the next state. The signals under
`r` are evaluated once per cycle and those under each input once. -/
def ignoresAux (e : ℕ) (r : List Bool) (us : List (List Bool)) : ℕ → List Bool → Bool
  | 0, _ => true
  | n + 1, y =>
    let sr := N.signalsList r y
    us.all (fun u =>
        let su := N.signalsList u y
        su.getD e false == sr.getD e false &&
          (sr.getD e false || N.nextList su == N.nextList sr)) &&
      (sr.getD e false || ignoresAux e r us n (N.nextList sr))

/-- **The selector ignores its inputs while counting**: after the decision with the inputs `r`
from the state `x`, along the run with `r` held, for at most `bound` cycles and until `e` is high,
the value of `e` and the next state are the same under every input. -/
def ignoresInputs (e bound : ℕ) (r : BitString N.inputs) (x : BitString N.regs) : Bool :=
  N.ignoresAux e (List.ofFn r) (BitString.enumList N.inputs) bound
    (List.ofFn (N.step r x))

/-- **The delay law** under a uniform seed of `k` bits, for the input sequence `seq s` of the
seed `s`: the image of the uniform law on `k`-bit strings, with a timeout at the top of `ℕ∞`. -/
noncomputable def delayLaw {k : ℕ} (seq : BitString k → ℕ → BitString N.inputs)
    (x : BitString N.regs) (e bound : ℕ) : Measure ℕ∞ :=
  (Measure.uniformOfFinset (Finset.univ : Finset (BitString k))).map
    fun s => (N.delay (seq s) x e bound).elim ⊤ (↑)

variable {N}

/-- **The delay is `d`** exactly when `e` is high at cycle `d + 1 ≤ bound` and low at the cycles
from `1` to `d`. -/
theorem delay_eq_some_iff {us : ℕ → BitString N.inputs} {x : BitString N.regs} {e bound d : ℕ} :
    N.delay us x e bound = some d ↔ d < bound ∧ N.value us x (d + 1) e = true ∧
      ∀ i < d, N.value us x (i + 1) e = false := by
  simp only [delay, List.find?_range_eq_some, List.mem_range, Bool.not_eq_true']
  tauto

/-- **A timeout**: the delay is `none` exactly when `e` is low at the cycles from `1` to
`bound`. -/
theorem delay_eq_none_iff {us : ℕ → BitString N.inputs} {x : BitString N.regs} {e bound : ℕ} :
    N.delay us x e bound = none ↔ ∀ i < bound, N.value us x (i + 1) e = false := by
  simp [delay]

private theorem signals_eq_signalsList (u : BitString N.inputs) (y : BitString N.regs) :
    N.signals u y = N.signalsList (List.ofFn u) (List.ofFn y) := rfl

private theorem ofFn_step (u : BitString N.inputs) (y : BitString N.regs) :
    List.ofFn (N.step u y) = N.nextList (N.signals u y) :=
  List.ext_getElem (by simp [nextList]) fun i h _ => by
    have hi : i < N.next.length := by simpa using h
    simp [step, nextList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem value_succ (vs : ℕ → BitString N.inputs) (y : BitString N.regs) (d e : ℕ) :
    N.value vs y (d + 1) e = N.value (fun s => vs (s + 1)) (N.step (vs 0) y) d e := by
  rw [value, value, run_succ']

private theorem find?_value_eq {e : ℕ} {r : BitString N.inputs} (n : ℕ) :
    ∀ (y : BitString N.regs) (vs : ℕ → BitString N.inputs),
      N.ignoresAux e (List.ofFn r) (BitString.enumList N.inputs) n (List.ofFn y) = true →
      (List.range n).find? (fun d => N.value vs y d e) =
        (List.range n).find? (fun d => N.value (fun _ => r) y d e) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro y vs h
    simp only [ignoresAux, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq,
      ← signals_eq_signalsList] at h
    obtain ⟨hu, hstep⟩ := h
    obtain ⟨he, hs⟩ := hu (List.ofFn (vs 0)) (by simp)
    rw [← signals_eq_signalsList] at he hs
    have h0 : N.value vs y 0 e = N.value (fun _ => r) y 0 e := he
    rw [List.range_succ_eq_map, List.find?_cons, List.find?_cons, h0]
    cases hr : N.value (fun _ => r) y 0 e
    · have hr' : (N.signals r y).getD e false = false := hr
      simp only [hr', Bool.false_eq_true, false_or] at hstep hs
      have hs : N.step (vs 0) y = N.step r y :=
        List.ofFn_injective (by rw [ofFn_step, ofFn_step, hs])
      simp only [List.find?_map]
      have := ih _ (fun s => vs (s + 1)) (by rwa [ofFn_step])
      simp only [Function.comp_def, value_succ, hs]
      rw [this]
    · rfl

/-- **The delay depends only on the inputs at the decision**, if the selector ignores its inputs
while counting. -/
theorem delay_eq_of_ignoresInputs {e bound : ℕ} {r : BitString N.inputs} {x : BitString N.regs}
    (h : N.ignoresInputs e bound r x = true) {us : ℕ → BitString N.inputs} (hus : us 0 = r) :
    N.delay us x e bound = N.delay (fun _ => r) x e bound := by
  simp only [delay, value_succ, hus]
  rw [find?_value_eq bound _ _ h]

/-- The image of a uniform law under an embedding is the uniform law on the image. -/
private theorem map_uniformOfFinset {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (s : Finset α) (f : α ↪ β) :
    (Measure.uniformOfFinset s).map f = Measure.uniformOfFinset (s.map f) := by
  classical
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply, Finset.card_map,
    Finset.filter_map, Finset.card_map]
  rfl

variable {k : ℕ} {seq : BitString k → ℕ → BitString N.inputs} {x : BitString N.regs}
  {e bound : ℕ}

/-- **The delay law is uniform on `{0, ..., 2^k - 1}`** when the delays of the seeds, in the
order of `Cslib.BitString.enum`, are `some 0, ..., some (2^k - 1)`. -/
theorem delayLaw_eq_uniform
    (h : (BitString.enum k).map (fun s => N.delay (seq s) x e bound) =
      (List.range (2 ^ k)).map some) :
    N.delayLaw seq x e bound =
      Measure.uniformOfFinset ((Finset.range (2 ^ k)).map Nat.castEmbedding) := by
  let f : BitString k ↪ ℕ∞ :=
    (BitString.equivFin k).toEmbedding.trans (Fin.valEmbedding.trans Nat.castEmbedding)
  have hf : (fun s => (N.delay (seq s) x e bound).elim ⊤ (↑)) = f := by
    funext s
    have := congrArg (·[(BitString.equivFin k s : ℕ)]?) h
    simp only [BitString.enum_eq_ofFn, List.map_ofFn, List.getElem?_ofFn, List.getElem?_map,
      List.getElem?_range (BitString.equivFin k s).isLt] at this
    simp [f, show N.delay (seq s) x e bound = some (BitString.equivFin k s) by simpa using this]
  rw [delayLaw, hf, map_uniformOfFinset]
  congr 1
  ext n
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (BitString.equivFin k s).isLt, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨(BitString.equivFin k).symm ⟨m, hm⟩, by simp [f]⟩

/-- **The maximum probability of a uniform delay** is `2^{-k}`. -/
theorem delayLaw_apply_le
    (h : (BitString.enum k).map (fun s => N.delay (seq s) x e bound) =
      (List.range (2 ^ k)).map some)
    (d : ℕ∞) : N.delayLaw seq x e bound {d} ≤ (2 ^ k : ℝ≥0∞)⁻¹ := by
  classical
  rw [delayLaw_eq_uniform h, Measure.uniformOfFinset_apply_singleton, Finset.card_map,
    Finset.card_range]
  split_ifs <;> simp

end Cslib.Digital.Netlist
