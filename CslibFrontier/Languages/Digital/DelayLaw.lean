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
is the number of cycles after cycle `0` for which `e` stays low, or `bound` if `e` is not high
again by cycle `bound`.

**The delay depends only on the inputs at the decision.** The generator keeps producing bits
while the selector counts, so the delay is a function of the inputs at cycle `0` alone only if
the selector ignores its inputs while `e` is low.
`Cslib.Digital.Netlist.ignoresInputs e bound r x` checks this by enumeration along the run with
the inputs `r` held: until `e` is high, `e` and the next state are the same under every input.
Then the delay of every input sequence starting with `r` is that of the constant sequence `r`
(`Cslib.Digital.Netlist.delay_eq_of_ignoresInputs`).

**The law.** For a map `seq` from `k` seed bits to input sequences, the delay law under a uniform
seed is the image of the uniform law on `k`-bit strings (`Cslib.Digital.Netlist.delayLaw`). If
the delays of the `2^k` seeds, enumerated in the order of `Cslib.BitString.enum`, are
`0, 1, ..., 2^k - 1`, then the delay is uniform on `{0, ..., 2^k - 1}`
(`Cslib.Digital.Netlist.delayLaw_eq_uniform`), and every delay has probability at most `2^{-k}`
(`Cslib.Digital.Netlist.delayLaw_apply_le`): the maximum probability of the delay, which
governs the trace count of a single-sample attack, is `2^{-k}`. The uniformity of the seed is an
assumption about the generator, which is not part of the netlist.

## Main definitions

* `Cslib.Digital.Netlist.delay`, `Cslib.Digital.Netlist.ignoresInputs`,
  `Cslib.Digital.Netlist.delayLaw`.

## Main results

* `Cslib.Digital.Netlist.delay_eq_of_ignoresInputs`.
* `Cslib.Digital.Netlist.delayLaw_eq_uniform`, `Cslib.Digital.Netlist.delayLaw_apply_le`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.Digital.Netlist

variable (N : Netlist)

/-- **The delay** of the decision at cycle `0` of the run over `us` from `x`: the number of
cycles after cycle `0` before the signal `e` is high again, or `bound` if it is not high again by
cycle `bound`. -/
def delay (us : ℕ → BitString N.inputs) (x : BitString N.regs) (e bound : ℕ) : ℕ :=
  ((List.range bound).find? fun d => N.value us x (d + 1) e).getD bound

/-- The check of `ignoresInputs` from the state `y`, for at most `n` cycles: under every input of
`us`, `e` has its value under `r`, and while it is low, so has the next state. -/
def ignoresAux (e : ℕ) (r : BitString N.inputs) (us : List (BitString N.inputs)) :
    ℕ → BitString N.regs → Bool
  | 0, _ => true
  | n + 1, y =>
    us.all (fun u => (N.signals u y).getD e false == (N.signals r y).getD e false) &&
      ((N.signals r y).getD e false ||
        us.all (fun u => List.ofFn (N.step u y) == List.ofFn (N.step r y)) &&
          ignoresAux e r us n (N.step r y))

/-- **The selector ignores its inputs while counting**: after the decision with the inputs `r`
from the state `x`, along the run with `r` held, for at most `bound` cycles and until `e` is high,
the value of `e` and the next state are the same under every input. -/
def ignoresInputs (e bound : ℕ) (r : BitString N.inputs) (x : BitString N.regs) : Bool :=
  N.ignoresAux e r (BitString.enum N.inputs) bound (N.step r x)

/-- **The delay law** under a uniform seed of `k` bits, for the input sequence `seq s` of the
seed `s`: the image of the uniform law on `k`-bit strings. -/
noncomputable def delayLaw {k : ℕ} (seq : BitString k → ℕ → BitString N.inputs)
    (x : BitString N.regs) (e bound : ℕ) : Measure ℕ :=
  (Measure.uniformOfFinset (Finset.univ : Finset (BitString k))).map
    fun s => N.delay (seq s) x e bound

variable {N}

private theorem value_succ (vs : ℕ → BitString N.inputs) (y : BitString N.regs) (d e : ℕ) :
    N.value vs y (d + 1) e = N.value (fun s => vs (s + 1)) (N.step (vs 0) y) d e := by
  rw [value, value, run_succ']

private theorem find?_value_eq {e : ℕ} {r : BitString N.inputs} (n : ℕ) :
    ∀ (y : BitString N.regs) (vs : ℕ → BitString N.inputs),
      N.ignoresAux e r (BitString.enum N.inputs) n y = true →
      (List.range n).find? (fun d => N.value vs y d e) =
        (List.range n).find? (fun d => N.value (fun _ => r) y d e) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro y vs h
    simp only [ignoresAux, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨he, hstep⟩ := h
    have h0 : N.value vs y 0 e = N.value (fun _ => r) y 0 e :=
      he (vs 0) (BitString.mem_enum _ _)
    rw [List.range_succ_eq_map, List.find?_cons, List.find?_cons, h0]
    cases hr : N.value (fun _ => r) y 0 e
    · rcases hstep with hstep | ⟨hstep, hn⟩
      · exact absurd hstep (by simpa [value, run] using hr)
      have hs : N.step (vs 0) y = N.step r y :=
        List.ofFn_injective (hstep (vs 0) (BitString.mem_enum _ _))
      simp only [List.find?_map]
      have := ih _ (fun s => vs (s + 1)) hn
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

private theorem map_uniformOfFinset_equiv {α β : Type*} [Fintype α] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] (f : α ≃ β) :
    (Measure.uniformOfFinset (Finset.univ : Finset α)).map f =
      Measure.uniformOfFinset (Finset.univ : Finset β) := by
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
    show f ⁻¹' {b} = {f.symm b} by ext; simp [Equiv.eq_symm_apply]]
  simp [Finset.card_univ, Fintype.card_congr f]

variable {k : ℕ} {seq : BitString k → ℕ → BitString N.inputs} {x : BitString N.regs}
  {e bound : ℕ}

/-- **The delay law is uniform on `{0, ..., 2^k - 1}`** when the delays of the seeds, in the
order of `Cslib.BitString.enum`, are `0, 1, ..., 2^k - 1`. -/
theorem delayLaw_eq_uniform
    (h : (BitString.enum k).map (fun s => N.delay (seq s) x e bound) = List.range (2 ^ k)) :
    N.delayLaw seq x e bound =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (2 ^ k)))).map Fin.val := by
  have hf : (fun s => N.delay (seq s) x e bound) = Fin.val ∘ BitString.equivFin k := by
    funext s
    have := congrArg (·[(BitString.equivFin k s : ℕ)]?) h
    simp only [BitString.enum_eq_ofFn, List.map_ofFn, List.getElem?_ofFn,
      List.getElem?_range (BitString.equivFin k s).isLt] at this
    simpa using this
  rw [delayLaw, hf, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_uniformOfFinset_equiv]

/-- **The maximum probability of a uniform delay** is `2^{-k}`. -/
theorem delayLaw_apply_le
    (h : (BitString.enum k).map (fun s => N.delay (seq s) x e bound) = List.range (2 ^ k))
    (d : ℕ) : N.delayLaw seq x e bound {d} ≤ (2 ^ k : ℝ≥0∞)⁻¹ := by
  classical
  rw [delayLaw_eq_uniform h, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton d), Measure.uniformOfFinset_apply, Finset.card_univ,
    Fintype.card_fin, div_eq_mul_inv]
  push_cast
  refine mul_le_of_le_one_left (by positivity) ?_
  have : (Finset.univ.filter fun i : Fin (2 ^ k) => i ∈ Fin.val ⁻¹' {d}).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj => by
      simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff] at hi hj
      exact Fin.ext (hi.2.trans hj.2.symm)
  exact_mod_cast this

end Cslib.Digital.Netlist
