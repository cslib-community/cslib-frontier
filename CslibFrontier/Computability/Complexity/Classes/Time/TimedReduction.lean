/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.Basic
public import CslibFrontier.Computability.Probabilistic.Time
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic

/-!
# Timed reductions for fair-coin and nondeterministic machines

A problem `B` decidable within time `O(t' m)` on instances of length `m` pulls back along a
function `g` computable within time `O(T a)` to a problem decidable within time
`O(T a + t' |encB (g a)|)`: compute `g a`, then decide whether it is in `B`. For deterministic time
this is `Cslib.Complexity.preimage_mem_DTIME`. This module proves it for nondeterministic time.

The two phases are composed for fair-coin machines
(`Cslib.Probability.ComputesInTimeOn.preprocess`): the composed machine halts on every run within
the new bound, and its output on `enc a` has the same distribution as the output of the given
machine on `encB (g a)`. `Turing.MultiTapePTM.exists_computesInTimeOn_preimage` states this for
time bounds up to constant factors and summands. A nondeterministic machine is read as a fair-coin
machine through its choice table (`Turing.MultiTapeNTM.choiceTable`), whose coins select the
permitted actions; it accepts exactly when the output `[true]` has positive probability.

The time bounds need not be computable: no clock is written on a tape.

## Main results

* `Turing.MultiTapePTM.exists_computesInTimeOn_preimage`: run a fair-coin machine on a computed
  input.
* `Cslib.Complexity.preimage_mem_NTIME`: `NTIME` under timed reductions.
* `Cslib.Complexity.setOf_and_mem_NTIME`: the same with a deterministic test, which charges the
  nondeterministic phase only to the instances that pass.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Probability

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {t' t : ℕ → ℕ} {g : α → β}
  {T S : α → ℕ} {C : ℕ}

/-- **Running a fair-coin machine on a computed input.** Suppose that `g` is computable within time
`O(T a)`, that the fair-coin machine `m` halts on every run on `encB b` within
`c₁ * t' |encB b| + c₂` steps, and that `T a + t' |encB (g a)|` is within `O(t |enc a|)`. Then some
fair-coin machine halts on every run on `enc a` within `O(t |enc a|)` steps, with the output
distribution of `m` on `encB (g a)`. This is `Cslib.Probability.ComputesInTimeOn.preprocess` for
time bounds up to constants. -/
theorem _root_.Turing.MultiTapePTM.exists_computesInTimeOn_preimage {c₁ c₂ k : ℕ} {State : Type}
    [Finite State] (m : MultiTapePTM k Bool State)
    (hm : ∀ b, ∀ final ∈ (ProbComp.eval (m.runClosedConfigFrom (c₁ * t' (encB b).length + c₂)
      (m.initialConfig (encB b)))).support, final.tapes.state = none)
    (hg : ComputableInOWithOutput g enc encB T S)
    (ht : ∀ a, T a + t' (encB (g a)).length ≤ C * t (enc a).length + C) :
    ∃ c₁' c₂' : ℕ, ComputesInTimeOn enc encBits (fun a => c₁' * t (enc a).length + c₂')
      fun a => m.runClosed (c₁ * t' (encB (g a)).length + c₂) (encB (g a)) := by
  obtain ⟨c₀, hg, -⟩ := hg
  have hprogram : ComputesInTimeOn encB encBits (fun b => c₁ * t' (encB b).length + c₂)
      fun b => m.runClosed (c₁ * t' (encB b).length + c₂) (encB b) :=
    ⟨k, State, inferInstance, m, fun b => ⟨PMF.map_id _, hm b⟩⟩
  exact ⟨(2 * c₀ + c₁) * C, (2 * c₀ + c₁) * C + 2 * c₀ + c₂ + 4, (hprogram.preprocess hg).mono
    fun a => by nlinarith [Nat.mul_le_mul_left (2 * c₀ + c₁) (ht a)]⟩

/-- **`NTIME` under timed reductions.** If `B` is decidable by a nondeterministic machine within
time `O(t' m)` on instances whose encoding has length `m`, and `g` is computable within time
`O(T a)`, then `g ⁻¹' B` is decidable by a nondeterministic machine within time `O(t n)` on
instances whose encoding has length `n`, as soon as `T a + t' |encB (g a)|` is within
`O(t |enc a|)`: compute `g a`, then decide whether it is in `B`. -/
theorem preimage_mem_NTIME {B : Set β} (hB : B ∈ NTIME encB t')
    (hg : ComputableInOWithOutput g enc encB T S)
    (ht : ∀ a, T a + t' (encB (g a)).length ≤ C * t (enc a).length + C) :
    g ⁻¹' B ∈ NTIME enc t := by
  obtain ⟨c₁, c₂, k, State, _, ntm, hntm⟩ := hB
  set M := Nat.card (Turing.Action k Bool State)
  have hclock (n : ℕ) : M * (c₁ * n + c₂) + 1 = M * c₁ * n + (M * c₂ + 1) := by ring
  -- the choice table halts within `M` times the bound of `ntm`, plus one step
  obtain ⟨c₁', c₂', k', State', hfinite, m, hm⟩ :=
    ntm.choiceTable.exists_computesInTimeOn_preimage (fun b => MultiTapePTM.runsInTime_toNTM_iff _
      |>.mp (hclock _ ▸ ntm.runsInTime_choiceTable (hntm b).1)) hg ht
  refine ⟨c₁', c₂', k', State', hfinite, m.toNTM, fun a => ?_⟩
  have htime := m.runsInTime_toNTM_iff.mpr (hm a).2
  refine ⟨htime, ?_⟩
  -- both sides say that `[true]` is a possible output of the choice table on `encB (g a)`
  rw [Set.mem_preimage, hntm.mem_iff_exists_checkChoices ((Nat.le_succ _).trans (hclock _).le),
    MultiTapeNTM.accepts_iff_exists_time_eq htime,
    m.exists_computationPath_toNTM_iff (P := fun cfg => cfg.output = [true]),
    ← PMF.mem_support_map_iff, ← ProbComp.eval_map, ← MultiTapePTM.runClosed_eq_map, ← (hm a).1,
    coe_encBits, PMF.map_id, MultiTapePTM.eval_runClosed_eq_map_coins, PMF.mem_support_map_iff]
  simp only [BitString.mem_support_uniformList_iff, MultiTapeNTM.checkChoices, decide_eq_true_eq]

/-- **`NTIME` under timed reductions with a test.** The instances `a` that pass a deterministic test
`c` and whose image `g a` is in `B` form a problem in `NTIME enc t`. Only the instances that pass
are charged for `g a` and for the nondeterministic phase. -/
theorem setOf_and_mem_NTIME {B : Set β} {c : α → Bool} {Tc Sc : α → ℕ} (hB : B ∈ NTIME encB t')
    (hc : ComputableInOWithOutput c enc encBool Tc Sc)
    (hg : ComputableInOWithOutput g enc encB T S)
    (hTc : ∀ a, Tc a ≤ C * t (enc a).length + C)
    (ht : ∀ a, c a = true → T a + t' (encB (g a)).length ≤ C * t (enc a).length + C) :
    {a | c a = true ∧ g a ∈ B} ∈ NTIME enc t := by
  by_cases hB' : B = Set.univ
  · subst hB'
    simpa using NTIME_mono_of_le_mul_add (fun _ => le_rfl) (DTIME_subset_NTIME
      (setOf_mem_DTIME_of_computableInO (t := fun n => C * t n + C) hc hTc))
  · -- send the instances that fail the test to a fixed instance outside `B`, in constant time
    obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem B).mp hB'
    obtain ⟨k, hk⟩ := computableInTimeAndSpace_of_const (encIn := enc) (encOut := encB) b
    have hconst : ComputableInOWithOutput (fun _ : α => b) enc encB (fun _ => 0) fun _ => 0 :=
      .of_bounds hk (k + (encB b).length) (fun _ => by omega) (fun _ => by omega) fun _ => by omega
    convert preimage_mem_NTIME (t := t) (C := 2 * C + t' (encB b).length) hB (hc.ite hg hconst)
      fun a => ?_ using 1
    · ext a
      by_cases h : c a = true <;> simp [h, hb]
    · have := hTc a
      have := Nat.zero_le (t' (encB b).length * t (enc a).length)
      by_cases h : c a = true
      · have := ht a h
        simp only [h, ↓reduceIte]
        linarith
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        linarith [Nat.zero_le (C * t (enc a).length)]

end Cslib.Complexity
