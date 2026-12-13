/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import CslibFrontier.Foundations.Data.Nat.Log2
import Mathlib.Tactic.Linarith

/-!
# Time bounds for space-bounded computations

A halting computation within a space bound depending on the encoded input length can be given
a time bound depending only on that length, without increasing its space. The bound counts the
machine's readable configurations: the input head position and work-tape storage. This is the
encoded-function form of the space-to-time inclusion in cslib pull request #767, using the
configuration count of `Turing.MultiTapeTM.haltsAt_le_card`.

## Main results

* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_time_of_length`: replace an arbitrary
  time bound by a bound on the encoded input length.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_time_two_pow`: the time is at most
  `(n + 2) * c * 2 ^ (c * s n)` for a machine-dependent constant `c`.
* `Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_log2_output_le`: the logarithmic output
  length `Nat.log2 ((encOut (f a)).length + 1)` is bounded by `K * (s n + Nat.log2 n + 1)`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*, Section 8.4][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 4.1][AroraBarak09]
-/

public section

namespace Turing.MultiTapeTM

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

/-- **A computation within space `s n` halts within a time bound of `n`.** A function computable
within space `s n` on encoded inputs of length `n`, within any time bound, is computable within the
same space and some time bound that depends only on `n`; for an explicit bound see
`Turing.MultiTapeTM.ComputableInTimeAndSpace.exists_time_two_pow`. -/
theorem ComputableInTimeAndSpace.exists_time_of_length {f : α → β} {t : α → ℕ} {s : ℕ → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t fun a => s (encIn a).length) :
    ∃ t' : ℕ → ℕ, ComputableInTimeAndSpaceOfLength f encIn encOut t' s := by
  obtain ⟨k, State, hfin, tm, htm⟩ := h
  let := Fintype.ofFinite State
  exact ⟨fun n => (n + 2) * storageBound Bool State k (s n), k, State, hfin, tm,
    fun a => (htm a).of_card⟩

/-- **The configuration-counting bound**: a function computable within space `s n` on encoded
inputs of length `n` is computable within the same space and time `(n + 2) * c * 2 ^ (c * s n)`,
for a constant `c` of the machine. -/
theorem ComputableInTimeAndSpace.exists_time_two_pow {f : α → β} {t : α → ℕ} {s : ℕ → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t fun a => s (encIn a).length) :
    ∃ c, ComputableInTimeAndSpaceOfLength f encIn encOut (fun n => (n + 2) * c * 2 ^ (c * s n))
      s := by
  obtain ⟨k, State, hfin, tm, htm⟩ := h
  let := Fintype.ofFinite State
  set c := storageBoundBase Bool State k + storageBoundExp Bool k
  have h' : tm.ComputesFunInTimeAndSpace encIn encOut f
      (fun a => ((encIn a).length + 2) * storageBound Bool State k (s (encIn a).length))
      fun a => s (encIn a).length := fun a => (htm a).of_card
  refine ⟨c, k, State, hfin, tm, h'.mono (fun a => ?_) fun _ => le_rfl⟩
  dsimp only
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ((storageBound_le_base_mul_pow _).trans
    (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))))

/-- **Logarithmic output-length bound from space**: if `f` is computable within space `s n` on
encoded inputs of length `n`, then `Nat.log2 ((encOut (f a)).length + 1)` is bounded by
`K * (s n + Nat.log2 n + 1)` for a machine-dependent constant `K`. -/
theorem ComputableInTimeAndSpace.exists_log2_output_le {f : α → β} {t : α → ℕ} {s : ℕ → ℕ}
    (h : ComputableInTimeAndSpace f encIn encOut t fun a => s (encIn a).length) :
    ∃ K, ∀ a, Nat.log2 ((encOut (f a)).length + 1) ≤
      K * (s (encIn a).length + Nat.log2 (encIn a).length + 1) := by
  obtain ⟨c, k, State, hfin, tm, htm⟩ := h.exists_time_two_pow
  refine ⟨c + (c + 2).size + 4, fun a => ?_⟩
  obtain ⟨u, hu_le, hu⟩ := exists_haltsAt_of_runsInTime (htm a).2.1
  have hout_le : (encOut (f a)).length ≤
      ((encIn a).length + 2) * (c * 2 ^ (c * s (encIn a).length)) := by
    rw [← output_haltsAt (htm a).1 hu, ← Nat.mul_assoc]
    refine (tm.length_output_runFrom_le _ u).trans ?_
    simpa only [MultiTapeNTM.initCfg, Cfg.init, List.length_nil, Nat.zero_add] using hu_le
  have h1 := Nat.log2_mono_le (Nat.le_succ ((encOut (f a)).length + 1))
  have h2 := Nat.log2_add_two_of_exp_bound hout_le
  have h3 := Nat.log2_add_le_sum (encIn a).length 2
  have hlog2 : Nat.log2 2 = 1 := by decide
  nlinarith

end Turing.MultiTapeTM
