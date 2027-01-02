/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Y. R. Pei, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Ring

/-!
# Restricting padded slices of nonuniform NC¹ languages

At length `m ^ k`, fix every input after the first `m` bits. Frontier's De Morgan substitution
pays for two shared constant gates and one extra level. Both fit the square budgets for all
sufficiently large `k`, with one threshold independent of the payload length and suffix.

## Main results

* `eventually_exists_circuit_fixedSuffix_of_mem_NC_one` bounds the resulting circuit on
  the original inputs. The suffix may be chosen separately for each pair of lengths.

## References

* Y. R. Pei, *NSUBEXP ⊄ nonuniform NC¹ in Lean*, `PeaBrane/nsubexp-nc1-lean`,
  revision `bf0c051b9846a73c44347ded245cbba829d8864d`,
  `Blocks/Wire.lean` (`Delay.fix_suffix`) and `Blocks/Degree.lean` (`Delay.project_bound`).
  Pei permits constant input sources for free. Here the overhead is included before projecting
  the size and depth bounds. No equivalence of gate bases is needed for this implication.
-/

public section

namespace Cslib.Circuits.Boolean

open Filter

/-- Every sufficiently large padding degree works simultaneously for all payload lengths
`m ≥ 2`. The projected depth uses the unshifted logarithm, even though the definition of
`NC 1` allows a shift by one. -/
theorem eventually_exists_circuit_fixedSuffix_of_mem_NC_one {L : Language Bool} (h : L ∈ NC 1) :
    ∀ᶠ k : ℕ in atTop, ∀ m p : ℕ, 2 ≤ m → m + p = m ^ k → ∀ r : BitString p,
      ∃ D : Circuit signature m 1,
        D.Computes interpretation (single fun x => L.slice (m + p) (Fin.append x r)) ∧
        D.size ≤ m ^ (k * k) ∧ D.depth ≤ k * k * Nat.log 2 m := by
  obtain ⟨c, s, hs, circuits⟩ := PolylogDepth.mem_iff.1 h
  obtain ⟨d, hd⟩ : PolynomiallyBounded (fun n => s n + 2) := by fun_prop
  obtain ⟨N, hN⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop d, eventually_ge_atTop (3 * c + 1)]
    with k hk hkd hkc
  intro m p hm he r
  have hpos : 0 < m := by omega
  have hlarge : N ≤ m + p := by
    rw [he]
    exact hk.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm k))
  obtain ⟨C, hC, hdepth, hsize⟩ := circuits (m + p)
  refine ⟨C.comp (substituteCircuit (appendInputs r)), fun x => ?_, ?_, ?_⟩
  · rw [Circuit.eval_comp, eval_substituteCircuit, substitute_appendInputs]
    exact hC (Fin.append x r)
  · rw [Circuit.size_comp, size_substituteCircuit, Nat.add_comm]
    have hs' : s (m + p) + 2 ≤ (m + p) ^ d := hN _ hlarge
    refine ((Nat.add_le_add_right hsize 2).trans hs').trans ?_
    rw [he, ← pow_mul]
    exact Nat.pow_le_pow_right hpos (Nat.mul_le_mul_left k hkd)
  · have hlog : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using hm)
    have hunit : 1 ≤ k * Nat.log 2 m := Nat.mul_pos (by omega) hlog
    have hround : Nat.log 2 (m + p) ≤ (Nat.log 2 m + 1) * k := by
      rw [he]
      refine (Nat.log_mono_right (Nat.pow_le_pow_left
        (Nat.lt_pow_succ_log_self Nat.one_lt_two m).le k)).trans ?_
      rw [← pow_mul, Nat.log_pow Nat.one_lt_two]
    have hbudget : Nat.log 2 (m + p) + 1 ≤ 3 * (k * Nat.log 2 m) := by
      have hmul := Nat.mul_le_mul_right k (show Nat.log 2 m + 1 ≤ 2 * Nat.log 2 m by omega)
      rw [mul_assoc, mul_comm (Nat.log 2 m) k] at hmul
      omega
    rw [pow_one] at hdepth
    refine (Circuit.depth_comp_le C _).trans ?_
    refine (Nat.add_le_add (hdepth.trans (Nat.mul_le_mul_left c hbudget))
      (depth_substituteCircuit_le _)).trans ?_
    calc
      _ ≤ c * (3 * (k * Nat.log 2 m)) + k * Nat.log 2 m := Nat.add_le_add_left hunit _
      _ = (3 * c + 1) * (k * Nat.log 2 m) := by ring
      _ ≤ k * (k * Nat.log 2 m) := Nat.mul_le_mul_right _ hkc
      _ = k * k * Nat.log 2 m := (Nat.mul_assoc _ _ _).symm

end Cslib.Circuits.Boolean
