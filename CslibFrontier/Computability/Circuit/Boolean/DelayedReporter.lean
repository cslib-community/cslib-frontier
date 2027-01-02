/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Y. R. Pei, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DelayedGuard
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# Clocked reports for delayed padding

The missing premise is a semidecision procedure for hard slices on unary pairs (#26405).
Given one, halt within the padded length to report a hard slice. No bound on the first
successful report is needed. Capping the power at one more than the clock preserves the
comparison even at equality.

## Main results

* `exists_polyTime_guard_of_isRE` gives one polynomial-time test on unary lengths that
  both slows the padding and admits a hard slice for each degree.

## References

* Y. R. Pei, *NSUBEXP ⊄ nonuniform NC¹ in Lean*, `PeaBrane/nsubexp-nc1-lean`,
  revision `bf0c051b9846a73c44347ded245cbba829d8864d`, `Delay.raw_report` and
  `Delay.guard_pdec`. Positive reports here are halts of a native recognizer, so there
  is no output-bit convention to translate.
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Cslib.Complexity.Ladner (capPow)

private def reported (d : Desc) (n i j : ℕ) : Bool :=
  (runWord d (encProd encUnary encUnary (i, j)) n).isSome

private def checkGuard (d : Desc) (p : ℕ × ℕ) : Bool :=
  (List.range (p.1 + 1)).all fun i =>
    (List.range p.2).all fun j =>
      !reported d p.1 i j || decide (capPow p.2 i (p.1 + 1) ≤ p.1)

private theorem checkGuard_iff (d : Desc) (n m : ℕ) :
    checkGuard d (n, m) = true ↔
      delayedPaddingGuard (fun t i j => reported d t i j = true) n m := by
  simp only [checkGuard, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,
    delayedPaddingGuard]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun j =>
    forall_congr' fun _ => ?_
  cases reported d n i j <;> simp [capPow, min_le_iff]

private theorem polyTime_checkGuard (d : Desc) :
    ComputableInPolyTime (checkGuard d) (encProd encUnary encUnary) encBool := by
  have word : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => encProd encUnary encUnary (p.1.2, p.2))
      (encProd (encProd (encProd encUnary encUnary) encUnary) encUnary) encBits :=
    ComputableInPolyTime.encoding_comp (output := encProd encUnary encUnary)
      (f := fun p : ((ℕ × ℕ) × ℕ) × ℕ => (p.1.2, p.2)) (by fun_prop)
  unfold checkGuard reported
  refine ComputableInPolyTime.allWithInput (encA := encUnary) (by polytime) ?_
  refine ComputableInPolyTime.allWithInput (encA := encUnary) (by polytime) ?_
  polytime

-- At degree zero the test must still distinguish zero from one.
example : ¬ capPow 0 0 (0 + 1) ≤ 0 := by decide

/-- Assuming recursive enumerability of the hard slices of a language outside NC¹,
one polynomial-time Boolean guard on unary pairs suffices for both delayed padding
arguments. The same guard works for every power and every hard-slice degree. -/
theorem exists_polyTime_guard_of_isRE {L : Language Bool} (hard : L ∉ NC 1)
    (search : IsRE {p : ℕ × ℕ | HardSlice L p.1 p.2} (encProd encUnary encUnary)) :
    ∃ G : ℕ × ℕ → Bool, ComputableInPolyTime G (encProd encUnary encUnary) encBool ∧
      (∀ i : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ, G (n, m) = true → m ^ i ≤ n) ∧
      ∀ k : ℕ, ∃ m, HardSlice L k m ∧ G (m ^ k, m) = true := by
  obtain ⟨d, hd⟩ := exists_desc_of_isRE search
  have reports (i j : ℕ) : HardSlice L i j ↔ ∃ n, reported d n i j = true :=
    hd (i, j)
  have detect (i j : ℕ) (h : HardSlice L i j) : ∀ᶠ n in atTop, reported d n i j = true := by
    obtain ⟨t, ht⟩ := (reports i j).mp h
    unfold reported at ht ⊢
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
    filter_upwards [eventually_ge_atTop t] with n hn
    exact Option.isSome_iff_exists.mpr ⟨w, runWord_mono hn hw⟩
  refine ⟨checkGuard d, polyTime_checkGuard d, fun i => ?_, fun k => ?_⟩
  · filter_upwards [eventually_pow_le_of_delayedPaddingGuard hard
      (seen := fun n i j => reported d n i j = true) detect i] with n hn
    exact fun m hm => hn m ((checkGuard_iff d n m).mp hm)
  · obtain ⟨m, hm, hg⟩ := exists_hardSlice_delayedPaddingGuard hard
      (seen := fun n i j => reported d n i j = true)
      (fun n i j h => (reports i j).mpr ⟨n, h⟩) k
    exact ⟨m, hm, (checkGuard_iff d _ _).mpr hg⟩

end Cslib.Circuits.Boolean
