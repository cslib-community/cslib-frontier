/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SubLogLogSpace
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sub-`log log n` space classes equal the regular languages

On raw binary words (`Turing.MultiTapeTM.encBits`), both deterministic and nondeterministic
off-line multi-tape space classes below `log log n` collapse to the class of regular languages:

  `DSPACE encBits s = {L : Language Bool | L.IsRegular}`
  `NSPACE encBits s = {L : Language Bool | L.IsRegular}`

for every space bound `s : ℕ → ℕ` with `s n = o(log log n)`. No monotonicity, constructibility, or
computability hypothesis on `s` is required.

## Machine model, input representation, and resources

* **Machine model:** native finite-state binary multi-tape Turing machines (`Turing.MultiTapeTM`
  and `Turing.MultiTapeNTM`) with a read-only two-way input tape clamped at left and right
  endmarkers, `k` two-way work tapes, and a write-only output tape.
* **Input representation:** raw binary words (`Turing.MultiTapeTM.encBits`, the identity embedding
  on `List Bool`, i.e., `Language Bool`).
* **Resources:** visited work-tape cells (`Turing.MultiTapeNTM.RunsInSpace`, absorbing affine
  factors `c₁ * s n + c₂` in `DSPACE` and `NSPACE`).

## Main results

* `Cslib.Complexity.DSPACE_subset_NSPACE`: `DSPACE enc s ⊆ NSPACE enc s` for every encoding and
  space bound.
* `Cslib.Complexity.isRegular_subset_DSPACE_zero`: every regular binary language lies in
  `DSPACE encBits (fun _ => 0)`.
* `Cslib.Complexity.NSPACE_eq_isRegular_of_isLittleO_log_log`: `NSPACE encBits s` equals the
  regular binary languages whenever `s = o(log log n)`.
* `Cslib.Complexity.DSPACE_eq_isRegular_of_isLittleO_log_log`: `DSPACE encBits s` equals the
  regular binary languages whenever `s = o(log log n)`.

## References

* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of Memory Limited
  Computations*][StearnsHartmanisLewis1965]
* [J. E. Hopcroft, J. D. Ullman, *Some Results on Tape-Bounded Turing
  Machines*][HopcroftUllman1969]
* [C. S. Calude, J. Hromkovič, *Complexity: A Language-Theoretic Point of View*,
  Section 3][CaludeHromkovic1997]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Filter

/-- Deterministic space is contained in nondeterministic space for every encoding and bound. -/
theorem DSPACE_subset_NSPACE {α : Type} {enc : α ↪ List Bool} {s : ℕ → ℕ} :
    DSPACE enc s ⊆ NSPACE enc s := by
  rintro A ⟨c₁, c₂, t, hA⟩
  obtain ⟨k, State, hfin, ntm, hntm⟩ :=
    MultiTapeTM.ComputableInTimeAndSpace.exists_decidesInSpace (A := A) hA
      (fun a => by simp [MultiTapeTM.indicator])
  exact ⟨k, State, hfin, ntm, c₁, c₂, hntm⟩

/-- Every regular binary language is decidable in zero work-tape space (`DSPACE encBits 0`). -/
theorem isRegular_subset_DSPACE_zero :
    ({L : Language Bool | L.IsRegular} : Set (Set (List Bool))) ⊆ DSPACE encBits (fun _ => 0) := by
  rintro L hL
  refine ⟨0, 0, fun n => n + 1, ?_⟩
  simpa only [Nat.zero_mul, Nat.zero_add, encBits_apply] using
    MultiTapeTM.decidableInTimeAndSpace_zeroSpace_of_isRegular hL

private lemma affine_isLittleO_log_log {s : ℕ → ℕ}
    (hs : (fun n : ℕ => (s n : ℝ)) =o[atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ))))
    (c₁ c₂ : ℕ) :
    (fun n : ℕ => ((c₁ * s n + c₂ : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  have htend : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hconst : (fun _ : ℕ => (c₂ : ℝ)) =o[atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ))) :=
    (Asymptotics.isLittleO_const_id_atTop (c₂ : ℝ)).comp_tendsto htend
  simpa only [Nat.cast_add, Nat.cast_mul] using (hs.const_mul_left (c₁ : ℝ)).add hconst

/-- **Hopcroft–Ullman / Stearns–Hartmanis–Lewis `o(log log n)` space gap for `NSPACE`.**
Every nondeterministic space class on raw bit words with bound `s = o(log log n)` consists of
exactly the regular binary languages. -/
theorem NSPACE_eq_isRegular_of_isLittleO_log_log {s : ℕ → ℕ}
    (hs : (fun n : ℕ => (s n : ℝ)) =o[atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ)))) :
    NSPACE encBits s = ({L : Language Bool | L.IsRegular} : Set (Set (List Bool))) := by
  apply Set.Subset.antisymm
  · rintro L ⟨k, State, hfin, ntm, c₁, c₂, hL⟩
    exact MultiTapeNTM.isRegular_of_isLittleO_log_log (yes := true)
      (fun w => (hL.1 w).1) (affine_isLittleO_log_log hs c₁ c₂) (fun w => (hL.1 w).2)
  · exact isRegular_subset_DSPACE_zero.trans
      (DSPACE_subset_NSPACE.trans (NSPACE_mono fun _ => Nat.zero_le _))

/-- **Stearns–Hartmanis–Lewis `o(log log n)` space gap for `DSPACE`.**
Every deterministic space class on raw bit words with bound `s = o(log log n)` consists of
exactly the regular binary languages. -/
theorem DSPACE_eq_isRegular_of_isLittleO_log_log {s : ℕ → ℕ}
    (hs : (fun n : ℕ => (s n : ℝ)) =o[atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ)))) :
    DSPACE encBits s = ({L : Language Bool | L.IsRegular} : Set (Set (List Bool))) := by
  apply Set.Subset.antisymm
  · exact DSPACE_subset_NSPACE.trans (NSPACE_eq_isRegular_of_isLittleO_log_log hs).subset
  · exact isRegular_subset_DSPACE_zero.trans (DSPACE_mono fun _ => Nat.zero_le _)

-- Non-vacuity witness: an unbounded `o(log log n)` bound `n ↦ Nat.log2 (Nat.log2 (Nat.log2 n))`
-- satisfies the hypothesis of both space-gap theorems.
private example :
    DSPACE encBits (fun n => Nat.log2 (Nat.log2 (Nat.log2 n))) =
      ({L : Language Bool | L.IsRegular} : Set (Set (List Bool))) := by
  apply DSPACE_eq_isRegular_of_isLittleO_log_log
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_le : ∀ m : ℕ, (Nat.log2 m : ℝ) ≤ 2 * Real.log (m : ℝ) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have h2 : (2 : ℝ) ^ Nat.log2 m ≤ (m : ℝ) := by exact_mod_cast Nat.log2_self_le hm
      have hlog : (Nat.log2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log (by positivity) h2
      nlinarith
  have hll_tend : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_o : (fun n : ℕ => Real.log (Real.log (Real.log (n : ℝ)))) =o[atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).comp_tendsto hll_tend
    simpa [Real.rpow_one, Function.comp_def] using h
  have hrhs_o : (fun n : ℕ => 2 * Real.log (Real.log (Real.log (n : ℝ))) + 2 * Real.log 4) =o[atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) :=
    (hlog_o.const_mul_left 2).add
      ((Asymptotics.isLittleO_const_id_atTop (2 * Real.log 4)).comp_tendsto hll_tend)
  refine (Asymptotics.IsBigO.of_bound (1 : ℝ) ?_).trans_isLittleO hrhs_o
  filter_upwards [hll_tend.eventually_ge_atTop 2, eventually_ge_atTop 16] with n hll hn16
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlll_nn : 0 ≤ Real.log (Real.log (Real.log (n : ℝ))) := Real.log_nonneg (by linarith)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 : (Nat.log2 (Nat.log2 n) : ℝ) ≤ 4 * Real.log (Real.log (n : ℝ)) := by
    rcases eq_or_ne (Nat.log2 n) 0 with h0 | hne
    · rw [h0]; simp; linarith
    · have hle := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (hlog2_le n)
      rw [Real.log_mul (by norm_num) hlogn_pos.ne'] at hle
      have := hlog2_le (Nat.log2 n)
      linarith
  have h3 : (Nat.log2 (Nat.log2 (Nat.log2 n)) : ℝ) ≤
      2 * Real.log (Real.log (Real.log (n : ℝ))) + 2 * Real.log 4 := by
    rcases eq_or_ne (Nat.log2 (Nat.log2 n)) 0 with h0 | hne
    · rw [h0]; simp; linarith
    · have hle := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) h2
      rw [Real.log_mul (by norm_num) (by linarith : Real.log (Real.log (n : ℝ)) ≠ 0)] at hle
      have := hlog2_le (Nat.log2 (Nat.log2 n))
      linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith), one_mul]
  exact h3

end Cslib.Complexity
