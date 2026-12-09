/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.PolyLogSeparation
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.StevesClass
public import CslibFrontier.Computability.Pebbling.ReversiblePath
import Cslib.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Computability.Complexity.Classes.Constructible.Space
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.Space.Time
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.LogRpow
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural properties, collapse equivalences, and separation barriers for Steve's Class (`SC`)

This module establishes unconditional structural theorems, collapse equivalences, and separation
barriers around Steve's Class (`Cslib.Complexity.SC`, `Cslib.Complexity.SCk`) directly on canonical
`CslibFrontier` multi-tape Turing machine (`Turing.MultiTapeTM`), space (`DSPACE`, `L`, `PolyL`),
simultaneous time–space (`TISP`), alternating linear time (`SigmaKTIME`, `ATIME`), and reversible
path-pebbling (`Cslib.Pebbling.persistentReversiblePebblingPrice`) models:

1. **Exact first level, transducer/logspace closure (`k ≥ 1`), and sharpness at `k = 0`:**
   * `Cslib.Complexity.SCk_one_eq_L`: `SCk 1 enc = L enc`, matching the reverse inclusion to
     `Cslib.Complexity.L_subset_SCk_one`.
   * `Cslib.Complexity.mem_SCk_of_manyOne_TISP`: for every `k ≥ 1`, `SCk k` is closed under
     many-one reductions computable simultaneously in polynomial time and `O((log₂ n + 1) ^ k)`
     work space, via small-space composition
     (`Turing.MultiTapeTM.ComputableInTimeAndSpace.comp_space`).
   * `Cslib.Complexity.LogSpaceReducible.mem_SCk` and `Cslib.Complexity.LogSpaceReducible.mem_SC`:
     `SCk k` (`k ≥ 1`) and `SC` are closed under logspace many-one reductions.
   * `Cslib.Complexity.SCk_zero_ssubset_SCk_one` and
     `Cslib.Complexity.not_closed_SCk_zero_under_logSpaceReducible`: unconditionally
     `SCk 0 encBits ⊂ SCk 1 encBits` (via the space hierarchy theorem on `1` vs `Nat.log2`), and
     the `1 ≤ k` hypothesis for logspace closure is tight (`SCk 0` fails logspace closure).
2. **`SC = P` collapse equivalences, completeness dichotomy, and `SC ⊆ LinH ⊆ ATIME(id)`:**
   * `Cslib.Complexity.SC_eq_P_iff_circuitValueBits_mem` and
     `Cslib.Complexity.SC_eq_P_iff_exists_P_eq_SCk`: `SC encBits = P encBits` holds if and only
     if `circuitValueBits ∈ SC encBits`, and if and only if `P` collapses uniformly across all
     encodings into a single finite level `SCk k₀` (`k₀ ≥ 1`).
   * `Cslib.Complexity.exists_SC_eq_SCk_of_logSpaceComplete`: any `LogSpaceComplete` problem for
     `SC` on `encBits` collapses `SC` uniformly to some `SCk k₀` (`k₀ ≥ 1`), contrasting with
     Book's unconditional absence of `LogSpaceComplete` problems in `PolyL`
     (`Cslib.Complexity.ne_PolyL_of_logSpaceComplete`).
   * `Cslib.Complexity.SC_ssubset_P_or_SC_ssubset_PolyL`: unconditionally
     `SC encBits ⊂ P encBits ∨ SC encBits ⊂ PolyL encBits`.
   * `Cslib.Complexity.SC_subset_iUnion_SigmaKTIME_id` and `Cslib.Complexity.SC_subset_ATIME_id`:
     unconditionally `SC encBits ⊆ ⋃ d, SigmaKTIME d encBits id ⊆ ATIME encBits id` via
     Nepomnjascii's theorem (`Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_sublinear_space`).
3. **Exact `o(log₂ T)` space-hierarchy threshold for time-to-space simulations:**
   * `Cslib.Complexity.littleO_log2_iff_forall_two_pow`: for monotone `S : ℕ → ℕ`, the little-`o`
     condition `S(T) = o(log₂ T)` is equivalent to `S(2 ^ (c * s)) = o(s)` for every `c ≥ 1`.
   * `Cslib.Complexity.not_DTIME_subset_DSPACE_of_littleO_log2`: no deterministic time-to-space
     simulation `DTIME encBits t ⊆ DSPACE encBits (S ∘ t)` can hold for all `t(n) ≥ n` when
     `S(T) = o(log₂ T)`, witnessed directly by `spaceDiagonal (4 * (· + 1))` and configuration
     counting (`Cslib.Complexity.exists_mem_DTIME_of_mem_DSPACE`). In contrast,
     `S(T) = (log₂ T + 1) ^ k` (`k ≥ 1`) does not cross this threshold
     (`Cslib.Complexity.not_littleO_log2_succ_pow`), while `S(T) = log₂ (log₂ T)` does
     (`Cslib.Complexity.littleO_log2_log2_log2`).
4. **Black-box reversible simulation space lower bound:**
   * `Cslib.Complexity.blackBoxReversibleSpace_lower_bound`: for any time `T`, space `S`, and
     macro-block length `β` with `1 ≤ S ≤ T` and `1 ≤ β ≤ T`, any black-box reversible simulation
     using `p` checkpoints at least the persistent reversible pebbling price of the macro-block
     path (`Cslib.Pebbling.persistentReversiblePebblingPrice_pathDigraph`) satisfies
     `S * Nat.log2 (T / S) ≤ 2 * (β + S * p)`.
   * `Cslib.Complexity.blackBoxReversibleSpace_polylog_lower_bound`: for `T(n) = (n + 1) ^ c`
     (`c ≥ 1`) and `S(n) = (Nat.log2 n + 1) ^ k` (`k ≥ 1`), every black-box reversible simulation
     incurs `Ω((Nat.log2 n + 1) ^ (k + 1))` total space, showing the `k ↦ k + 1` polylog-exponent
     increase of Bennett-style reversible simulation is tight for black-box pebbling.

## Main results

* `Cslib.Complexity.SCk_one_eq_L`
* `Cslib.Complexity.mem_SCk_of_manyOne_TISP`
* `Cslib.Complexity.LogSpaceReducible.mem_SCk`, `Cslib.Complexity.LogSpaceReducible.mem_SC`
* `Cslib.Complexity.SCk_zero_ssubset_SCk_one`
* `Cslib.Complexity.not_closed_SCk_zero_under_logSpaceReducible`
* `Cslib.Complexity.SC_eq_P_iff_circuitValueBits_mem`
* `Cslib.Complexity.SC_eq_P_iff_exists_P_eq_SCk`
* `Cslib.Complexity.exists_SC_eq_SCk_of_logSpaceComplete`
* `Cslib.Complexity.SC_ssubset_P_or_SC_ssubset_PolyL`
* `Cslib.Complexity.SCk_subset_iUnion_SigmaKTIME_id`,
  `Cslib.Complexity.SC_subset_iUnion_SigmaKTIME_id`, `Cslib.Complexity.SC_subset_ATIME_id`
* `Cslib.Complexity.littleO_log2_iff_forall_two_pow`
* `Cslib.Complexity.not_DTIME_subset_DSPACE_of_littleO_log2`
* `Cslib.Complexity.littleO_log2_log2_log2`, `Cslib.Complexity.not_littleO_log2_succ_pow`
* `Cslib.Complexity.blackBoxReversibleSpace_lower_bound`,
  `Cslib.Complexity.blackBoxReversibleSpace_polylog_lower_bound`

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Sections 4.3 and 5.4]
  [AroraBarak09]
* [C. H. Bennett, *Time/space trade-offs for reversible computation*][Bennett1989]
* [R. V. Book, *Translational lemmas, polynomial time, and $(\log n)^j$-space*][Book1976]
* [R. E. Ladner, *The circuit value problem is log space complete for P*][Ladner1975]
* [M. Li, J. Tromp, P. Vitányi, *Reversible simulation of irreversible computation by pebble
  games*][LiTrompVitanyi1998]
* [V. A. Nepomnjascii, *Rudimentary predicates and Turing calculations*][Nepomnjascii1970]
* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of memory limited
  computations*][StearnsHartmanisLewis1965]
-/

public section

namespace Cslib.Complexity

open Filter Cslib.Pebbling
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Part 1: `SC¹ = L`, transducer/logspace closure (`k ≥ 1`), and sharpness at `k = 0` -/

/-- **`SC¹ = L`**: simultaneous polynomial time and `O(log₂ n + 1)` space coincides with
deterministic logarithmic space, for every type and encoding. -/
theorem SCk_one_eq_L {α : Type} (enc : α ↪ List Bool) : SCk 1 enc = L enc := by
  refine Set.Subset.antisymm (fun A hA => ?_) L_subset_SCk_one
  have hD : A ∈ DSPACE enc (fun n => Nat.log2 n ^ 1) := SCk_subset_DSPACE_log2_pow 1 hA
  exact mem_L_iff_mem_DSPACE.mpr (by simpa only [pow_one] using hD)

/-- Auxiliary bound: binary encoding length of `m + 1` when `m ≤ C * (n + 1) ^ d`. -/
private theorem length_encNat_succ_le_of_le_mul_pow {m n C d : ℕ} (h : m ≤ C * (n + 1) ^ d) :
    (encNat (m + 1)).length ≤ (Nat.size (C + 1) + d) * (Nat.log2 n + 1) := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have hn : (n + 1) ^ d ≤ 2 ^ (d * (Nat.log2 n + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self d
  have h1 : m + 1 ≤ (C + 1) * (n + 1) ^ d := by
    rw [Nat.add_one_mul]
    exact (Nat.succ_le_succ h).trans (Nat.add_le_add_left (Nat.pow_pos (Nat.succ_pos n)) _)
  refine (lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hn
    (Nat.two_pow_pos _))).trans_le ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right two_pos (by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)

/-- Auxiliary bound: `Nat.log2 m + 1 ≤ (encNat (m + 1)).length` for every `m : ℕ`. -/
private theorem log2_succ_le_length_encNat_succ (m : ℕ) :
    Nat.log2 m + 1 ≤ (encNat (m + 1)).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · have hle : 2 ^ Nat.log2 m ≤ m + 1 := (Nat.log2_self_le hm.ne').trans (Nat.le_succ m)
    have hgt : Nat.log2 m < (m + 1).size := Nat.lt_size.mpr hle
    omega

/-- Auxiliary bound: `(encNat (n + 1)).length ≤ 2 * (Nat.log2 n + 1)` for every `n : ℕ`. -/
private theorem length_encNat_succ_le_two_mul_log2_succ (n : ℕ) :
    (encNat (n + 1)).length ≤ 2 * (Nat.log2 n + 1) := by
  have h := length_encNat_le_log2_add_two (j := n + 1) (N := n) le_rfl
  omega

/-- Output length of a `MultiTapeTM` computation is bounded by its time bound. -/
private theorem length_output_le_of_computableInTimeAndSpace {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β} {tf sf : α → ℕ}
    (hf : ComputableInTimeAndSpace f encA encB tf sf) (a : α) :
    (encB (f a)).length ≤ tf a := by
  obtain ⟨k, State, _, tm, htm⟩ := hf
  obtain ⟨u, hu_le, hu⟩ := exists_haltsAt_of_runsInTime (htm a).2.1
  rw [← output_haltsAt (htm a).1 hu]
  exact (tm.length_output_runFrom_le _ u).trans (by simpa [MultiTapeNTM.initCfg] using hu_le)

/-- **Closure of `SCk k` (`k ≥ 1`) under simultaneous polytime / `O((log₂ n + 1) ^ k)`-space
many-one reductions**: if `f` is computable in time `O((n + 1) ^ c_f)` and work space
`O((log₂ n + 1) ^ k)` with `a ∈ A ↔ f a ∈ B`, and `B ∈ SCk k encB`, then `A ∈ SCk k encA`. -/
theorem mem_SCk_of_manyOne_TISP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {k c_f : ℕ} (hk : 1 ≤ k) {f : α → β}
    (hf : ∃ C₁ C₂ : ℕ, ComputableInTimeAndSpace f encA encB
      (fun a => C₁ * ((encA a).length + 1) ^ c_f + C₂)
      (fun a => C₁ * (Nat.log2 (encA a).length + 1) ^ k + C₂))
    (hred : ∀ a, a ∈ A ↔ f a ∈ B) (hB : B ∈ SCk k encB) :
    A ∈ SCk k encA := by
  obtain ⟨C₁, C₂, htf⟩ := hf
  obtain ⟨c_B, hcB⟩ := mem_SCk.mp hB
  obtain ⟨c₁, hg, -⟩ := mem_TISP_iff_computableInO.mp hcB
  obtain ⟨c, hcomp⟩ := htf.comp_space hg
  set Cf : ℕ := C₁ + C₂
  set K : ℕ := Nat.size (Cf + 1) + c_f
  set M : ℕ := C₁ + C₂ + c₁ * K ^ k + c₁ + K + 3
  set Cg : ℕ := c₁ * (Cf + 1) ^ c_B + c₁ + 1
  set C_time : ℕ := c * (Cg * (Cf + 1) * M ^ 3)
  set C_space : ℕ := c * M
  set C_out : ℕ := max (max C_time C_space) 1
  have htf_le (a : α) :
      C₁ * ((encA a).length + 1) ^ c_f + C₂ ≤ Cf * ((encA a).length + 1) ^ c_f := by
    have hpos : 1 ≤ ((encA a).length + 1) ^ c_f := Nat.one_le_pow c_f _ (Nat.succ_pos _)
    dsimp only [Cf]
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right C₂ hpos) _
  have hm_le (a : α) : (encB (f a)).length ≤ Cf * ((encA a).length + 1) ^ c_f :=
    (length_output_le_of_computableInTimeAndSpace htf a).trans (htf_le a)
  have hinner (a : α) :
      (C₁ * (Nat.log2 (encA a).length + 1) ^ k + C₂) +
        c₁ * ((Nat.log2 (encB (f a)).length + 1) ^ k + 1) +
        (encNat ((encA a).length + 1)).length +
        (encNat ((encB (f a)).length + 1)).length + 1 ≤
        M * (Nat.log2 (encA a).length + 1) ^ k := by
    set n := (encA a).length
    set m := (encB (f a)).length
    set L := Nat.log2 n + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL_pow : L ≤ L ^ k := Nat.le_self_pow (by omega) L
    have h1_pow : 1 ≤ L ^ k := Nat.one_le_pow k L hL1
    have hmid_enc : (encNat (m + 1)).length ≤ K * L :=
      length_encNat_succ_le_of_le_mul_pow (hm_le a)
    have hmid_log : Nat.log2 m + 1 ≤ K * L :=
      (log2_succ_le_length_encNat_succ m).trans hmid_enc
    have hin_enc : (encNat (n + 1)).length ≤ 2 * L :=
      length_encNat_succ_le_two_mul_log2_succ n
    have hmk : (Nat.log2 m + 1) ^ k ≤ K ^ k * L ^ k := by
      simpa only [mul_pow] using Nat.pow_le_pow_left hmid_log k
    have hc1m : c₁ * (Nat.log2 m + 1) ^ k ≤ c₁ * K ^ k * L ^ k := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c₁ hmk
    have hKL : K * L ≤ K * L ^ k := Nat.mul_le_mul_left K hL_pow
    have h2L : 2 * L ≤ 2 * L ^ k := Nat.mul_le_mul_left 2 hL_pow
    have hC2 : C₂ ≤ C₂ * L ^ k := Nat.le_mul_of_pos_right C₂ h1_pow
    have hc1 : c₁ ≤ c₁ * L ^ k := Nat.le_mul_of_pos_right c₁ h1_pow
    have hM : M * L ^ k =
        C₁ * L ^ k + C₂ * L ^ k + c₁ * K ^ k * L ^ k + c₁ * L ^ k + K * L ^ k + 2 * L ^ k +
          L ^ k := by
      dsimp only [M]; ring
    rw [Nat.mul_add, mul_one]
    linarith
  have hind : indicator A = indicator B ∘ f :=
    indicator_eq_iff.mpr fun a => by
      simp only [Function.comp_apply]
      exact (hred a).trans (indicator_eq_iff.mp rfl (f a))
  refine mem_SCk.mpr ⟨c_f * c_B + c_f + 2 + 3 * k, mem_TISP_iff_computableInO.mpr ?_⟩
  rw [hind]
  refine ⟨C_out, hcomp.mono (fun a => ?_) (fun a => ?_), fun a => ?_⟩
  · set n := (encA a).length
    set m := (encB (f a)).length
    set L := Nat.log2 n + 1
    have hL_le : L ≤ n + 1 := Nat.add_le_add_right (Nat.log2_le_self n) 1
    have hm1_le : m + 1 ≤ (Cf + 1) * (n + 1) ^ c_f := by
      have hpos : 1 ≤ (n + 1) ^ c_f := Nat.one_le_pow c_f (n + 1) (Nat.succ_pos n)
      rw [Nat.add_one_mul]
      exact Nat.add_le_add (hm_le a) hpos
    have hinner_poly :
        ((C₁ * L ^ k + C₂) + c₁ * ((Nat.log2 m + 1) ^ k + 1) +
          (encNat (n + 1)).length + (encNat (m + 1)).length + 1) ^ 3 ≤
          M ^ 3 * (n + 1) ^ (3 * k) := by
      calc _ ≤ (M * L ^ k) ^ 3 := Nat.pow_le_pow_left (hinner a) 3
        _ = M ^ 3 * L ^ (3 * k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 3]
        _ ≤ M ^ 3 * (n + 1) ^ (3 * k) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le (3 * k))
    have htg_le : c₁ * ((m + 1) ^ c_B + 1) + 1 ≤ Cg * (n + 1) ^ (c_f * c_B) := by
      have hmb : (m + 1) ^ c_B ≤ (Cf + 1) ^ c_B * (n + 1) ^ (c_f * c_B) := by
        calc (m + 1) ^ c_B ≤ ((Cf + 1) * (n + 1) ^ c_f) ^ c_B := Nat.pow_le_pow_left hm1_le c_B
          _ = (Cf + 1) ^ c_B * (n + 1) ^ (c_f * c_B) := by rw [mul_pow, ← pow_mul]
      have hpos : 1 ≤ (n + 1) ^ (c_f * c_B) := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hc1b : c₁ * (m + 1) ^ c_B ≤ c₁ * (Cf + 1) ^ c_B * (n + 1) ^ (c_f * c_B) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c₁ hmb
      have hCg : Cg * (n + 1) ^ (c_f * c_B) =
          c₁ * (Cf + 1) ^ c_B * (n + 1) ^ (c_f * c_B) + (c₁ + 1) * (n + 1) ^ (c_f * c_B) := by
        dsimp only [Cg]; ring
      have hc11 : c₁ + 1 ≤ (c₁ + 1) * (n + 1) ^ (c_f * c_B) :=
        Nat.le_mul_of_pos_right (c₁ + 1) hpos
      rw [Nat.mul_add, mul_one]
      omega
    have htf1_le : C₁ * (n + 1) ^ c_f + C₂ + 1 ≤ (Cf + 1) * (n + 1) ^ c_f := by
      have hpos : 1 ≤ (n + 1) ^ c_f := Nat.one_le_pow c_f (n + 1) (Nat.succ_pos n)
      rw [Nat.add_one_mul]
      exact Nat.add_le_add (htf_le a) hpos
    have hprod :
        (c₁ * ((m + 1) ^ c_B + 1) + 1) * (C₁ * (n + 1) ^ c_f + C₂ + 1) * (n + 1) ^ 2 *
          ((C₁ * L ^ k + C₂) + c₁ * ((Nat.log2 m + 1) ^ k + 1) +
            (encNat (n + 1)).length + (encNat (m + 1)).length + 1) ^ 3 ≤
          (Cg * (Cf + 1) * M ^ 3) * (n + 1) ^ (c_f * c_B + c_f + 2 + 3 * k) := by
      calc _ ≤ (Cg * (n + 1) ^ (c_f * c_B)) * ((Cf + 1) * (n + 1) ^ c_f) * (n + 1) ^ 2 *
              (M ^ 3 * (n + 1) ^ (3 * k)) := by
            gcongr
        _ = (Cg * (Cf + 1) * M ^ 3) *
              ((n + 1) ^ (c_f * c_B) * (n + 1) ^ c_f * (n + 1) ^ 2 * (n + 1) ^ (3 * k)) := by
            ring
        _ = (Cg * (Cf + 1) * M ^ 3) * (n + 1) ^ (c_f * c_B + c_f + 2 + 3 * k) := by
            rw [← pow_add, ← pow_add, ← pow_add]
    have hfinal :
        c * ((c₁ * ((m + 1) ^ c_B + 1) + 1) * (C₁ * (n + 1) ^ c_f + C₂ + 1) * (n + 1) ^ 2 *
          ((C₁ * L ^ k + C₂) + c₁ * ((Nat.log2 m + 1) ^ k + 1) +
            (encNat (n + 1)).length + (encNat (m + 1)).length + 1) ^ 3) ≤
          C_time * (n + 1) ^ (c_f * c_B + c_f + 2 + 3 * k) := by
      simpa only [C_time, Nat.mul_assoc] using Nat.mul_le_mul_left c hprod
    have hle_out : C_time ≤ C_out := (le_max_left _ _).trans (le_max_left _ _)
    exact hfinal.trans (Nat.mul_le_mul hle_out (Nat.le_succ _))
  · have hfinal :
        c * ((C₁ * (Nat.log2 (encA a).length + 1) ^ k + C₂) +
          c₁ * ((Nat.log2 (encB (f a)).length + 1) ^ k + 1) +
          (encNat ((encA a).length + 1)).length +
          (encNat ((encB (f a)).length + 1)).length + 1) ≤
          C_space * (Nat.log2 (encA a).length + 1) ^ k := by
      simpa only [C_space, Nat.mul_assoc] using Nat.mul_le_mul_left c (hinner a)
    have hle_out : C_space ≤ C_out := (le_max_right _ _).trans (le_max_left _ _)
    exact hfinal.trans (Nat.mul_le_mul hle_out (Nat.le_succ _))
  · simp only [encBool_apply, List.length_singleton]
    have h1 : 1 ≤ C_out := le_max_right _ _
    exact h1.trans (Nat.le_mul_of_pos_right C_out (Nat.succ_pos _))

/-- **`SCk k` (`k ≥ 1`) is closed under logspace many-one reductions**, for arbitrary types and
encodings. -/
theorem LogSpaceReducible.mem_SCk {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {k : ℕ} (hk : 1 ≤ k)
    (hAB : LogSpaceReducible encA encB A B) (hB : B ∈ SCk k encB) :
    A ∈ SCk k encA := by
  obtain ⟨f, hf, hred⟩ := hAB
  obtain ⟨tf, cf, htf_poly, htf⟩ := hf.exists_polyBounded_time
  obtain ⟨Cf, df, htf_le⟩ := htf_poly.exists_le
  refine mem_SCk_of_manyOne_TISP hk (c_f := df) ⟨max Cf cf, 0, htf.mono (fun a => ?_) (fun a => ?_)⟩
    hred hB
  · rw [Nat.add_zero]
    exact (htf_le a).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  · rw [Nat.add_zero]
    have hpow : Nat.log2 (encA a).length + 1 ≤ (Nat.log2 (encA a).length + 1) ^ k :=
      Nat.le_self_pow (by omega) _
    exact (Nat.mul_le_mul_left cf hpow).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

/-- **Steve's Class `SC` is closed under logspace many-one reductions**, for arbitrary types and
encodings. -/
theorem LogSpaceReducible.mem_SC {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β}
    (hAB : LogSpaceReducible encA encB A B) (hB : B ∈ SC encB) :
    A ∈ SC encA := by
  obtain ⟨k, hk⟩ := Cslib.Complexity.mem_SC.mp hB
  have hk' : B ∈ SCk (max k 1) encB := SCk_mono (le_max_left k 1) hk
  exact SCk_subset_SC (max k 1) (hAB.mem_SCk (le_max_right k 1) hk')

/-- **Strict inclusion `SC⁰ ⊂ SC¹`**: constant-space polynomial time is strictly contained in
logarithmic space `SC¹ = L` on bit strings, by the space hierarchy theorem on `1` versus `log₂`. -/
theorem SCk_zero_ssubset_SCk_one : SCk 0 encBits ⊂ SCk 1 encBits := by
  have h1 : DSPACE encBits (fun _ => 1) ⊂ DSPACE encBits Nat.log2 :=
    DSPACE_ssubset_DSPACE spaceConstructible_log2 (fun _ => le_rfl) fun c => by
      filter_upwards [eventually_ge_atTop (2 ^ (2 * c))] with n hn
      have hpos : 0 < 2 ^ (2 * c) := Nat.two_pow_pos (2 * c)
      have hlog : 2 * c ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hn
      omega
  have h0 : SCk 0 encBits ⊆ DSPACE encBits (fun _ => 1) := by
    simpa only [pow_zero] using SCk_subset_DSPACE_log2_pow (enc := encBits) 0
  have hL : DSPACE encBits Nat.log2 = SCk 1 encBits := by
    rw [SCk_one_eq_L]
    exact Set.ext fun _ => mem_L_iff_mem_DSPACE.symm
  exact hL ▸ Set.ssubset_of_subset_of_ssubset h0 h1

/-- The singleton `{true}` on `encBool` lies in `SCk 0 encBool` (decided in constant time and
constant work space by the identity logspace machine on constant-length `encBool` inputs). -/
private theorem singleton_true_mem_SCk_zero : ({true} : Set Bool) ∈ SCk 0 encBool := by
  obtain ⟨t, cs, ht_poly, htf⟩ :=
    (ComputableInLogSpace.id (encIn := encBool)).exists_polyBounded_time
  obtain ⟨A, d, hA⟩ := ht_poly.exists_le
  refine mem_SCk.mpr ⟨0, mem_TISP_iff_computableInO.mpr ?_⟩
  have hind : indicator ({true} : Set Bool) = fun b : Bool => b :=
    indicator_eq_iff.mpr fun b => by simp only [Set.mem_singleton_iff]
  rw [hind]
  refine ⟨max (A * 2 ^ d) (cs + 1), htf.mono (fun b => ?_) (fun b => ?_), fun b => ?_⟩
  · have hb : t b ≤ A * 2 ^ d := by
      simpa only [encBool_apply, List.length_singleton] using hA b
    simp only [encBool_apply, List.length_singleton, pow_zero]
    have hle : A * 2 ^ d ≤ max (A * 2 ^ d) (cs + 1) := le_max_left _ _
    omega
  · have hlog1 : Nat.log2 1 = 0 := by decide
    simp only [encBool_apply, List.length_singleton, hlog1, zero_add, mul_one, pow_zero]
    have hle : cs + 1 ≤ max (A * 2 ^ d) (cs + 1) := le_max_right _ _
    omega
  · simp only [encBool_apply, List.length_singleton, pow_zero]
    have h1 : 1 ≤ max (A * 2 ^ d) (cs + 1) := (Nat.succ_pos cs).trans_le (le_max_right _ _)
    omega

/-- **Tightness of `1 ≤ k` in logspace closure**: `SCk 0` is not closed under logspace many-one
reductions, because there exists a problem `A ∈ L encBits \ SCk 0 encBits` reducing in logarithmic
space to `{true} ∈ SCk 0 encBool`. -/
theorem not_closed_SCk_zero_under_logSpaceReducible :
    ∃ A : Set (List Bool),
      A ∈ L encBits ∧ LogSpaceReducible encBits encBool A {true} ∧
      ({true} : Set Bool) ∈ SCk 0 encBool ∧ A ∉ SCk 0 encBits := by
  obtain ⟨A, hA1, hA0⟩ := Set.exists_of_ssubset SCk_zero_ssubset_SCk_one
  have hAL : A ∈ L encBits := SCk_one_eq_L encBits ▸ hA1
  obtain ⟨f, hf, hAf⟩ := (SCk_one_eq_L encBits ▸ hA1 : A ∈ L encBits)
  exact ⟨A, hAL, ⟨f, hf, fun a => by simpa only [Set.mem_singleton_iff] using hAf a⟩,
    singleton_true_mem_SCk_zero, hA0⟩

/-! ### Part 2: `SC = P` collapse equivalences, completeness collapse, and `SC ⊆ LinH ⊆ ATIME` -/

/-- **Uniform `SC`-hierarchy collapse under `LogSpaceComplete`**: if `SC` admits any
`LogSpaceComplete` problem on `encBits`, then `SC` collapses uniformly (across all types and
encodings) to a single finite level `SCk k₀` (`k₀ ≥ 1`). Contrast with
`Cslib.Complexity.ne_PolyL_of_logSpaceComplete`, where the space hierarchy forbids such a collapse
for `PolyL`. -/
theorem exists_SC_eq_SCk_of_logSpaceComplete {B : Set (List Bool)}
    (hB : LogSpaceComplete @SC encBits B) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {α : Type} (enc : α ↪ List Bool), SC enc = SCk k₀ enc := by
  obtain ⟨k, hk⟩ := mem_SC.mp hB.1
  refine ⟨max k 1, le_max_right k 1, fun enc => Set.Subset.antisymm (fun A hA => ?_)
    (SCk_subset_SC (max k 1))⟩
  exact (hB.2 enc A hA).mem_SCk (le_max_right k 1) (SCk_mono (le_max_left k 1) hk)

/-- **`SC = P` iff `circuitValueBits ∈ SC`**: because `circuitValueBits` is `LogSpaceComplete` for
`P` and `SC` is closed under logspace reductions, `SC = P` reduces to deciding the bit-string
Circuit Value Problem in `SC`. -/
theorem SC_eq_P_iff_circuitValueBits_mem :
    SC encBits = P encBits ↔ circuitValueBits ∈ SC encBits := by
  constructor
  · intro hEq
    exact hEq.symm ▸ circuitValueBits_mem_P
  · intro hCV
    refine Set.Subset.antisymm SC_subset_P fun A hA => ?_
    exact (circuitValueBits_logSpaceComplete.2 encBits A hA).mem_SC hCV

/-- **Uniform finite-level collapse equivalence for `SC = P`**: `SC encBits = P encBits` holds if
and only if there exists a single exponent `k₀ ≥ 1` such that `P enc = SCk k₀ enc` uniformly for
every type `α` and encoding `enc : α ↪ List Bool`. -/
theorem SC_eq_P_iff_exists_P_eq_SCk :
    SC encBits = P encBits ↔
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {α : Type} (enc : α ↪ List Bool), P enc = SCk k₀ enc := by
  constructor
  · intro hEq
    have hCV : circuitValueBits ∈ SC encBits := SC_eq_P_iff_circuitValueBits_mem.mp hEq
    obtain ⟨k, hk⟩ := mem_SC.mp hCV
    refine ⟨max k 1, le_max_right k 1, fun enc => Set.Subset.antisymm (fun A hA => ?_)
      (SCk_subset_P (max k 1))⟩
    exact (circuitValueBits_logSpaceComplete.2 enc A hA).mem_SCk (le_max_right k 1)
      (SCk_mono (le_max_left k 1) hk)
  · rintro ⟨k₀, -, hEq⟩
    exact Set.Subset.antisymm SC_subset_P (hEq encBits ▸ SCk_subset_SC k₀)

/-- **Unconditional strict-containment disjunction**: `SC` is strictly contained in at least one of
`P` and `PolyL` on bit strings, combining `SC ⊆ P ∩ PolyL` with `P ≠ PolyL`
(`Cslib.Complexity.P_ne_PolyL`). In particular, `SC = P` forces `SC = P ⊂ PolyL`. -/
theorem SC_ssubset_P_or_SC_ssubset_PolyL :
    SC encBits ⊂ P encBits ∨ SC encBits ⊂ PolyL encBits := by
  by_cases hP : SC encBits = P encBits
  · right
    exact Set.ssubset_iff_subset_ne.mpr ⟨SC_subset_PolyL, hP.symm ▸ P_ne_PolyL⟩
  · left
    exact Set.ssubset_iff_subset_ne.mpr ⟨SC_subset_P, hP⟩

/-- **Unconditional containment `SCk k ⊆ ⋃ d, SigmaKTIME d encBits id`**: every problem in a fixed
level `SCk k` of Steve's Class lies in the linear-time alternating hierarchy `LinH`, by
Nepomnjascii's theorem (`Cslib.Complexity.TISP_subset_SigmaKTIME_linear_of_sublinear_space`). -/
theorem SCk_subset_iUnion_SigmaKTIME_id (k : ℕ) :
    SCk k encBits ⊆ ⋃ d : ℕ, SigmaKTIME d encBits id := by
  intro A hA
  obtain ⟨c, hc⟩ := mem_SCk.mp hA
  have hsub :
      A ∈ TISP encBits (fun n => (n + 1) ^ c) (fun n => ⌊(n : ℝ) ^ (1 - (1 / 2 : ℝ))⌋₊) :=
    TISP_polylog_subset_rpow (by norm_num : (0 : ℝ) < 1 - (1 / 2 : ℝ)) k hc
  obtain ⟨d, hd⟩ :=
    TISP_subset_SigmaKTIME_linear_of_sublinear_space c (by norm_num : (0 : ℝ) < 1 / 2)
  exact Set.mem_iUnion.mpr ⟨d, hd hsub⟩

/-- **Unconditional containment `SC ⊆ ⋃ d, SigmaKTIME d encBits id`**: Steve's Class is contained
in the linear-time alternating hierarchy `LinH`. -/
theorem SC_subset_iUnion_SigmaKTIME_id :
    SC encBits ⊆ ⋃ d : ℕ, SigmaKTIME d encBits id := by
  intro A hA
  obtain ⟨k, hk⟩ := mem_SC.mp hA
  exact SCk_subset_iUnion_SigmaKTIME_id k hk

/-- **Unconditional containment `SC ⊆ ATIME(id)`**: Steve's Class is contained in alternating
linear time. -/
theorem SC_subset_ATIME_id : SC encBits ⊆ ATIME encBits id := by
  intro A hA
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp (SC_subset_iUnion_SigmaKTIME_id hA)
  exact SigmaKTIME_id_subset_ATIME hd

/-! ### Part 3: Exact `o(log₂ T)` space-hierarchy threshold for time-to-space simulations -/

/-- **Exact growth-rate characterization of `S(T) = o(log₂ T)`**: for any monotone `S : ℕ → ℕ`,
`S(T)` is little-`o` of `Nat.log2 T` if and only if `S(2 ^ (c * s))` is little-`o` of `s` for every
positive integer `c`. -/
theorem littleO_log2_iff_forall_two_pow {S : ℕ → ℕ} (hS : Monotone S) :
    (∀ C : ℕ, ∀ᶠ T in atTop, C * S T + C ≤ Nat.log2 T) ↔
      (∀ c : ℕ, 1 ≤ c → ∀ C : ℕ, ∀ᶠ s in atTop, C * S (2 ^ (c * s)) + C ≤ s) := by
  constructor
  · intro h c hc C
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h (c * (C + 1)))
    filter_upwards [eventually_ge_atTop (T₀ + 1)] with s hs
    have hpow : T₀ ≤ 2 ^ (c * s) := by
      have h1 : s ≤ c * s := Nat.le_mul_of_pos_left s hc
      exact (by omega : T₀ ≤ c * s).trans Nat.lt_two_pow_self.le
    have hbound := hT₀ (2 ^ (c * s)) hpow
    rw [Nat.log2_two_pow] at hbound
    have hmul : c * (C * S (2 ^ (c * s)) + C) ≤ c * s := by
      have hr : c * (C + 1) * S (2 ^ (c * s)) + c * (C + 1) =
          c * (C * S (2 ^ (c * s)) + C) + c * S (2 ^ (c * s)) + c := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul hc
  · intro h C
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (h 1 le_rfl (2 * C + 1))
    filter_upwards [eventually_ge_atTop (2 ^ (s₀ + 1))] with T hT
    have hT_pos : 0 < T := lt_of_lt_of_le (Nat.two_pow_pos _) hT
    have hs_ge : s₀ + 1 ≤ Nat.log2 T := (Nat.le_log2 hT_pos.ne').mpr hT
    have hT_le : T ≤ 2 ^ (Nat.log2 T + 1) := Nat.lt_log2_self.le
    have hmono : S T ≤ S (2 ^ (1 * (Nat.log2 T + 1))) := by
      simpa only [one_mul] using hS hT_le
    have hbound := hs₀ (Nat.log2 T + 1) (by omega)
    have h1 : (2 * C + 1) * S T + (2 * C + 1) ≤ Nat.log2 T + 1 := by
      have := Nat.mul_le_mul_left (2 * C + 1) hmono
      omega
    nlinarith [Nat.zero_le (S T)]

/-- **Unconditional impossibility of `o(log₂ T)` deterministic time-to-space simulation**: if
`S : ℕ → ℕ` satisfies `∀ C, ∀ᶠ T, C * S T + C ≤ Nat.log2 T`, then
`DTIME encBits t ⊆ DSPACE encBits (S ∘ t)` cannot hold for all `t : ℕ → ℕ` with `∀ n, n ≤ t n`.
Witnessed directly by the linear-space diagonal language `spaceDiagonal (fun n => 4 * (n + 1))`
and configuration counting (`Cslib.Complexity.exists_mem_DTIME_of_mem_DSPACE`). -/
theorem not_DTIME_subset_DSPACE_of_littleO_log2 {S : ℕ → ℕ}
    (hS : ∀ C : ℕ, ∀ᶠ T in atTop, C * S T + C ≤ Nat.log2 T) :
    ¬ ∀ t : ℕ → ℕ, (∀ n, n ≤ t n) → DTIME encBits t ⊆ DSPACE encBits (S ∘ t) := by
  intro hSim
  let G : ℕ → ℕ := fun n => 4 * (n + 1)
  have hG1 : SpaceConstructible (fun n => n + 1) := by
    simpa only [pow_one] using spaceConstructible_succ_pow 1
  have hG : SpaceConstructible G := hG1.const_mul 4
  have hG_log : ∀ n, 4 * Nat.log2 n ≤ G n := fun n => by
    dsimp only [G]
    have := Nat.log2_le_self n
    omega
  have hD_mem_G : {x | spaceDiagonal G x = true} ∈ DSPACE encBits G :=
    setOf_spaceDiagonal_mem_DSPACE hG fun n => by
      have := hG_log n; omega
  have hD_mem_lin : {x | spaceDiagonal G x = true} ∈ DSPACE encBits (fun n => n + 1) :=
    DSPACE_mono_of_le_mul_add (C := 4) (fun n => by dsimp only [G]; omega) hD_mem_G
  obtain ⟨c, hc⟩ := exists_mem_DTIME_of_mem_DSPACE hD_mem_lin
  let t : ℕ → ℕ := fun n => (n + 2) * 2 ^ (c * (n + 1))
  have ht_ge : ∀ n, n ≤ t n := fun n => by
    dsimp only [t]
    exact (Nat.le_add_right n 2).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have hD_St : {x | spaceDiagonal G x = true} ∈ DSPACE encBits (S ∘ t) := hSim t ht_ge hc
  refine setOf_spaceDiagonal_notMem_DSPACE (G := G) (f := S ∘ t) hG_log (fun C => ?_) hD_St
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hS ((c + 3) * (C + 1)))
  filter_upwards [eventually_ge_atTop T₀] with n hn
  have ht_ge_T₀ : T₀ ≤ t n := hn.trans (ht_ge n)
  have hbound := hT₀ (t n) ht_ge_T₀
  have hlog_t : Nat.log2 (t n) ≤ (c + 3) * (n + 1) := by
    have htn_lt : t n < 2 ^ ((c + 3) * (n + 1)) := by
      have hn2 : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
      have h2n : 2 ^ (n + 2) ≤ 2 ^ (2 * (n + 1)) := Nat.pow_le_pow_right two_pos (by omega)
      have hn2' : n + 2 < 2 ^ (2 * (n + 1)) := lt_of_lt_of_le hn2 h2n
      calc t n = (n + 2) * 2 ^ (c * (n + 1)) := rfl
        _ < 2 ^ (2 * (n + 1)) * 2 ^ (c * (n + 1)) :=
            Nat.mul_lt_mul_of_pos_right hn2' (Nat.two_pow_pos _)
        _ = 2 ^ (2 * (n + 1) + c * (n + 1)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ ((c + 3) * (n + 1)) :=
            Nat.pow_le_pow_right two_pos (by ring_nf; omega)
    have htn_pos : 0 < t n := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    exact Nat.le_of_lt_succ ((Nat.log2_lt htn_pos.ne').mpr (by
      exact htn_lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_succ _))))
  have hcombined : (c + 3) * (C * (S ∘ t) n + C) ≤ (c + 3) * (n + 1) := by
    have hr : (c + 3) * (C + 1) * S (t n) + (c + 3) * (C + 1) =
        (c + 3) * (C * S (t n) + C) + (c + 3) * S (t n) + (c + 3) := by ring
    dsimp only [Function.comp_apply]
    omega
  have hle : C * (S ∘ t) n + C ≤ n + 1 := Nat.le_of_mul_le_mul_left hcombined (by omega)
  dsimp only [G]
  omega

/-- Concrete non-vacuity witness for the `o(log₂ T)` threshold: `S(T) = Nat.log2 (Nat.log2 T)`
satisfies `∀ C, ∀ᶠ T, C * S T + C ≤ Nat.log2 T`. -/
theorem littleO_log2_log2_log2 :
    ∀ C : ℕ, ∀ᶠ T in atTop, C * Nat.log2 (Nat.log2 T) + C ≤ Nat.log2 T := by
  intro C
  have hmul : ∀ᶠ m in atTop, (2 * C + 1) * Nat.log2 m ≤ m := by
    filter_upwards [Nat.eventually_mul_log_le (2 * C + 1) one_lt_two] with m hm
    rwa [Nat.log2_eq_log_two]
  obtain ⟨M, hM⟩ := eventually_atTop.mp hmul
  filter_upwards [eventually_ge_atTop (2 ^ (max M (2 * C + 1)))] with T hT
  have hpos : 0 < 2 ^ (max M (2 * C + 1)) := Nat.two_pow_pos _
  have hlog_ge : max M (2 * C + 1) ≤ Nat.log2 T := (Nat.le_log2 (by omega)).mpr hT
  have h1 := hM (Nat.log2 T) ((le_max_left M (2 * C + 1)).trans hlog_ge)
  have h2 : 2 * C + 1 ≤ Nat.log2 T := (le_max_right M (2 * C + 1)).trans hlog_ge
  nlinarith [Nat.zero_le (Nat.log2 (Nat.log2 T))]

/-- Sharpness of the `o(log₂ T)` threshold: for every `k ≥ 1`, the polylogarithmic simulation
bound `S(T) = (Nat.log2 T + 1) ^ k` does not satisfy `o(log₂ T)` (so configuration counting +
space hierarchy cannot refute `DTIME(T) ⊆ DSPACE((log₂ T + 1) ^ k)`). -/
theorem not_littleO_log2_succ_pow {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ C : ℕ, ∀ᶠ T in atTop, C * (Nat.log2 T + 1) ^ k + C ≤ Nat.log2 T := by
  intro h
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h 1)
  have hbound := hT₀ T₀ le_rfl
  have hpow : Nat.log2 T₀ + 1 ≤ (Nat.log2 T₀ + 1) ^ k := Nat.le_self_pow (by omega) _
  omega

/-! ### Part 4: Black-box reversible simulation space lower bound -/

/-- Auxiliary elementary bound: `L ≤ 2 ^ (L / 2 + 1)` for every `L : ℕ`. -/
private theorem le_two_pow_half_add_one (L : ℕ) : L ≤ 2 ^ (L / 2 + 1) := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    match L with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | L + 4 =>
      have hprev := ih (L + 2) (by omega)
      have hdiv : (L + 4) / 2 + 1 = ((L + 2) / 2 + 1) + 1 := by omega
      rw [hdiv, pow_succ']
      omega

/-- **Black-box reversible simulation space lower bound**: for any computation of time `T` and
space `S` partitioned into `q = ⌈T / β⌉` macro-blocks of length `β` (`1 ≤ S ≤ T`, `1 ≤ β ≤ T`),
any black-box reversible simulation using `p` checkpoints at least the persistent reversible
pebbling price of the `q`-vertex directed path (`Cslib.Pebbling.persistentReversiblePebblingPrice`)
requires total space `β + S * p` satisfying `S * Nat.log2 (T / S) ≤ 2 * (β + S * p)`. -/
theorem blackBoxReversibleSpace_lower_bound {S β T p : ℕ}
    (hS1 : 1 ≤ S) (hST : S ≤ T) (hβ1 : 1 ≤ β) (hβT : β ≤ T)
    (hp : persistentReversiblePebblingPrice pathDigraph ((T + β - 1) / β - 1) ≤ p) :
    S * Nat.log2 (T / S) ≤ 2 * (β + S * p) := by
  set L := Nat.log2 (T / S)
  by_cases hβ_big : S * L ≤ 2 * β
  · omega
  · push Not at hβ_big
    set q := (T + β - 1) / β
    have hq1 : 1 ≤ q := by
      dsimp only [q]
      exact (Nat.le_div_iff_mul_le hβ1).mpr (by omega)
    have hp_clog : Nat.clog 2 q + 1 ≤ p := by
      rw [persistentReversiblePebblingPrice_pathDigraph, Nat.sub_add_cancel hq1] at hp
      exact hp
    have hT_le_βq : T ≤ β * q := by
      have hdm := Nat.div_add_mod (T + β - 1) β
      have hmod := Nat.mod_lt (T + β - 1) hβ1
      dsimp only [q]
      omega
    have hL_pow : L ≤ 2 ^ (L / 2 + 1) := le_two_pow_half_add_one L
    have hβ_lt : β < S * 2 ^ (L / 2) := by
      have h1 : 2 * β < S * 2 ^ (L / 2 + 1) :=
        lt_of_lt_of_le hβ_big (Nat.mul_le_mul_left S hL_pow)
      rw [pow_succ'] at h1
      nlinarith
    have hTS_pos : 0 < T / S := (Nat.div_pos hST hS1)
    have h2L_le_T : S * 2 ^ L ≤ T :=
      (Nat.mul_le_mul_left S (Nat.log2_self_le hTS_pos.ne')).trans (Nat.mul_div_le T S)
    have hlt_q : 2 ^ (L - L / 2) < q := by
      have hS_lt : S * 2 ^ L < S * (2 ^ (L / 2) * q) := by
        calc S * 2 ^ L ≤ T := h2L_le_T
          _ ≤ β * q := hT_le_βq
          _ < (S * 2 ^ (L / 2)) * q := Nat.mul_lt_mul_of_pos_right hβ_lt hq1
          _ = S * (2 ^ (L / 2) * q) := by ring
      have h2_lt : 2 ^ L < 2 ^ (L / 2) * q := Nat.lt_of_mul_lt_mul_left hS_lt
      have hsplit : 2 ^ L = 2 ^ (L / 2) * 2 ^ (L - L / 2) := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self L 2)]
      rw [hsplit] at h2_lt
      exact Nat.lt_of_mul_lt_mul_left h2_lt
    have hq_le_clog : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog one_lt_two q
    have hhalf_lt : L - L / 2 < Nat.clog 2 q :=
      (Nat.pow_lt_pow_iff_right one_lt_two).mp (lt_of_lt_of_le hlt_q hq_le_clog)
    have hL_le_2p : L ≤ 2 * p := by omega
    have hSL : S * L ≤ 2 * (S * p) := by
      calc S * L ≤ S * (2 * p) := Nat.mul_le_mul_left S hL_le_2p
        _ = 2 * (S * p) := by ring
    omega

/-- Auxiliary bound: for every `k : ℕ`, `(Nat.log2 n + 1) ^ (2 * k) ≤ n + 1` eventually. -/
private theorem eventually_log2_succ_pow_le_succ (k : ℕ) :
    ∀ᶠ n in atTop, (Nat.log2 n + 1) ^ (2 * k) ≤ n + 1 := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 (2 * k) one_pos
      (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hreal : (((Nat.log2 n + 1) ^ (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by
    have h := hN₀ n hn
    simp only [add_zero, one_mul] at h
    rw [Nat.log2_eq_log_two]
    exact_mod_cast h
  rw [Real.rpow_one] at hreal
  have hnat : (Nat.log2 n + 1) ^ (2 * k) ≤ n := by exact_mod_cast hreal
  omega

/-- **Polylogarithmic tightness of Bennett-style reversible simulation on `SCk k`**: for every
`c ≥ 1` and `k ≥ 1`, eventually for all `n`, any black-box reversible simulation of time
`T = (n + 1) ^ c` and space `S = (Nat.log2 n + 1) ^ k` over any macro-block length `1 ≤ β ≤ T`
and checkpoint count `p` at least the persistent reversible pebbling price incurs
`c * (Nat.log2 n + 1) ^ (k + 1) ≤ 12 * (β + (Nat.log2 n + 1) ^ k * p)` total space. -/
theorem blackBoxReversibleSpace_polylog_lower_bound {c k : ℕ} (hc : 1 ≤ c) :
    ∀ᶠ n in atTop, ∀ β p : ℕ, 1 ≤ β → β ≤ (n + 1) ^ c →
      persistentReversiblePebblingPrice pathDigraph (((n + 1) ^ c + β - 1) / β - 1) ≤ p →
      c * (Nat.log2 n + 1) ^ (k + 1) ≤ 12 * (β + (Nat.log2 n + 1) ^ k * p) := by
  filter_upwards [eventually_log2_succ_pow_le_succ k, eventually_ge_atTop 4] with n hSsq hn4
    β p hβ1 hβT hp
  set S := (Nat.log2 n + 1) ^ k
  set T := (n + 1) ^ c
  have hS1 : 1 ≤ S := Nat.one_le_pow k _ (Nat.succ_pos _)
  have hSsq' : S ^ 2 ≤ n + 1 := by
    dsimp only [S]
    rw [← pow_mul, Nat.mul_comm k 2]
    exact hSsq
  have hn1_le_T : n + 1 ≤ T := Nat.le_self_pow (by omega) (n + 1)
  have hST : S ≤ T := (Nat.le_self_pow two_ne_zero S).trans (hSsq'.trans hn1_le_T)
  have hlog2_ge2 : 2 ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr (by omega)
  have h2pow_le_T : 2 ^ (c * Nat.log2 n) ≤ T := by
    rw [Nat.mul_comm c, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.log2_self_le (by omega)).trans (Nat.le_succ n)) c
  have hS_mul_le_T : S * 2 ^ (c * Nat.log2 n / 2) ≤ T := by
    refine (Nat.pow_le_pow_iff_left two_ne_zero).mp ?_
    have h2sq : (2 ^ (c * Nat.log2 n / 2)) ^ 2 ≤ 2 ^ (c * Nat.log2 n) := by
      rw [← pow_mul, Nat.mul_comm (c * Nat.log2 n / 2) 2]
      exact Nat.pow_le_pow_right two_pos (Nat.mul_div_le _ 2)
    calc (S * 2 ^ (c * Nat.log2 n / 2)) ^ 2
        = S ^ 2 * (2 ^ (c * Nat.log2 n / 2)) ^ 2 := mul_pow _ _ 2
      _ ≤ T * T := Nat.mul_le_mul (hSsq'.trans hn1_le_T) (h2sq.trans h2pow_le_T)
      _ = T ^ 2 := (sq T).symm
  have hdiv_ge : 2 ^ (c * Nat.log2 n / 2) ≤ T / S :=
    (Nat.le_div_iff_mul_le hS1).mpr (by simpa only [Nat.mul_comm] using hS_mul_le_T)
  have hlog_div : c * Nat.log2 n / 2 ≤ Nat.log2 (T / S) :=
    (Nat.le_log2 (lt_of_lt_of_le (Nat.two_pow_pos _) hdiv_ge).ne').mpr hdiv_ge
  have hbb := blackBoxReversibleSpace_lower_bound hS1 hST hβ1 hβT hp
  have hcm : c * (Nat.log2 n + 1) ≤ 6 * (c * Nat.log2 n / 2) := by
    have hcm2 : 2 ≤ c * Nat.log2 n := by nlinarith
    have h6 : 2 * (c * Nat.log2 n) ≤ 6 * (c * Nat.log2 n / 2) := by omega
    have hmul : c * (Nat.log2 n + 1) ≤ 2 * (c * Nat.log2 n) := by nlinarith
    exact hmul.trans h6
  calc c * (Nat.log2 n + 1) ^ (k + 1)
      = S * (c * (Nat.log2 n + 1)) := by dsimp only [S]; rw [pow_succ]; ring
    _ ≤ S * (6 * (c * Nat.log2 n / 2)) := Nat.mul_le_mul_left S hcm
    _ ≤ S * (6 * Nat.log2 (T / S)) := Nat.mul_le_mul_left S (Nat.mul_le_mul_left 6 hlog_div)
    _ = 6 * (S * Nat.log2 (T / S)) := by ring
    _ ≤ 6 * (2 * (β + S * p)) := Nat.mul_le_mul_left 6 hbb
    _ = 12 * (β + S * p) := by ring

end Cslib.Complexity
