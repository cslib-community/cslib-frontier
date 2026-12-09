/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.HopcroftPaulValiant
public import CslibFrontier.Computability.Pebbling.Descending
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.PebblingWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.SavitchWalk
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.DriverComputable
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleSearchCorrect
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierBounds
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierTotal
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.InitialChunkCorrect
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeDecode
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.WidthSpace
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSearchSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.FirstHalt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time-versus-space via Hopcroft–Paul–Valiant pebbling (`DTIME(t) ⊆ DSPACE(t / log₂ t)`)

This module supplies direct native `MultiTapeTM` consumers of the Hopcroft–Paul–Valiant black
pebbling upper bound [HopcroftPaulValiant1977], connecting `Cslib.Pebbling.HopcroftPaulValiant`,
`Cslib.Pebbling.Descending`, `Cslib.Reachability.Walk`, and `Turing.MultiTapePTM.BlockComputation`:

1. **Integer pebbling budget & descending-DAG evaluator:** `Cslib.Complexity.hpvPebbleBudget` turns
   the real-valued black-pebbling bound of [HopcroftPaulValiant1977] into a pure integer pebble
   budget computable natively in `O(log N)` space, yielding a generic descending-DAG evaluator
   (`Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant`) using Savitch's
   recursive pebbling walk (`Cslib.Reachability.Walk`) [Savitch1970] in space
   `O_d(|p| + N² + (N / (Nat.log2 N + 1)) * (B + Nat.log2 N + 1) + S_g)`.
2. **Classic `t / log₂ t` simulation (`DTIME(t) ⊆ DSPACE(t / log₂ t)`):** Setting dyadic block
   width `b = 2 ^ (2 * T.size / 3)` (`≈ T^(2/3)`) and horizon `q = ⌈T / b⌉` (`≈ T^(1/3)`),
   the evaluator runs on `QueryMachine` over read-only input `w`, replaying checked block intervals
   with `QueryReplay.Supplier.prepareWords` and `hpvPebbleBudget (3 * k + 1) (q + 1)` pebbles.
   Since `(q + 1)² ≤ O(b) ≤ o(T / log₂ T)` and `(q / log₂ q) · b = Θ(T / log₂ T)`, this gives an
   independent, pure-pebbling proof of `DTIME enc t ⊆ DSPACE enc (t / (log₂ t + 1))` for any
   function `t` satisfying `∀ n, n ≤ t n` (`DTIME_subset_DSPACE_div_log_via_pebbling`), without
   time-constructibility or Tree Evaluation (`O(√(t log t))`) machinery.

## Scope

* `Cslib.Complexity.DTIME_subset_DSPACE_sqrt` (in
  `CslibFrontier/Computability/Complexity/Classes/TimeSpace/Williams.lean`) establishes the stronger
  `O(√(t log t))` inclusion via packed Tree Evaluation ([Williams2025]); this module preserves the
  classic Hopcroft–Paul–Valiant pure-pebbling path (`O(t / log₂ t)`) [HopcroftPaulValiant1977] and
  completes the descending-DAG stack (`Descending` / `PebblingWords` / `SavitchWalk`) with native
  `ComputableInSpace` and `MultiTapeTM` theorems.
* Time-constructibility of `t` is not assumed: `BlockComputation.Driver` guesses candidate runtime
  bounds directly from `w.length`.

## Main definitions

* `Cslib.Complexity.hpvPebbleBudget`: pure integer pebble budget for descending DAGs.
* `Cslib.Complexity.hpvBlockWidth`, `Cslib.Complexity.hpvHorizon`,
  `Cslib.Complexity.hpvParameters`: dyadic block width `2 ^ (2 * T.size / 3)` and horizon `⌈T / b⌉`.
* `Cslib.Complexity.hpvEvaluator`: `ScheduleSearch.Evaluator` replaying block intervals along a
  Hopcroft–Paul–Valiant pebbling walk.

## Main results

* `Cslib.Complexity.blackPebblable_descending_hpvPebbleBudget`: every vertex of a descending
  in-degree-`≤ d` DAG is black-pebblable with `hpvPebbleBudget d N` pebbles.
* `Cslib.Complexity.computableInSpace_eval_descending_of_hopcroftPaulValiant`: generic native
  `ComputableInSpace` evaluation of descending DAGs in Hopcroft–Paul–Valiant space.
* `Cslib.Complexity.DTIME_subset_DSPACE_div_log_via_pebbling`: pure-pebbling simulation
  `DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1))` whenever `∀ n, n ≤ t n`.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977].
* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape
  complexities*][Savitch1970].
* [R. R. Williams, *Simulating Time With Square-Root Space*][Williams2025].
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace
open Turing.MultiTapePTM.BlockComputation

namespace Cslib.Complexity

open Cslib.Pebbling Cslib.Reachability

/-! ### Integer pebbling budget and Hopcroft–Paul–Valiant bridge -/

/-- Pure integer pebble budget matching Hopcroft–Paul–Valiant's `O(d² N / log₂ N)` bound while
staying capped at `N` (`0` when `N < 2` or `d = 0`). -/
def hpvPebbleBudget (d N : ℕ) : ℕ :=
  min N (d * (2 * d + 10) * N / Nat.log2 N)

theorem hpvPebbleBudget_eq (d N : ℕ) :
    hpvPebbleBudget d N = min N (d * (2 * d + 10) * N / Nat.log2 N) := by
  rw [hpvPebbleBudget]

theorem hpvPebbleBudget_le (d N : ℕ) : hpvPebbleBudget d N ≤ N := by
  rw [hpvPebbleBudget_eq]
  exact Nat.min_le_left _ _

theorem hpvPebbleBudget_le_div_log2 (d N : ℕ) :
    hpvPebbleBudget d N ≤ d * (2 * d + 10) * N / Nat.log2 N := by
  rw [hpvPebbleBudget_eq]
  exact Nat.min_le_right _ _

/-- Relating `Nat.log2 N` and `Nat.log2 N + 1`: for every `d` and `N`,
`hpvPebbleBudget d N ≤ 2 * d * (2 * d + 10) * (N / (Nat.log2 N + 1)) + d * (2 * d + 10)`. -/
theorem hpvPebbleBudget_le_mul_div (d N : ℕ) :
    hpvPebbleBudget d N ≤
      2 * d * (2 * d + 10) * (N / (Nat.log2 N + 1)) + d * (2 * d + 10) := by
  rcases lt_or_ge N 2 with hN2 | hN2
  · have hdiv : hpvPebbleBudget d N ≤ 1 := (hpvPebbleBudget_le d N).trans (by omega)
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [hpvPebbleBudget_eq]
    · have : 1 ≤ d * (2 * d + 10) := by nlinarith
      omega
  · have hpow1 : 2 ^ 1 ≤ N := by omega
    have hsz : 2 ≤ N.size := Nat.lt_size.mpr hpow1
    have hlog_pos : 1 ≤ Nat.log2 N := by rw [Nat.log2_eq_size_sub_one]; omega
    set L := Nat.log2 N
    set q := N / (L + 1)
    set r := N % (L + 1)
    have hmod : r < L + 1 := Nat.mod_lt N (by omega)
    have hdecomp : N = (L + 1) * q + r := (Nat.div_add_mod N (L + 1)).symm
    have hN_le : N ≤ (2 * q + 1) * L := by
      have : (L + 1) * q ≤ (2 * L) * q := Nat.mul_le_mul_right q (by omega)
      nlinarith
    have hmul_le : d * (2 * d + 10) * N ≤ L * (d * (2 * d + 10) * (2 * q + 1)) := by
      calc
        d * (2 * d + 10) * N ≤ d * (2 * d + 10) * ((2 * q + 1) * L) :=
          Nat.mul_le_mul_left _ hN_le
        _ = L * (d * (2 * d + 10) * (2 * q + 1)) := by ring
    have hdiv_le : d * (2 * d + 10) * N / L ≤ d * (2 * d + 10) * (2 * q + 1) :=
      Nat.div_le_of_le_mul hmul_le
    refine (hpvPebbleBudget_le_div_log2 d N).trans (hdiv_le.trans_eq ?_)
    ring

/-- `Nat.log2` is natively computable in linear encoded-input space. -/
private theorem natLog2_inSpace :
    ComputableInSpace Nat.log2 encNat encNat (fun n => (encNat n).length) :=
  (budget_natPred natSize).of_enc_eq fun n => by rw [Nat.log2_eq_size_sub_one]

/-- `hpvPebbleBudget d` is natively computable in linear encoded-input space. -/
theorem hpvPebbleBudget_inSpace (d : ℕ) :
    ComputableInSpace (hpvPebbleBudget d) encNat encNat (fun N => (encNat N).length) := by
  have hid : ComputableInSpace (fun N : ℕ => N) encNat encNat (fun N => (encNat N).length) :=
    of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hnum := budget_natMul (budget_const (d * (2 * d + 10))) hid
  have hdiv := budget_natDiv hnum natLog2_inSpace
  have hcmp := budget_natLt hid hdiv
  exact (budget_ite hcmp hid hdiv).of_enc_eq fun N => congrArg encNat (by
    rcases lt_trichotomy N (d * (2 * d + 10) * N / Nat.log2 N) with hlt | heq | hgt
    · rw [hpvPebbleBudget_eq, min_def, ite_eq_left hlt.le]
      simp only [decide_eq_true_eq, ite_eq_left hlt]
    · rw [hpvPebbleBudget_eq, min_def, ← heq, ite_eq_left le_rfl]
      simp only [decide_eq_true_eq, lt_irrefl, ↓reduceIte]
    · rw [hpvPebbleBudget_eq, min_def, ite_eq_right (not_le_of_gt hgt)]
      simp only [decide_eq_true_eq, ite_eq_right (not_lt_of_gt hgt)])

/-- Bridge from Hopcroft–Paul–Valiant's real-valued bound to `BlackPebblable` at integer budget
`hpvPebbleBudget d N` on descending in-degree-`≤ d` DAGs (`1 ≤ d`, `2 ≤ N`). -/
theorem blackPebblable_descending_hpvPebbleBudget {d N : ℕ} (hd1 : 1 ≤ d) (hN : 2 ≤ N)
    {child : ℕ → Fin d → ℕ} (hchild : ∀ i, 0 < i → ∀ a, child i a < i) (v : Fin N) :
    BlackPebblable (Descending.graph child) (hpvPebbleBudget d N) v := by
  have hG : WellFounded (Descending.graph (N := N) child).Adj :=
    Descending.wellFounded_graph child hchild
  have hd : ∀ u : Fin N, {x | (Descending.graph child).Adj x u}.ncard ≤ d :=
    Descending.ncard_graph_adj_le child
  have hn : 2 ≤ Fintype.card (Fin N) := by simpa only [Fintype.card_fin] using hN
  have hreal := blackPebblingPrice_hopcroftPaulValiant hG hd1 hd hn v
  rw [Fintype.card_fin] at hreal
  have hcap : blackPebblingPrice (Descending.graph child) v ≤ N := by
    simpa only [Fintype.card_fin] using blackPebblingPrice_le_fintypeCard hG v
  have hlog_pos : 1 ≤ Nat.log2 N := by
    have hpow : 2 ^ 1 ≤ N := by omega
    have hsz : 2 ≤ N.size := Nat.lt_size.mpr hpow
    rw [Nat.log2_eq_size_sub_one]; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_le : (Nat.log2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hNpos, Real.rpow_natCast]
    exact_mod_cast Nat.log2_self_le (by omega : N ≠ 0)
  have hlog_rpos : (0 : ℝ) < Nat.log2 N := by exact_mod_cast hlog_pos
  have hdiv_le : ((d * (2 * d + 10) * N : ℕ) : ℝ) / Real.logb 2 (N : ℝ) ≤
      ((d * (2 * d + 10) * N : ℕ) : ℝ) / (Nat.log2 N : ℝ) :=
    div_le_div_of_nonneg_left (by exact_mod_cast Nat.zero_le _) hlog_rpos hlog_le
  have hmul_real : ((blackPebblingPrice (Descending.graph child) v * Nat.log2 N : ℕ) : ℝ) ≤
      ((d * (2 * d + 10) * N : ℕ) : ℝ) := by
    push_cast at hdiv_le ⊢
    exact (le_div_iff₀ hlog_rpos).mp (hreal.trans hdiv_le)
  have hnat_div : blackPebblingPrice (Descending.graph child) v ≤
      d * (2 * d + 10) * N / Nat.log2 N :=
    (Nat.le_div_iff_mul_le hlog_pos).mpr (Nat.cast_le.mp hmul_real)
  have hbud : blackPebblingPrice (Descending.graph child) v ≤ hpvPebbleBudget d N :=
    le_min hcap hnat_div
  exact (blackPebblable_blackPebblingPrice (blackPebblable_fintypeCard hG v)).mono hbud

/-! ### Generic Hopcroft–Paul–Valiant evaluator for descending DAGs -/

private theorem diffIndex_le_length (u v : List Bool) :
    Descending.diffIndex u v ≤ u.length := by
  unfold Descending.diffIndex
  cases hf : (List.range u.length).find? fun i => u.getD i false != v.getD i false with
  | none => exact le_rfl
  | some j => exact (List.mem_range.mp (List.mem_of_find?_eq_some hf)).le

private theorem lookup_eq_of_joint_walk {d : ℕ} (edge : List Bool → List Bool → Bool)
    (child : ℕ → Fin d → ℕ) (gates : ℕ → (Fin d → List Bool) → List Bool)
    (source : List Bool) (pebbles N : ℕ)
    (value : ℕ → List Bool)
    (hchild : ∀ i, 0 < i → ∀ a, child i a < i)
    (hzero : value 0 = source)
    (hsucc : ∀ i, 0 < i → i < N → value i = gates i fun a => value (child i a))
    (edge_eq : edge = wordStep (Descending.ready child) pebbles)
    {v : Fin N}
    (hreach : Reachability.reach edge N N (List.replicate N false)
      (Cslib.BitString.indicatorList {v}) = true) :
    let initS : Walk.State × List (ℕ × List Bool) :=
      ((List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]), [])
    let stepFn : Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
      fun (st, tbl) =>
        let st' := Walk.step edge N st
        (st', Descending.tableStep child gates source pebbles st.1 st'.1 tbl)
    (((stepFn^[2 ^ (N + 1) - 1] initS).2).lookup (v : ℕ)) = some (value v) := by
  intro initS stepFn
  let ws : ℕ → List Bool := fun j =>
    ((Walk.step edge N)^[j] (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)])).1
  let ts : ℕ → List (ℕ × List Bool) := fun j => (stepFn^[j] initS).2
  have hfst (j : ℕ) : (stepFn^[j] initS).1 =
      (Walk.step edge N)^[j]
        (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  refine Descending.lookup_eq_of_tableStep (s := pebbles) child gates source hchild hzero hsucc
    ws ts (2 ^ (N + 1) - 1) (fun j _ => ?_) rfl (fun j _ => ?_) rfl (fun j _ => ?_) ?_
  · have hw := Walk.width_iterate edge (w := N)
      (s := (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]))
      ⟨List.length_replicate, by simp⟩ j
    exact hw.1
  · subst edge_eq
    have he := Walk.eq_or_edge_iterate
      (d := N) (u := List.replicate N false) (v := Cslib.BitString.indicatorList {v})
      List.length_replicate (Cslib.BitString.length_indicatorList _) hreach j
    exact he.imp Eq.symm id
  · dsimp only [ws, ts]
    rw [Function.iterate_succ_apply']
    dsimp only [stepFn]
    rw [hfst j, Function.iterate_succ_apply']
  · dsimp only [ws]
    rw [Walk.iterate_step_run]

private theorem holds_joint_walk {d : ℕ} (edge : List Bool → List Bool → Bool)
    (child : ℕ → Fin d → ℕ) (gates : ℕ → (Fin d → List Bool) → List Bool)
    (source : List Bool) (pebbles N : ℕ) (value : ℕ → List Bool)
    (hchild : ∀ i, 0 < i → ∀ a, child i a < i)
    (hzero : value 0 = source)
    (hsucc : ∀ i, 0 < i → i < N → value i = gates i fun a => value (child i a))
    (edge_eq : edge = wordStep (Descending.ready child) pebbles)
    {v : Fin N}
    (hreach : Reachability.reach edge N N (List.replicate N false)
      (Cslib.BitString.indicatorList {v}) = true) (j : ℕ) :
    let initS : Walk.State × List (ℕ × List Bool) :=
      ((List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]), [])
    let stepFn : Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
      fun (st, tbl) =>
        let st' := Walk.step edge N st
        (st', Descending.tableStep child gates source pebbles st.1 st'.1 tbl)
    Descending.Holds (N := N) value
      (Cslib.BitString.supportOfList N
        (((Walk.step edge N)^[j]
          (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)])).1))
      ((stepFn^[j] initS).2) ∧
    ((stepFn^[j] initS).2).length ≤ pebbles := by
  intro initS stepFn
  have hfst (k : ℕ) : (stepFn^[k] initS).1 =
      (Walk.step edge N)^[k]
        (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  induction j with
  | zero =>
    refine ⟨?_, Nat.zero_le _⟩
    simpa [initS, ← Cslib.BitString.indicatorList_empty] using Descending.holds_nil
  | succ j ih =>
    have hw1 := (Walk.width_iterate edge (w := N)
      (s := (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]))
      ⟨List.length_replicate, by simp⟩ j).1
    have hw2 := (Walk.width_iterate edge (w := N)
      (s := (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)]))
      ⟨List.length_replicate, by simp⟩ (j + 1)).1
    have he : (((Walk.step edge N)^[j]
        (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)])).1 =
        ((Walk.step edge N)^[j + 1]
          (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)])).1) ∨
        wordStep (Descending.ready child) pebbles
          ((Walk.step edge N)^[j]
            (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)])).1
          ((Walk.step edge N)^[j + 1]
            (List.replicate N false, [(Cslib.BitString.indicatorList {v}, N)])).1 = true := by
      have hed := Walk.eq_or_edge_iterate
        (d := N) (u := List.replicate N false) (v := Cslib.BitString.indicatorList {v})
        List.length_replicate (Cslib.BitString.length_indicatorList _) hreach j
      subst edge_eq
      exact hed.imp Eq.symm id
    rw [Function.iterate_succ_apply' (Walk.step edge N) j] at hw2 he
    have hstep_snd : (stepFn^[j + 1] initS).2 =
        Descending.tableStep child gates source pebbles (stepFn^[j] initS).1.1
          (Walk.step edge N (stepFn^[j] initS).1).1 (stepFn^[j] initS).2 :=
      congrArg Prod.snd (Function.iterate_succ_apply' stepFn j initS)
    rw [hstep_snd, hfst j, Function.iterate_succ_apply']
    exact ⟨Descending.holds_tableStep_of_wordStep child gates source hchild hzero hsucc
      hw1 hw2 he ih.1, Descending.length_tableStep_le child gates source ih.2⟩

private theorem length_encTable_bound {N : ℕ} (value : ℕ → List Bool)
    {C : Finset (Fin N)} {tbl : List (ℕ × List Bool)}
    (hholds : Descending.Holds value C tbl) {B : ℕ}
    (hB : ∀ i < N, (value i).length ≤ B) :
    (Descending.encTable tbl).length ≤ tbl.length * (4 * N.size + 2 * B + 3) := by
  refine (length_encList_le (encProd encNat encBits) tbl (b := 2 * N.size + B + 1)
    fun q hq => ?_).trans_eq (by ring)
  obtain ⟨v, _, hv⟩ := (hholds.mem_keys q.1).1 (List.mem_map_of_mem hq)
  have hval := hholds.value_eq q hq
  have hq1 : (encNat q.1).length ≤ N.size := by
    rw [← hv]
    exact (length_encNat_mono (Nat.le_of_lt v.isLt)).trans (by rw [length_encNat_eq_size])
  have hq2 : (encBits q.2).length ≤ B := by
    rw [hval, encBits_apply, ← hv]; exact hB v v.isLt
  rw [length_encProd]
  omega

private abbrev IndState := ℕ × ℕ × List Bool

private noncomputable def encIndState : IndState ↪ List Bool :=
  encProd encNat (encProd encNat encBits)

private def indStep (s : IndState) : IndState :=
  (s.1, s.2.1 + 1, s.2.2 ++ [decide (s.2.1 = s.1)])

private theorem iterate_indStep (t k : ℕ) :
    indStep^[k] (t, 0, []) = (t, k, List.ofFn fun i : Fin k => decide (i.val = t)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, indStep, List.ofFn_succ_last]
    rfl

private theorem indStep_inSpace :
    ComputableInSpace indStep encIndState encIndState (fun s => (encIndState s).length) := by
  have ht := fst encNat (encProd encNat encBits)
  have hrest := snd encNat (encProd encNat encBits)
  have hidx := hrest.fst'
  have hacc := hrest.snd'
  have hbit : ComputableInSpace (fun s : IndState => [decide (s.2.1 = s.1)])
      encIndState encBits (fun s => (encIndState s).length) :=
    (budget_natEq hidx ht).of_enc_eq fun _ => rfl
  have happ : ComputableInSpace (fun s : IndState => s.2.2 ++ [decide (s.2.1 = s.1)])
      encIndState encBits (fun s => (encIndState s).length) :=
    (hacc.append (encD := encBits) (g := fun s : IndState => s.2.2 ++ [decide (s.2.1 = s.1)])
      hbit fun s => by simp only [encBits_apply]).weaken (.add (.refl _) (.refl _))
  exact (budget_prod ht (budget_prod (budget_natSucc hidx) happ)).of_enc_eq fun _ => rfl

private theorem singletonWord_inSpace :
    ComputableInSpace (fun q : ℕ × ℕ => List.ofFn fun i : Fin q.1 => decide (i.val = q.2))
      (encProd encNat encNat) encBits
      fun q => q.1 + (encProd encNat encNat q).length + 1 := by
  have hn := fst encNat encNat
  have ht := snd encNat encNat
  have hinit := budget_prod ht (budget_prod (budget_const (encB := encNat) 0)
    (budget_const (encB := encBits) []))
  have hbound (q : ℕ × ℕ) (k : ℕ) (hk : k ≤ q.1) :
      (encIndState (indStep^[k] (q.2, 0, []))).length ≤
        3 * (q.1 + (encProd encNat encNat q).length + 1) := by
    rw [iterate_indStep, encIndState, length_encProd, length_encProd, encBits_apply,
      List.length_ofFn]
    have hk_le := length_encNat_mono hk
    simp only [length_encProd] at *
    omega
  have hiter := ComputableInSpace.iterate hn hinit indStep_inSpace hbound hbound
  refine (hiter.snd'.snd'.weaken (.of_le_linear 12 12 fun q => ?_)).of_enc_eq fun q => ?_
  · simp only [length_encProd]; omega
  · rw [iterate_indStep]

private theorem replicate_false_eq_ofFn (n : ℕ) :
    List.replicate n false = List.ofFn fun i : Fin n => decide (i.val = n) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  rw [List.getElem_replicate, List.getElem_ofFn]
  have hne : j ≠ n := by simp only [List.length_replicate] at hj; omega
  exact (decide_eq_false hne).symm

private theorem indicatorSingleton_eq_ofFn {n t : ℕ} (ht : t < n) :
    Cslib.BitString.indicatorList {⟨t, ht⟩} =
      List.ofFn fun i : Fin n => decide (i.val = t) := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [Cslib.BitString.indicatorList, List.getElem_ofFn, Finset.mem_singleton, Fin.ext_iff]

private def unaryStep (u : List Bool) : List Bool := true :: u

private theorem iterate_unaryStep (k : ℕ) (u : List Bool) :
    unaryStep^[k] u = List.replicate k true ++ u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]; rfl

private theorem unaryStep_inSpace :
    ComputableInSpace unaryStep encBits encBits fun u => (encBits u).length + 1 :=
  ((const (encB := encBits) [true]).append (encD := encBits) (g := unaryStep)
    (budget_id (.refl _)) fun u => by simp only [unaryStep, encBits_apply]; rfl).weaken
    ⟨2, fun _ => by simp only [encBits_apply]; omega⟩

private theorem natToUnary_inSpace :
    ComputableInSpace (fun n : ℕ => n) encNat encUnary fun n => n + (encNat n).length + 1 := by
  have hid : ComputableInSpace (fun n : ℕ => n) encNat encNat fun n => (encNat n).length :=
    budget_id (.refl _)
  have hstate (n k : ℕ) (hk : k ≤ n) :
      (encBits (unaryStep^[k] [])).length ≤ n := by
    rw [iterate_unaryStep, List.append_nil, encBits_apply, List.length_replicate]
    exact hk
  have hiter := ComputableInSpace.iterate (step := unaryStep) hid (const [])
    unaryStep_inSpace (Q := fun n => n + 1) (B := fun n => n)
    (fun n k hk => by simpa only [encBits_apply] using Nat.add_le_add_right (hstate n k hk) 1)
    hstate
  refine (hiter.weaken (.of_le_linear 4 4 fun n => by omega)).of_enc_eq fun n => ?_
  rw [iterate_unaryStep, List.append_nil, encUnary_apply, encBits_apply]

private theorem budget_pi {α Index Value : Type} [Fintype Index]
    {encIn : α ↪ List Bool} {enc : Value ↪ List Bool} {values : α → Index → Value} {Bs : α → ℕ}
    (hIn : (fun a => (encIn a).length) ≼ Bs)
    (hvalues : ∀ i, ComputableInSpace (fun a => values a i) encIn enc Bs) :
    ComputableInSpace values encIn (encPi enc) Bs := by
  classical
  choose T hT using fun i => (hvalues i).exists_inO
  refine (of_inO (ComputableInO.pi hT)).weaken (hIn.add ⟨Fintype.card Index, fun a => ?_⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

private theorem lookup_length_le_encTable (t : List (ℕ × List Bool)) (k : ℕ) :
    ((t.lookup k).getD []).length ≤ (Descending.encTable t).length := by
  cases hl : t.lookup k with
  | none => simp
  | some w =>
    have hmem := List.mem_of_lookup_eq_some hl
    have hle : ((encProd encNat encBits) (k, w)).length ≤ (Descending.encTable t).length :=
      length_le_encList_of_mem _ hmem
    simp only [Option.getD_some, length_encProd, encBits_apply] at hle ⊢
    omega

/-- Parameter pair `(input, pebbles)` for descending-DAG pebbling walks. -/
private structure DagParam (α : Type) where
  /-- Outer problem instance. -/
  input : α
  /-- Pebble budget `s`. -/
  pebbles : ℕ

/-- Right-nested `encProd` layout for `DagParam α`: `encProd encP encNat` in field order
`(input, pebbles)`, with `pebbles` in binary (`encNat`). Bit-for-bit identical to the former
private tuple encoding. -/
private enc_structure encDagParam (α : Type) (encP : α ↪ List Bool) : DagParam α where
  input : encP,
  pebbles : encNat

/-- Joint walk-and-table state `(param, width, walk, table)` for descending-DAG evaluation. -/
private structure DagRT (α : Type) where
  /-- Outer instance and pebble budget `(input, pebbles)`. -/
  param : DagParam α
  /-- Number of DAG nodes `N` (encoded in unary). -/
  width : ℕ
  /-- Current Savitch pebbling-walk state. -/
  walk : Walk.State
  /-- Currently pebbled `(vertex, value)` table. -/
  table : List (ℕ × List Bool)

/-- Right-nested `encProd` layout for `DagRT α`:
`encProd (encDagParam α encP) (encProd encUnary (encProd Walk.encState Descending.encTable))` in
field order `(param, width, walk, table)`, with `width` in unary (`encUnary`). Purely private
flattened helper layout; no public encoded words change. -/
private enc_structure encDagRT (α : Type) (encP : α ↪ List Bool) : DagRT α where
  param : (encDagParam α encP),
  width : encUnary,
  walk : Walk.encState,
  table : Descending.encTable

private instance {α : Type} [Inhabited α] : Inhabited (DagRT α) :=
  ⟨⟨⟨default, 0⟩, 0, ([], []), []⟩⟩

/-- Intermediate joint-step pair `(prev, nextWalk)` pairing the pre-step `DagRT` state with the
post-step `Walk.State` produced by `Walk.roundStep`. -/
private structure DagY (α : Type) where
  /-- Pre-step walk-and-table state. -/
  prev : DagRT α
  /-- Next `Walk.State` produced by one Savitch walk step. -/
  nextWalk : Walk.State

/-- Right-nested `encProd` layout for `DagY α`: `encProd (encDagRT α encP) Walk.encState` in field
order `(prev, nextWalk)`. Purely private flattened helper layout; no public encoded words
change. -/
private enc_structure encDagY (α : Type) (encP : α ↪ List Bool) : DagY α where
  prev : (encDagRT α encP),
  nextWalk : Walk.encState

private noncomputable def dagRoundMid {α : Type} (edge : DagParam α → List Bool → List Bool → Bool)
    (x : DagRT α) : DagY α :=
  ⟨x, (Walk.roundStep edge ((x.param, x.width), x.walk)).2⟩

private noncomputable def dagRoundSpace {α : Type} (encP : α ↪ List Bool)
    (Se : DagParam α × List Bool × List Bool → ℕ) (x : DagRT α) : ℕ :=
  (encDagRT α encP x).length + (Walk.topLevel x.walk + 1) * (Walk.topLevel x.walk + x.width + 1) +
    Reachability.edgeMax Se x.param x.width

private noncomputable def dagUpdate {α : Type} {d : ℕ} (child : α → ℕ → Fin d → ℕ)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (y : DagY α) : DagRT α :=
  let p := y.prev.param.input
  let s := y.prev.param.pebbles
  let u := y.prev.walk.1
  let v := y.nextWalk.1
  ⟨y.prev.param, y.prev.width, y.nextWalk,
    Descending.tableStep (child p) (gates p) (source p) s u v y.prev.table⟩

private noncomputable def dagJointStep {α : Type} {d : ℕ}
    (edge : DagParam α → List Bool → List Bool → Bool) (child : α → ℕ → Fin d → ℕ)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (x : DagRT α) : DagRT α :=
  dagUpdate child gates source (dagRoundMid edge x)

private theorem dagJointStep_eq {α : Type} {d : ℕ}
    (edge : DagParam α → List Bool → List Bool → Bool) (child : α → ℕ → Fin d → ℕ)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (param : DagParam α) (width : ℕ) (walk : Walk.State) (tbl : List (ℕ × List Bool)) :
    dagJointStep edge child gates source ⟨param, width, walk, tbl⟩ =
      ⟨param, width, Walk.step (edge param) width walk,
        Descending.tableStep (child param.input) (gates param.input) (source param.input)
          param.pebbles walk.1 (Walk.step (edge param) width walk).1 tbl⟩ := rfl

private theorem dagRoundMid_inSpace {α : Type} {encP : α ↪ List Bool}
    {edge : DagParam α → List Bool → List Bool → Bool}
    {Te Se : DagParam α × List Bool × List Bool → ℕ}
    (hedge : ComputableInO (fun (p, u, v) => edge p u v)
      (Reachability.encEdgeArgs (encDagParam α encP)) encBool Te Se) :
    ComputableInSpace (dagRoundMid edge) (encDagRT α encP) (encDagY α encP)
      (dagRoundSpace encP Se) := by
  have hround_step := Walk.computableInSpace_roundStep (encP := encDagParam α encP)
    (edge := edge) hedge
  have hrt : ComputableInSpace (fun x : DagRT α => x) (encDagRT α encP) (encDagRT α encP)
      (dagRoundSpace encP Se) :=
    budget_id (.of_le fun x => by simp only [dagRoundSpace]; omega)
  have hround_in := budget_prod
    (budget_prod (encDagRT_param_budget α encP hrt) (encDagRT_width_budget α encP hrt))
    (encDagRT_walk_budget α encP hrt)
  have hnext := snd' (budget_comp hround_step hround_in ⟨2, fun x => by
    have hl : (Walk.encRound (encDagParam α encP) ((x.param, x.width), x.walk)).length ≤
        2 * (encDagRT α encP x).length := by
      simp only [Walk.encRound, encDagRT_apply, encDagRTFields, length_encProd, encUnary_apply,
        List.length_replicate]
      omega
    simp only [dagRoundSpace]
    omega⟩)
  exact encDagY_mk_budget α encP hrt hnext

private theorem dagUpdate_inSpace {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (child : α → ℕ → Fin d → ℕ) (gates : α → ℕ → (Fin d → List Bool) → List Bool)
    (source : α → List Bool) (Sg : α → ℕ)
    (hchild_in : ∀ a, ComputableInSpace (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpace source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpace
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    ComputableInSpace (dagUpdate child gates source) (encDagY α encP) (encDagRT α encP)
      fun y => (encDagY α encP y).length + Sg y.prev.param.input + 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
  let Sy : DagY α → ℕ := fun y => (encDagY α encP y).length + Sg y.prev.param.input + 1
  have hidY : ComputableInSpace (fun y : DagY α => y) (encDagY α encP) (encDagY α encP) Sy :=
    budget_id (.of_le fun _ => by simp only [Sy]; omega)
  have hprev := encDagY_prev_budget α encP hidY
  have hnext := encDagY_nextWalk_budget α encP hidY
  have hparam := encDagRT_param_budget α encP hprev
  have hw := encDagRT_width_budget α encP hprev
  have hst := encDagRT_walk_budget α encP hprev
  have htbl := encDagRT_table_budget α encP hprev
  have hp := encDagParam_input_budget α encP hparam
  have hs := encDagParam_pebbles_budget α encP hparam
  have hu := fst' hst
  have hv := fst' hnext
  have hi := Descending.budget_diffIndex hu hv
  have hi0 := budget_natIsZero hi
  have hp_len_le (y : DagY α) : (encP y.prev.param.input).length ≤ (encDagY α encP y).length :=
    (encDagParam_input_length_le α encP y.prev.param).trans
      ((encDagRT_param_length_le α encP y.prev).trans (encDagY_prev_length_le α encP y))
  have hi_len_le (y : DagY α) :
      (encNat (Descending.diffIndex y.prev.walk.1 y.nextWalk.1)).length ≤
        (encDagY α encP y).length := by
    have h1 := (length_encNat_mono (diffIndex_le_length y.prev.walk.1 y.nextWalk.1)).trans
      (length_encNat_le_self _)
    have hu_le : y.prev.walk.1.length ≤ (encDagY α encP y).length := by
      have hw_le := (encDagRT_walk_length_le α encP y.prev).trans (encDagY_prev_length_le α encP y)
      simp only [Walk.encState, length_encProd, encBits_apply] at hw_le
      omega
    exact h1.trans hu_le
  have hsrc := budget_comp hsource_in hp (.of_le fun y => by
    have := hp_len_le y; simp only [Sy]; omega)
  have hchild_y : ∀ a : Fin d, ComputableInSpace
      (fun y : DagY α =>
        child y.prev.param.input (Descending.diffIndex y.prev.walk.1 y.nextWalk.1) a)
      (encDagY α encP) encNat Sy := fun a =>
    budget_comp (hchild_in a) (budget_prod hp hi) ⟨4, fun y => by
      have := hp_len_le y; have := hi_len_le y; simp only [Sy, length_encProd]; omega⟩
  have hchildVal : ∀ a : Fin d, ComputableInSpace
      (fun y : DagY α => (y.prev.table.lookup (child y.prev.param.input
        (Descending.diffIndex y.prev.walk.1 y.nextWalk.1) a)).getD [])
      (encDagY α encP) encBits Sy := fun a => Descending.budget_lookup htbl (hchild_y a)
  have hchildVals := budget_pi (.of_le fun y => by simp only [Sy]; omega) hchildVal
  have hgates_y : ComputableInSpace
      (fun y : DagY α => gates y.prev.param.input (Descending.diffIndex y.prev.walk.1 y.nextWalk.1)
        fun a => (y.prev.table.lookup (child y.prev.param.input
          (Descending.diffIndex y.prev.walk.1 y.nextWalk.1) a)).getD [])
      (encDagY α encP) encBits Sy := by
    refine budget_comp hgates_in (budget_prod hp (budget_prod hi hchildVals))
      ⟨8 * d + 12, fun y => ?_⟩
    have htbl_le : (Descending.encTable y.prev.table).length ≤ (encDagY α encP y).length :=
      (encDagRT_table_length_le α encP y.prev).trans (encDagY_prev_length_le α encP y)
    have hpi_le : (encPi encBits (fun a : Fin d =>
        (y.prev.table.lookup (child y.prev.param.input
          (Descending.diffIndex y.prev.walk.1 y.nextWalk.1) a)).getD [])).length ≤
        d * (2 * (Descending.encTable y.prev.table).length + 1) := by
      change (encList encBits (List.ofFn _)).length ≤ _
      have hl := length_encList_le encBits
        (List.ofFn (fun i : Fin (Fintype.card (Fin d)) => (y.prev.table.lookup
          (child y.prev.param.input (Descending.diffIndex y.prev.walk.1 y.nextWalk.1)
            ((Fintype.equivFin (Fin d)).symm i))).getD []))
        (b := (Descending.encTable y.prev.table).length) fun q hq => by
          obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hq
          rw [encBits_apply]
          exact lookup_length_le_encTable _ _
      simpa only [List.length_ofFn, Fintype.card_fin] using hl
    have hmul : d * (2 * (Descending.encTable y.prev.table).length + 1) ≤
        2 * d * (encDagY α encP y).length + d := by
      calc
        d * (2 * (Descending.encTable y.prev.table).length + 1)
            ≤ d * (2 * (encDagY α encP y).length + 1) := Nat.mul_le_mul_left d (by omega)
        _ = 2 * d * (encDagY α encP y).length + d := by ring
    have h1 := hp_len_le y
    have h2 := hi_len_le y
    simp only [Sy, length_encProd]
    nlinarith
  have hentry := budget_ite hi0 hsrc hgates_y
  have hu_eq_v : ComputableInSpace (fun y : DagY α => decide (y.prev.walk.1 = y.nextWalk.1))
      (encDagY α encP) encBool Sy :=
    budget_comp_lin (of_inO ComputableInO.eqWords) (.of_le_linear 1 1 fun _ => by
      simp only [length_encProd, encBits_apply]; omega) (budget_prod hu hv)
  have hget_diff := Descending.budget_getD_diffIndex hu hv
  have herase := Descending.budget_erase htbl hi
  have hlen_lt := budget_natLt (budget_length htbl) hs
  have hcons := budget_cons (budget_prod hi hentry) htbl
  refine (encDagRT_mk_budget α encP hparam hw hnext (budget_ite hu_eq_v htbl
    (budget_ite hget_diff herase (budget_ite hlen_lt hcons htbl)))).of_enc_eq fun y => ?_
  refine congrArg (encDagRT α encP) (congrArg (DagRT.mk y.prev.param y.prev.width y.nextWalk) ?_)
  simp only [Descending.tableStep, Descending.entry, decide_eq_true_eq,
    show (default : List Bool) = [] from rfl]

private noncomputable def dagEdgeSpace {α : Type} (encP : α ↪ List Bool) (Sg : α → ℕ)
    (q : DagParam α × List Bool × List Bool) : ℕ :=
  (encProd (encDagParam α encP) (encProd encBits encBits) q).length +
    ((encProd (encDagParam α encP) encNat (q.1, Descending.diffIndex q.2.1 q.2.2)).length +
      Sg q.1.input) +
    (encDagParam α encP q.1).length

private noncomputable def dagInit {α : Type} (d : ℕ) (N target : α → ℕ)
    (htarget : ∀ p, target p < N p) (p : α) : DagRT α :=
  ⟨⟨p, hpvPebbleBudget d (N p)⟩, N p,
    (List.replicate (N p) false,
      [(Cslib.BitString.indicatorList {⟨target p, htarget p⟩}, N p)]), []⟩

private theorem dagJointStep_inSpace {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (child : α → ℕ → Fin d → ℕ) (gates : α → ℕ → (Fin d → List Bool) → List Bool)
    (source : α → List Bool) (Sg : α → ℕ)
    (hchild_in : ∀ a, ComputableInSpace (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpace source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpace
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    let edge : DagParam α → List Bool → List Bool → Bool := fun q u v =>
      wordStep (Descending.ready (child q.input)) q.pebbles u v
    ComputableInSpace (dagJointStep edge child gates source) (encDagRT α encP) (encDagRT α encP)
      fun x => dagRoundSpace encP (dagEdgeSpace encP Sg) x +
        ((encDagY α encP (dagRoundMid edge x)).length + Sg x.param.input + 1) := by
  intro edge
  let encParam := encDagParam α encP
  let Sc : DagParam α × ℕ → ℕ :=
    fun (q, i) => (encProd encParam encNat (q, i)).length + Sg q.input
  have hchild_p : ∀ a : Fin d, ComputableInSpace (fun q : DagParam α × ℕ => child q.1.input q.2 a)
      (encProd encParam encNat) encNat Sc := fun a => by
    have hidq := budget_id (enc := encProd encParam encNat) (S := Sc)
      (.of_le fun q => by rcases q with ⟨⟨p, s⟩, i⟩; simp only [Sc]; omega)
    exact budget_comp (hchild_in a)
      (budget_prod (encDagParam_input_budget α encP (fst' hidq)) (snd' hidq))
      (.of_le fun q => by
        rcases q with ⟨⟨p, s⟩, i⟩
        simp only [Sc, encParam, encDagParam_apply, encDagParamFields, length_encProd]
        omega)
  obtain ⟨_, hedge⟩ := (Descending.wordStep_inSpace (child := fun q : DagParam α => child q.input)
    (s := DagParam.pebbles) hchild_p (of_inO (encDagParam_pebbles_inO α encP))).exists_inO
  exact (dagUpdate_inSpace hd1 child gates source Sg hchild_in hsource_in hgates_in).comp
    (dagRoundMid_inSpace hedge)

private theorem dagJointStep_iterate_eq {α : Type} {d : ℕ}
    (edge : DagParam α → List Bool → List Bool → Bool) (child : α → ℕ → Fin d → ℕ)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (p : α) (pebbles n : ℕ) (w0 : Walk.State) (k : ℕ) :
    let stepFn := dagJointStep edge child gates source
    let initS : DagRT α := ⟨⟨p, pebbles⟩, n, w0, []⟩
    let pairFn : Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
      fun (st, tbl) =>
        let st' := Walk.step (edge ⟨p, pebbles⟩) n st
        (st', Descending.tableStep (child p) (gates p) (source p) pebbles st.1 st'.1 tbl)
    (stepFn^[k] initS).param = ⟨p, pebbles⟩ ∧
      (stepFn^[k] initS).width = n ∧
      (stepFn^[k] initS).walk = (Walk.step (edge ⟨p, pebbles⟩) n)^[k] w0 ∧
      ((stepFn^[k] initS).walk, (stepFn^[k] initS).table) = pairFn^[k] (w0, []) := by
  intro stepFn initS pairFn
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases hcur : stepFn^[k] initS with ⟨param, width, walk, tbl⟩
    rw [hcur] at ih
    dsimp only at ih
    obtain ⟨rfl, rfl, hwalk, hpair⟩ := ih
    rw [Function.iterate_succ_apply' stepFn, hcur]
    dsimp only [stepFn]
    rw [dagJointStep_eq, Function.iterate_succ_apply' (Walk.step _ _),
      Function.iterate_succ_apply' pairFn, ← hpair, hwalk]
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem dagJointStep_iterate_state_bound {α : Type} {encP : α ↪ List Bool} {d : ℕ}
    (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
    (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (value : α → ℕ → List Bool)
    (hzero : ∀ p, value p 0 = source p)
    (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
    (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
    (p : α)
    (hreach : Reachability.reach (fun u v => wordStep (Descending.ready (child p))
        (hpvPebbleBudget d (N p)) u v) (N p) (N p) (List.replicate (N p) false)
      (Cslib.BitString.indicatorList {⟨target p, htarget p⟩}) = true) (j : ℕ) :
    let edge : DagParam α → List Bool → List Bool → Bool := fun q u v =>
      wordStep (Descending.ready (child q.input)) q.pebbles u v
    let S_out := (encP p).length + (N p) ^ 2 +
      hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1
    let cur := (dagJointStep edge child gates source)^[j] (dagInit d N target htarget p)
    (encDagRT α encP cur).length ≤ 100 * S_out ∧ Walk.topLevel cur.walk ≤ N p := by
  intro edge S_out cur
  let w0 : Walk.State := (List.replicate (N p) false,
    [(Cslib.BitString.indicatorList {⟨target p, htarget p⟩}, N p)])
  obtain ⟨hpar, hwid, hwalk, hpair⟩ :=
    dagJointStep_iterate_eq edge child gates source p (hpvPebbleBudget d (N p)) (N p) w0 j
  have hhw := Walk.width_iterate (edge ⟨p, hpvPebbleBudget d (N p)⟩) (w := N p) (s := w0)
    ⟨List.length_replicate, by simp [w0]⟩ j
  have hhd := Walk.levelsLE_iterate (edge ⟨p, hpvPebbleBudget d (N p)⟩) (N p) (s := w0)
    (Walk.levelsLE_singleton (N p) _) j
  have hsl : (Walk.encState cur.walk).length ≤ 24 * (N p) ^ 2 := by
    have h1 : (Walk.encState cur.walk).length ≤ 6 * ((N p + 1) * (N p + N p + 1)) := by
      rw [show cur.walk = _ from hwalk]
      exact Walk.length_encState_le hhw hhd
    have hN2 := hN p
    nlinarith
  have hpeb_sz : (encNat (hpvPebbleBudget d (N p))).length ≤ N p :=
    (length_encNat_mono (hpvPebbleBudget_le d (N p))).trans (length_encNat_le_self _)
  have hholds := holds_joint_walk (edge ⟨p, hpvPebbleBudget d (N p)⟩) (child p) (gates p)
    (source p) (hpvPebbleBudget d (N p)) (N p) (value p) (hchild p) (hzero p) (hsucc p)
    rfl hreach j
  have htbl_len : (Descending.encTable cur.table).length ≤
      hpvPebbleBudget d (N p) * (4 * (N p).size + 2 * B p + 3) := by
    have h2 : cur.table = ((fun (st, tbl) =>
        let st' := Walk.step (edge ⟨p, hpvPebbleBudget d (N p)⟩) (N p) st
        (st', Descending.tableStep (child p) (gates p) (source p) (hpvPebbleBudget d (N p))
          st.1 st'.1 tbl))^[j] (w0, [])).2 := congrArg Prod.snd hpair
    rw [h2]
    exact (length_encTable_bound (value p) hholds.1 (hval_len p)).trans
      (Nat.mul_le_mul_right _ hholds.2)
  have hlogN : (N p).size = Nat.log2 (N p) + 1 := by
    have := Nat.log2_eq_size_sub_one (N p)
    have := Nat.size_pos.mpr (by have := hN p; omega : 0 < N p)
    omega
  have htbl_s : (Descending.encTable cur.table).length ≤
      7 * (hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1)) := by
    rw [hlogN] at htbl_len
    have := Nat.mul_le_mul_left (hpvPebbleBudget d (N p))
      (show 4 * (Nat.log2 (N p) + 1) + 2 * B p + 3 ≤ 7 * (B p + Nat.log2 (N p) + 1) by omega)
    nlinarith
  have hNsq : N p ≤ (N p) ^ 2 := Nat.le_self_pow (by decide) (N p)
  refine ⟨?_, by rw [show cur.walk = _ from hwalk]; exact Walk.topLevel_le hhd⟩
  simp only [Walk.encState, encDagRT_apply, encDagRTFields, length_encProd, encUnary_apply,
    List.length_replicate, show cur.param = _ from hpar, show cur.width = _ from hwid,
    encDagParam_apply, encDagParamFields] at hsl ⊢
  dsimp only [S_out] at htbl_s ⊢
  nlinarith

/-- Generic Hopcroft–Paul–Valiant native evaluation of a descending in-degree-`≤ d` DAG
with source at `0`, gates at positive indices `i < N p`, values of bit-width at most `B p`,
and gate/child workspace bounded by `(encP p).length + ... + Sg p`.

Time complexity is existentially quantified via Savitch's pebbling walk; space is
`O_d(|p| + (N p)² + hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1)`. -/
theorem computableInSpace_eval_descending_of_hopcroftPaulValiant
    {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
    (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (value : α → ℕ → List Bool)
    (hzero : ∀ p, value p 0 = source p)
    (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
    (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
    (hN_in : ComputableInSpace N encP encNat fun p => (encP p).length + Sg p)
    (htarget_in : ComputableInSpace target encP encNat fun p => (encP p).length + Sg p)
    (hchild_in : ∀ a, ComputableInSpace (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpace source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpace
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    ComputableInSpace (fun p => value p (target p)) encP encBits
      fun p => (encP p).length + (N p) ^ 2 +
        hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1 := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨p₀⟩⟩
  · exact ((const (encB := encBits) []).mono_le (fun p => isEmptyElim p)).of_enc_eq
      fun p => isEmptyElim p
  have : Inhabited α := ⟨p₀⟩
  let edge : DagParam α → List Bool → List Bool → Bool := fun q u v =>
    wordStep (Descending.ready (child q.input)) q.pebbles u v
  let stepFn := dagJointStep edge child gates source
  let S_out : α → ℕ := fun p =>
    (encP p).length + (N p) ^ 2 + hpvPebbleBudget d (N p) * (B p + Nat.log2 (N p) + 1) + Sg p + 1
  have hS_bound (p : α) : (encP p).length + Sg p ≤ S_out p ∧
      N p + (encNat (N p)).length + 1 ≤ S_out p ∧ (encNat (target p)).length ≤ S_out p ∧
      N p + 1 ≤ S_out p ∧ 2 * N p ≤ (N p) ^ 2 := by
    have := length_encNat_le_self (N p)
    have := length_encNat_mono (htarget p).le
    have : 2 * N p ≤ (N p) ^ 2 := by nlinarith [hN p]
    dsimp only [S_out]
    omega
  have hN_s := hN_in.weaken (.of_le fun p => (hS_bound p).1)
  have htarget_s := htarget_in.weaken (.of_le fun p => (hS_bound p).1)
  have hN_unary_s : ComputableInSpace N encP encUnary S_out :=
    budget_comp (g := fun n : ℕ => n) natToUnary_inSpace hN_s (.of_le fun p => (hS_bound p).2.1)
  have hsrc_s : ComputableInSpace (fun p => List.replicate (N p) false) encP encBits S_out :=
    (budget_comp singletonWord_inSpace (budget_prod hN_s hN_s) ⟨4, fun p => by
      simp only [length_encProd]
      linarith [hS_bound p]⟩).of_enc_eq fun p => by rw [replicate_false_eq_ofFn]
  have hdst_s : ComputableInSpace
      (fun p => Cslib.BitString.indicatorList {⟨target p, htarget p⟩}) encP encBits S_out :=
    (budget_comp singletonWord_inSpace (budget_prod hN_s htarget_s) ⟨4, fun p => by
      simp only [length_encProd]
      linarith [hS_bound p]⟩).of_enc_eq fun p => by rw [indicatorSingleton_eq_ofFn (htarget p)]
  have hinit_s : ComputableInSpace (dagInit d N target htarget) encP (encDagRT α encP) S_out :=
    encDagRT_mk_budget α encP
      (encDagParam_mk_budget α encP
        (budget_id (.of_le fun p => le_trans (Nat.le_add_right _ _) (hS_bound p).1))
        (budget_comp_linear (hpvPebbleBudget_inSpace d) hN_s))
      hN_unary_s
      (budget_prod hsrc_s (budget_cons (budget_prod hdst_s hN_unary_s) (budget_const [])))
      (budget_const [])
  have hsteps_s : ComputableInSpace (fun p => 2 ^ (N p + 1) - 1) encP encNat S_out :=
    budget_natPred (budget_twoPow (budget_natSucc hN_s) (.of_le fun p => (hS_bound p).2.2.2.1))
  have hreach (p : α) : Reachability.reach (edge ⟨p, hpvPebbleBudget d (N p)⟩) (N p) (N p)
      (List.replicate (N p) false)
      (Cslib.BitString.indicatorList {⟨target p, htarget p⟩}) = true :=
    (Descending.reach_wordStep_ready_iff_blackPebblable (child p)
      fun i hi hiN a => (hchild p i hi a).trans hiN).mpr
      (blackPebblable_descending_hpvPebbleBudget hd1 (hN p) (hchild p) ⟨target p, htarget p⟩)
  have hstate (p : α) (j : ℕ) := dagJointStep_iterate_state_bound (encP := encP) N target hN
    htarget child hchild gates source value hzero hsucc B Sg hval_len p (hreach p) j
  have hedgeMax (p : α) : Reachability.edgeMax (dagEdgeSpace encP Sg)
      ⟨p, hpvPebbleBudget d (N p)⟩ (N p) ≤ 24 * ((encP p).length + (N p) ^ 2 + Sg p + 1) := by
    refine listMax_le fun u hu => listMax_le fun v hv => ?_
    have hul : u.length = N p := Cslib.BitString.mem_enumList.mp hu
    have hvl : v.length = N p := Cslib.BitString.mem_enumList.mp hv
    have := ((length_encNat_mono (diffIndex_le_length u v)).trans
      (length_encNat_le_self u.length)).trans_eq hul
    have := (length_encNat_mono (hpvPebbleBudget_le d (N p))).trans (length_encNat_le_self _)
    simp only [dagEdgeSpace, encDagParam_apply, encDagParamFields, length_encProd, encBits_apply,
      hul, hvl]
    linarith [(hS_bound p).2.2.2.2]
  let w0 (p : α) : Walk.State :=
    (List.replicate (N p) false, [(Cslib.BitString.indicatorList {⟨target p, htarget p⟩}, N p)])
  have hiter := ComputableInSpace.iterate (n := fun p => 2 ^ (N p + 1) - 1) hsteps_s hinit_s
    (dagJointStep_inSpace hd1 child gates source Sg hchild_in hsource_in hgates_in)
    (Q := fun p => 600 * S_out p) (B := fun p => 100 * S_out p)
    (fun p k _ => by
      obtain ⟨hB1, htop⟩ := hstate p k
      obtain ⟨hpar_k, hwid_k, _, _⟩ :=
        dagJointStep_iterate_eq edge child gates source p (hpvPebbleBudget d (N p)) (N p) (w0 p) k
      have h1 : (stepFn^[k + 1] (dagInit d N target htarget p)).walk =
          (Walk.roundStep edge (((stepFn^[k] (dagInit d N target htarget p)).param,
            (stepFn^[k] (dagInit d N target htarget p)).width),
            (stepFn^[k] (dagInit d N target htarget p)).walk)).2 := by
        rw [Function.iterate_succ_apply']
        cases stepFn^[k] (dagInit d N target htarget p)
        rfl
      have hr2_le : (Walk.encState (Walk.roundStep edge
            (((stepFn^[k] (dagInit d N target htarget p)).param,
              (stepFn^[k] (dagInit d N target htarget p)).width),
              (stepFn^[k] (dagInit d N target htarget p)).walk)).2).length ≤ 100 * S_out p :=
        h1 ▸ (encDagRT_walk_length_le α encP _).trans (hstate p (k + 1)).1
      have htop_mul : (Walk.topLevel (stepFn^[k] (dagInit d N target htarget p)).walk + 1) *
          (Walk.topLevel (stepFn^[k] (dagInit d N target htarget p)).walk + N p + 1) ≤
          6 * (N p) ^ 2 := by nlinarith [htop, hN p]
      have hY_le := le_of_eq (length_encProd (encDagRT α encP) Walk.encState
        (stepFn^[k] (dagInit d N target htarget p),
          (dagRoundMid edge (stepFn^[k] (dagInit d N target htarget p))).nextWalk))
      have hemax := hedgeMax p
      simp only [dagRoundSpace, encDagY_apply, encDagYFields, dagRoundMid, dagInit, stepFn, w0,
        S_out, edge] at hB1 hY_le hr2_le hpar_k hwid_k htop_mul ⊢
      rw [hpar_k, hwid_k] at hY_le hr2_le ⊢
      dsimp only at hY_le hr2_le htop_mul ⊢
      omega)
    (fun p k _ => (hstate p k).1)
  exact (Descending.budget_lookup (encDagRT_table_budget α encP (hiter.weaken
    (.of_le_linear 1200 1200 fun p => by
      have : (encNat (2 ^ (N p + 1) - 1)).length ≤ N p + 1 := by
        simpa only [length_encNat_eq_size, Nat.size_le] using
          Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide : 0 < 1)
      linarith [(hS_bound p).2.2.2.1]))) htarget_s).of_enc_eq fun p => congrArg encBits (by
        have h2 := congrArg Prod.snd (dagJointStep_iterate_eq edge child gates source p
          (hpvPebbleBudget d (N p)) (N p) (w0 p) (2 ^ (N p + 1) - 1)).2.2.2
        dsimp only [dagInit, w0] at h2 ⊢
        rw [h2, lookup_eq_of_joint_walk (edge ⟨p, hpvPebbleBudget d (N p)⟩) (child p) (gates p)
          (source p) (hpvPebbleBudget d (N p)) (N p) (value p) (hchild p) (hzero p) (hsucc p)
          rfl (hreach p) (v := ⟨target p, htarget p⟩), Option.getD_some])

/-- Corollary of `computableInSpace_eval_descending_of_hopcroftPaulValiant` expanding
`hpvPebbleBudget d (N p)` explicitly in terms of `N p / (Nat.log2 (N p) + 1)`. -/
theorem computableInSpace_eval_descending_of_hopcroftPaulValiant_div_log
    {α : Type} {encP : α ↪ List Bool} {d : ℕ} (hd1 : 1 ≤ d)
    (N target : α → ℕ) (hN : ∀ p, 2 ≤ N p) (htarget : ∀ p, target p < N p)
    (child : α → ℕ → Fin d → ℕ) (hchild : ∀ p i, 0 < i → ∀ a, child p i a < i)
    (gates : α → ℕ → (Fin d → List Bool) → List Bool) (source : α → List Bool)
    (value : α → ℕ → List Bool)
    (hzero : ∀ p, value p 0 = source p)
    (hsucc : ∀ p i, 0 < i → i < N p → value p i = gates p i fun a => value p (child p i a))
    (B Sg : α → ℕ) (hval_len : ∀ p i, i < N p → (value p i).length ≤ B p)
    (hN_in : ComputableInSpace N encP encNat fun p => (encP p).length + Sg p)
    (htarget_in : ComputableInSpace target encP encNat fun p => (encP p).length + Sg p)
    (hchild_in : ∀ a, ComputableInSpace (fun q : α × ℕ => child q.1 q.2 a)
      (encProd encP encNat) encNat fun q => (encProd encP encNat q).length + Sg q.1)
    (hsource_in : ComputableInSpace source encP encBits fun p => (encP p).length + Sg p)
    (hgates_in : ComputableInSpace
      (fun q : α × ℕ × (Fin d → List Bool) => gates q.1 q.2.1 q.2.2)
      (encProd encP (encProd encNat (encPi encBits))) encBits
      fun q => (encProd encP (encProd encNat (encPi encBits)) q).length + Sg q.1) :
    ComputableInSpace (fun p => value p (target p)) encP encBits
      fun p => (encP p).length + (N p) ^ 2 +
        (N p / (Nat.log2 (N p) + 1)) * (B p + Nat.log2 (N p) + 1) +
        B p + Nat.log2 (N p) + Sg p + 1 := by
  refine (computableInSpace_eval_descending_of_hopcroftPaulValiant hd1 N target hN htarget
    child hchild gates source value hzero hsucc B Sg hval_len hN_in htarget_in hchild_in
    hsource_in hgates_in).weaken ⟨2 * d * (2 * d + 10) + 1, fun p => ?_⟩
  let x := N p / (Nat.log2 (N p) + 1)
  let y := B p + Nat.log2 (N p) + 1
  let c := d * (2 * d + 10)
  have hb : hpvPebbleBudget d (N p) * y ≤ (2 * c * x + c) * y := by
    have h1 := Nat.mul_le_mul_right y (hpvPebbleBudget_le_mul_div d (N p))
    simpa only [c, x, y, Nat.mul_assoc] using h1
  have hxy : (2 * c * x + c) * y ≤ (2 * c + 1) * (x * y + B p + Nat.log2 (N p) + 1) := by
    calc
      (2 * c * x + c) * y = (2 * c) * (x * y) + c * y := by ring
      _ ≤ (2 * c + 1) * (x * y) + (2 * c + 1) * y :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = (2 * c + 1) * (x * y + B p + Nat.log2 (N p) + 1) := by dsimp only [y]; ring
  have hmain := hb.trans hxy
  have hm : 1 ≤ 2 * c + 1 := by omega
  have hlin : (encP p).length + (N p) ^ 2 + Sg p + 1 ≤
      (2 * c + 1) * ((encP p).length + (N p) ^ 2 + Sg p + 1) :=
    Nat.le_mul_of_pos_left _ hm
  calc
    (encP p).length + (N p) ^ 2 + hpvPebbleBudget d (N p) * y + Sg p + 1
        = ((encP p).length + (N p) ^ 2 + Sg p + 1) + hpvPebbleBudget d (N p) * y := by omega
    _ ≤ (2 * c + 1) * ((encP p).length + (N p) ^ 2 + Sg p + 1) +
          (2 * c + 1) * (x * y + B p + Nat.log2 (N p) + 1) := Nat.add_le_add hlin hmain
    _ = _ := by dsimp only [c, x, y]; ring

/-! ## Dyadic block parameters and `t / log₂ t` arithmetic -/

/-- Dyadic block width `2 ^ (2 * T.size / 3)` (`≈ T ^ (2 / 3)`) for Hopcroft–Paul–Valiant
block simulation. -/
def hpvBlockWidth (T : ℕ) : ℕ := 2 ^ (2 * T.size / 3)

/-- Number of time blocks of width `hpvBlockWidth T` needed to cover `T` steps. -/
def hpvHorizon (T : ℕ) : ℕ := T ⌈/⌉ hpvBlockWidth T

theorem hpvBlockWidth_eq (T : ℕ) : hpvBlockWidth T = 2 ^ (2 * T.size / 3) := by
  rw [hpvBlockWidth]

theorem hpvHorizon_eq (T : ℕ) : hpvHorizon T = T ⌈/⌉ hpvBlockWidth T := by
  rw [hpvHorizon]

/-- The Hopcroft–Paul–Valiant block width is positive even at `T = 0`. -/
theorem hpvBlockWidth_pos (T : ℕ) : 0 < hpvBlockWidth T := by
  rw [hpvBlockWidth_eq]
  exact Nat.pow_pos (by decide)

/-- The selected horizon covers every step of the time guess `T`. -/
theorem hpvCoverage (T : ℕ) : T ≤ hpvHorizon T * hpvBlockWidth T := by
  simpa only [hpvHorizon_eq, smul_eq_mul, Nat.mul_comm] using
    (le_smul_ceilDiv (α := ℕ) (b := T) (hpvBlockWidth_pos T))

/-- Computing `hpvBlockWidth T` takes space linear in the binary encoding of `T`. -/
theorem hpvBlockWidth_inSpace :
    ComputableInSpace hpvBlockWidth encNat encNat (fun T => (encNat T).length) := by
  have hid : ComputableInSpace (fun T : ℕ => T) encNat encNat
      (fun T => (encNat T).length) := of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  have hexp := budget_natDiv
    (budget_natMul (budget_const (encB := encNat) 2) (budget_comp_linear natSize hid))
    (budget_const (encB := encNat) 3)
  refine (budget_natPow_variable (budget_const (encB := encNat) 2) hexp
    (.of_le_linear 4 4 fun T => ?_)).of_enc_eq fun T => by rw [hpvBlockWidth_eq]
  have htwo : (encNat 2).length = 2 := rfl
  have hexp_le : (2 * T.size / 3).size ≤ T.size :=
    Nat.size_le_size (by omega) |>.trans (Nat.size_le_self _)
  simp only [htwo, length_encNat_eq_size] at hexp_le ⊢
  omega

/-- Computing `hpvHorizon T` takes space linear in the binary encoding of `T`. -/
theorem hpvHorizon_inSpace :
    ComputableInSpace hpvHorizon encNat encNat (fun T => (encNat T).length) := by
  have hid : ComputableInSpace (fun T : ℕ => T) encNat encNat
      (fun T => (encNat T).length) := of_inO (ComputableInO.of_eq (f := id) fun _ => rfl)
  exact (budget_natDiv (budget_natPred (budget_natAdd hid hpvBlockWidth_inSpace))
    hpvBlockWidth_inSpace).of_enc_eq fun T => by
      rw [hpvHorizon_eq, Nat.ceilDiv_eq_add_pred_div]

/-- Dyadic `T ^ (2 / 3)` block parameters packaged for `BlockComputation.OuterSearch`. -/
def hpvParameters : OuterSearch.Parameters where
  blockWidth := hpvBlockWidth
  horizon := hpvHorizon
  blockWidth_pos := hpvBlockWidth_pos
  coverage := hpvCoverage
  blockWidth_inSpace := hpvBlockWidth_inSpace
  horizon_inSpace := hpvHorizon_inSpace

theorem hpvParameters_blockWidth (T : ℕ) : hpvParameters.blockWidth T = hpvBlockWidth T := by
  rw [hpvParameters]

theorem hpvParameters_horizon (T : ℕ) : hpvParameters.horizon T = hpvHorizon T := by
  rw [hpvParameters]

private theorem two_pow_size_sub_one_le {n : ℕ} (hn : 0 < n) : 2 ^ (n.size - 1) ≤ n := by
  have hs : 1 ≤ n.size := Nat.size_pos.mpr hn
  have h := two_pow_size_le_two_mul hn
  have hpow : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hs]
  omega

/-- For `0 < n`, the binary bit-length `n.size` equals `Nat.log2 n + 1`. -/
theorem natLog2_add_one_eq_size {n : ℕ} (hn : 0 < n) : Nat.log2 n + 1 = n.size := by
  have hs : 1 ≤ n.size := Nat.size_pos.mpr hn
  have hl := Nat.log2_eq_size_sub_one n
  omega

private theorem size_mul_le_two_mul_mul_size {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    u * v.size ≤ 2 * v * u.size := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hm1 : 1 ≤ u.size := Nat.size_pos.mpr hu
  have hsz : u.size ≤ v.size := Nat.size_le_size huv
  rcases eq_or_lt_of_le hsz with heq | hlt
  · rw [heq]
    nlinarith
  · set k' := v.size - u.size - 1
    have hvs : v.size = u.size + k' + 1 := by omega
    have hstep : ∀ k : ℕ, u.size + k + 1 ≤ 2 ^ k * (2 * u.size) := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        have : u.size + (k + 1) + 1 ≤ 2 * (u.size + k + 1) := by omega
        calc
          u.size + (k + 1) + 1 ≤ 2 * (u.size + k + 1) := this
          _ ≤ 2 * (2 ^ k * (2 * u.size)) := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) * (2 * u.size) := by ring
    have hu_lt : u < 2 ^ u.size := Nat.lt_size_self u
    have hv_pow : 2 ^ (v.size - 1) ≤ v := two_pow_size_sub_one_le hv
    have hpow_eq : 2 ^ u.size * 2 ^ k' = 2 ^ (v.size - 1) := by
      rw [← pow_add, show u.size + k' = v.size - 1 by omega]
    calc
      u * v.size ≤ 2 ^ u.size * (u.size + k' + 1) := by
        rw [← hvs]; exact Nat.mul_le_mul_right _ hu_lt.le
      _ ≤ 2 ^ u.size * (2 ^ k' * (2 * u.size)) := Nat.mul_le_mul_left _ (hstep k')
      _ = 2 ^ (v.size - 1) * (2 * u.size) := by rw [← Nat.mul_assoc, hpow_eq]
      _ ≤ v * (2 * u.size) := Nat.mul_le_mul_right _ hv_pow
      _ = 2 * v * u.size := by ring

/-- Approximate monotonicity of `u / (Nat.log2 u + 1)` up to a factor of `2` and additive `2`. -/
theorem div_log2_le_of_le {u v : ℕ} (huv : u ≤ v) :
    u / (Nat.log2 u + 1) ≤ 2 * (v / (Nat.log2 v + 1)) + 2 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · have hv : 0 < v := lt_of_lt_of_le hu huv
    have hs : 0 < v.size := Nat.size_pos.mpr hv
    have hm : 0 < u.size := Nat.size_pos.mpr hu
    rw [natLog2_add_one_eq_size hu, natLog2_add_one_eq_size hv]
    have hmul := size_mul_le_two_mul_mul_size hu huv
    have hv_lt : v < v.size * (v / v.size + 1) := by
      have := Nat.div_add_mod v v.size
      have := Nat.mod_lt v hs
      nlinarith
    have h1 : u * v.size < (2 * (v / v.size + 1) * u.size) * v.size := by
      calc
        u * v.size ≤ 2 * v * u.size := hmul
        _ < 2 * (v.size * (v / v.size + 1)) * u.size := by nlinarith
        _ = (2 * (v / v.size + 1) * u.size) * v.size := by ring
    have h2 : u < u.size * (2 * (v / v.size) + 2) := by
      have := Nat.lt_of_mul_lt_mul_right h1
      nlinarith
    exact (Nat.div_lt_of_lt_mul h2).le

/-- Logarithmic overhead `Nat.log2 m + 1` is linearly dominated by `m / (Nat.log2 m + 1) + 1`. -/
theorem natLog2_add_one_le_div_log2 (m : ℕ) :
    Nat.log2 m + 1 ≤ 4 * (m / (Nat.log2 m + 1)) + 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [natLog2_add_one_eq_size hm]
    by_cases h4 : m.size ≤ 4
    · omega
    · have h5 : 5 ≤ m.size := by omega
      have hsq : ∀ s : ℕ, 5 ≤ s → s ^ 2 ≤ 4 * 2 ^ (s - 1) := by
        intro s hs
        induction s with
        | zero => omega
        | succ s ih =>
          rcases eq_or_lt_of_le hs with h5s | hgt
          · have : s = 4 := by omega
            subst this
            norm_num
          · have ihs := ih (by omega)
            have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            have h2s : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by nlinarith
            calc
              (s + 1) ^ 2 ≤ 2 * s ^ 2 := h2s
              _ ≤ 2 * (4 * 2 ^ (s - 1)) := Nat.mul_le_mul_left 2 ihs
              _ = 4 * 2 ^ s := by rw [hpow]; ring
      have hspos : 0 < m.size := Nat.size_pos.mpr hm
      have hm_lt : m < m.size * (m / m.size + 1) := by
        have := Nat.div_add_mod m m.size
        have := Nat.mod_lt m hspos
        nlinarith
      have hmul : m.size * m.size < (4 * (m / m.size + 1)) * m.size := by
        calc
          m.size * m.size = m.size ^ 2 := by ring
          _ ≤ 4 * 2 ^ (m.size - 1) := hsq m.size h5
          _ ≤ 4 * m := Nat.mul_le_mul_left 4 (two_pow_size_sub_one_le hm)
          _ < (4 * (m / m.size + 1)) * m.size := by nlinarith
      have h3 := Nat.lt_of_mul_lt_mul_right hmul
      omega

/-- Affine scaling bound for `(c * x + d) / (Nat.log2 (c * x + d) + 1)`. -/
theorem div_log2_affine_le (c d x : ℕ) :
    (c * x + d) / (Nat.log2 (c * x + d) + 1) ≤
      c * (x / (Nat.log2 x + 1)) + c + d := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp only [zero_mul, zero_add]
    exact (Nat.div_le_self _ _).trans (by omega)
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp only [mul_zero, zero_add]
      exact (Nat.div_le_self _ _).trans (by omega)
    · have hcx : 0 < c * x + d := by nlinarith
      have hle : x ≤ c * x + d := by nlinarith
      have hlog : Nat.log2 x + 1 ≤ Nat.log2 (c * x + d) + 1 := by
        rw [natLog2_add_one_eq_size hx, natLog2_add_one_eq_size hcx]
        exact Nat.size_le_size hle
      have hdiv1 : (c * x + d) / (Nat.log2 (c * x + d) + 1) ≤ (c * x + d) / (Nat.log2 x + 1) :=
        Nat.div_le_div_left hlog (Nat.succ_pos _)
      set L := Nat.log2 x + 1
      have hL : 1 ≤ L := Nat.succ_pos _
      have hx_lt : x < L * (x / L + 1) := by
        have := Nat.div_add_mod x L
        have := Nat.mod_lt x hL
        nlinarith
      have hmul : c * x + d < L * (c * (x / L) + c + d + 1) := by
        have hd : d ≤ d * L := Nat.le_mul_of_pos_right d hL
        nlinarith
      have hdiv2 : (c * x + d) / L < c * (x / L) + c + d + 1 := Nat.div_lt_of_lt_mul hmul
      omega

/-- Dyadic block width `hpvBlockWidth T` is `O(T / (Nat.log2 T + 1) + 1)`. -/
theorem hpvBlockWidth_le_div_log2 (T : ℕ) :
    hpvBlockWidth T ≤ 3 * (T / (Nat.log2 T + 1)) + 3 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [hpvBlockWidth_eq]
    decide
  · have hs : 1 ≤ T.size := Nat.size_pos.mpr hT
    set u := T.size - 1 - 2 * T.size / 3
    have hexp : 2 * T.size / 3 + u = T.size - 1 := by omega
    have hsu : T.size ≤ 3 * (u + 1) := by omega
    have hu_pow : u + 1 ≤ 2 ^ u := Nat.lt_two_pow_self
    have hmul : hpvBlockWidth T * T.size ≤ 3 * T := by
      rw [hpvBlockWidth_eq]
      calc
        2 ^ (2 * T.size / 3) * T.size ≤ 2 ^ (2 * T.size / 3) * (3 * (u + 1)) :=
          Nat.mul_le_mul_left _ hsu
        _ ≤ 2 ^ (2 * T.size / 3) * (3 * 2 ^ u) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hu_pow)
        _ = 3 * 2 ^ (2 * T.size / 3 + u) := by rw [pow_add]; ring
        _ = 3 * 2 ^ (T.size - 1) := by rw [hexp]
        _ ≤ 3 * T := Nat.mul_le_mul_left 3 (two_pow_size_sub_one_le hT)
    rw [natLog2_add_one_eq_size hT]
    have hT_lt : T < T.size * (T / T.size + 1) := by
      have := Nat.div_add_mod T T.size
      have := Nat.mod_lt T hs
      nlinarith
    have h1 : hpvBlockWidth T * T.size < (3 * (T / T.size) + 3) * T.size := by nlinarith
    exact (Nat.lt_of_mul_lt_mul_right h1).le

/-- Squared dyadic block horizon `(hpvHorizon T + 1) ^ 2` is `O(T / (Nat.log2 T + 1) + 1)`. -/
theorem hpvHorizon_add_one_sq_le_div_log2 (T : ℕ) :
    (hpvHorizon T + 1) ^ 2 ≤ 48 * (T / (Nat.log2 T + 1)) + 48 := by
  have hb := hpvBlockWidth_pos T
  set b := hpvBlockWidth T
  set m := T.size - 2 * T.size / 3
  have hexp : 2 * T.size / 3 + m = T.size := by omega
  have h2m : 2 * m ≤ 2 * T.size / 3 + 2 := by omega
  have hT_lt : T < 2 ^ m * b := by
    calc
      T < 2 ^ T.size := Nat.lt_size_self T
      _ = 2 ^ (2 * T.size / 3 + m) := by rw [hexp]
      _ = 2 ^ (2 * T.size / 3) * 2 ^ m := pow_add _ _ _
      _ = 2 ^ m * b := by simp only [b, hpvBlockWidth_eq, Nat.mul_comm]
  have hhor_le : hpvHorizon T ≤ 2 ^ m := by
    rw [hpvHorizon_eq, Nat.ceilDiv_eq_add_pred_div]
    change (T + b - 1) / b ≤ 2 ^ m
    have hbm : T < b * 2 ^ m := by rw [Nat.mul_comm]; exact hT_lt
    have hnum : T + b - 1 < b * (2 ^ m + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hnum)
  have hsq : (hpvHorizon T + 1) ^ 2 ≤ 16 * b := by
    have h1 : hpvHorizon T + 1 ≤ 2 * 2 ^ m := by
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hpow : 2 ^ (2 * m) ≤ 4 * b := by
      calc
        2 ^ (2 * m) ≤ 2 ^ (2 * T.size / 3 + 2) := Nat.pow_le_pow_right (by decide) h2m
        _ = 4 * b := by simp only [b, hpvBlockWidth_eq, pow_add]; ring
    calc
      (hpvHorizon T + 1) ^ 2 ≤ (2 * 2 ^ m) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 4 * 2 ^ (2 * m) := by ring
      _ ≤ 4 * (4 * b) := Nat.mul_le_mul_left 4 hpow
      _ = 16 * b := by ring
  exact hsq.trans (by have := hpvBlockWidth_le_div_log2 T; nlinarith)

/-- Product of the Hopcroft–Paul–Valiant pebble factor `(hpvHorizon T + 1) / (log₂ + 1)` and block
width `hpvBlockWidth T` is bounded by `9 * (T / (Nat.log2 T + 1)) + 9`. -/
theorem hpvHorizon_div_log2_mul_blockWidth_le (T : ℕ) :
    ((hpvHorizon T + 1) / (Nat.log2 (hpvHorizon T + 1) + 1)) * hpvBlockWidth T ≤
      9 * (T / (Nat.log2 T + 1)) + 9 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [hpvHorizon_eq, hpvBlockWidth_eq]
    decide
  · set b := hpvBlockWidth T
    set q := hpvHorizon T + 1
    set Lq := Nat.log2 q + 1
    have hbpos : 0 < b := hpvBlockWidth_pos T
    have hqpos : 0 < q := Nat.succ_pos _
    have hs : 1 ≤ T.size := Nat.size_pos.mpr hT
    set u := T.size - 1 - 2 * T.size / 3
    have hexp : 2 * T.size / 3 + u = T.size - 1 := by omega
    have hsu : T.size ≤ 3 * (u + 1) := by omega
    have hb_le_T : b ≤ T := by
      have h2 : 2 * T.size / 3 ≤ T.size - 1 := by omega
      calc
        b ≤ 2 ^ (T.size - 1) := by
          dsimp only [b]; rw [hpvBlockWidth_eq]
          exact Nat.pow_le_pow_right (by decide) h2
        _ ≤ T := two_pow_size_sub_one_le hT
    have hu_le_hor : 2 ^ u ≤ hpvHorizon T := by
      apply Nat.le_of_mul_le_mul_right _ hbpos
      calc
        2 ^ u * b = 2 ^ (T.size - 1) := by
          dsimp only [b]
          rw [hpvBlockWidth_eq, ← pow_add, show u + 2 * T.size / 3 = T.size - 1 by omega]
        _ ≤ T := two_pow_size_sub_one_le hT
        _ ≤ hpvHorizon T * b := hpvCoverage T
    have hu_sz : u + 1 ≤ q.size := Nat.lt_size.mpr (hu_le_hor.trans (Nat.le_succ _))
    have hs_Lq : T.size ≤ 3 * Lq := by
      rw [show Lq = q.size from natLog2_add_one_eq_size hqpos]
      omega
    have hqb_le : q * b ≤ 3 * T := by
      have hround : hpvHorizon T * b < T + b := by
        rw [hpvHorizon_eq, Nat.ceilDiv_eq_add_pred_div]
        change (T + b - 1) / b * b < T + b
        have hdm := Nat.div_mul_le_self (T + b - 1) b
        omega
      calc
        q * b = hpvHorizon T * b + b := by simp only [q]; ring
        _ ≤ T + 2 * b := by omega
        _ ≤ 3 * T := by omega
    have hmul : ((q / Lq) * b) * T.size ≤ 9 * T := by
      calc
        ((q / Lq) * b) * T.size ≤ ((q / Lq) * b) * (3 * Lq) := Nat.mul_le_mul_left _ hs_Lq
        _ = 3 * (((q / Lq) * Lq) * b) := by ring
        _ ≤ 3 * (q * b) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right b (Nat.div_mul_le_self _ _))
        _ ≤ 3 * (3 * T) := Nat.mul_le_mul_left 3 hqb_le
        _ = 9 * T := by ring
    rw [natLog2_add_one_eq_size hT]
    have hT_lt : T < T.size * (T / T.size + 1) := by
      have := Nat.div_add_mod T T.size
      have := Nat.mod_lt T hs
      nlinarith
    have hfin : ((q / Lq) * b) * T.size < (9 * (T / T.size) + 9) * T.size := by nlinarith
    exact (Nat.lt_of_mul_lt_mul_right hfin).le

/-! ## Native `QueryMachine` HPV evaluator over `BlockComputation` -/

private def dagChild (k σ q : ℕ) : ℕ → Fin (k * 3 + 1) → ℕ
  | 0, _ => 0
  | n + 1, a =>
    if n < q then
      Fin.cases n (fun p =>
        let hd := finProdFinEquiv.symm p
        match ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ with
        | none => 0
        | some j => j + 1) a
    else 0

private theorem dagChild_lt (k σ q i : ℕ) (hi : 0 < i) (a : Fin (k * 3 + 1)) :
    dagChild k σ q i a < i := by
  cases i with
  | zero => omega
  | succ n =>
    simp only [dagChild]
    split_ifs with hn
    · refine Fin.cases (Nat.lt_succ_self n) (fun p => ?_) a
      simp only [Fin.cases_succ]
      set hd := finProdFinEquiv.symm p
      have hspec := ScheduleRead.searchIterate_spec k (hd.1.val + 1) σ n hd.2.val n
      change match ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ with
        | none => _ | some _ => _ at hspec
      cases hs : ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ with
      | none => exact Nat.succ_pos n
      | some j =>
        rw [hs] at hspec
        simp only at hspec
        exact Nat.succ_lt_succ hspec.1
    · exact Nat.succ_pos n

private theorem dagChild_eq_blockTree {k q : ℕ} (σ : ℕ) {n : ℕ} (hn : n < q)
    (a : Fin (k * 3 + 1)) :
    dagChild k σ q (n + 1) a =
      MultiTapePTM.BlockComputation.child (MultiTapePTM.scheduleOfNat k q σ)
        (n + 1) a := by
  simp only [dagChild, MultiTapePTM.BlockComputation.child]
  rw [ite_eq_left hn, dite_eq_left hn]
  refine Fin.cases rfl (fun p => ?_) a
  simp only [Fin.cases_succ]
  set hd := finProdFinEquiv.symm p
  have hs := ScheduleRead.search_eq_lastBefore (k := k) (q := q) σ ⟨n, hn⟩ hd.1 hd.2
  change ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ = _ at hs
  rw [hs]
  cases MultiTapePTM.lastBefore
      (MultiTapePTM.InWindow (MultiTapePTM.scheduleOfNat k q σ)
        hd.1 (MultiTapePTM.portBlock
          (MultiTapePTM.scheduleOfNat k q σ) ⟨n, hn⟩ hd.1 hd.2)) ⟨n, hn⟩ <;> rfl

private theorem dagChild_inSpace (k : ℕ) (a : Fin (k * 3 + 1)) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × ℕ => dagChild k p.1.1 p.1.2.1 p.2 a)
      (encProd (encProd encNat (encProd encNat encNat)) encNat) encNat
      (fun p => (encProd (encProd encNat (encProd encNat encNat)) encNat p).length) := by
  let encParam := encProd encNat (encProd encNat encNat)
  have hp := fst encParam encNat
  have hi := snd encParam encNat
  have hσ := hp.fst'
  have hq := hp.snd'.fst'
  have hi0 := budget_natIsZero hi
  have hpred := budget_natPred hi
  have hlt := budget_natLt hpred hq
  refine Fin.cases ?_ ?_ a
  · refine (budget_ite hi0 (budget_const 0) (budget_ite hlt hpred (budget_const 0))).of_enc_eq ?_
    rintro ⟨⟨σ, q, peb⟩, i⟩
    cases i with
    | zero => rfl
    | succ n =>
      by_cases hn : n < q <;> simp [dagChild, hn]
  · intro p
    set hd := finProdFinEquiv.symm p
    have hsearch := budget_comp_linear (ScheduleRead.search_inSpace k (hd.1.val + 1))
      (ScheduleRead.encSearchArgs_mk_budget hσ hpred (budget_const (encB := encNat) hd.2.val))
    have hbody := optionElim (encA := encNat) 0
      (budget_natSucc (of_inO ComputableInDegree.id'.inO_one))
    have hval := budget_comp_linear hbody hsearch
    refine (budget_ite hi0 (budget_const 0) (budget_ite hlt hval (budget_const 0))).of_enc_eq ?_
    rintro ⟨⟨σ, q, peb⟩, i⟩
    refine congrArg encNat ?_
    cases i with
    | zero => rfl
    | succ n =>
      by_cases hn : n < q
      · simp only [dagChild, hn, ↓reduceIte, Fin.cases_succ, Option.elim, Nat.add_sub_cancel,
          decide_eq_true_eq]
        rw [ite_eq_right (Nat.add_one_ne_zero n)]
        cases ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ <;> rfl
      · simp [dagChild, hn]

private noncomputable def dagEdge (k : ℕ) : (ℕ × ℕ × ℕ) → List Bool → List Bool → Bool :=
  fun (σ, q, pebbles) u v => wordStep (Descending.ready (dagChild k σ q)) pebbles u v

private noncomputable def dagEvalGate {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (N b σ : ℕ) (i : ℕ)
    (inputs : Fin (k * 3 + 1) → List Bool) : List Bool :=
  let words : QueryReplay.Assignments.Words k :=
    { previous := inputs 0
      providers := fun h δ => inputs (Fin.succ (finProdFinEquiv (h, δ))) }
  (QueryReplay.CheckedGate.machine M e).finish
    ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨N, b, σ, i - 1, words⟩) b)

/-- Schedule-search arguments `(inputLength, blockWidth, schedule, horizon)` carried inside
`HpvState`. -/
private structure HpvArgs where
  /-- Input word length `N`. -/
  inputLength : ℕ
  /-- Block width `b`. -/
  blockWidth : ℕ
  /-- Encoded movement schedule `σ`. -/
  schedule : ℕ
  /-- Block horizon `q`. -/
  horizon : ℕ

/-- Right-nested `encProd` layout for `HpvArgs`:
`encProd encNat (encProd encNat (encProd encNat encNat))` in field order
`(inputLength, blockWidth, schedule, horizon)` (all binary `encNat`). Bit-for-bit identical to the
former private tuple encoding. -/
private enc_structure encHpvArgs : HpvArgs where
  inputLength : encNat,
  blockWidth : encNat,
  schedule : encNat,
  horizon : encNat

/-- Savitch-walk registers `(cur, next, stepsLeft)` carried inside `HpvState`. -/
private structure HpvWalk where
  /-- Current Savitch pebbling-walk state. -/
  cur : Walk.State
  /-- Pending next walk state (used during phase-1 build and phase-3 gate calls). -/
  next : Walk.State
  /-- Remaining walk steps in phase 2. -/
  stepsLeft : ℕ

/-- Right-nested `encProd` layout for `HpvWalk`:
`encProd Walk.encState (encProd Walk.encState encNat)` in field order `(cur, next, stepsLeft)`,
with `stepsLeft` in binary (`encNat`). Bit-for-bit identical to the former private tuple
encoding. -/
private enc_structure encHpvWalk : HpvWalk where
  cur : Walk.encState,
  next : Walk.encState,
  stepsLeft : encNat

/-- Pebbling workspace registers `(src, tbl, pad)` carried inside `HpvState`. -/
private structure HpvMem where
  /-- Encoded initial block view `src`. -/
  src : List Bool
  /-- Currently pebbled `(vertex, value)` table. -/
  tbl : List (ℕ × List Bool)
  /-- Zero-padding register ensuring `(q + 1)² ≤ |encHpv st|` during phase 2. -/
  pad : List Bool

/-- Right-nested `encProd` layout for `HpvMem`:
`encProd encBits (encProd Descending.encTable encBits)` in field order `(src, tbl, pad)`.
Bit-for-bit identical to the former private tuple encoding. -/
private enc_structure encHpvMem : HpvMem where
  src : encBits,
  tbl : Descending.encTable,
  pad : encBits

/-- Caller state `(args, phase, walk, mem)` of `hpvEvaluator`. -/
private structure HpvState where
  /-- Schedule-search parameters `(N, b, σ, q)`. -/
  args : HpvArgs
  /-- Control phase (`0` init, `1` pad/walk setup, `2` walk step, `3` gate call, `4` halted). -/
  phase : ℕ
  /-- Savitch-walk registers `(cur, next, stepsLeft)`. -/
  walk : HpvWalk
  /-- Pebbling workspace registers `(src, tbl, pad)`. -/
  mem : HpvMem

/-- Right-nested `encProd` layout for `HpvState`:
`encProd encHpvArgs (encProd encNat (encProd encHpvWalk encHpvMem))` in field order
`(args, phase, walk, mem)`, with `phase` in binary (`encNat`). Bit-for-bit identical to the former
private tuple encoding (preserving `hpvEvaluator.encState` bit-for-bit). -/
private enc_structure encHpv : HpvState where
  args : encHpvArgs,
  phase : encNat,
  walk : encHpvWalk,
  mem : encHpvMem

private noncomputable def hpvStartState (a : ScheduleSearch.StartArgs) : HpvState :=
  ⟨⟨a.inputLength, a.blockWidth, a.schedule, a.horizon⟩, 0, ⟨([], []), ([], []), 0⟩, ⟨[], [], []⟩⟩

private def hpvStepPhase0 {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)
    (st0 : HpvState) : HpvState :=
  let b := st0.args.blockWidth
  let q := st0.args.horizon
  let src := st0.mem.src
  let tailLen := (k + 1) * b.size + (2 + Encoding.windowBits k b)
  if src.length < tailLen then
    ⟨st0.args, 0, ⟨([], []), ([], []), 0⟩, ⟨false :: src, [], []⟩⟩
  else
    let fullSrc := InitialChunk.headerWord M e ++ src
    if q = 0 then
      ⟨st0.args, 4, ⟨([], []), ([], []), 0⟩, ⟨fullSrc, [(0, fullSrc)], []⟩⟩
    else
      ⟨st0.args, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩

private def hpvStepPhase1 (st0 : HpvState) : HpvState :=
  let q := st0.args.horizon
  let ws := st0.walk.cur
  let nextWs := st0.walk.next
  let stepsLeft := st0.walk.stepsLeft
  if ws.1.length < q + 1 then
    ⟨st0.args, 1,
      ⟨(false :: ws.1, []), (decide (ws.1.length = 0) :: nextWs.1, []), 2 * stepsLeft + 1⟩,
      st0.mem⟩
  else if st0.mem.pad.length < (q + 1) ^ 2 then
    ⟨st0.args, 1, st0.walk, ⟨st0.mem.src, st0.mem.tbl, false :: st0.mem.pad⟩⟩
  else
    ⟨st0.args, 2, ⟨(ws.1, [(nextWs.1, q + 1)]), ([], []), stepsLeft⟩, st0.mem⟩

private def hpvCanStep (st0 : HpvState) : Bool :=
  let q := st0.args.horizon
  let ws := st0.walk.cur
  let pad := st0.mem.pad
  decide (ws.1.length = q + 1) && decide (Walk.topLevel ws ≤ q + 1) &&
    decide ((q + 1) ^ 2 ≤ pad.length)

private def hpvPhase2Finish (k : ℕ) (p : HpvState × Walk.State) : HpvState :=
  let st0 := p.1
  let q := st0.args.horizon
  let ws := st0.walk.cur
  let stepsLeft := st0.walk.stepsLeft
  let src := st0.mem.src
  let tbl := st0.mem.tbl
  let pad := st0.mem.pad
  let ws' := p.2
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  let i := Descending.diffIndex ws.1 ws'.1
  if ws.1 != ws'.1 && !ws.1.getD i false && decide (tbl.length < pebbles) && decide (0 < i) then
    ⟨st0.args, 3, ⟨ws, ws', stepsLeft⟩, st0.mem⟩
  else
    let tbl' :=
      if ws.1 = ws'.1 then tbl
      else if ws.1.getD i false then tbl.filter fun r => r.1 != i
      else if tbl.length < pebbles then (if i = 0 then (0, src) :: tbl else tbl)
      else tbl
    ⟨st0.args, 2, ⟨ws', ([], []), stepsLeft - 1⟩, ⟨src, tbl', pad⟩⟩

private noncomputable def hpvPhase2Prep (k : ℕ) (st0 : HpvState) : HpvState × Walk.State :=
  let σ := st0.args.schedule
  let q := st0.args.horizon
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  (st0, (Walk.roundStep (dagEdge k) (((σ, q, pebbles), q + 1), st0.walk.cur)).2)

private noncomputable def hpvStepPhase2 (k : ℕ) (st0 : HpvState) : HpvState :=
  if st0.walk.stepsLeft = 0 then
    ⟨st0.args, 4, ⟨st0.walk.cur, st0.walk.next, 0⟩, st0.mem⟩
  else if hpvCanStep st0 then
    hpvPhase2Finish k (hpvPhase2Prep k st0)
  else
    st0

private noncomputable def hpvCallerStep {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (st0 : HpvState) : HpvState :=
  if st0.phase = 0 then hpvStepPhase0 M e st0
  else if st0.phase = 1 then hpvStepPhase1 st0
  else if st0.phase = 2 then hpvStepPhase2 k st0
  else st0

private noncomputable def hpvCaller {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) : QueryMachine HpvState where
  init := hpvStartState ⟨0, 0, 0, 0⟩
  query _ := 0
  next p := hpvCallerStep M e p.1
  emit _ := []
  halted st0 := decide (st0.phase = 4)
  finish _ := []

private noncomputable def hpvRequest {k s : ℕ} {Q : Type} (e : Q ≃ Fin s) (st0 : HpvState) :
    Option (QueryReplay.CheckedGate.State k Q) :=
  if st0.phase = 3 then
    let N := st0.args.inputLength
    let b := st0.args.blockWidth
    let σ := st0.args.schedule
    let q := st0.args.horizon
    let ws := st0.walk.cur
    let nextWs := st0.walk.next
    let tbl := st0.mem.tbl
    let i := Descending.diffIndex ws.1 nextWs.1
    let words : QueryReplay.Assignments.Words k :=
      { previous := (tbl.lookup (dagChild k σ q i 0)).getD []
        providers := fun h δ =>
          (tbl.lookup (dagChild k σ q i (Fin.succ (finProdFinEquiv (h, δ))))).getD [] }
    some (QueryReplay.Supplier.prepareWords e ⟨N, b, σ, i - 1, words⟩)
  else none

private noncomputable def hpvResume {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (st0 : HpvState) (t : QueryReplay.CheckedGate.State k Q) : HpvState :=
  let i := Descending.diffIndex st0.walk.cur.1 st0.walk.next.1
  let word := (QueryReplay.CheckedGate.machine M e).finish t
  ⟨st0.args, 2, ⟨st0.walk.next, ([], []), st0.walk.stepsLeft - 1⟩,
    ⟨st0.mem.src, (i, word) :: st0.mem.tbl, st0.mem.pad⟩⟩

private theorem length_encNat_succ_le (n : ℕ) :
    (encNat (n + 1)).length ≤ (encNat n).length + 1 := by
  simp only [length_encNat_eq_size]
  exact Nat.size_le.mpr (by have := Nat.lt_size_self n; rw [pow_succ']; omega)

private theorem hpvStepPhase0_inSpace {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) :
    ComputableInSpace (hpvStepPhase0 M e) encHpv encHpv (fun x => (encHpv x).length) := by
  let S : HpvState → ℕ := fun x => (encHpv x).length
  have hid : ComputableInSpace (fun x : HpvState => x) encHpv encHpv S :=
    of_inO ComputableInDegree.id'.inO_one
  have hargs := encHpv_args_budget hid
  have hmem := encHpv_mem_budget hid
  have hb := encHpvArgs_blockWidth_budget hargs
  have hq := encHpvArgs_horizon_budget hargs
  have hsrc := encHpvMem_src_budget hmem
  have hbsz := budget_comp_linear natSize hb
  have hwin := budget_natMul (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) k)
    (budget_natMul (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 3)
      (budget_natMul hb (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 2)))
  have htail := budget_natAdd
    (budget_natMul (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) (k + 1)) hbsz)
    (budget_natAdd (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 2) hwin)
  have hsrcLen := budget_comp_linear Encoding.NativeDecode.wordLength_inSpace hsrc
  have hcmp := budget_natLt hsrcLen htail
  have hcons := budget_bitsAppend
    (budget_const (encIn := encHpv) (Bs := S) (encB := encBits) [false]) hsrc
  have hfullSrc := budget_bitsAppend
    (budget_const (encIn := encHpv) (Bs := S) (encB := encBits) (InitialChunk.headerWord M e)) hsrc
  have hwalk0 :
      ComputableInSpace (fun _ : HpvState => (⟨([], []), ([], []), 0⟩ : HpvWalk))
        encHpv encHpvWalk S :=
    budget_const (encIn := encHpv) (Bs := S) (encB := encHpvWalk) ⟨([], []), ([], []), 0⟩
  have hwalk1 :
      ComputableInSpace (fun _ : HpvState => (⟨([], []), ([], []), 1⟩ : HpvWalk))
        encHpv encHpvWalk S :=
    budget_const (encIn := encHpv) (Bs := S) (encB := encHpvWalk) ⟨([], []), ([], []), 1⟩
  have hnilTbl :=
    budget_const (encIn := encHpv) (Bs := S) (encB := Descending.encTable) []
  have hnilPad := budget_const (encIn := encHpv) (Bs := S) (encB := encBits) []
  have hb0 := encHpv_mk_budget hargs
    (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 0)
    hwalk0 (encHpvMem_mk_budget hcons hnilTbl hnilPad)
  have htbl0 := budget_cons
    (budget_prod (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 0) hfullSrc) hnilTbl
  have hq0 := budget_natIsZero hq
  have hb4 := encHpv_mk_budget hargs
    (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 4)
    hwalk0 (encHpvMem_mk_budget hfullSrc htbl0 hnilPad)
  have hb1 := encHpv_mk_budget hargs
    (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 1)
    hwalk1 (encHpvMem_mk_budget hfullSrc hnilTbl hnilPad)
  refine (budget_ite hcmp hb0 (budget_ite hq0 hb4 hb1)).of_enc_eq fun x => congrArg encHpv ?_
  simp only [hpvStepPhase0, decide_eq_true_eq, List.singleton_append]
  rw [show (k + 1) * x.args.blockWidth.size + (2 + k * (3 * (x.args.blockWidth * 2))) =
      (k + 1) * x.args.blockWidth.size + (2 + Encoding.windowBits k x.args.blockWidth) by
    simp only [Encoding.windowBits]]

private theorem hpvStepPhase1_inSpace :
    ComputableInSpace hpvStepPhase1 encHpv encHpv (fun x => (encHpv x).length) := by
  let S : HpvState → ℕ := fun x => (encHpv x).length
  have hid : ComputableInSpace (fun x : HpvState => x) encHpv encHpv S :=
    of_inO ComputableInDegree.id'.inO_one
  have hargs := encHpv_args_budget hid
  have hwalk := encHpv_walk_budget hid
  have hmem := encHpv_mem_budget hid
  have hcur := encHpvWalk_cur_budget hwalk
  have hnext := encHpvWalk_next_budget hwalk
  have hsteps := encHpvWalk_stepsLeft_budget hwalk
  have hpad := encHpvMem_pad_budget hmem
  have hq1 := budget_natSucc (encHpvArgs_horizon_budget hargs)
  have hwsLen := budget_comp_linear Encoding.NativeDecode.wordLength_inSpace hcur.fst'
  have hcmp1 := budget_natLt hwsLen hq1
  have hcmp2 := budget_natLt
    (budget_comp_linear Encoding.NativeDecode.wordLength_inSpace hpad)
    (budget_natMul hq1 hq1)
  have hbit : ComputableInSpace (fun x : HpvState => [decide (x.walk.cur.1.length = 0)])
      encHpv encBits S := (budget_natIsZero hwsLen).of_enc_eq fun _ => rfl
  have hconsWs := budget_bitsAppend
    (budget_const (encIn := encHpv) (Bs := S) (encB := encBits) [false]) hcur.fst'
  have hconsNext := budget_bitsAppend hbit hnext.fst'
  have hsteps' := budget_natSucc
    (budget_natMul (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 2) hsteps)
  have hconsPad := budget_bitsAppend
    (budget_const (encIn := encHpv) (Bs := S) (encB := encBits) [false]) hpad
  have hnilStack := budget_const (encIn := encHpv) (Bs := S) (encB := encList Walk.encEntry) []
  have hw1 : ComputableInSpace _ encHpv encHpvWalk S :=
    encHpvWalk_mk_budget
      (by simpa only [Walk.encState] using budget_prod hconsWs hnilStack)
      (by simpa only [Walk.encState] using budget_prod hconsNext hnilStack)
      hsteps'
  have hb1 : ComputableInSpace _ encHpv encHpv S :=
    encHpv_mk_budget hargs
      (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 1) hw1 hmem
  have hb2 : ComputableInSpace _ encHpv encHpv S :=
    encHpv_mk_budget hargs
      (budget_const (encIn := encHpv) (Bs := S) (encB := encNat) 1)
      hwalk (encHpvMem_mk_budget (encHpvMem_src_budget hmem) (encHpvMem_tbl_budget hmem) hconsPad)
  let S3 : HpvState → ℕ := fun x => S x + (x.args.horizon + 1)
  have hS3 : ∀ x : HpvState, S x ≤ S3 x := fun _ => Nat.le_add_right _ _
  have hq1_u : ComputableInSpace (fun x : HpvState => x.args.horizon + 1) encHpv encUnary S3 := by
    refine (natToUnary_inSpace.comp hq1).weaken (.of_le_linear 2 2 fun x => ?_)
    have hq_le := length_encNat_succ_le x.args.horizon
    have hqx : (encNat x.args.horizon).length ≤ S x :=
      (encHpvArgs_horizon_length_le x.args).trans (encHpv_args_length_le x)
    dsimp only [S3]
    omega
  have hentry3 : ComputableInSpace (fun x : HpvState => (x.walk.next.1, x.args.horizon + 1))
      encHpv Walk.encEntry S3 := by
    simpa only [Walk.encEntry] using budget_prod (hnext.fst'.weaken (.of_le hS3)) hq1_u
  have hws3 : ComputableInSpace
      (fun x : HpvState => (x.walk.cur.1, [(x.walk.next.1, x.args.horizon + 1)]))
      encHpv Walk.encState S3 := by
    simpa only [Walk.encState] using budget_prod (hcur.fst'.weaken (.of_le hS3))
      (budget_cons hentry3
        (budget_const (encIn := encHpv) (Bs := S3) (encB := encList Walk.encEntry) []))
  have hb3 : ComputableInSpace _ encHpv encHpv S3 :=
    encHpv_mk_budget (hargs.weaken (.of_le hS3))
      (budget_const (encIn := encHpv) (Bs := S3) (encB := encNat) 2)
      (encHpvWalk_mk_budget hws3
        (budget_const (encIn := encHpv) (Bs := S3) (encB := Walk.encState) ([], []))
        (hsteps.weaken (.of_le hS3)))
      (hmem.weaken (.of_le hS3))
  have h23 := (hcmp2.ite hb2 hb3).weaken (S₁ := S) ⟨3, fun x => by
    dsimp only
    split_ifs with hc
    · omega
    · simp only [decide_eq_true_eq, not_lt] at hc
      have hpad_l : x.mem.pad.length ≤ S x := by
        have := (encHpvMem_pad_length_le x.mem).trans (encHpv_mem_length_le x)
        simpa only [encBits_apply] using this
      have hq1_le : x.args.horizon + 1 ≤ (x.args.horizon + 1) * (x.args.horizon + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      dsimp only [S3]
      omega⟩
  refine ((hcmp1.ite hb1 h23).weaken (S₁ := S) ⟨4, fun x => by
    dsimp only
    split_ifs <;> omega⟩).of_enc_eq fun x => congrArg encHpv ?_
  simp only [hpvStepPhase1, decide_eq_true_eq, ← sq, List.singleton_append]

private theorem hpvCanStep_inSpace :
    ComputableInSpace hpvCanStep encHpv encBool (fun x => (encHpv x).length) := by
  have hid : ComputableInSpace (fun x : HpvState => x) encHpv encHpv (fun x => (encHpv x).length) :=
    of_inO ComputableInDegree.id'.inO_one
  have hq := encHpvArgs_horizon_budget (encHpv_args_budget hid)
  have hws := encHpvWalk_cur_budget (encHpv_walk_budget hid)
  have hpad := encHpvMem_pad_budget (encHpv_mem_budget hid)
  have hq1 := budget_natSucc hq
  have hwsLen := budget_comp_linear Encoding.NativeDecode.wordLength_inSpace hws.fst'
  have hc1 := budget_natEq hwsLen hq1
  have hstack : ComputableInSpace Prod.snd Walk.encState (encList Walk.encEntry)
      (fun ws => (Walk.encState ws).length) := by
    simpa only [Walk.encState] using snd encBits (encList Walk.encEntry)
  have hhead : ComputableInSpace (fun ws : Walk.State => ws.2.headD ([], 0)) Walk.encState
      (encProd encBits encUnary) (fun ws => (Walk.encState ws).length) := by
    simpa only [Walk.encEntry] using budget_headD (([], 0) : List Bool × ℕ) hstack
  have hunary : ComputableInSpace (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) := by
    refine ((Encoding.NativeDecode.wordLength_inSpace.of_encIn_eq
      (encIn' := encUnary) (fun n => List.replicate n true)
      (fun n => by rw [encUnary_apply, encBits_apply])).of_enc_eq
      (fun n => by rw [List.length_replicate])).weaken (.of_le fun _ => le_rfl)
  have htop : ComputableInSpace Walk.topLevel Walk.encState encNat
      (fun ws => (Walk.encState ws).length) :=
    (budget_comp_linear hunary hhead.snd').of_enc_eq fun ws => by
      rcases ws with ⟨cur, _ | ⟨⟨t, l⟩, rest⟩⟩ <;> rfl
  have hc2 := budget_natLe (budget_comp_linear htop hws) hq1
  have hpadLen := budget_comp_linear Encoding.NativeDecode.wordLength_inSpace hpad
  have hc3 := budget_natLe (budget_natMul hq1 hq1) hpadLen
  exact (budget_finite (encC := encBool) (fun p : Bool × Bool × Bool => p.1 && p.2.1 && p.2.2)
    (budget_prod hc1 (budget_prod hc2 hc3))).of_enc_eq fun x => congrArg encBool (by
      simp only [hpvCanStep, sq])

private theorem hpvPhase2Finish_inSpace (k : ℕ) :
    ComputableInSpace (hpvPhase2Finish k) (encProd encHpv Walk.encState) encHpv
      (fun p => (encProd encHpv Walk.encState p).length) := by
  let S : HpvState × Walk.State → ℕ := fun p => (encProd encHpv Walk.encState p).length
  have hid : ComputableInSpace (fun p : HpvState × Walk.State => p) (encProd encHpv Walk.encState)
      (encProd encHpv Walk.encState) S :=
    of_inO ComputableInDegree.id'.inO_one
  have hx := hid.fst'
  have hws' := hid.snd'
  have hargs := encHpv_args_budget hx
  have hq := encHpvArgs_horizon_budget hargs
  have hwalk := encHpv_walk_budget hx
  have hmem := encHpv_mem_budget hx
  have hws := encHpvWalk_cur_budget hwalk
  have hsteps := encHpvWalk_stepsLeft_budget hwalk
  have hsrc := encHpvMem_src_budget hmem
  have htbl := encHpvMem_tbl_budget hmem
  have hpad := encHpvMem_pad_budget hmem
  have hq1 := budget_natSucc hq
  have hpeb := budget_comp_linear (hpvPebbleBudget_inSpace (k * 3 + 1)) hq1
  have hu := hws.fst'
  have hv := hws'.fst'
  have hi := Descending.budget_diffIndex hu hv
  have hget := Descending.budget_getD_diffIndex hu hv
  have hlen_lt := budget_natLt (budget_length htbl) hpeb
  have hi0 := budget_natIsZero hi
  have hiPos :=
    budget_natLt
      (budget_const (encIn := encProd encHpv Walk.encState) (Bs := S) (encB := encNat) 0) hi
  have hu_eq_v :
      ComputableInSpace (fun p : HpvState × Walk.State => decide (p.1.walk.cur.1 = p.2.1))
      (encProd encHpv Walk.encState) encBool S :=
    budget_comp_lin (of_inO ComputableInO.eqWords)
      (.of_le_linear 1 1 fun _ => by simp only [length_encProd, encBits_apply]; omega)
      (budget_prod hu hv)
  have hcond := budget_finite (encC := encBool)
    (fun r : Bool × Bool × Bool × Bool => !r.1 && !r.2.1 && r.2.2.1 && r.2.2.2)
    (budget_prod hu_eq_v (budget_prod hget (budget_prod hlen_lt hiPos)))
  have hpush0 := budget_cons
    (budget_prod (budget_const (encIn := encProd encHpv Walk.encState) (Bs := S) (encB := encNat) 0)
      hsrc)
    htbl
  have herase := Descending.budget_erase htbl hi
  have htbl' := budget_ite hu_eq_v htbl
    (budget_ite hget herase (budget_ite hlen_lt (budget_ite hi0 hpush0 htbl) htbl))
  have hb3 := encHpv_mk_budget hargs
    (budget_const (encIn := encProd encHpv Walk.encState) (Bs := S) (encB := encNat) 3)
    (encHpvWalk_mk_budget hws hws' hsteps) hmem
  have hb2 := encHpv_mk_budget hargs
    (budget_const (encIn := encProd encHpv Walk.encState) (Bs := S) (encB := encNat) 2)
    (encHpvWalk_mk_budget hws'
      (budget_const (encIn := encProd encHpv Walk.encState) (Bs := S) (encB := Walk.encState)
        ([], []))
      (budget_natPred hsteps))
    (encHpvMem_mk_budget hsrc htbl' hpad)
  refine (budget_ite hcond hb3 hb2).of_enc_eq fun p => congrArg encHpv ?_
  dsimp only [hpvPhase2Finish]
  have hne : (!(decide (p.1.walk.cur.1 = p.2.1))) = (p.1.walk.cur.1 != p.2.1) :=
    Bool.eq_iff_iff.mpr (by simp [bne])
  rw [hne]
  by_cases hc : (p.1.walk.cur.1 != p.2.1 &&
      !p.1.walk.cur.1.getD (Descending.diffIndex p.1.walk.cur.1 p.2.1) false &&
      decide (p.1.mem.tbl.length < hpvPebbleBudget (k * 3 + 1) (p.1.args.horizon + 1)) &&
      decide (0 < Descending.diffIndex p.1.walk.cur.1 p.2.1)) = true
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq]

private noncomputable def hpvEdgeBound {k : ℕ} (Se : (ℕ × ℕ × ℕ) × List Bool × List Bool → ℕ)
    (x : HpvState) : ℕ :=
  let σ := x.args.schedule
  let q := x.args.horizon
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  Reachability.edgeMax Se (σ, q, pebbles) (q + 1)

private noncomputable def hpvEdgeSpace : (ℕ × ℕ × ℕ) × List Bool × List Bool → ℕ :=
  let encParam := encProd encNat (encProd encNat encNat)
  fun r =>
    (encProd encParam (encProd encBits encBits) (r.1, r.2.1, r.2.2)).length +
      (encProd encParam encNat (r.1, Descending.diffIndex r.2.1 r.2.2)).length +
      (encParam r.1).length

private noncomputable def hpvRoundSpace (k : ℕ) (x : HpvState) : ℕ :=
  (encHpv x).length +
    (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (x.args.horizon + 1) + 1) +
    hpvEdgeBound (k := k) hpvEdgeSpace x

private theorem hpvPhase2Prep_inSpace (k : ℕ) :
    ComputableInSpace (hpvPhase2Prep k) encHpv (encProd encHpv Walk.encState)
      (hpvRoundSpace k) := by
  let encParam := encProd encNat (encProd encNat encNat)
  obtain ⟨Te, hedge⟩ := (Descending.wordStep_inSpace
    (child := fun p : ℕ × ℕ × ℕ => dagChild k p.1 p.2.1) (s := fun p : ℕ × ℕ × ℕ => p.2.2)
    (dagChild_inSpace k) (snd encNat (encProd encNat encNat)).snd').exists_inO
  have hedge' : ComputableInO (fun p => dagEdge k p.1 p.2.1 p.2.2)
      (Reachability.encEdgeArgs encParam) encBool Te hpvEdgeSpace := by
    simpa only [Reachability.encEdgeArgs, dagEdge, hpvEdgeSpace] using hedge
  have hround_step := Walk.computableInSpace_roundStep (encP := encParam) (edge := dagEdge k) hedge'
  let hid := of_inO (ComputableInDegree.id'.inO_one (encIn := encHpv))
  have hargs := encHpv_args_budget hid
  have hσ := encHpvArgs_schedule_budget hargs
  have hq := encHpvArgs_horizon_budget hargs
  have hcur := encHpvWalk_cur_budget (encHpv_walk_budget hid)
  have hq1 := budget_natSucc hq
  have hpeb := budget_comp_linear (hpvPebbleBudget_inSpace (k * 3 + 1)) hq1
  have hSround_ge : ∀ x : HpvState, (encHpv x).length ≤ hpvRoundSpace k x := fun x => by
    dsimp only [hpvRoundSpace]
    omega
  have hq1_unary :
      ComputableInSpace (fun x : HpvState => x.args.horizon + 1) encHpv encUnary
        (hpvRoundSpace k) := by
    refine (natToUnary_inSpace.comp hq1).weaken (.of_le_linear 2 2 fun x => ?_)
    have hq1_le : x.args.horizon + 1 ≤
        (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (x.args.horizon + 1) + 1) :=
      (by omega : x.args.horizon + 1 ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hq_le := length_encNat_succ_le x.args.horizon
    have hqx : (encNat x.args.horizon).length ≤ (encHpv x).length :=
      (encHpvArgs_horizon_length_le x.args).trans (encHpv_args_length_le x)
    dsimp only [hpvRoundSpace]
    omega
  have hr_in : ComputableInSpace
      (fun x : HpvState => (((x.args.schedule, x.args.horizon,
        hpvPebbleBudget (k * 3 + 1) (x.args.horizon + 1)),
        x.args.horizon + 1), x.walk.cur))
      encHpv (Walk.encRound encParam) (hpvRoundSpace k) :=
    budget_prod (budget_prod ((budget_prod hσ (budget_prod hq hpeb)).weaken
      (.of_le hSround_ge)) hq1_unary) (hcur.weaken (.of_le hSround_ge))
  have hround_x := (budget_comp hround_step hr_in ⟨8, fun x => by
    have hlen : (Walk.encRound encParam
        (((x.args.schedule, x.args.horizon, hpvPebbleBudget (k * 3 + 1) (x.args.horizon + 1)),
          x.args.horizon + 1), x.walk.cur)).length ≤
        6 * (encHpv x).length + 6 * (x.args.horizon + 1) + 6 := by
      have hp_le := (length_encNat_mono (hpvPebbleBudget_le (k * 3 + 1) (x.args.horizon + 1))).trans
        (length_encNat_le_self _)
      have hq_le := length_encNat_succ_le x.args.horizon
      simp only [Walk.encRound, encParam, encHpv_apply, encHpvFields, encHpvArgs_apply,
        encHpvArgsFields, encHpvWalk_apply, encHpvWalkFields, encHpvMem_apply, encHpvMemFields,
        length_encProd, encUnary_apply, encBits_apply, List.length_replicate] at hp_le ⊢
      omega
    have hq_mul : x.args.horizon + 2 ≤
        (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (x.args.horizon + 1) + 1) :=
      (by omega : x.args.horizon + 2 ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [hpvRoundSpace, hpvEdgeBound] at hlen hq_mul ⊢
    omega⟩).snd'
  exact (budget_prod (hid.weaken (.of_le hSround_ge)) hround_x).of_enc_eq fun _ => rfl

private theorem hpvStepPhase2_inSpace (k : ℕ) :
    ComputableInSpace (hpvStepPhase2 k) encHpv encHpv (fun x => (encHpv x).length) := by
  let hid := of_inO (ComputableInDegree.id'.inO_one (encIn := encHpv))
  have hcore : ComputableInSpace (fun x => hpvPhase2Finish k (hpvPhase2Prep k x)) encHpv encHpv
      (hpvRoundSpace k) :=
    budget_comp_linear (hpvPhase2Finish_inSpace k) (hpvPhase2Prep_inSpace k)
  have hedge_le : ∀ x : HpvState, hpvCanStep x = true →
      hpvRoundSpace k x ≤ 100 * ((encHpv x).length + 1) := by
    intro x hx
    simp only [hpvCanStep, Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with ⟨⟨_, htop_le⟩, hpad_le⟩
    set q := x.args.horizon
    have htop_mul : (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (q + 1) + 1) ≤
        6 * (q + 1) ^ 2 := by
      have h1 := Nat.mul_le_mul (Nat.add_le_add_right htop_le 1)
        (Nat.add_le_add_right (Nat.add_le_add_right htop_le (q + 1)) 1)
      nlinarith
    have hpeb_len : (encNat (hpvPebbleBudget (k * 3 + 1) (q + 1))).length ≤ q + 1 :=
      (length_encNat_mono (hpvPebbleBudget_le (k * 3 + 1) (q + 1))).trans (length_encNat_le_self _)
    have hpad_l : (q + 1) ^ 2 ≤ (encHpv x).length := by
      have : x.mem.pad.length ≤ (encHpv x).length := by
        simpa only [encBits_apply] using
          (encHpvMem_pad_length_le x.mem).trans (encHpv_mem_length_le x)
      exact hpad_le.trans this
    have hemax : hpvEdgeBound (k := k) hpvEdgeSpace x ≤ 30 * (encHpv x).length + 30 := by
      refine listMax_le fun u hu => listMax_le fun v hv => ?_
      have hul : u.length = q + 1 := Cslib.BitString.mem_enumList.mp hu
      have hvl : v.length = q + 1 := Cslib.BitString.mem_enumList.mp hv
      have hdiff_len : (encNat (Descending.diffIndex u v)).length ≤ q + 1 :=
        (length_encNat_mono (diffIndex_le_length u v)).trans
          (by rw [hul]; exact length_encNat_le_self _)
      have hq_le : q + 1 ≤ (encHpv x).length :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) (q + 1)).trans hpad_l
      have hσ_le : (encNat x.args.schedule).length ≤ (encHpv x).length :=
        (encHpvArgs_schedule_length_le x.args).trans (encHpv_args_length_le x)
      have hqenc_le : (encNat x.args.horizon).length ≤ (encHpv x).length :=
        (encHpvArgs_horizon_length_le x.args).trans (encHpv_args_length_le x)
      simp only [hpvEdgeSpace, length_encProd, encBits_apply, hul, hvl]
      dsimp only [q] at hdiff_len hq_le hpeb_len
      omega
    dsimp only [hpvRoundSpace, q] at htop_mul hpad_l ⊢
    omega
  have hguard_lin : ComputableInSpace
      (fun x : HpvState => if hpvCanStep x then hpvPhase2Finish k (hpvPhase2Prep k x) else x)
      encHpv encHpv (fun x => (encHpv x).length) :=
    (hpvCanStep_inSpace.ite hcore hid).weaken ⟨102, fun x => by
      dsimp only
      split_ifs with hx
      · have := hedge_le x hx
        omega
      · omega⟩
  have hwalk := encHpv_walk_budget hid
  have hsteps0 := budget_natIsZero (encHpvWalk_stepsLeft_budget hwalk)
  have hhaltSt := encHpv_mk_budget (encHpv_args_budget hid)
    (budget_const (encIn := encHpv) (Bs := fun x => (encHpv x).length) (encB := encNat) 4)
    (encHpvWalk_mk_budget (encHpvWalk_cur_budget hwalk) (encHpvWalk_next_budget hwalk)
      (budget_const (encIn := encHpv) (Bs := fun x => (encHpv x).length) (encB := encNat) 0))
    (encHpv_mem_budget hid)
  refine (budget_ite hsteps0 hhaltSt hguard_lin).of_enc_eq fun x => congrArg encHpv ?_
  simp only [hpvStepPhase2, decide_eq_true_eq]

private theorem hpvCallerStep_inSpace {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) :
    ComputableInSpace (hpvCallerStep M e) encHpv encHpv (fun x => (encHpv x).length) := by
  have hid := of_inO (ComputableInDegree.id'.inO_one (encIn := encHpv))
  have hp := encHpv_phase_budget hid
  have h0 := budget_natEq hp (budget_const (encIn := encHpv) (Bs := fun x => (encHpv x).length)
    (encB := encNat) 0)
  have h1 := budget_natEq hp (budget_const (encIn := encHpv) (Bs := fun x => (encHpv x).length)
    (encB := encNat) 1)
  have h2 := budget_natEq hp (budget_const (encIn := encHpv) (Bs := fun x => (encHpv x).length)
    (encB := encNat) 2)
  refine (budget_ite h0 (hpvStepPhase0_inSpace M e)
    (budget_ite h1 hpvStepPhase1_inSpace
      (budget_ite h2 (hpvStepPhase2_inSpace k) hid))).of_enc_eq fun x => congrArg encHpv ?_
  simp only [hpvCallerStep, decide_eq_true_eq]

private theorem hpvRequest_inSpace {k s : ℕ} {Q : Type} [Finite Q] (e : Q ≃ Fin s) :
    ComputableInSpace (hpvRequest (k := k) e) encHpv
      (encOption (QueryReplay.CheckedGate.encState (k := k) (Q := Q)))
      (fun x => (encHpv x).length) := by
  have hid := of_inO (ComputableInDegree.id'.inO_one (encIn := encHpv))
  have hargs := encHpv_args_budget hid
  have hN := encHpvArgs_inputLength_budget hargs
  have hb := encHpvArgs_blockWidth_budget hargs
  have hσ := encHpvArgs_schedule_budget hargs
  have hq := encHpvArgs_horizon_budget hargs
  have hphase3 := budget_natEq (encHpv_phase_budget hid)
    (budget_const (encIn := encHpv) (Bs := fun x => (encHpv x).length) (encB := encNat) 3)
  have hwalk := encHpv_walk_budget hid
  have htbl := encHpvMem_tbl_budget (encHpv_mem_budget hid)
  have hi := Descending.budget_diffIndex
    (encHpvWalk_cur_budget hwalk).fst' (encHpvWalk_next_budget hwalk).fst'
  have hp_dag := budget_prod (budget_prod hσ (budget_prod hq
    (budget_const (encIn := encHpv) (Bs := fun x => (encHpv x).length) (encB := encNat) 0))) hi
  have hlookup (a : Fin (k * 3 + 1)) :
      ComputableInSpace
        (fun x : HpvState =>
          (x.mem.tbl.lookup (dagChild k x.args.schedule x.args.horizon
            (Descending.diffIndex x.walk.cur.1 x.walk.next.1) a)).getD [])
        encHpv encBits (fun x => (encHpv x).length) :=
    Descending.budget_lookup htbl (budget_comp_linear (dagChild_inSpace k a) hp_dag)
  have hprev := hlookup 0
  have hprovs : ComputableInSpace
      (fun x : HpvState => fun (h : Fin k) (δ : Fin 3) =>
        (x.mem.tbl.lookup (dagChild k x.args.schedule x.args.horizon
          (Descending.diffIndex x.walk.cur.1 x.walk.next.1)
          (Fin.succ (finProdFinEquiv (h, δ))))).getD [])
      encHpv (QueryReplay.Providers.Labels.encProviderWords (k := k))
      (fun x => (encHpv x).length) :=
    pi_linear fun h => pi_linear fun δ => hlookup (Fin.succ (finProdFinEquiv (h, δ)))
  have hwords := QueryReplay.Assignments.encWords_mk_budget hprev hprovs
  have hwordArgs := QueryReplay.Supplier.encWordArgs_mk_budget hN hb hσ (budget_natPred hi) hwords
  have hprep := budget_comp_linear (QueryReplay.Supplier.prepareWords_inSpace (k := k) e) hwordArgs
  have hsome := budget_comp_linear
    (of_inO (ComputableInDegree.optionSome
      (enc₁ := QueryReplay.CheckedGate.encState (k := k) (Q := Q))
      (enc := encOption (QueryReplay.CheckedGate.encState (k := k) (Q := Q)))).inO_one)
    hprep
  refine (budget_ite hphase3 hsome
    (budget_const (encIn := encHpv) (Bs := fun x => (encHpv x).length)
      (encB := encOption (QueryReplay.CheckedGate.encState (k := k) (Q := Q))) none)).of_enc_eq
    fun x => congrArg (encOption _) ?_
  simp only [hpvRequest, decide_eq_true_eq]

private theorem hpvResume_inSpace {k s : ℕ} {Q : Type} [Finite Q] (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) :
    ComputableInSpace
      (fun p : HpvState × QueryReplay.CheckedGate.State k Q => hpvResume M e p.1 p.2)
      (encProd encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q))) encHpv
      (fun p =>
        (encProd encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q)) p).length) := by
  have hx := fst encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q))
  have ht := snd encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q))
  have hword := budget_comp_linear (QueryReplay.CheckedGate.machine_finish_inSpace M e) ht
  have hargs := encHpv_args_budget hx
  have hwalk := encHpv_walk_budget hx
  have hmem := encHpv_mem_budget hx
  have hws := encHpvWalk_cur_budget hwalk
  have hnext := encHpvWalk_next_budget hwalk
  have hsteps := encHpvWalk_stepsLeft_budget hwalk
  have hsrc := encHpvMem_src_budget hmem
  have htbl := encHpvMem_tbl_budget hmem
  have hpad := encHpvMem_pad_budget hmem
  have hi := Descending.budget_diffIndex hws.fst' hnext.fst'
  have htbl' := budget_cons (budget_prod hi hword) htbl
  have hwalk' := encHpvWalk_mk_budget hnext
    (budget_const (encB := Walk.encState) ([], [])) (budget_natPred hsteps)
  exact encHpv_mk_budget hargs (budget_const (encB := encNat) 2) hwalk'
    (encHpvMem_mk_budget hsrc htbl' hpad)

/-- Hopcroft–Paul–Valiant `ScheduleSearch.Evaluator` replaying block intervals along a Savitch
pebbling walk over checked replay gates on the read-only input. -/
noncomputable def hpvEvaluator {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) : ScheduleSearch.Evaluator where
  State := HpvState ⊕ (HpvState × QueryReplay.CheckedGate.State k Q)
  encState := QueryMachine.encWithCalls encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q))
  machine := (hpvCaller M e).withCalls (QueryReplay.CheckedGate.machine M e)
    (hpvRequest e) (hpvResume M e)
  start := fun a => .inl (hpvStartState a)
  outcome := fun (a, st) =>
    Sum.elim
      (fun st0 => RootDecision.classify k e (a.blockWidth, (st0.mem.tbl.lookup a.horizon).getD []))
      (fun _ => none) st
  machine_query_inSpace := QueryMachine.withCalls_query_inSpace (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) encHpv
    (QueryReplay.CheckedGate.encState (k := k) (Q := Q)) (budget_const 0)
    (QueryReplay.CheckedGate.machine_query_inSpace M e) (hpvRequest_inSpace e)
  machine_next_inSpace := QueryMachine.withCalls_next_inSpace (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) encHpv
    (QueryReplay.CheckedGate.encState (k := k) (Q := Q))
    ((budget_comp_linear (hpvCallerStep_inSpace M e) (fst encHpv (encOption encBool))).of_enc_eq
      fun _ => rfl)
    (QueryReplay.CheckedGate.machine_next_inSpace M e)
    (QueryReplay.CheckedGate.machine_halted_inSpace M e)
    (hpvRequest_inSpace e) (hpvResume_inSpace M e)
  machine_halted_inSpace := QueryMachine.withCalls_halted_inSpace (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) encHpv
    (QueryReplay.CheckedGate.encState (k := k) (Q := Q))
    (budget_natEq (encHpv_phase_budget (of_inO ComputableInDegree.id'.inO_one))
      (budget_const (encB := encNat) 4))
  start_inSpace := by
    have hstart := of_inO ScheduleSearch.encStartArgs_fields_deg.inO_one
    have hid : ComputableInSpace
        (fun a : ScheduleSearch.StartArgs =>
          (⟨a.inputLength, a.blockWidth, a.schedule, a.horizon⟩ : HpvArgs))
        ScheduleSearch.encStartArgs encHpvArgs
        (fun a => (ScheduleSearch.encStartArgs a).length) :=
      encHpvArgs_mk_budget hstart.fst' hstart.snd'.fst' hstart.snd'.snd'.fst'
        hstart.snd'.snd'.snd'
    have hc := encHpv_mk_budget hid (budget_const (encB := encNat) 0)
      (budget_const (encB := encHpvWalk) ⟨([], []), ([], []), 0⟩)
      (budget_const (encB := encHpvMem) ⟨[], [], []⟩)
    exact (budget_comp_linear (of_inO (ComputableInO.inl encHpv
      (encProd encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q))))) hc).of_enc_eq
      fun _ => rfl
  outcome_inSpace := by
    have hargs := fst ScheduleSearch.encArgs
      (QueryMachine.encWithCalls encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q)))
    have hst := snd ScheduleSearch.encArgs
      (QueryMachine.encWithCalls encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q)))
    have hargsF : ComputableInSpace
        (fun p : ScheduleSearch.Args × HpvState =>
          (p.1.inputLength, p.1.blockWidth, p.1.horizon))
        (encProd ScheduleSearch.encArgs encHpv) ScheduleSearch.encArgsFields
        (fun p => (encProd ScheduleSearch.encArgs encHpv p).length) :=
      budget_comp_linear (of_inO ScheduleSearch.encArgs_fields_deg.inO_one)
        (fst ScheduleSearch.encArgs encHpv)
    have hlhs : ComputableInSpace
        (fun p : ScheduleSearch.Args × HpvState =>
          RootDecision.classify k e (p.1.blockWidth, (p.2.mem.tbl.lookup p.1.horizon).getD []))
        (encProd ScheduleSearch.encArgs encHpv) (encOption encBool)
        (fun p => (encProd ScheduleSearch.encArgs encHpv p).length) :=
      budget_comp_linear (RootDecision.classify_inSpace (k := k) e)
        (budget_prod hargsF.snd'.fst'
          (Descending.budget_lookup
            (encHpvMem_tbl_budget (encHpv_mem_budget (snd ScheduleSearch.encArgs encHpv)))
            hargsF.snd'.snd'))
    have hbody := sumElimSnd hlhs
      (budget_const (encIn := encProd ScheduleSearch.encArgs
        (encProd encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q)))) none)
    exact (budget_comp_linear hbody (budget_prod hargs hst)).of_enc_eq fun p => by
      rcases p with ⟨a, st | st⟩ <;> rfl

/-- Per-schedule workspace allowance of `hpvEvaluator`. -/
def hpvAllowance (k K N b q : ℕ) : ℕ :=
  K * ((q + 1) ^ 2 +
    hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
    b + Nat.log2 N + 1)

theorem hpvAllowance_eq (k K N b q : ℕ) :
    hpvAllowance k K N b q = K * ((q + 1) ^ 2 +
      hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
      b + Nat.log2 N + 1) := by
  rw [hpvAllowance]

private theorem replicate_append_singleton_eq_ofFn (q : ℕ) :
    List.replicate q false ++ [true] = List.ofFn fun i : Fin (q + 1) => decide (i.val = q) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
  rw [List.getElem_ofFn]
  dsimp only
  by_cases hlt : i < q
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
    exact (decide_eq_false (by omega)).symm
  · have heq : i = q := by omega
    subst heq
    rw [List.getElem_append_right (by simp), List.getElem_singleton]
    simp

private theorem diffIndex_lt_of_ne {u v : List Bool} (huv : u ≠ v) (hlen : u.length = v.length) :
    Descending.diffIndex u v < u.length := by
  unfold Descending.diffIndex
  cases hf : (List.range u.length).find? fun i => u.getD i false != v.getD i false with
  | some j => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
  | none =>
    exfalso
    apply huv
    refine List.ext_getElem hlen fun j hj _ => ?_
    have hnone := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hlen ▸ hj), Option.getD_some, bne_iff_ne, ne_eq, not_not] at hnone
    exact hnone

private theorem pow_size_le_of_lt_pow {k q σ : ℕ} (hσ : σ < 3 ^ ((k + 1) * q)) :
    (encNat σ).length ≤ 2 * (k + 1) * q := by
  have hlt4 : 3 ^ ((k + 1) * q) ≤ 2 ^ (2 * (k + 1) * q) := by
    calc
      3 ^ ((k + 1) * q) ≤ 4 ^ ((k + 1) * q) := Nat.pow_le_pow_left (by decide) _
      _ = (2 ^ 2) ^ ((k + 1) * q) := rfl
      _ = 2 ^ (2 * ((k + 1) * q)) := by rw [← pow_mul]
      _ = 2 ^ (2 * (k + 1) * q) := by ring_nf
  have hlt2 : σ < 2 ^ (2 * (k + 1) * q) := lt_of_lt_of_le hσ hlt4
  rw [length_encNat_eq_size, Nat.size_le]
  exact hlt2

private theorem context_length_le {k σ n q : ℕ} (hnq : n ≤ q) :
    (QueryReplay.Gate.encContext (k := k)
      ⟨(ScheduleRead.origin k 0 (σ, n)).1,
       (ScheduleRead.origin k 0 (σ, n)).2,
       ScheduleRead.fullrow k (σ, n)⟩).length ≤
      8 * Nat.log2 (q + 1) + 28 * (k + 1) + 32 := by
  have hpos : (ScheduleRead.origin k 0 (σ, n)).1 ≤ q :=
    (ScheduleRead.iterate_snd_le k 0 2 σ n).trans hnq
  have hneg : (ScheduleRead.origin k 0 (σ, n)).2 ≤ q :=
    (ScheduleRead.iterate_snd_le k 0 0 σ n).trans hnq
  have hsz_pos : (encNat (ScheduleRead.origin k 0 (σ, n)).1).length ≤ Nat.log2 (q + 1) + 1 := by
    refine (length_encNat_mono (hpos.trans (Nat.le_succ q))).trans ?_
    rw [length_encNat_eq_size, ← natLog2_add_one_eq_size (Nat.succ_pos q)]
  have hsz_neg : (encNat (ScheduleRead.origin k 0 (σ, n)).2).length ≤ Nat.log2 (q + 1) + 1 := by
    refine (length_encNat_mono (hneg.trans (Nat.le_succ q))).trans ?_
    rw [length_encNat_eq_size, ← natLog2_add_one_eq_size (Nat.succ_pos q)]
  have hrow : (encPi (encFinite SignType) (ScheduleRead.fullrow k (σ, n))).length ≤
      7 * (k + 1) := by
    have hl := length_encPi_le (encFinite SignType) (ScheduleRead.fullrow k (σ, n))
      (bound := Nat.card SignType) fun _ => (length_encFinite_lt _).le
    have hcard : Nat.card SignType = 3 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hopt : Fintype.card (Option (Fin k)) = k + 1 := by
      simp [Fintype.card_option, Fintype.card_fin]
    rw [hcard, hopt] at hl
    omega
  simp only [QueryReplay.Gate.encContext_apply, QueryReplay.Gate.encContextFields, length_encProd]
  omega

private theorem encHpv_length_le (N b σ q phase : ℕ) (ws nextWs : Walk.State) (stepsLeft : ℕ)
    (src : List Bool) (tbl : List (ℕ × List Bool)) (pad : List Bool) :
    (encHpv ⟨⟨N, b, σ, q⟩, phase, ⟨ws, nextWs, stepsLeft⟩, ⟨src, tbl, pad⟩⟩).length ≤
      32 * ((encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length +
        (encNat phase).length + (Walk.encState ws).length + (Walk.encState nextWs).length +
        (encNat stepsLeft).length + src.length + (Descending.encTable tbl).length +
        pad.length + 1) := by
  simp only [encHpv_apply, encHpvFields, encHpvArgs_apply, encHpvArgsFields, encHpvWalk_apply,
    encHpvWalkFields, encHpvMem_apply, encHpvMemFields, length_encProd, encBits_apply]
  omega

private abbrev hpvBaseSpace (k N b q : ℕ) : ℕ :=
  (q + 1) ^ 2 + hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
    b + Nat.log2 N + 1

private abbrev hpvConstW (k s : ℕ) : ℕ :=
  7 * k + (s + 1).size + 8

private noncomputable abbrev hpvConstGate (k : ℕ) (Q : Type) : ℕ :=
  2048 * (k + 1) * (Nat.card (Option Q) + Nat.card OutputSummary + 1) +
    4 * (28 * (k + 1) + 32) + 64

private noncomputable abbrev hpvConstK (k s : ℕ) (Q : Type) : ℕ :=
  10000 * (hpvConstW k s + hpvConstGate k Q + k + 1)

private theorem hpv_callee_enc_le {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b]
    (σ i q : ℕ) (words : QueryReplay.Assignments.Words k) (u : ℕ)
    (hiq : i - 1 ≤ q) (hprev : words.previous.length ≤ Encoding.width k s b)
    (hw : Encoding.width k s b ≤ hpvConstW k s * (b + 1)) :
    (QueryReplay.CheckedGate.encState ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) u)).length ≤
      (hpvConstW k s + hpvConstGate k Q) * hpvBaseSpace k w.length b q := by
  have hbnd := QueryReplay.Supplier.length_runFrom_prepareWords_le M e w b σ (i - 1) u words
  dsimp only at hbnd
  let C_ctx := 28 * (k + 1) + 32
  let S_base := hpvBaseSpace k w.length b q
  let CardSum := Nat.card (Option Q) + Nat.card OutputSummary + 1
  have hctx := context_length_le (k := k) (σ := σ) hiq
  have h1 : words.previous.length + 1 ≤ hpvConstW k s * (b + 1) + 1 :=
    Nat.add_le_add_right (hprev.trans hw) 1
  have h2 : 2 * (QueryReplay.Gate.encContext
      ⟨(ScheduleRead.origin k 0 (σ, i - 1)).1,
       (ScheduleRead.origin k 0 (σ, i - 1)).2,
       ScheduleRead.fullrow k (σ, i - 1)⟩).length + 2 ≤
      2 * C_ctx + 16 * Nat.log2 (q + 1) + 2 :=
    Nat.add_le_add_right (by have := Nat.mul_le_mul_left 2 hctx; omega) 2
  have hraw : (QueryReplay.CheckedGate.encState ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) u)).length ≤
      hpvConstW k s * (b + 1) + 2 * C_ctx + 16 * Nat.log2 (q + 1) + 4 +
        1024 * (k + 1) * (b + Nat.log2 w.length + CardSum) := by
    have hcard_assoc : b + Nat.log2 w.length + Nat.card (Option Q) +
        Nat.card OutputSummary + 1 = b + Nat.log2 w.length + CardSum := by
      dsimp only [CardSum]
      ring
    rw [← hcard_assoc]
    linarith only [hbnd, h1, h2]
  have hS_pos : 1 ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
  have hlog_sq : Nat.log2 (q + 1) ≤ S_base := by
    have := Nat.log2_le_size (q + 1)
    have := Nat.size_le_self (q + 1)
    have : q + 1 ≤ (q + 1) ^ 2 := by nlinarith only
    dsimp only [S_base, hpvBaseSpace]
    omega
  have hC_w_le : hpvConstW k s * (b + 1) ≤ hpvConstW k s * S_base :=
    Nat.mul_le_mul_left _ (by dsimp only [S_base, hpvBaseSpace]; omega)
  have hsum_card : b + Nat.log2 w.length + CardSum ≤ 2 * CardSum * S_base := by
    have hCard : 1 ≤ CardSum := by dsimp only [CardSum]; omega
    have hbN : b + Nat.log2 w.length + 1 ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
    have hs1 : S_base ≤ CardSum * S_base := Nat.le_mul_of_pos_left S_base hCard
    have hs2 : CardSum ≤ CardSum * S_base := Nat.le_mul_of_pos_right CardSum hS_pos
    linarith only [hbN, hs1, hs2]
  have h1024 : 1024 * (k + 1) * (b + Nat.log2 w.length + CardSum) ≤
      2048 * (k + 1) * CardSum * S_base := by
    calc
      1024 * (k + 1) * (b + Nat.log2 w.length + CardSum)
          ≤ 1024 * (k + 1) * (2 * CardSum * S_base) := Nat.mul_le_mul_left _ hsum_card
      _ = 2048 * (k + 1) * CardSum * S_base := by ring
  have hctx4 : 2 * C_ctx + 4 ≤ (2 * C_ctx + 4) * S_base := Nat.le_mul_of_pos_right _ hS_pos
  have h16log : 16 * Nat.log2 (q + 1) ≤ 16 * S_base := Nat.mul_le_mul_left 16 hlog_sq
  have hlin : (2 * C_ctx + 4) * S_base + 16 * S_base ≤ (4 * C_ctx + 64) * S_base := by
    have := Nat.mul_le_mul_right S_base (show 2 * C_ctx + 4 + 16 ≤ 4 * C_ctx + 64 by omega)
    linarith only [this]
  have hfinal : hpvConstW k s * S_base + ((2 * C_ctx + 4) * S_base + 16 * S_base) +
      2048 * (k + 1) * CardSum * S_base ≤ (hpvConstW k s + hpvConstGate k Q) * S_base := by
    dsimp only [hpvConstGate, C_ctx, CardSum] at hlin ⊢
    linarith only [hlin]
  change _ ≤ (hpvConstW k s + hpvConstGate k Q) * S_base
  exact hraw.trans (by linarith only [hC_w_le, hctx4, h16log, h1024, hfinal])

private theorem hpv_step_normal {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool)
    (args : HpvArgs) (phase : ℕ) (wk : HpvWalk) (mem : HpvMem)
    (hlt : phase < 4) (hne3 : phase ≠ 3) :
    (hpvEvaluator M e).machine.step w (Sum.inl ⟨args, phase, wk, mem⟩) =
      Sum.inl (hpvCallerStep M e ⟨args, phase, wk, mem⟩) := by
  have hreq : hpvRequest (k := k) e ⟨args, phase, wk, mem⟩ = none := by
    simp [hpvRequest, hne3]
  have hne4 : phase ≠ 4 := by omega
  have hhal : (hpvCaller M e).halted ⟨args, phase, wk, mem⟩ = false := by
    change decide (phase = 4) = false
    simp [hne4]
  exact (QueryMachine.withCalls_step_normal (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) w
    ⟨args, phase, wk, mem⟩ hreq).trans
    (by rw [QueryMachine.step, hhal]; rfl)

private noncomputable abbrev hpvWalkStepFn {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (fullSrc : List Bool) :
    Walk.State × List (ℕ × List Bool) → Walk.State × List (ℕ × List Bool) :=
  fun (ws, tbl) =>
    let dagN := q + 1
    let pebbles := hpvPebbleBudget (k * 3 + 1) dagN
    let edge := dagEdge k (σ, q, pebbles)
    let gates := dagEvalGate M e w w.length b σ
    let ws' := Walk.step edge dagN ws
    (ws', Descending.tableStep (dagChild k σ q) gates fullSrc pebbles ws.1 ws'.1 tbl)

private noncomputable abbrev hpvMkWalkState {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (fullSrc : List Bool) (j : ℕ) : HpvState :=
  let dagN := q + 1
  let dst := Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}
  let initS : Walk.State × List (ℕ × List Bool) :=
    ((List.replicate dagN false, [(dst, dagN)]), [])
  let (ws, tbl) := (hpvWalkStepFn M e w b q σ fullSrc)^[j] initS
  ⟨⟨w.length, b, σ, q⟩, 2, ⟨ws, ([], []), (2 ^ (dagN + 1) - 1) - j⟩,
    ⟨fullSrc, tbl, List.replicate (dagN ^ 2) false⟩⟩

private theorem hpv_walk_fst_step {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (fullSrc : List Bool) (j : ℕ) :
    ((hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), [])).1 =
      (Walk.step (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1))^[j]
        (List.replicate (q + 1) false,
          [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]) := by
  induction j with
  | zero => rfl
  | succ j ihj => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihj]

private theorem hpv_walk_enc_bound {k s : ℕ}
    (w : List Bool) (b q σ : ℕ) (hq_pos : 0 < q) (fullSrc : List Bool)
    (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hwidth_le : Encoding.width k s b ≤ hpvConstW k s * (b + 1))
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q)
    (phase steps : ℕ) (ws1 ws2 : Walk.State) (tbl : List (ℕ × List Bool))
    (hph : (encNat phase).length ≤ 2)
    (hw1 : (Walk.encState ws1).length ≤ 6 * (((q + 1) + 1) * ((q + 1) + (q + 1) + 1)))
    (hw2 : (Walk.encState ws2).length ≤ 6 * (((q + 1) + 1) * ((q + 1) + (q + 1) + 1)))
    (htbl : (Descending.encTable tbl).length ≤
      hpvPebbleBudget (k * 3 + 1) (q + 1) *
        (4 * (Nat.log2 (q + 1) + 1) + 2 * Encoding.width k s b + 3))
    (hst : (encNat steps).length ≤ (q + 1) + 1) :
    (encHpv ⟨⟨w.length, b, σ, q⟩, phase, ⟨ws1, ws2, steps⟩,
        ⟨fullSrc, tbl, List.replicate ((q + 1) ^ 2) false⟩⟩).length + 1 ≤
      32 * (3 * hpvConstW k s + 2 * (k + 1) + 64) * hpvBaseSpace k w.length b q := by
  let dagN := q + 1
  let pebbles := hpvPebbleBudget (k * 3 + 1) dagN
  let S_base := hpvBaseSpace k w.length b q
  have hS_pos : 1 ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
  have hS_q2 : dagN ^ 2 ≤ S_base := by dsimp only [S_base, hpvBaseSpace, dagN]; omega
  have henc := encHpv_length_le w.length b σ q phase ws1 ws2 steps fullSrc tbl
    (List.replicate (dagN ^ 2) false)
  rw [List.length_replicate, hfullSrc_len] at henc
  have h1 : pebbles * (4 * (Nat.log2 dagN + 1) + 2 * Encoding.width k s b + 3) ≤
      2 * hpvConstW k s * S_base := by
    have h11 : 4 * (Nat.log2 dagN + 1) + 2 * Encoding.width k s b + 3 ≤
        2 * hpvConstW k s * (b + Nat.log2 dagN + 1) := by
      have hCw8 : 8 ≤ hpvConstW k s := by dsimp only [hpvConstW]; omega
      have hlog_dag : dagN.size = Nat.log2 dagN + 1 :=
        (natLog2_add_one_eq_size (Nat.succ_pos q)).symm
      have hlog1 : 1 ≤ Nat.log2 dagN := by
        have hsz := Nat.lt_size.mpr (by omega : 2 ^ 1 ≤ dagN)
        omega
      nlinarith only [hwidth_le, hCw8, hlog1]
    exact (Nat.mul_le_mul_left pebbles h11).trans (by
      rw [show pebbles * (2 * hpvConstW k s * (b + Nat.log2 dagN + 1)) =
        2 * hpvConstW k s * (pebbles * (b + Nat.log2 dagN + 1)) by ring]
      exact Nat.mul_le_mul_left _ (by dsimp only [S_base, hpvBaseSpace, dagN, pebbles]; omega))
  have hdag2 : 2 ≤ dagN := by omega
  have h2 : 6 * ((dagN + 1) * (dagN + dagN + 1)) ≤ 24 * S_base :=
    (by nlinarith only [hdag2] : 6 * ((dagN + 1) * (dagN + dagN + 1)) ≤ 24 * dagN ^ 2).trans
      (Nat.mul_le_mul_left 24 hS_q2)
  have hdag_sq : dagN + 1 ≤ 2 * S_base :=
    (by nlinarith only [hdag2] : dagN + 1 ≤ 2 * dagN ^ 2).trans (Nat.mul_le_mul_left 2 hS_q2)
  have hsrc_le : Encoding.width k s b ≤ hpvConstW k s * S_base :=
    hwidth_le.trans (Nat.mul_le_mul_left _ (by dsimp only [S_base, hpvBaseSpace]; omega))
  dsimp only [dagN, pebbles, S_base] at henc h1 h2 hdag_sq hsrc_le hS_q2 hS_pos ⊢
  nlinarith only [henc, hph, hw1, hw2, htbl, hst, hbase_step, h1, h2, hdag_sq, hsrc_le,
    hS_q2, hS_pos]

private theorem hpv_walk_step_bounds {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (fullSrc : List Bool)
    (value : ℕ → List Bool) (hvalue0 : value 0 = fullSrc)
    (hvalueSucc : ∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a))
    (hval_len : ∀ i < q + 1, (value i).length ≤ Encoding.width k s b)
    (hreach : Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
      (q + 1) (q + 1) (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true) (j : ℕ) :
    let initS : Walk.State × List (ℕ × List Bool) :=
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), [])
    let cur := (hpvWalkStepFn M e w b q σ fullSrc)^[j] initS
    (Walk.encState cur.1).length ≤ 6 * (((q + 1) + 1) * ((q + 1) + (q + 1) + 1)) ∧
    (Descending.encTable cur.2).length ≤ hpvPebbleBudget (k * 3 + 1) (q + 1) *
      (4 * (Nat.log2 (q + 1) + 1) + 2 * Encoding.width k s b + 3) ∧
    (encNat ((2 ^ ((q + 1) + 1) - 1) - j)).length ≤ (q + 1) + 1 ∧
    Descending.Holds value (Cslib.BitString.supportOfList (q + 1) cur.1.1) cur.2 ∧
    cur.1.1.length = q + 1 ∧ Walk.topLevel cur.1 ≤ q + 1 := by
  intro initS cur
  let dagN := q + 1
  let pebbles := hpvPebbleBudget (k * 3 + 1) dagN
  let edge := dagEdge k (σ, q, pebbles)
  have hinitW : Walk.Width dagN initS.1 :=
    ⟨List.length_replicate, by simp [initS, dagN, Cslib.BitString.length_indicatorList]⟩
  have hhw := Walk.width_iterate edge (w := dagN) (s := initS.1) hinitW j
  have hhd := Walk.levelsLE_iterate edge dagN (s := initS.1) (Walk.levelsLE_singleton dagN _) j
  have hfst := hpv_walk_fst_step M e w b q σ fullSrc j
  have hholds := holds_joint_walk edge (dagChild k σ q) (dagEvalGate M e w w.length b σ)
    fullSrc pebbles dagN value (dagChild_lt k σ q) hvalue0 hvalueSucc rfl hreach j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [cur]
    rw [hfst]
    exact Walk.length_encState_le hhw hhd
  · rw [natLog2_add_one_eq_size (Nat.succ_pos q)]
    exact (length_encTable_bound value hholds.1 hval_len).trans (Nat.mul_le_mul_right _ hholds.2)
  · rw [length_encNat_eq_size, Nat.size_le]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
  · dsimp only [cur]
    rw [hfst]
    exact hholds.1
  · dsimp only [cur]
    rw [hfst]
    exact hhw.1
  · dsimp only [cur]
    rw [hfst]
    exact Walk.topLevel_le hhd

private theorem hpv_walk_mkLen_raw {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ) (hq_pos : 0 < q) (fullSrc : List Bool)
    (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hwidth_le : Encoding.width k s b ≤ hpvConstW k s * (b + 1))
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q)
    (hnilW : (Walk.encState (([], []) : Walk.State)).length ≤ 3)
    (value : ℕ → List Bool) (hvalue0 : value 0 = fullSrc)
    (hvalueSucc : ∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a))
    (hval_len : ∀ i < q + 1, (value i).length ≤ Encoding.width k s b)
    (hreach : Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
      (q + 1) (q + 1) (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true)
    (j : ℕ) :
    (encHpv (hpvMkWalkState M e w b q σ fullSrc j)).length + 1 ≤
      32 * (3 * hpvConstW k s + 2 * (k + 1) + 64) * hpvBaseSpace k w.length b q := by
  obtain ⟨hsl, htbl_len, hst_len, _, _, _⟩ :=
    hpv_walk_step_bounds M e w b q σ fullSrc value hvalue0 hvalueSucc hval_len hreach j
  rcases hst : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) with ⟨ws, tbl⟩
  rw [hst] at hsl htbl_len
  dsimp only [hpvMkWalkState]
  rw [hst]
  exact hpv_walk_enc_bound w b q σ hq_pos fullSrc hfullSrc_len hwidth_le hbase_step 2 _ ws ([], [])
    tbl (by decide) hsl (by nlinarith only [hnilW]) htbl_len hst_len

private theorem hpv_enc_le_allowance {k s : ℕ} {Q : Type} {N b q c len : ℕ}
    (hlen : len ≤ c * hpvBaseSpace k N b q) (hc : c ≤ hpvConstK k s Q) :
    len ≤ hpvAllowance k (hpvConstK k s Q) N b q :=
  hlen.trans (Nat.mul_le_mul_right (hpvBaseSpace k N b q) hc)

private theorem hpv_walk_step_call {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b]
    (q σ : ℕ) (hq_pos : 0 < q) (fullSrc : List Bool)
    (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hwidth_le : Encoding.width k s b ≤ hpvConstW k s * (b + 1))
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q)
    (hnilW : (Walk.encState (([], []) : Walk.State)).length ≤ 3)
    (value : ℕ → List Bool) (hvalue0 : value 0 = fullSrc)
    (hvalueSucc : ∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a))
    (hval_len : ∀ i < q + 1, (value i).length ≤ Encoding.width k s b)
    (hreach : Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
      (q + 1) (q + 1) (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true)
    (j : ℕ) (hj : j < 2 ^ (q + 2) - 1)
    (ws : Walk.State) (tbl : List (ℕ × List Bool))
    (hcur : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) = (ws, tbl))
    (hcan : hpvCanStep (hpvMkWalkState M e w b q σ fullSrc j) = true)
    (hcall : ws.1 ≠
        (Walk.step (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) ws).1 ∧
      !ws.1.getD (Descending.diffIndex ws.1
        (Walk.step (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) ws).1) false ∧
      tbl.length < hpvPebbleBudget (k * 3 + 1) (q + 1) ∧
      0 < Descending.diffIndex ws.1
        (Walk.step (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) ws).1) :
    ∃ d, (hpvEvaluator M e).machine.runFrom w
        (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) d =
        Sum.inl (hpvMkWalkState M e w b q σ fullSrc (j + 1)) ∧
      ∀ t ≤ d, ((hpvEvaluator M e).encState ((hpvEvaluator M e).machine.runFrom w
        (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) t)).length ≤
        hpvAllowance k (hpvConstK k s Q) w.length b q := by
  let pebbles := hpvPebbleBudget (k * 3 + 1) (q + 1)
  let ws' := Walk.step (dagEdge k (σ, q, pebbles)) (q + 1) ws
  let i := Descending.diffIndex ws.1 ws'.1
  let mkWalkState := hpvMkWalkState M e w b q σ fullSrc
  rcases hcall with ⟨hne, hgetf, hlenlt, hipos⟩
  obtain ⟨hws_enc, htbl_len, hst_len, hholds, hws_len, _⟩ :=
    hpv_walk_step_bounds M e w b q σ fullSrc value hvalue0 hvalueSucc hval_len hreach j
  obtain ⟨hws'_enc, _, _, _, hws'_len, _⟩ :=
    hpv_walk_step_bounds M e w b q σ fullSrc value hvalue0 hvalueSucc hval_len hreach (j + 1)
  have hstep_succ : (hpvWalkStepFn M e w b q σ fullSrc)^[j + 1]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) =
      (ws', Descending.tableStep (dagChild k σ q) (dagEvalGate M e w w.length b σ)
        fullSrc pebbles ws.1 ws'.1 tbl) := by rw [Function.iterate_succ_apply', hcur]
  rw [hcur] at hws_enc htbl_len hholds hws_len
  rw [hstep_succ] at hws'_enc hws'_len
  dsimp only at hws_enc htbl_len hholds hws_len hws'_enc hws'_len
  have hlt_dagN : i < q + 1 := hws_len ▸ diffIndex_lt_of_ne hne (hws_len.trans hws'_len.symm)
  let s_req : HpvState := ⟨⟨w.length, b, σ, q⟩, 3, ⟨ws, ws', (2 ^ (q + 1 + 1) - 1) - j⟩,
    ⟨fullSrc, tbl, List.replicate ((q + 1) ^ 2) false⟩⟩
  have h1step : (hpvEvaluator M e).machine.runFrom w (Sum.inl (mkWalkState j)) 1 =
      Sum.inl s_req := by
    have hcan' : hpvCanStep ⟨⟨w.length, b, σ, q⟩, 2, ⟨ws, ([], []), 2 ^ (q + 1 + 1) - 1 - j⟩,
        ⟨fullSrc, tbl, List.replicate ((q + 1) ^ 2) false⟩⟩ = true := by
      simpa only [mkWalkState, hpvMkWalkState, hcur] using hcan
    change (hpvEvaluator M e).machine.step w (Sum.inl (mkWalkState j)) = Sum.inl s_req
    dsimp only [mkWalkState, hpvMkWalkState]
    rw [hcur, hpv_step_normal M e w _ 2 _ _ (by decide) (by decide)]
    dsimp only [hpvCallerStep, hpvStepPhase2, hpvPhase2Finish, hpvPhase2Prep, Walk.roundStep, s_req,
      pebbles, ws']
    simp only [show ((2 : ℕ) = 0) = False from by decide, show ((2 : ℕ) = 1) = False from by decide,
      ↓reduceIte, Nat.sub_ne_zero_of_lt hj, hcan']
    refine congrArg Sum.inl (ite_eq_left ?_)
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    exact ⟨⟨⟨hne, hgetf⟩, hlenlt⟩, hipos⟩
  let words : QueryReplay.Assignments.Words k :=
    { previous := (tbl.lookup (dagChild k σ q i 0)).getD []
      providers := fun h δ =>
        (tbl.lookup (dagChild k σ q i (Fin.succ (finProdFinEquiv (h, δ))))).getD [] }
  obtain ⟨T_call, _, hT_halt, hT_pre, hT_state⟩ := QueryMachine.exists_first_halt_le
    (QueryReplay.CheckedGate.machine M e) w _ b
    (QueryReplay.Supplier.halted_runFrom_prepareWords M e w w.length b σ (i - 1) words)
  have hres_eq : hpvResume M e s_req ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) T_call) =
      mkWalkState (j + 1) := by
    have hget_false : ws.1.getD i false = false := by simpa [i, ws', pebbles] using hgetf
    dsimp only [hpvResume, s_req, mkWalkState, hpvMkWalkState]
    rw [hstep_succ, hT_state]
    dsimp only [pebbles, ws', i] at hne hlenlt hipos hget_false ⊢
    simp only [Descending.tableStep, hne, ↓reduceIte, hget_false, Bool.false_eq_true, hlenlt,
      Descending.entry, hipos.ne',
      show 2 ^ (q + 1 + 1) - 1 - j - 1 = 2 ^ (q + 1 + 1) - 1 - (j + 1) by omega]
    rfl
  have hrun_call := QueryMachine.withCalls_runFrom_call (hpvCaller M e)
    (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) w s_req
    (QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) T_call
    rfl (by simp [hpvRequest, s_req, words, i]) hT_pre hT_halt
  have hsreq_enc := hpv_walk_enc_bound w b q σ hq_pos fullSrc hfullSrc_len hwidth_le hbase_step
    3 _ ws ws' tbl (by decide) hws_enc hws'_enc htbl_len hst_len
  have hmk_raw (m : ℕ) := hpv_walk_mkLen_raw M e w b q σ hq_pos fullSrc hfullSrc_len hwidth_le
    hbase_step hnilW value hvalue0 hvalueSucc hval_len hreach m
  refine ⟨1 + (T_call + 2), ?_,
    QueryMachine.runFrom_add_encoding_le (hpvEvaluator M e).encState (Sum.inl (mkWalkState j))
      (T := 1) (U := T_call + 2) (fun t ht => ?_) (fun t ht => ?_)⟩
  · rw [QueryMachine.runFrom_add (M := (hpvEvaluator M e).machine)
      (start := (Sum.inl (mkWalkState j) : (hpvEvaluator M e).State)), h1step]
    exact hrun_call.trans (congrArg Sum.inl hres_eq)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact hpv_enc_le_allowance (hmk_raw j) (by dsimp only [hpvConstK]; omega)
    · rw [h1step]
      exact hpv_enc_le_allowance hsreq_enc (by dsimp only [hpvConstK]; omega)
  · rw [h1step]
    have hprev_len : words.previous.length ≤ Encoding.width k s b := by
      cases hl : tbl.lookup (dagChild k σ q i 0) with
      | none => simp [words, hl]
      | some v =>
        have hmem := List.mem_of_lookup_eq_some hl
        obtain ⟨v_idx, _, hv_idx⟩ := (hholds.mem_keys _).1 (List.mem_map_of_mem hmem)
        have hv_eq : v = value (dagChild k σ q i 0) := hholds.value_eq _ hmem
        simpa [words, hl, hv_eq, hv_idx] using hval_len v_idx v_idx.isLt
    have hcall_enc := QueryMachine.withCalls_runFrom_call_encoding_le (hpvCaller M e)
      (QueryReplay.CheckedGate.machine M e) (hpvRequest e) (hpvResume M e) w encHpv
      (QueryReplay.CheckedGate.encState (k := k) (Q := Q)) (s := s_req)
      (start := QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) (T := T_call)
      (C := (encHpv s_req).length + (encHpv (mkWalkState (j + 1))).length)
      (D := (hpvConstW k s + hpvConstGate k Q) * hpvBaseSpace k w.length b q)
      rfl (by simp [hpvRequest, s_req, words, i]) hT_pre hT_halt (by omega) (by rw [hres_eq]; omega)
      (fun u _ => hpv_callee_enc_le M e w b σ i q words u (by omega) hprev_len hwidth_le) t ht
    dsimp only [hpvEvaluator, s_req, mkWalkState] at hcall_enc ⊢
    refine hpv_enc_le_allowance (c := 128 * (3 * hpvConstW k s + 2 * (k + 1) + 64) +
      (hpvConstW k s + hpvConstGate k Q) + 4) (hcall_enc.trans ?_)
      (by dsimp only [hpvConstK]; omega)
    conv_rhs => rw [add_mul, add_mul, show (128 : ℕ) = 4 * 32 from rfl, mul_assoc 4, mul_assoc 4]
    exact le_trans (by linarith only [hsreq_enc, hmk_raw (j + 1)]) (Nat.le_add_right _ _)

private theorem hpv_walk_step_direct {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ)
    (fullSrc : List Bool) (j : ℕ) (hj : j < 2 ^ (q + 2) - 1)
    (ws : Walk.State) (tbl : List (ℕ × List Bool))
    (hcur : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) = (ws, tbl))
    (hcan : hpvCanStep (hpvMkWalkState M e w b q σ fullSrc j) = true)
    (hncall : ¬(ws.1 ≠
        (Walk.step (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) ws).1 ∧
      !ws.1.getD (Descending.diffIndex ws.1
        (Walk.step (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) ws).1) false ∧
      tbl.length < hpvPebbleBudget (k * 3 + 1) (q + 1) ∧
      0 < Descending.diffIndex ws.1
        (Walk.step (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) ws).1)) :
    (hpvEvaluator M e).machine.runFrom w (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) 1 =
      Sum.inl (hpvMkWalkState M e w b q σ fullSrc (j + 1)) := by
  let dagN := q + 1
  let pebbles := hpvPebbleBudget (k * 3 + 1) dagN
  let ws' := Walk.step (dagEdge k (σ, q, pebbles)) dagN ws
  let i := Descending.diffIndex ws.1 ws'.1
  have hcond : (ws.1 != ws'.1 && !ws.1.getD i false && decide (tbl.length < pebbles) &&
      decide (0 < i)) = false := Bool.eq_false_iff.mpr fun hc => by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
    exact hncall ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  have hcan' : hpvCanStep ⟨⟨w.length, b, σ, q⟩, 2, ⟨ws, ([], []), 2 ^ (q + 1 + 1) - 1 - j⟩,
      ⟨fullSrc, tbl, List.replicate ((q + 1) ^ 2) false⟩⟩ = true := by
    dsimp only [hpvMkWalkState] at hcan
    rwa [hcur] at hcan
  have hstep_succ : (hpvWalkStepFn M e w b q σ fullSrc)^[j + 1]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) =
      (ws', Descending.tableStep (dagChild k σ q) (dagEvalGate M e w w.length b σ)
        fullSrc pebbles ws.1 ws'.1 tbl) := by
    rw [Function.iterate_succ_apply', hcur]
  have htbl_eq : (if ws.1 = ws'.1 then tbl
      else if ws.1.getD i false then tbl.filter fun r => r.1 != i
      else if tbl.length < pebbles then (if i = 0 then (0, fullSrc) :: tbl else tbl)
      else tbl) =
      Descending.tableStep (dagChild k σ q) (dagEvalGate M e w w.length b σ)
        fullSrc pebbles ws.1 ws'.1 tbl := by
    simp only [Descending.tableStep, Descending.entry, i, pebbles, dagN]
    split_ifs with h1 h2 h3 h4
    · rfl
    · rfl
    · rw [h4]
    · exact absurd ⟨h1, by rw [Bool.eq_false_iff.mpr h2]; rfl, h3, Nat.pos_of_ne_zero h4⟩ hncall
    · rfl
  change (hpvEvaluator M e).machine.step w (Sum.inl (hpvMkWalkState M e w b q σ fullSrc j)) = _
  dsimp only [hpvMkWalkState]
  dsimp only [pebbles, ws', i, dagN] at hcond htbl_eq hstep_succ
  rw [hcur, hpv_step_normal M e w _ 2 _ _ (by decide) (by decide)]
  have hne0 : 2 ^ (q + 1 + 1) - 1 - j ≠ 0 := Nat.sub_ne_zero_of_lt hj
  dsimp only [hpvCallerStep, hpvStepPhase2, hpvPhase2Finish, hpvPhase2Prep, Walk.roundStep]
  simp only [show ((2 : ℕ) = 0) = False from by decide, show ((2 : ℕ) = 1) = False from by decide,
    ↓reduceIte, hne0, hcan', hstep_succ,
    show 2 ^ (q + 1 + 1) - 1 - j - 1 = 2 ^ (q + 1 + 1) - 1 - (j + 1) by omega]
  rw [ite_eq_right (Bool.eq_false_iff.mp hcond), htbl_eq]

private theorem hpv_walk_chain {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b]
    (q σ : ℕ) (hq_pos : 0 < q) (fullSrc : List Bool)
    (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hwidth_le : Encoding.width k s b ≤ hpvConstW k s * (b + 1))
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q)
    (hnilW : (Walk.encState (([], []) : Walk.State)).length ≤ 3)
    (value : ℕ → List Bool) (hvalue0 : value 0 = fullSrc)
    (hvalueSucc : ∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a))
    (hval_len : ∀ i < q + 1, (value i).length ≤ Encoding.width k s b)
    (hreach : Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
      (q + 1) (q + 1) (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true) :
    ∃ U, (hpvEvaluator M e).machine.runFrom w
        (Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0)) U =
      Sum.inl (hpvMkWalkState M e w b q σ fullSrc (2 ^ ((q + 1) + 1) - 1)) ∧
    ∀ t ≤ U, ((hpvEvaluator M e).encState ((hpvEvaluator M e).machine.runFrom w
        (Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0)) t)).length ≤
      hpvAllowance k (hpvConstK k s Q) w.length b q := by
  let mkWalkState := hpvMkWalkState M e w b q σ fullSrc
  have hmkLen (j : ℕ) : ((hpvEvaluator M e).encState (Sum.inl (mkWalkState j))).length ≤
      hpvAllowance k (hpvConstK k s Q) w.length b q :=
    hpv_enc_le_allowance (hpv_walk_mkLen_raw M e w b q σ hq_pos fullSrc hfullSrc_len hwidth_le
      hbase_step hnilW value hvalue0 hvalueSucc hval_len hreach j)
      (by dsimp only [hpvConstK]; omega)
  refine QueryMachine.exists_runFrom_chain_encoding_le (M := (hpvEvaluator M e).machine) (w := w)
    (hpvEvaluator M e).encState (fun j => Sum.inl (mkWalkState j)) (2 ^ (q + 2) - 1) (hmkLen 0)
    fun j hj => ?_
  obtain ⟨_, _, _, _, hws_len, htop_le⟩ :=
    hpv_walk_step_bounds M e w b q σ fullSrc value hvalue0 hvalueSucc hval_len hreach j
  rcases hcur : (hpvWalkStepFn M e w b q σ fullSrc)^[j]
      ((List.replicate (q + 1) false,
        [(Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}, q + 1)]), []) with ⟨ws, tbl⟩
  rw [hcur] at hws_len htop_le
  have hcan : hpvCanStep (mkWalkState j) = true := by
    dsimp only [mkWalkState, hpvMkWalkState]
    rw [hcur]
    simp only [hpvCanStep, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate]
    exact ⟨⟨hws_len, htop_le⟩, le_rfl⟩
  by_cases hcall : ws.1 ≠ (Walk.step (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1)))
        (q + 1) ws).1 ∧
      !ws.1.getD (Descending.diffIndex ws.1 (Walk.step (dagEdge k (σ, q,
        hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) ws).1) false ∧
      tbl.length < hpvPebbleBudget (k * 3 + 1) (q + 1) ∧
      0 < Descending.diffIndex ws.1 (Walk.step (dagEdge k (σ, q,
        hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) ws).1
  · exact hpv_walk_step_call M e w b q σ hq_pos fullSrc hfullSrc_len hwidth_le hbase_step hnilW
      value hvalue0 hvalueSucc hval_len hreach j hj ws tbl hcur hcan hcall
  · have h1 := hpv_walk_step_direct M e w b q σ fullSrc j hj ws tbl hcur hcan hcall
    refine ⟨1, h1, fun t ht => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · exact hmkLen j
    · rw [h1]
      exact hmkLen (j + 1)

private theorem length_encTable_singleton (k : ℕ) (v : List Bool) :
    (Descending.encTable [(k, v)]).length ≤ 4 * (encNat k).length + 2 * v.length + 5 := by
  have hl := length_encList_le (encProd encNat encBits) [(k, v)]
    (b := 2 * (encNat k).length + v.length + 1) fun p hp => by
      obtain rfl := List.mem_singleton.mp hp
      simp only [length_encProd, encBits_apply]
      omega
  rw [List.length_singleton, one_mul] at hl
  exact hl.trans (by omega)

private def phase1aNext (j : ℕ) : List Bool :=
  match j with
  | 0 => []
  | k + 1 => List.replicate k false ++ [true]

private theorem hpv_base_args_le {k N b q σ : ℕ} (hσ : σ < 3 ^ ((k + 1) * q)) :
    (encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length ≤
      (2 * (k + 1) + 4) * hpvBaseSpace k N b q := by
  let S_base := hpvBaseSpace k N b q
  have hN_sz : (encNat N).length ≤ Nat.log2 N + 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hpos
    · simp
    · rw [length_encNat_eq_size, natLog2_add_one_eq_size hpos]
  have hq_sz : (encNat q).length ≤ (q + 1) ^ 2 :=
    ((length_encNat_mono (Nat.le_succ q)).trans (length_encNat_le_self (q + 1))).trans
      (Nat.le_self_pow (by decide) (q + 1))
  have hb_sz : (encNat b).length ≤ b := length_encNat_le_self b
  have hσ_sz : (encNat σ).length ≤ 2 * (k + 1) * q := pow_size_le_of_lt_pow hσ
  have hqsq : q ≤ (q + 1) ^ 2 := by nlinarith only
  have hS_q2 : (q + 1) ^ 2 ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
  have hm_σ : 2 * (k + 1) * q ≤ 2 * (k + 1) * S_base :=
    Nat.mul_le_mul_left (2 * (k + 1)) (hqsq.trans hS_q2)
  have hS_b : b ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
  have hS_N : Nat.log2 N + 1 ≤ S_base := by dsimp only [S_base, hpvBaseSpace]; omega
  have h3 : (2 * (k + 1) + 3) * S_base ≤ (2 * (k + 1) + 4) * S_base :=
    Nat.mul_le_mul_right S_base (by omega)
  calc
    (encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length
        ≤ Nat.log2 N + 1 + b + 2 * (k + 1) * q + (q + 1) ^ 2 := by omega
    _ ≤ S_base + S_base + 2 * (k + 1) * S_base + S_base := by omega
    _ = (2 * (k + 1) + 3) * S_base := by ring
    _ ≤ (2 * (k + 1) + 4) * S_base := h3

private theorem hpv_phase0_run {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b] (q σ : ℕ)
    (hwidth_le : Encoding.width k s b ≤ hpvConstW k s * (b + 1))
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q) :
    let tailLen := (k + 1) * b.size + (2 + Encoding.windowBits k b)
    let fullSrc := InitialChunk.headerWord M e ++ List.replicate tailLen false
    (hpvEvaluator M e).machine.runFrom w ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩)
        (tailLen + 1) =
      Sum.inl (if q = 0
        then ⟨⟨w.length, b, σ, q⟩, 4, ⟨([], []), ([], []), 0⟩, ⟨fullSrc, [(0, fullSrc)], []⟩⟩
        else ⟨⟨w.length, b, σ, q⟩, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩) ∧
    ∀ t ≤ tailLen + 1, ((hpvEvaluator M e).encState ((hpvEvaluator M e).machine.runFrom w
      ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩) t)).length ≤
      hpvAllowance k (hpvConstK k s Q) w.length b q := by
  intro tailLen fullSrc
  have hfullSrc_len : fullSrc.length = Encoding.width k s b := by
    rw [show fullSrc = List.ofFn (Encoding.encode (k := k) (b := b) e
      (some (MultiTapePTM.BlockComputation.initialView (MultiTapePTM.ofDeterministic M) b))) from
        (InitialChunk.encoded_initial_eq M e b).symm, List.length_ofFn]
  have hstep (j : ℕ) (hj : j ≤ tailLen) :
      (hpvEvaluator M e).machine.runFrom w ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩) j =
        Sum.inl ⟨⟨w.length, b, σ, q⟩, 0, ⟨([], []), ([], []), 0⟩,
          ⟨List.replicate j false, [], []⟩⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [QueryMachine.runFrom_succ, ih (Nat.le_of_succ_le hj),
        hpv_step_normal M e w _ 0 _ _ (by decide) (by decide)]
      simp only [hpvCallerStep, hpvStepPhase0, ↓reduceIte, List.length_replicate,
        List.replicate_succ]
      rw [ite_eq_left (by omega : j < tailLen)]
  have hend : (hpvEvaluator M e).machine.runFrom w ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩)
      (tailLen + 1) = Sum.inl (if q = 0
        then ⟨⟨w.length, b, σ, q⟩, 4, ⟨([], []), ([], []), 0⟩, ⟨fullSrc, [(0, fullSrc)], []⟩⟩
        else ⟨⟨w.length, b, σ, q⟩, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩) := by
    rw [QueryMachine.runFrom_succ, hstep tailLen le_rfl,
      hpv_step_normal M e w _ 0 _ _ (by decide) (by decide)]
    simp only [hpvCallerStep, hpvStepPhase0, ↓reduceIte, List.length_replicate]
    rw [ite_eq_right (by omega : ¬ tailLen < tailLen)]
  refine ⟨hend, fun t ht => ?_⟩
  have hS_pos : 1 ≤ hpvBaseSpace k w.length b q := by dsimp only [hpvBaseSpace]; omega
  have hsrc_le : Encoding.width k s b ≤ hpvConstW k s * hpvBaseSpace k w.length b q :=
    hwidth_le.trans (Nat.mul_le_mul_left _ (by dsimp only [hpvBaseSpace]; omega))
  have hnilW : (Walk.encState (([], []) : Walk.State)).length ≤ 3 := by
    simp only [Walk.encState, length_encProd, encBits_apply, encList_nil, List.length_nil]
    norm_num
  have hnilT : (Descending.encTable []).length = 0 := by simp [Descending.encTable]
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hj : t ≤ tailLen := Nat.lt_succ_iff.mp hlt
    rw [hstep t hj]
    change (encHpv _).length + 1 ≤ _
    have ht_le : t ≤ hpvConstW k s * hpvBaseSpace k w.length b q :=
      (hj.trans (by rw [← hfullSrc_len, List.length_append, List.length_replicate]; omega)).trans
        hsrc_le
    have henc := encHpv_length_le w.length b σ q 0 ([], []) ([], []) 0
      (List.replicate t false) [] []
    rw [hnilT, List.length_replicate, show (encNat 0).length = 0 from rfl, List.length_nil] at henc
    exact hpv_enc_le_allowance (c := 32 * (hpvConstW k s + 2 * (k + 1) + 16))
      (by nlinarith only [henc, hnilW, hbase_step, ht_le, hS_pos])
      (by dsimp only [hpvConstK]; omega)
  · rw [hend]
    split_ifs
    · change (encHpv _).length + 1 ≤ _
      have htbl0 := length_encTable_singleton 0 fullSrc
      have henc := encHpv_length_le w.length b σ q 4 ([], []) ([], []) 0 fullSrc [(0, fullSrc)] []
      rw [show (encNat 4).length = 3 from rfl, show (encNat 0).length = 0 from rfl,
        List.length_nil, hfullSrc_len] at henc
      rw [hfullSrc_len, show (encNat 0).length = 0 from rfl] at htbl0
      exact hpv_enc_le_allowance (c := 32 * (3 * hpvConstW k s + 2 * (k + 1) + 20))
        (by nlinarith only [henc, hnilW, htbl0, hbase_step, hsrc_le, hS_pos])
        (by dsimp only [hpvConstK]; omega)
    · change (encHpv _).length + 1 ≤ _
      have henc := encHpv_length_le w.length b σ q 1 ([], []) ([], []) 1 fullSrc [] []
      rw [hnilT, show (encNat 1).length = 1 from rfl, List.length_nil, hfullSrc_len] at henc
      exact hpv_enc_le_allowance (c := 32 * (hpvConstW k s + 2 * (k + 1) + 20))
        (by nlinarith only [henc, hnilW, hbase_step, hsrc_le, hS_pos])
        (by dsimp only [hpvConstK]; omega)

private theorem hpv_phase1_run {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b q σ : ℕ)
    (fullSrc : List Bool) (hfullSrc_len : fullSrc.length = Encoding.width k s b)
    (hwidth_le : Encoding.width k s b ≤ hpvConstW k s * (b + 1))
    (hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q) :
    let start1 : HpvState := ⟨⟨w.length, b, σ, q⟩, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩
    (hpvEvaluator M e).machine.runFrom w (Sum.inl start1) ((q + 1) + (q + 1) ^ 2 + 1) =
      Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0) ∧
    ∀ t ≤ (q + 1) + (q + 1) ^ 2, ((hpvEvaluator M e).encState ((hpvEvaluator M e).machine.runFrom w
      (Sum.inl start1) t)).length ≤ hpvAllowance k (hpvConstK k s Q) w.length b q := by
  intro start1
  let phase1a (j : ℕ) : HpvState :=
    ⟨⟨w.length, b, σ, q⟩, 1, ⟨(List.replicate j false, []), (phase1aNext j, []), 2 ^ (j + 1) - 1⟩,
      ⟨fullSrc, [], []⟩⟩
  have hp1a (j : ℕ) (hj : j ≤ q + 1) :
      (hpvEvaluator M e).machine.runFrom w (Sum.inl start1) j = Sum.inl (phase1a j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      dsimp only [hpvEvaluator] at ih ⊢
      rw [QueryMachine.runFrom_succ, ih (Nat.le_of_succ_le hj)]
      change (hpvEvaluator M e).machine.step w (Sum.inl (phase1a j)) = _
      rw [hpv_step_normal M e w _ 1 _ _ (by decide) (by decide)]
      simp only [hpvCallerStep, hpvStepPhase1, phase1a, List.length_replicate, ↓reduceIte]
      rw [ite_eq_left (by omega : j < q + 1)]
      cases j with
      | zero => rfl
      | succ j =>
        have hpow : 2 * (2 ^ (j + 2) - 1) + 1 = 2 ^ (j + 3) - 1 := by
          have : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
          rw [show 2 ^ (j + 3) = 2 * 2 ^ (j + 2) from pow_succ' 2 (j + 2)]
          omega
        simp only [phase1aNext, List.replicate_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          decide_false, List.cons_append, hpow]
        rfl
  let dst := Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}
  have hdst_eq : phase1aNext (q + 1) = dst := by
    rw [phase1aNext, replicate_append_singleton_eq_ofFn, ← indicatorSingleton_eq_ofFn]
  let phase1b (j : ℕ) : HpvState :=
    ⟨⟨w.length, b, σ, q⟩, 1, ⟨(List.replicate (q + 1) false, []), (dst, []), 2 ^ (q + 2) - 1⟩,
      ⟨fullSrc, [], List.replicate j false⟩⟩
  have hp1b (j : ℕ) (hj : j ≤ (q + 1) ^ 2) :
      (hpvEvaluator M e).machine.runFrom w (Sum.inl start1) ((q + 1) + j) =
        Sum.inl (phase1b j) := by
    induction j with
    | zero =>
      simpa only [Nat.add_zero, phase1a, phase1b, hdst_eq, List.replicate_zero] using
        hp1a (q + 1) le_rfl
    | succ j ih =>
      dsimp only [hpvEvaluator] at ih ⊢
      rw [← Nat.add_assoc, QueryMachine.runFrom_succ, ih (Nat.le_of_succ_le hj)]
      change (hpvEvaluator M e).machine.step w (Sum.inl (phase1b j)) = _
      rw [hpv_step_normal M e w _ 1 _ _ (by decide) (by decide)]
      simp only [hpvCallerStep, hpvStepPhase1, phase1b, List.length_replicate,
        show ((1 : ℕ) = 0) = False from by decide, Nat.not_lt.mpr le_rfl,
        show j < (q + 1) ^ 2 by omega, ↓reduceIte]
      rfl
  have hwalkEnter : (hpvEvaluator M e).machine.runFrom w (Sum.inl start1)
      ((q + 1) + (q + 1) ^ 2 + 1) = Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0) := by
    have h1b := hp1b ((q + 1) ^ 2) le_rfl
    dsimp only [hpvEvaluator] at h1b ⊢
    rw [QueryMachine.runFrom_succ, h1b]
    change (hpvEvaluator M e).machine.step w (Sum.inl (phase1b ((q + 1) ^ 2))) = _
    rw [hpv_step_normal M e w _ 1 _ _ (by decide) (by decide)]
    simp only [hpvCallerStep, hpvStepPhase1, List.length_replicate,
      show ((1 : ℕ) = 0) = False from by decide, Nat.not_lt.mpr le_rfl, ↓reduceIte,
      hpvMkWalkState, Function.iterate_zero_apply, Nat.sub_zero]
    rfl
  have hlen_p1 (w1 w2 pad : List Bool) (steps : ℕ) (hw1 : w1.length ≤ q + 1)
      (hw2 : w2.length ≤ q + 1) (hpad : pad.length ≤ (q + 1) ^ 2)
      (hst : (encNat steps).length ≤ q + 2) :
      ((hpvEvaluator M e).encState (Sum.inl
        ⟨⟨w.length, b, σ, q⟩, 1, ⟨(w1, []), (w2, []), steps⟩, ⟨fullSrc, [], pad⟩⟩)).length ≤
        hpvAllowance k (hpvConstK k s Q) w.length b q := by
    change (encHpv _).length + 1 ≤ _
    have hS_q2 : (q + 1) ^ 2 ≤ hpvBaseSpace k w.length b q := by dsimp only [hpvBaseSpace]; omega
    have hws_enc (u : List Bool) (hu : u.length ≤ q + 1) :
        (Walk.encState (u, [])).length ≤ 2 * (q + 1) + 4 := by
      simp only [Walk.encState, length_encProd, encBits_apply, encList_nil, List.length_nil]
      omega
    have henc := encHpv_length_le w.length b σ q 1 (w1, []) (w2, []) steps fullSrc [] pad
    rw [show (Descending.encTable []).length = 0 from rfl,
      show (encNat 1).length = 1 from rfl, hfullSrc_len] at henc
    have hsrc_le : Encoding.width k s b ≤ hpvConstW k s * hpvBaseSpace k w.length b q :=
      hwidth_le.trans (Nat.mul_le_mul_left _ (by dsimp only [hpvBaseSpace]; omega))
    have hq_sq2 : q + 2 ≤ 2 * hpvBaseSpace k w.length b q :=
      (by nlinarith only : q + 2 ≤ 2 * (q + 1) ^ 2).trans (Nat.mul_le_mul_left 2 hS_q2)
    exact hpv_enc_le_allowance (c := 32 * (hpvConstW k s + 2 * (k + 1) + 29))
      (by nlinarith only [henc, hst, hws_enc w1 hw1, hws_enc w2 hw2, hbase_step, hsrc_le, hpad,
        hq_sq2, hS_q2, (Nat.le_add_left 1 _ : 1 ≤ hpvBaseSpace k w.length b q)])
      (by dsimp only [hpvConstK]; omega)
  refine ⟨hwalkEnter, fun t ht => ?_⟩
  by_cases h1 : t ≤ q + 1
  · rw [hp1a t h1]
    refine hlen_p1 _ _ _ _ (by simp [h1])
      (by cases t with | zero => simp [phase1aNext] | succ t => simpa [phase1aNext] using h1)
      (by simp) (by
        rw [length_encNat_eq_size, Nat.size_le]
        exact lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
          (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [show t = (q + 1) + (t - (q + 1)) by omega, hp1b _ (by omega)]
    refine hlen_p1 _ _ _ _ (by simp) (by simp [dst, Cslib.BitString.length_indicatorList])
      (by simp; omega) (by
        rw [length_encNat_eq_size, Nat.size_le]
        exact Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))

private theorem hpv_dag_value_spec {k s : ℕ} {Q : Type}
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b]
    (q σ : ℕ) (hq_pos : 0 < q) :
    let fullSrc := InitialChunk.headerWord M e ++
      List.replicate ((k + 1) * b.size + (2 + Encoding.windowBits k b)) false
    let value : ℕ → List Bool := fun i => List.ofFn (Encoding.encode (k := k) (b := b) e
      (MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
        (MultiTapePTM.scheduleOfNat k q σ) i))
    value 0 = fullSrc ∧
    (∀ i, 0 < i → i < q + 1 →
      value i = dagEvalGate M e w w.length b σ i fun a => value (dagChild k σ q i a)) ∧
    (∀ i < q + 1, (value i).length ≤ Encoding.width k s b) ∧
    Reachability.reach (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (q + 1) (q + 1)
      (List.replicate (q + 1) false)
      (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true := by
  intro fullSrc value
  refine ⟨?_, ?_, fun i _ => by simp only [value, List.length_ofFn, le_refl], ?_⟩
  · simp only [value, MultiTapePTM.BlockComputation.value]
    exact InitialChunk.encoded_initial_eq M e b
  · intro i hi0 hidag
    rcases Nat.exists_eq_succ_of_ne_zero hi0.ne' with ⟨n, rfl⟩
    rw [Nat.succ_eq_add_one] at hidag ⊢
    have hnq : n < q := by omega
    simp only [dagEvalGate, Nat.add_sub_cancel]
    have hgate := QueryReplay.Supplier.finish_prepareWords_encode M e w b σ ⟨n, hnq⟩
      (MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
        (MultiTapePTM.scheduleOfNat k q σ) (dagChild k σ q (n + 1) 0))
      (fun h δ => MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
        (MultiTapePTM.scheduleOfNat k q σ)
        (dagChild k σ q (n + 1) (Fin.succ (finProdFinEquiv (h, δ)))))
    rw [hgate]
    dsimp only [value]
    congr 2
    have hchild_rw := dagChild_eq_blockTree (k := k) (q := q) σ hnq
    have hint := MultiTapePTM.BlockComputation.intervalGate_value
      (MultiTapePTM.ofDeterministic M) w b (MultiTapePTM.scheduleOfNat k q σ) hnq
    simp only [MultiTapePTM.BlockComputation.intervalGate, dite_eq_left hnq] at hint
    simpa only [hchild_rw] using hint.symm
  · exact (Descending.reach_wordStep_ready_iff_blackPebblable (dagChild k σ q)
      (fun i hi hiN a => (dagChild_lt k σ q i hi a).trans hiN)).mpr
      (blackPebblable_descending_hpvPebbleBudget (by omega) (by omega)
        (dagChild_lt k σ q) ⟨q, Nat.lt_succ_self q⟩)

/-- `hpvEvaluator` correctly decides every in-range movement schedule for `M` within exact
Hopcroft–Paul–Valiant pebbling space `hpvAllowance k K`. -/
theorem hpvEvaluator_correct {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) :
    ∃ K, (hpvEvaluator M e).Correct M (hpvAllowance k K) := by
  classical
  refine ⟨hpvConstK k s Q, fun w b hb q σ hσ => ?_⟩
  let tailLen := (k + 1) * b.size + (2 + Encoding.windowBits k b)
  let fullSrc := InitialChunk.headerWord M e ++ List.replicate tailLen false
  have hfullSrc : fullSrc = List.ofFn (Encoding.encode (k := k) (b := b) e
      (some (MultiTapePTM.BlockComputation.initialView (MultiTapePTM.ofDeterministic M) b))) :=
    (InitialChunk.encoded_initial_eq M e b).symm
  have hfullSrc_len : fullSrc.length = Encoding.width k s b := by rw [hfullSrc, List.length_ofFn]
  have hwidth_le : Encoding.width k s b ≤ hpvConstW k s * (b + 1) := by
    have := Encoding.width_le k s b
    dsimp only [hpvConstW]
    nlinarith
  have hbase_step := hpv_base_args_le (N := w.length) (b := b) hσ
  obtain ⟨hphase0_end, hphase0_len⟩ := hpv_phase0_run M e w b q σ hwidth_le hbase_step
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · refine ⟨tailLen + 1,
      by rw [hphase0_end]; simp [hpvEvaluator, hpvCaller, QueryMachine.withCalls], ?_, hphase0_len⟩
    rw [hphase0_end]
    simp only [↓reduceIte, hpvEvaluator, Sum.elim_inl, List.lookup, BEq.rfl, Option.getD_some]
    rw [← InitialChunk.encoded_initial_eq M e b, RootDecision.classify_ofFn_eq_decision_decode,
      Encoding.decode_encode]
    simpa only [MultiTapePTM.BlockComputation.value, Nat.zero_mul] using
      RootDecision.decision_value_eq_boundary M w b (MultiTapePTM.scheduleOfNat k 0 σ)
  · have hp0_ne : (hpvEvaluator M e).machine.runFrom w
        ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩) (tailLen + 1) =
        Sum.inl ⟨⟨w.length, b, σ, q⟩, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩ := by
      rw [hphase0_end, ite_eq_right hq_pos.ne']
    obtain ⟨hphase1_end, hphase1_len⟩ :=
      hpv_phase1_run M e w b q σ fullSrc hfullSrc_len hwidth_le hbase_step
    let value : ℕ → List Bool := fun i => List.ofFn (Encoding.encode (k := k) (b := b) e
      (MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
        (MultiTapePTM.scheduleOfNat k q σ) i))
    obtain ⟨hvalue0, hvalueSucc, hval_len, hreach⟩ := hpv_dag_value_spec M e w b q σ hq_pos
    have hnilW : (Walk.encState (([], []) : Walk.State)).length ≤ 3 := by
      simp only [Walk.encState, length_encProd, encBits_apply, encList_nil, List.length_nil]
      norm_num
    obtain ⟨U, hU_run, hU_bound⟩ := hpv_walk_chain M e w b q σ hq_pos fullSrc hfullSrc_len
      hwidth_le hbase_step hnilW value hvalue0 hvalueSucc hval_len hreach
    let endSt := hpvMkWalkState M e w b q σ fullSrc (2 ^ (q + 2) - 1)
    let haltedSt : HpvState := ⟨endSt.args, 4, ⟨endSt.walk.cur, endSt.walk.next, 0⟩, endSt.mem⟩
    have hfin_step : (hpvEvaluator M e).machine.step w (Sum.inl endSt) = Sum.inl haltedSt := by
      rw [hpv_step_normal M e w _ 2 _ _ (by decide) (by decide)]
      simp only [hpvCallerStep, show ((2 : ℕ) = 0) = False from by decide,
        show ((2 : ℕ) = 1) = False from by decide, ↓reduceIte, hpvStepPhase2, endSt, Nat.sub_self,
        haltedSt]
      cases (hpvWalkStepFn M e w b q σ fullSrc)^[2 ^ (q + 2) - 1] _
      rfl
    have hwalkEnter : (hpvEvaluator M e).machine.runFrom w
        ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩)
        ((tailLen + 1) + ((q + 1) + (q + 1) ^ 2 + 1)) =
        Sum.inl (hpvMkWalkState M e w b q σ fullSrc 0) := by
      rw [QueryMachine.runFrom_add, hp0_ne, hphase1_end]
    have hrun_tot : (hpvEvaluator M e).machine.runFrom w
        ((hpvEvaluator M e).start ⟨w.length, b, σ, q⟩)
        (((tailLen + 1) + ((q + 1) + (q + 1) ^ 2 + 1)) + U + 1) = Sum.inl haltedSt := by
      rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_add, hwalkEnter, hU_run, hfin_step]
    have hmkLen_raw := hpv_walk_mkLen_raw M e w b q σ hq_pos fullSrc hfullSrc_len hwidth_le
      hbase_step hnilW value hvalue0 hvalueSucc hval_len hreach
    refine ⟨((tailLen + 1) + ((q + 1) + (q + 1) ^ 2 + 1)) + U + 1, by rw [hrun_tot]; rfl, ?_, ?_⟩
    · rw [hrun_tot]
      have hlookup := lookup_eq_of_joint_walk
        (dagEdge k (σ, q, hpvPebbleBudget (k * 3 + 1) (q + 1))) (dagChild k σ q)
        (dagEvalGate M e w w.length b σ) fullSrc (hpvPebbleBudget (k * 3 + 1) (q + 1)) (q + 1)
        value (dagChild_lt k σ q) hvalue0 hvalueSucc rfl hreach (v := ⟨q, Nat.lt_succ_self q⟩)
      simp only [hpvEvaluator, haltedSt, endSt, Sum.elim_inl, hlookup, Option.getD_some]
      rw [RootDecision.classify_ofFn_eq_decision_decode, Encoding.decode_encode]
      exact RootDecision.decision_value_eq_boundary M w b (MultiTapePTM.scheduleOfNat k q σ)
    · refine QueryMachine.runFrom_add_encoding_le (hpvEvaluator M e).encState _
        (QueryMachine.runFrom_add_encoding_le (hpvEvaluator M e).encState _
          (QueryMachine.runFrom_add_encoding_le (hpvEvaluator M e).encState _ hphase0_len
            fun t ht => by
              rw [hp0_ne]
              rcases lt_or_eq_of_le ht with hlt | rfl
              · exact hphase1_len t (Nat.lt_succ_iff.mp hlt)
              · rw [hphase1_end]
                exact hpv_enc_le_allowance (hmkLen_raw 0) (by dsimp only [hpvConstK]; omega))
          (by rw [hwalkEnter]; exact hU_bound)) fun t ht => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · rw [QueryMachine.runFrom_zero, QueryMachine.runFrom_add, hwalkEnter, hU_run]
        exact hpv_enc_le_allowance (hmkLen_raw (2 ^ (q + 2) - 1))
          (by dsimp only [hpvConstK]; omega)
      · rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.runFrom_add,
          hwalkEnter, hU_run, hfin_step]
        have hr := hmkLen_raw (2 ^ (q + 2) - 1)
        have hdiff : (encHpv haltedSt).length ≤ (encHpv endSt).length + 4 := by
          simp only [haltedSt, endSt, hpvMkWalkState, Nat.sub_self, encHpv_apply, encHpvFields,
            length_encProd, show (encNat 4).length = 3 from rfl,
            show (encNat 2).length = 2 from rfl]
          omega
        have hS_pos : 1 ≤ hpvBaseSpace k w.length b q := by dsimp only [hpvBaseSpace]; omega
        change (encHpv haltedSt).length + 1 ≤ _
        exact hpv_enc_le_allowance (c := 32 * (3 * hpvConstW k s + 2 * (k + 1) + 64) + 4)
          (by nlinarith only [hr, hdiff, hS_pos]) (by dsimp only [hpvConstK]; omega)

/-! ## Driver space bound and `DTIME(t) ⊆ DSPACE(t / log₂ t)` via pebbling -/

/-- Per-guess workspace bound for `hpvAllowance` at dyadic parameters `hpvParameters`: for every
guess `g` and input length `N`, the inner driver term is bounded by
`(K + 1) * (165 * c_peb + 120) * (g / (log₂ g + 1) + (log₂ N + 1) + 1)`. -/
private theorem hpvAllowance_guess_le (k K N g : ℕ) :
    let d := k * 3 + 1
    let c_peb := d * (2 * d + 10)
    hpvAllowance k K N (hpvParameters.blockWidth g) (hpvParameters.horizon g) +
        (hpvParameters.blockWidth g).size + hpvParameters.horizon g ≤
      (K + 1) * (165 * c_peb + 120) * (g / (Nat.log2 g + 1) + 1) +
        (K + 1) * (Nat.log2 N + 1) := by
  intro d c_peb
  set b := hpvBlockWidth g
  set q := hpvHorizon g
  set G := g / (Nat.log2 g + 1) + 1
  have hb_div : b ≤ 3 * G := by
    have := hpvBlockWidth_le_div_log2 g
    omega
  have hq_sq : (q + 1) ^ 2 ≤ 48 * G := by
    have := hpvHorizon_add_one_sq_le_div_log2 g
    omega
  have hpeb_log : hpvPebbleBudget d (q + 1) * (Nat.log2 (q + 1) + 1) ≤ 144 * c_peb * G := by
    have hpeb1 := Nat.mul_le_mul_right (Nat.log2 (q + 1) + 1) (hpvPebbleBudget_le_mul_div d (q + 1))
    have hlog_q : Nat.log2 (q + 1) + 1 ≤ q + 1 := by
      rw [natLog2_add_one_eq_size (Nat.succ_pos q)]
      exact Nat.size_le_self _
    have hq_le : q + 1 ≤ (q + 1) ^ 2 := by nlinarith only
    calc
      hpvPebbleBudget d (q + 1) * (Nat.log2 (q + 1) + 1)
          ≤ (2 * c_peb * ((q + 1) / (Nat.log2 (q + 1) + 1)) + c_peb) * (Nat.log2 (q + 1) + 1) := by
        simpa only [c_peb, Nat.mul_assoc] using hpeb1
      _ = 2 * c_peb * (((q + 1) / (Nat.log2 (q + 1) + 1)) * (Nat.log2 (q + 1) + 1)) +
          c_peb * (Nat.log2 (q + 1) + 1) := by ring
      _ ≤ 2 * c_peb * (q + 1) ^ 2 + c_peb * (q + 1) ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ((Nat.div_mul_le_self _ _).trans hq_le))
          (Nat.mul_le_mul_left _ (hlog_q.trans hq_le))
      _ = 3 * c_peb * (q + 1) ^ 2 := by ring
      _ ≤ 3 * c_peb * (48 * G) := Nat.mul_le_mul_left _ hq_sq
      _ = 144 * c_peb * G := by ring
  have hpeb_b : hpvPebbleBudget d (q + 1) * b ≤ 21 * c_peb * G := by
    have hpeb1 := Nat.mul_le_mul_right b (hpvPebbleBudget_le_mul_div d (q + 1))
    have hmix : ((q + 1) / (Nat.log2 (q + 1) + 1)) * b ≤ 9 * G := by
      have := hpvHorizon_div_log2_mul_blockWidth_le g
      omega
    calc
      hpvPebbleBudget d (q + 1) * b ≤
          (2 * c_peb * ((q + 1) / (Nat.log2 (q + 1) + 1)) + c_peb) * b := by
        simpa only [c_peb, Nat.mul_assoc] using hpeb1
      _ = 2 * c_peb * (((q + 1) / (Nat.log2 (q + 1) + 1)) * b) + c_peb * b := by ring
      _ ≤ 2 * c_peb * (9 * G) + c_peb * (3 * G) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hmix) (Nat.mul_le_mul_left _ hb_div)
      _ = 21 * c_peb * G := by ring
  have hinner : (q + 1) ^ 2 + hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) + b + 1 ≤
      (165 * c_peb + 60) * G := by
    have hmul_sum : hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) =
        hpvPebbleBudget d (q + 1) * b + hpvPebbleBudget d (q + 1) * (Nat.log2 (q + 1) + 1) := by
      ring
    have hG1 : 1 ≤ G := Nat.succ_pos _
    linarith only [hmul_sum, hq_sq, hb_div, hpeb_b, hpeb_log, hG1]
  rw [hpvParameters_blockWidth, hpvParameters_horizon, hpvAllowance_eq, Nat.add_assoc]
  have hbq : b.size + q ≤ 60 * G := by
    have := Nat.size_le_self b
    have : q ≤ (q + 1) ^ 2 := by nlinarith only
    linarith only [this, ‹b.size ≤ b›, hb_div, hq_sq]
  have hK_le : K * ((q + 1) ^ 2 + hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) +
      b + Nat.log2 N + 1) ≤ (K + 1) * ((165 * c_peb + 60) * G) + (K + 1) * (Nat.log2 N + 1) := by
    have h1 : (q + 1) ^ 2 + hpvPebbleBudget d (q + 1) * (b + Nat.log2 (q + 1) + 1) +
        b + Nat.log2 N + 1 ≤ (165 * c_peb + 60) * G + (Nat.log2 N + 1) := by omega
    calc
      K * _ ≤ (K + 1) * ((165 * c_peb + 60) * G + (Nat.log2 N + 1)) :=
        Nat.mul_le_mul (Nat.le_succ K) h1
      _ = (K + 1) * ((165 * c_peb + 60) * G) + (K + 1) * (Nat.log2 N + 1) := by ring
  have h51 : b.size + q ≤ (K + 1) * (60 * G) :=
    hbq.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos K))
  linarith only [hK_le, h51]

/-- The complete simulation driver with Hopcroft–Paul–Valiant parameters and pebbling evaluator
uses `O(x / (log₂ x + 1))` work-tape space for any affine time bound `c₁ * x + c₂` and input
length `N ≤ x`. -/
theorem hpvDriver_space_le_div_log (k K c₁ c₂ : ℕ) :
    ∃ C, ∀ N x : ℕ, N ≤ x →
      MultiTapePTM.BlockComputation.Driver.space k (hpvAllowance k K) hpvParameters N
          (c₁ * x + c₂) ≤
        C * (x / (Nat.log2 x + 1)) + C := by
  let d := k * 3 + 1
  let c_peb := d * (2 * d + 10)
  let A_coef := 64 * (k + 2) * (K + 1) * (165 * c_peb + 148)
  let c_x := c₁ + 1
  let d_x := c₂ + 1
  refine ⟨A_coef * (2 * c_x + 2 * d_x + 4), fun N x hNx => ?_⟩
  have hmax : max (N + 1) (c₁ * x + c₂) ≤ c_x * x + d_x :=
    max_le (by dsimp only [c_x, d_x]; nlinarith only [Nat.succ_pos c₁, Nat.succ_pos c₂, hNx])
      (by dsimp only [c_x, d_x]; nlinarith only [Nat.succ_pos c₁, Nat.succ_pos c₂])
  let Y := 2 * c_x * (x / (Nat.log2 x + 1)) + (2 * c_x + 2 * d_x + 4)
  have hguess_Y (g : ℕ) (hg : g ≤ max (N + 1) (c₁ * x + c₂)) :
      g / (Nat.log2 g + 1) + 1 ≤ Y := by
    have hg1 := div_log2_le_of_le (hg.trans hmax)
    have hg2 := div_log2_affine_le c_x d_x x
    dsimp only [Y]
    nlinarith only [hg1, hg2]
  have hN_log : Nat.log2 N + 1 ≤ 8 * (x / (Nat.log2 x + 1)) + 12 := by
    have h1 := natLog2_add_one_le_div_log2 N
    have h2 := div_log2_le_of_le hNx
    nlinarith only [h1, h2]
  have hN_Y : Nat.log2 N + 1 ≤ 8 * Y := by
    have hQ : 8 * (x / (Nat.log2 x + 1)) ≤ 16 * c_x * (x / (Nat.log2 x + 1)) :=
      Nat.mul_le_mul_right _ (by dsimp only [c_x]; omega)
    have h8Y : 8 * Y = 16 * c_x * (x / (Nat.log2 x + 1)) + 16 * c_x + 16 * d_x + 32 := by
      dsimp only [Y]
      ring
    linarith only [hN_log, hQ, h8Y, Nat.succ_pos c₁]
  have hN_sz_Y : N.size ≤ 8 * Y := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [← natLog2_add_one_eq_size hN]
      exact hN_Y
  have hmax_Y : (max (N + 1) (c₁ * x + c₂)).size + 1 ≤ 5 * Y := by
    set Mv := max (N + 1) (c₁ * x + c₂)
    have hMv : 0 < Mv := lt_of_lt_of_le (Nat.succ_pos N) (le_max_left _ _)
    rw [← natLog2_add_one_eq_size hMv]
    have h1 := natLog2_add_one_le_div_log2 Mv
    have h2 := hguess_Y Mv le_rfl
    have hY1 : 1 ≤ Y := by dsimp only [Y]; omega
    linarith only [h1, h2, hY1]
  let X_g := (K + 1) * (165 * c_peb + 128) * Y
  have hdrv := MultiTapePTM.BlockComputation.Driver.space_le_of_le k (hpvAllowance k K)
    hpvParameters N (c₁ * x + c₂) X_g fun g hg => by
      have h1 := hpvAllowance_guess_le k K N g
      have h2 := Nat.mul_le_mul_left ((K + 1) * (165 * c_peb + 120)) (hguess_Y g hg)
      have h3 := Nat.mul_le_mul_left (K + 1) hN_Y
      dsimp only [X_g, c_peb, d] at h1 h2 ⊢
      linarith only [h1, h2, h3]
  have hY_le : Y ≤ (2 * c_x + 2 * d_x + 4) * (x / (Nat.log2 x + 1) + 1) := by
    have hmul : 2 * c_x * (x / (Nat.log2 x + 1)) ≤
        (2 * c_x + 2 * d_x + 4) * (x / (Nat.log2 x + 1)) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [Y]
    rw [Nat.mul_add_one]
    exact Nat.add_le_add_right hmul _
  have h20 : 20 * Y ≤ (K + 1) * (20 * Y) := Nat.le_mul_of_pos_left (20 * Y) (Nat.succ_pos K)
  have hsum : X_g + N.size + (max (N + 1) (c₁ * x + c₂)).size + 1 ≤
      (K + 1) * (165 * c_peb + 148) * Y := by
    dsimp only [X_g]
    linarith only [hN_sz_Y, hmax_Y, h20]
  calc
    MultiTapePTM.BlockComputation.Driver.space k (hpvAllowance k K) hpvParameters N (c₁ * x + c₂)
        ≤ 64 * (k + 2) * (X_g + N.size + (max (N + 1) (c₁ * x + c₂)).size + 1) := hdrv
    _ ≤ 64 * (k + 2) * ((K + 1) * (165 * c_peb + 148) * Y) := Nat.mul_le_mul_left _ hsum
    _ = A_coef * Y := by dsimp only [A_coef, c_peb, d]; ring
    _ ≤ A_coef * ((2 * c_x + 2 * d_x + 4) * (x / (Nat.log2 x + 1) + 1)) :=
      Nat.mul_le_mul_left _ hY_le
    _ = A_coef * (2 * c_x + 2 * d_x + 4) * (x / (Nat.log2 x + 1)) +
        A_coef * (2 * c_x + 2 * d_x + 4) := by ring

/-- Hopcroft–Paul–Valiant deterministic time-to-space inclusion via pure descending-DAG black
pebbling: `DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1))` for every function
`t` satisfying `∀ n, n ≤ t n`, without time-constructibility. -/
theorem DTIME_subset_DSPACE_div_log_via_pebbling {α : Type*} (enc : α ↪ List Bool) (t : ℕ → ℕ)
    (ht : ∀ n, n ≤ t n) :
    DTIME enc t ⊆ DSPACE enc (fun n => t n / (Nat.log2 (t n) + 1)) := by
  classical
  rintro A ⟨c₁, c₂, _, k, Q, hfin, M, hM⟩
  let : Finite Q := hfin
  let : Fintype Q := Fintype.ofFinite Q
  obtain ⟨K, hE⟩ := hpvEvaluator_correct M (Fintype.equivFin Q)
  obtain ⟨simTime, simFactor, k', Q', hfin', sim, hsim⟩ :=
    Driver.computableInSpace_decision hE hpvParameters
      (⟨Subtype.val, Subtype.val_injective⟩ : Set.range enc ↪ List Bool)
      (fun w => c₁ * t w.val.length + c₂) fun ⟨val, a, ha⟩ => by
        subst ha
        simpa only [Function.Embedding.coeFn_mk, MultiTapeNTM.initCfg] using
          ((hM a).runFrom_of_le le_rfl).1
  obtain ⟨C, hC⟩ := hpvDriver_space_le_div_log k K c₁ c₂
  refine mem_DSPACE_iff.mpr ⟨simFactor * C, simFactor * C, fun a => simTime ⟨enc a, a, rfl⟩,
    k', Q', hfin', sim, fun a => ?_⟩
  obtain ⟨hcomp, htime, hspace⟩ := hsim ⟨enc a, a, rfl⟩
  have hbit : [decide ((M.runFrom (Cfg.init M.q₀ (enc a))
      (c₁ * t (enc a).length + c₂)).output = [true])] = [indicator A a] := by
    rw [show (M.runFrom (Cfg.init M.q₀ (enc a)) (c₁ * t (enc a).length + c₂)).output =
        [indicator A a] from ((hM a).runFrom_of_le le_rfl).2]
    cases indicator A a <;> rfl
  refine ⟨by change sim.Computes (enc a) [indicator A a]; rwa [← hbit], htime, hspace.mono ?_⟩
  have hle := Nat.mul_le_mul_left simFactor (hC (enc a).length (t (enc a).length) (ht _))
  simpa only [Function.Embedding.coeFn_mk, Nat.mul_add, ← Nat.mul_assoc] using hle

end Cslib.Complexity

