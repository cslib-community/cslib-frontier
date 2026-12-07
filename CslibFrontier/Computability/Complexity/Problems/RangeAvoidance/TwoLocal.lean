/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.Basic
import CslibFrontier.Computability.Circuit.Boolean.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Unconditional polynomial-time Range Avoidance for 2-local circuits (`NC⁰₂-Avoid ∈ FP`)

This module formalizes the unconditional, oracle-free polynomial-time algorithm for Range Avoidance
on 2-local Boolean circuits (`NC⁰₂-Avoid ∈ FP`) due to Guruswami, Lyu, and Wang
[GuruswamiLyuWang2022]:

1. **Syntactic backward-cone soundness (`evalOutput_eq_of_coneInputs`,
   `AvoidInstance.dependsOn_of_isTwoLocal`):** on any well-formed circuit code, every wire whose
   capped backward cone `coneInputs n gates` has length at most `2` semantically depends only on
   those `≤ 2` input variables.
2. **Exact 2-variable `𝔽₂` ANF extraction (`QuadEq`, `extractQuadEq`):** evaluating each 2-local
   output on the `≤ 4` partial truth-table points recovers its algebraic normal form
   `c ⊕ a x_u ⊕ b x_v ⊕ d x_u x_v`.
3. **Iterative quadratic variable locking (`LockState`, `lockStep`):** whenever an unfixed output
   is quadratic (`d = true`, `u ≠ v`), fixing its target bit to `!(c ⊕ (a && b))` forces both
   `x_u = !b` and `x_v = !a` on every preimage, strictly increasing `m_rem - n_rem` by `+1` while
   preserving exact encoding length (`growth = 0`).
4. **Augmented `𝔽₂` Gaussian elimination (`AugRow`, `augStep`):** once all remaining `m_rem > n_rem`
   unfixed outputs are affine over `𝔽₂`, row reduction over the remaining `n_rem` columns finds a
   nonzero linear dependence `λ` (`λᵀ A = 0`) with zero encoding growth, and setting one active
   coordinate against `λᵀ c` produces an output string guaranteed outside the range.
5. **Native multi-tape polynomial-time theorem (`exists_twoLocal_avoid_computableInPolyTime`):**
   `solveTwoLocal` is `ComputableInPolyTime` from `encAvoidInstance` to `encBits` (no `NP` oracle)
   and solves every valid 2-local expanding `AvoidInstance`.

## Main definitions

* `Cslib.Complexity.RangeAvoidance.QuadEq`: 2-variable `𝔽₂` algebraic normal form.
* `Cslib.Complexity.RangeAvoidance.solveTwoLocal`: deterministic polynomial-time `NC⁰₂-Avoid`
  solver.

## Main results

* `Cslib.Complexity.RangeAvoidance.AvoidInstance.dependsOn_of_isTwoLocal`: semantic 2-locality
  from syntactic `IsTwoLocal`.
* `Cslib.Complexity.RangeAvoidance.solveTwoLocal_isAvoidSolution`: correctness on all valid
  2-local instances.
* `Cslib.Complexity.RangeAvoidance.computableInPolyTime_solveTwoLocal`: native multi-tape
  polynomial-time certificate.
* `Cslib.Complexity.RangeAvoidance.exists_twoLocal_avoid_computableInPolyTime`:
  **`NC⁰₂-Avoid ∈ FP`** [GuruswamiLyuWang2022].

## References

* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
-/

public section

namespace Cslib.Complexity.RangeAvoidance

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Syntactic backward-cone soundness -/

private theorem length_insertCap_ge (cap : ℕ) (acc : List ℕ) (x : ℕ) :
    acc.length ≤ (insertCap cap acc x).length := by
  unfold insertCap
  split_ifs
  · exact le_rfl
  · simp
  · exact le_rfl

private theorem length_insertCap_le (cap : ℕ) (acc : List ℕ) (x : ℕ) (h : acc.length ≤ cap) :
    (insertCap cap acc x).length ≤ cap := by
  unfold insertCap
  split_ifs with _ h2
  · exact h
  · simp only [List.length_append, List.length_singleton]; omega
  · exact h

private theorem mem_insertCap_of_mem {cap : ℕ} {acc : List ℕ} {x y : ℕ} (hy : y ∈ acc) :
    y ∈ insertCap cap acc x := by
  unfold insertCap
  split_ifs
  · exact hy
  · exact List.mem_append_left _ hy
  · exact hy

private theorem mem_insertCap_self_of_lt {cap : ℕ} {acc : List ℕ} {x : ℕ} (h : acc.length < cap) :
    x ∈ insertCap cap acc x := by
  unfold insertCap
  split_ifs with h1
  · exact h1
  · simp

private theorem forall_mem_insertCap {P : ℕ → Prop} {cap : ℕ} {acc : List ℕ} {x : ℕ}
    (hacc : ∀ y ∈ acc, P y) (hx : P x) : ∀ y ∈ insertCap cap acc x, P y := by
  unfold insertCap
  split_ifs
  · exact hacc
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hacc y hy
    · rw [List.mem_singleton.mp hy]; exact hx
  · exact hacc

private theorem nodup_insertCap {cap : ℕ} {acc : List ℕ} {x : ℕ} (h : acc.Nodup) :
    (insertCap cap acc x).Nodup := by
  unfold insertCap
  split_ifs with h1
  · exact h
  · rw [List.nodup_append]
    exact ⟨h, List.nodup_singleton x, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; intro heq; subst heq; exact h1 ha⟩
  · exact h

private theorem length_unionCap_ge (cap : ℕ) (a b : List ℕ) :
    a.length ≤ (unionCap cap a b).length := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (length_insertCap_ge cap a x).trans (ih _)

private theorem length_unionCap_le (cap : ℕ) (a b : List ℕ) (ha : a.length ≤ cap) :
    (unionCap cap a b).length ≤ cap := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (length_insertCap_le cap a x ha)

private theorem mem_unionCap_left {cap : ℕ} {a b : List ℕ} {y : ℕ} (hy : y ∈ a) :
    y ∈ unionCap cap a b := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact hy
  | cons x xs ih => exact ih (mem_insertCap_of_mem hy)

private theorem mem_unionCap_right_of_len_le {t : ℕ} {a b : List ℕ}
    (hlen : (unionCap (t + 1) a b).length ≤ t) {y : ℕ} (hy : y ∈ b) :
    y ∈ unionCap (t + 1) a b := by
  unfold unionCap at hlen ⊢
  induction b generalizing a with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.foldl_cons] at hlen ⊢
    rcases List.mem_cons.mp hy with rfl | hy'
    · have hlt : a.length < t + 1 := by
        have hge := length_unionCap_ge (t + 1) (insertCap (t + 1) a y) xs
        have hge2 := length_insertCap_ge (t + 1) a y
        unfold unionCap at hge
        omega
      exact mem_unionCap_left (mem_insertCap_self_of_lt hlt)
    · exact ih hlen hy'

private theorem forall_mem_unionCap {P : ℕ → Prop} {cap : ℕ} {a b : List ℕ}
    (ha : ∀ y ∈ a, P y) (hb : ∀ y ∈ b, P y) : ∀ y ∈ unionCap cap a b, P y := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (forall_mem_insertCap ha (hb x List.mem_cons_self))
      (fun y hy => hb y (List.mem_cons_of_mem x hy))

private theorem nodup_unionCap {cap : ℕ} {a b : List ℕ} (ha : a.Nodup) :
    (unionCap cap a b).Nodup := by
  unfold unionCap
  induction b generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih (nodup_insertCap ha)

private theorem length_le_of_nodup_subset {a b : List ℕ} (ha : a.Nodup)
    (hsub : ∀ z ∈ a, z ∈ b) : a.length ≤ b.length := by
  have h1 : a.toFinset.card = a.length := List.toFinset_card_of_nodup ha
  have h2 : b.toFinset.card ≤ b.length := List.toFinset_card_le b
  have h3 : a.toFinset ⊆ b.toFinset := fun z hz =>
    List.mem_toFinset.mpr (hsub z (List.mem_toFinset.mp hz))
  have h4 := Finset.card_le_card h3
  omega

private theorem foldl_unionCap_props {t n : ℕ} (tbl : List (List ℕ)) (ws : List ℕ) (acc : List ℕ)
    (hacc_nodup : acc.Nodup) (hacc_len : acc.length ≤ t + 1)
    (hacc_lt : ∀ i ∈ acc, i < n)
    (htbl_lt : ∀ c ∈ tbl, ∀ i ∈ c, i < n) :
    let res := ws.foldl (fun a w => unionCap (t + 1) a (tbl.getD w [])) acc
    res.Nodup ∧ res.length ≤ t + 1 ∧ (∀ i ∈ res, i < n) ∧
      (res.length ≤ t → ∀ w ∈ ws, ∀ i ∈ tbl.getD w [], i ∈ res) := by
  induction ws generalizing acc with
  | nil =>
    exact ⟨hacc_nodup, hacc_len, hacc_lt, fun _ _ hw => by cases hw⟩
  | cons w ws ih =>
    simp only [List.foldl_cons]
    have hw_lt : ∀ i ∈ tbl.getD w [], i < n := by
      by_cases h : w < tbl.length
      · rw [List.getD_eq_getElem _ _ h]
        exact htbl_lt _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
        intro _ hi; cases hi
    have hstep_nodup : (unionCap (t + 1) acc (tbl.getD w [])).Nodup := nodup_unionCap hacc_nodup
    have hstep_len : (unionCap (t + 1) acc (tbl.getD w [])).length ≤ t + 1 :=
      length_unionCap_le (t + 1) acc _ hacc_len
    have hstep_lt : ∀ i ∈ unionCap (t + 1) acc (tbl.getD w []), i < n :=
      forall_mem_unionCap hacc_lt hw_lt
    obtain ⟨hn, hl, hlt, hmem⟩ :=
      ih (unionCap (t + 1) acc (tbl.getD w [])) hstep_nodup hstep_len hstep_lt
    refine ⟨hn, hl, hlt, fun hle u hu i hi => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu'
    · have hge : ∀ (l : List ℕ) (a : List ℕ), a.length ≤
          (l.foldl (fun a w => unionCap (t + 1) a (tbl.getD w [])) a).length := by
        intro l
        induction l with
        | nil => intro a; exact le_rfl
        | cons z zs ihz =>
          intro a
          exact (length_unionCap_ge (t + 1) a _).trans (ihz _)
      have hge' := hge ws (unionCap (t + 1) acc (tbl.getD u []))
      have hmem_step : i ∈ unionCap (t + 1) acc (tbl.getD u []) :=
        mem_unionCap_right_of_len_le (hge'.trans hle) hi
      have hpres : ∀ (l : List ℕ) (a : List ℕ), i ∈ a →
          i ∈ l.foldl (fun a w => unionCap (t + 1) a (tbl.getD w [])) a := by
        intro l
        induction l with
        | nil => intro _ ha; exact ha
        | cons z zs ihz => intro _ ha; exact ihz _ (mem_unionCap_left ha)
      exact hpres ws _ hmem_step
    · exact hmem hle u hu' i hi

private theorem coneInputsCap_append_singleton (cap n : ℕ) (gates : List (Boolean.Op × List ℕ))
    (g : Boolean.Op × List ℕ) :
    coneInputsCap cap n (gates ++ [g]) =
      coneInputsCap cap n gates ++
        [g.2.foldl (fun acc w => unionCap cap acc ((coneInputsCap cap n gates).getD w [])) []] := by
  simp [coneInputsCap, List.foldl_append]

private theorem coneInputsCap_basic (t n : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    (coneInputsCap (t + 1) n gates).length = n + gates.length ∧
    (∀ c ∈ coneInputsCap (t + 1) n gates, c.Nodup ∧ c.length ≤ t + 1 ∧ ∀ i ∈ c, i < n) := by
  induction gates using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [coneInputsCap], fun c hc => ?_⟩
    simp only [coneInputsCap, List.foldl_nil, List.mem_map, List.mem_range] at hc
    obtain ⟨i, hi, rfl⟩ := hc
    exact ⟨List.nodup_singleton i, by simp, fun j hj => by rw [List.mem_singleton.mp hj]; exact hi⟩
  | append_singleton gates g ih =>
    obtain ⟨hlen, hprops⟩ := ih
    rw [coneInputsCap_append_singleton]
    set tbl := coneInputsCap (t + 1) n gates
    set cone := g.2.foldl (fun acc w => unionCap (t + 1) acc (tbl.getD w [])) []
    obtain ⟨hc_nodup, hc_len, hc_lt, -⟩ := foldl_unionCap_props (t := t) tbl g.2 []
      List.nodup_nil (Nat.zero_le _) (fun _ hi => by cases hi)
      (fun c hc => (hprops c hc).2.2)
    refine ⟨by simp [hlen, Nat.add_assoc], fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact hprops c hc
    · rw [List.mem_singleton.mp hc]
      exact ⟨hc_nodup, hc_len, hc_lt⟩

private theorem coneInputs_basic (n : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    (coneInputs n gates).length = n + gates.length ∧
    (∀ c ∈ coneInputs n gates, c.Nodup ∧ c.length ≤ 3 ∧ ∀ i ∈ c, i < n) :=
  coneInputsCap_basic 2 n gates

/-- On a well-formed gate list, every wire `w` whose `(t + 1)`-capped backward cone has length
`≤ t` depends only on the input bits listed in `(coneInputsCap (t + 1) n gates).getD w []`. -/
theorem evalOutput_eq_of_coneInputsCap {t n : ℕ} {gates : List (Boolean.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Boolean.signature n 0 gates)
    {x x' : List Bool} (hx : x.length = n) (hx' : x'.length = n)
    {w : ℕ} (hw : w < n + gates.length)
    (hlen : ((coneInputsCap (t + 1) n gates).getD w []).length ≤ t)
    (hagree : ∀ i ∈ (coneInputsCap (t + 1) n gates).getD w [],
      x.getD i false = x'.getD i false) :
    evalOutput x gates w = evalOutput x' gates w := by
  induction gates using List.reverseRecOn generalizing w with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hw
    have hcone : (coneInputsCap (t + 1) n []).getD w [] = [w] := by
      simp only [coneInputsCap, List.foldl_nil]
      rw [List.getD_eq_getElem _ _ (by simp [hw]), List.getElem_map, List.getElem_range]
    rw [hcone] at hagree
    simp only [evalOutput]
    exact hagree w List.mem_cons_self
  | append_singleton gates g ih =>
    rw [Program.isCodeFrom_append] at hcode
    obtain ⟨hcode_prev, hcode_g⟩ := hcode
    simp only [Nat.zero_add] at hcode_g
    obtain ⟨⟨harity, hwires_lt⟩, -⟩ := hcode_g
    obtain ⟨hlen_tbl, hprops_tbl⟩ := coneInputsCap_basic t n gates
    rw [coneInputsCap_append_singleton] at hlen hagree
    set tbl := coneInputsCap (t + 1) n gates
    set cone := g.2.foldl (fun acc u => unionCap (t + 1) acc (tbl.getD u [])) []
    obtain ⟨-, -, -, hc_mem⟩ := foldl_unionCap_props (t := t) tbl g.2 []
      List.nodup_nil (Nat.zero_le _) (fun _ hi => by cases hi)
      (fun c hc => (hprops_tbl c hc).2.2)
    have hlen_eval (y : List Bool) (hy : y.length = n) :
        (evalCode Boolean.interpretation false y gates).length = n + gates.length := by
      rw [length_evalCode, hy]
    by_cases hw_old : w < n + gates.length
    · have hget_tbl : (tbl ++ [cone]).getD w [] = tbl.getD w [] :=
        List.getD_append _ _ _ _ (by omega)
      rw [hget_tbl] at hlen hagree
      unfold evalOutput
      rw [evalCode_append_singleton, evalCode_append_singleton,
        List.getD_append _ _ _ _ (by rw [hlen_eval x hx]; exact hw_old),
        List.getD_append _ _ _ _ (by rw [hlen_eval x' hx']; exact hw_old)]
      exact ih hcode_prev hw_old hlen hagree
    · have hw_eq : w = n + gates.length := by
        simp only [List.length_append, List.length_singleton] at hw
        omega
      subst hw_eq
      have hget_last : (tbl ++ [cone]).getD (n + gates.length) [] = cone := by
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp [hlen_tbl]
      rw [hget_last] at hlen hagree
      unfold evalOutput
      rw [evalCode_append_singleton, evalCode_append_singleton,
        List.getD_append_right _ _ _ _ (by rw [hlen_eval x hx]),
        List.getD_append_right _ _ _ _ (by rw [hlen_eval x' hx']),
        hlen_eval x hx, hlen_eval x' hx', Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero]
      congr 1
      funext a
      have ha : a.val < g.2.length := by rw [harity]; exact a.isLt
      have hw_in : g.2[a.val] ∈ g.2 := List.getElem_mem ha
      have hlt_u : g.2[a.val] < n + gates.length := hwires_lt _ hw_in
      have hsub : ∀ i ∈ tbl.getD g.2[a.val] [], i ∈ cone := hc_mem hlen _ hw_in
      have hnodup_u : (tbl.getD g.2[a.val] []).Nodup := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact (hprops_tbl _ (List.getElem_mem (by omega))).1
      have hlen_u : (tbl.getD g.2[a.val] []).length ≤ t :=
        (length_le_of_nodup_subset hnodup_u hsub).trans hlen
      rw [List.getElem?_eq_getElem ha]
      simp only [Option.elim_some]
      exact ih hcode_prev hlt_u hlen_u fun i hi => hagree i (hsub i hi)

/-- On a well-formed gate list, every wire `w` whose capped backward cone has length `≤ 2`
depends only on the input bits listed in `(coneInputs n gates).getD w []`. -/
theorem evalOutput_eq_of_coneInputs {n : ℕ} {gates : List (Boolean.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Boolean.signature n 0 gates)
    {x x' : List Bool} (hx : x.length = n) (hx' : x'.length = n)
    {w : ℕ} (hw : w < n + gates.length)
    (hlen : ((coneInputs n gates).getD w []).length ≤ 2)
    (hagree : ∀ i ∈ (coneInputs n gates).getD w [], x.getD i false = x'.getD i false) :
    evalOutput x gates w = evalOutput x' gates w :=
  evalOutput_eq_of_coneInputsCap (t := 2) hcode hx hx' hw hlen hagree

/-- Every valid `IsKLocal t` circuit is semantically `t`-local: each output bit `j` depends on a
set of at most `t` input coordinates. -/
theorem AvoidInstance.dependsOn_of_isKLocal {t : ℕ} (inst : AvoidInstance) (hval : inst.IsValid)
    (ht : inst.IsKLocal t) (j : Fin inst.numOutputs) :
    ∃ S : Finset (Fin inst.numInputs), S.card ≤ t ∧
      DependsOn
        (fun x : BitString inst.numInputs =>
          (evalCircuitOutputs inst.code (List.ofFn x)).getD j.val false) S := by
  have hof := Circuit.isSome_ofCode_iff.mp hval.2
  obtain ⟨hcode, hout_len, hout_lt⟩ := hof
  have hj_lt : j.val < inst.code.2.length := by omega
  set o := inst.code.2[j.val]
  have ho_mem : o ∈ inst.code.2 := List.getElem_mem hj_lt
  have ho_lt : o < inst.numInputs + inst.code.1.length := hout_lt o ho_mem
  have hcone_len : ((coneInputsCap (t + 1) inst.numInputs inst.code.1).getD o []).length ≤ t :=
    ht o ho_mem
  obtain ⟨hlen_tbl, hprops_tbl⟩ := coneInputsCap_basic t inst.numInputs inst.code.1
  have hcone_props := hprops_tbl ((coneInputsCap (t + 1) inst.numInputs inst.code.1).getD o []) (by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem (by omega))
  let S : Finset (Fin inst.numInputs) :=
    Finset.univ.filter fun i => i.val ∈ (coneInputsCap (t + 1) inst.numInputs inst.code.1).getD o []
  refine ⟨S, ?_, fun x x' hxx => ?_⟩
  · have hcard_le : S.card ≤
        ((coneInputsCap (t + 1) inst.numInputs inst.code.1).getD o []).length := by
      have hinj : Function.Injective (Fin.val : Fin inst.numInputs → ℕ) := Fin.val_injective
      calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injective S hinj).symm
        _ ≤ ((coneInputsCap (t + 1) inst.numInputs inst.code.1).getD o []).toFinset.card := by
            refine Finset.card_le_card fun k hk => ?_
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
            exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
        _ ≤ ((coneInputsCap (t + 1) inst.numInputs inst.code.1).getD o []).length :=
            List.toFinset_card_le _
    exact hcard_le.trans hcone_len
  · have heval_getD (y : BitString inst.numInputs) :
        (evalCircuitOutputs inst.code (List.ofFn y)).getD j.val false =
          evalOutput (List.ofFn y) inst.code.1 o := by
      rw [inst.evalCircuitOutputs_eq_toCircuit hval, List.getD_ofFn_of_lt _ j.isLt,
        Circuit.eval_eq_evalOutput]
      have hc := inst.code_toCircuit hval
      have h1 : (inst.toCircuit hval).code.1 = inst.code.1 := congrArg Prod.fst hc
      have h2' : ((inst.toCircuit hval).outputs j).toNat = o := by
        have hget := congrArg (fun p => p.2[j.val]?) hc
        simp only [Circuit.code, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
          List.getElem?_eq_getElem hj_lt, Option.some.injEq] at hget
        exact hget
      rw [h1, h2']
    dsimp only
    rw [heval_getD x, heval_getD x']
    refine evalOutput_eq_of_coneInputsCap hcode List.length_ofFn List.length_ofFn ho_lt hcone_len
      fun i hi => ?_
    have hi_lt : i < inst.numInputs := hcone_props.2.2 i hi
    have hiS : (⟨i, hi_lt⟩ : Fin inst.numInputs) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [List.getD_ofFn_of_lt _ hi_lt, List.getD_ofFn_of_lt _ hi_lt]
    exact hxx ⟨i, hi_lt⟩ hiS

/-- Every valid `IsTwoLocal` circuit is semantically 2-local: each output bit `j` depends on a
set of at most `2` input coordinates. -/
theorem AvoidInstance.dependsOn_of_isTwoLocal (inst : AvoidInstance) (hval : inst.IsValid)
    (h2 : inst.IsTwoLocal) (j : Fin inst.numOutputs) :
    ∃ S : Finset (Fin inst.numInputs), S.card ≤ 2 ∧
      DependsOn
        (fun x : BitString inst.numInputs =>
          (evalCircuitOutputs inst.code (List.ofFn x)).getD j.val false) S :=
  inst.dependsOn_of_isKLocal hval h2 j

/-! ### 2. Exact 2-variable `𝔽₂` ANF representation and extraction -/

/-- Algebraic normal form `c ⊕ a x_u ⊕ b x_v ⊕ d x_u x_v` over `𝔽₂` on two variable indices. -/
@[ext] structure QuadEq where
  /-- First variable index. -/
  u : ℕ
  /-- Second variable index. -/
  v : ℕ
  /-- Constant term. -/
  c : Bool
  /-- Linear coefficient on `x_u`. -/
  a : Bool
  /-- Linear coefficient on `x_v`. -/
  b : Bool
  /-- Quadratic coefficient on `x_u x_v`. -/
  d : Bool
  deriving DecidableEq, Repr

/-- Binary encoding of `QuadEq`. -/
enc_structure encQuadEq : QuadEq where
  u : encNat, v : encNat, c : encBool, a : encBool, b : encBool, d : encBool

/-- Evaluate a `QuadEq` on an assignment word `x`. -/
@[expose] def QuadEq.eval (q : QuadEq) (x : List Bool) : Bool :=
  let xu := x.getD q.u false
  let xv := x.getD q.v false
  xor (xor (xor q.c (q.a && xu)) (q.b && xv)) (q.d && xu && xv)

/-- Substitute `x_idx := val` into `q`, leaving `u` and `v` unchanged (zero encoding growth). -/
@[expose] def QuadEq.substVar (idx : ℕ) (val : Bool) (q : QuadEq) : QuadEq :=
  let q1 : QuadEq :=
    if q.u == idx then
      ⟨q.u, q.v, xor q.c (q.a && val), false, xor q.b (q.d && val), false⟩
    else q
  if q1.v == idx then
    ⟨q1.u, q1.v, xor q1.c (q1.b && val), xor q1.a (q1.d && val), false, false⟩
  else q1

private theorem QuadEq.length_enc_substVar (idx : ℕ) (val : Bool) (q : QuadEq) :
    (encQuadEq (q.substVar idx val)).length = (encQuadEq q).length := by
  unfold QuadEq.substVar
  cases hu : (q.u == idx) <;> cases hv : (q.v == idx) <;>
    simp only [hv, ↓reduceIte, Bool.false_eq_true] <;> enc_len [encQuadEq_apply]

private theorem QuadEq.eval_substVar {idx : ℕ} {val : Bool} {q : QuadEq} {x : List Bool}
    (hx : x.getD idx false = val) :
    (q.substVar idx val).eval x = q.eval x := by
  rcases q with ⟨u, v, c, a, b, d⟩
  unfold QuadEq.substVar QuadEq.eval
  dsimp only
  by_cases hu : u = idx <;> by_cases hv : v = idx
  · subst hu; subst hv
    simp only [beq_self_eq_true, ↓reduceIte, hx]
    cases c <;> cases a <;> cases b <;> cases d <;> cases val <;> decide
  · subst hu
    have hv' : (v == u) = false := beq_false_of_ne hv
    simp only [beq_self_eq_true, ↓reduceIte, hv', Bool.false_eq_true, hx]
    generalize x.getD v false = xv
    cases c <;> cases a <;> cases b <;> cases d <;> cases val <;> cases xv <;> decide
  · subst hv
    have hu' : (u == v) = false := beq_false_of_ne hu
    simp only [hu', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hx]
    generalize x.getD u false = xu
    cases c <;> cases a <;> cases b <;> cases d <;> cases val <;> cases xu <;> decide
  · have hu' : (u == idx) = false := beq_false_of_ne hu
    have hv' : (v == idx) = false := beq_false_of_ne hv
    simp only [hu', hv', Bool.false_eq_true, ↓reduceIte]

private theorem QuadEq.substVar_clears {idx : ℕ} {val : Bool} {q : QuadEq} :
    (q.substVar idx val).u = q.u ∧ (q.substVar idx val).v = q.v ∧
    ((q.substVar idx val).a = true → q.u ≠ idx ∧ (q.a = true ∨ q.d = true)) ∧
    ((q.substVar idx val).b = true → q.v ≠ idx ∧ (q.b = true ∨ q.d = true)) ∧
    ((q.substVar idx val).d = true → q.u ≠ idx ∧ q.v ≠ idx ∧ q.d = true) := by
  rcases q with ⟨u, v, c, a, b, d⟩
  unfold QuadEq.substVar
  dsimp only
  by_cases hu : u = idx <;> by_cases hv : v = idx
  · subst hu; subst hv
    simp
  · subst hu
    have hv' : (v == u) = false := beq_false_of_ne hv
    simp only [beq_self_eq_true, ↓reduceIte, hv', Bool.false_eq_true]
    refine ⟨trivial, trivial, by simp, fun hb => ⟨hv, ?_⟩, by simp⟩
    cases b <;> cases d <;> cases val <;> simp_all
  · subst hv
    have hu' : (u == v) = false := beq_false_of_ne hu
    simp only [hu', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    refine ⟨trivial, trivial, fun ha => ⟨hu, ?_⟩, by simp, by simp⟩
    cases a <;> cases d <;> cases val <;> simp_all
  · have hu' : (u == idx) = false := beq_false_of_ne hu
    have hv' : (v == idx) = false := beq_false_of_ne hv
    simp only [hu', hv', Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, fun ha => ⟨hu, Or.inl ha⟩, fun hb => ⟨hv, Or.inl hb⟩,
      fun hd => ⟨hu, hv, hd⟩⟩

/-- **Quadratic locking identity**: when `q.d = true`, hitting `!(q.c ⊕ (q.a && q.b))` forces
both `x[q.u] = !q.b` and `x[q.v] = !q.a`. -/
private theorem QuadEq.lock_forces {q : QuadEq} (hd : q.d = true) {x : List Bool}
    (heq : q.eval x = !(xor q.c (q.a && q.b))) :
    x.getD q.u false = !q.b ∧ x.getD q.v false = !q.a := by
  rcases q with ⟨u, v, c, a, b, d⟩
  dsimp only at hd heq ⊢
  subst hd
  unfold QuadEq.eval at heq
  dsimp only at heq
  generalize hx_u : x.getD u false = xu
  generalize hx_v : x.getD v false = xv
  rw [hx_u, hx_v] at heq
  cases c <;> cases a <;> cases b <;> cases xu <;> cases xv <;> simp_all

/-- Construct an `n`-bit word with bit `u` set to `bu`, bit `v` set to `bv`, and all others
`false`. -/
@[expose] def mkTwoAssign (n u v : ℕ) (bu bv : Bool) : List Bool :=
  (List.range n).map fun i => (decide (i = u) && bu) || (decide (i = v) && bv)

private theorem length_mkTwoAssign (n u v : ℕ) (bu bv : Bool) :
    (mkTwoAssign n u v bu bv).length = n := by
  simp [mkTwoAssign]

private theorem getD_mkTwoAssign {n u v i : ℕ} (hi : i < n) (bu bv : Bool) :
    (mkTwoAssign n u v bu bv).getD i false =
      ((decide (i = u) && bu) || (decide (i = v) && bv)) := by
  unfold mkTwoAssign
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- Extract the exact `QuadEq` for output wire `o` given its capped backward cone `cone`. -/
@[expose] def extractQuadEq (n : ℕ) (gates : List (Boolean.Op × List ℕ)) (cone : List ℕ)
    (o : ℕ) : QuadEq :=
  if cone.length == 0 then
    ⟨0, 0, evalOutput (List.replicate n false) gates o, false, false, false⟩
  else if cone.length == 1 then
    let u := cone.getD 0 0
    let f0 := evalOutput (List.replicate n false) gates o
    let f1 := evalOutput (mkTwoAssign n u u true true) gates o
    ⟨u, u, f0, xor f0 f1, false, false⟩
  else
    let u := cone.getD 0 0
    let v := cone.getD 1 0
    let f00 := evalOutput (mkTwoAssign n u v false false) gates o
    let f10 := evalOutput (mkTwoAssign n u v true false) gates o
    let f01 := evalOutput (mkTwoAssign n u v false true) gates o
    let f11 := evalOutput (mkTwoAssign n u v true true) gates o
    ⟨u, v, f00, xor f00 f10, xor f00 f01, xor (xor (xor f00 f10) f01) f11⟩

private theorem bool_anf_two (f00 f10 f01 f11 bu bv : Bool) :
    xor (xor (xor f00 (xor f00 f10 && bu)) (xor f00 f01 && bv))
        (xor (xor (xor f00 f10) f01) f11 && bu && bv) =
      match bu, bv with
      | false, false => f00
      | true, false => f10
      | false, true => f01
      | true, true => f11 := by
  cases f00 <;> cases f10 <;> cases f01 <;> cases f11 <;> cases bu <;> cases bv <;> decide

private theorem extractQuadEq_spec {n : ℕ} {gates : List (Boolean.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Boolean.signature n 0 gates)
    {o : ℕ} (ho : o < n + gates.length)
    (hcone_len : ((coneInputs n gates).getD o []).length ≤ 2) :
    let cone := (coneInputs n gates).getD o []
    let q := extractQuadEq n gates cone o
    (∀ x : List Bool, x.length = n → q.eval x = evalOutput x gates o) ∧
    (q.a = true → q.u < n) ∧ (q.b = true → q.v < n) ∧
    (q.d = true → q.u < n ∧ q.v < n ∧ q.u ≠ q.v) := by
  obtain ⟨hlen_tbl, hprops_tbl⟩ := coneInputs_basic n gates
  set cone := (coneInputs n gates).getD o []
  have hc_props : cone.Nodup ∧ cone.length ≤ 3 ∧ ∀ i ∈ cone, i < n := by
    have hlt : o < (coneInputs n gates).length := by omega
    have hmem : cone ∈ coneInputs n gates := by
      dsimp only [cone]
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    exact hprops_tbl cone hmem
  rcases hcone : cone with _ | ⟨u, rest⟩
  · simp only [extractQuadEq, List.length_nil, beq_self_eq_true, ↓reduceIte, QuadEq.eval,
      Bool.false_and, Bool.xor_false, Bool.false_eq_true, IsEmpty.forall_iff, and_self, and_true]
    intro x hx
    exact evalOutput_eq_of_coneInputs hcode List.length_replicate hx ho hcone_len (fun i hi => by
      change i ∈ cone at hi; rw [hcone] at hi; cases hi)
  · rcases rest with _ | ⟨v, rest'⟩
    · have hu_lt : u < n := hc_props.2.2 u (by rw [hcone]; exact List.mem_cons_self)
      simp only [extractQuadEq, List.length_cons, List.length_nil, Nat.zero_add,
        beq_self_eq_true, ↓reduceIte, List.getD_cons_zero,
        show (1 == 0) = false by decide, Bool.false_eq_true]
      refine ⟨fun x hx => ?_, fun _ => hu_lt, by simp, by simp⟩
      unfold QuadEq.eval
      simp only [Bool.false_and, Bool.xor_false]
      cases hxu : x.getD u false
      · simp only [Bool.and_false, Bool.xor_false]
        exact evalOutput_eq_of_coneInputs hcode List.length_replicate hx ho hcone_len fun i hi => by
          change i ∈ cone at hi
          rw [hcone, List.mem_singleton] at hi
          subst hi
          rw [hxu, List.getD_eq_getElem _ _ (by simp [hu_lt]), List.getElem_replicate]
      · simp only [Bool.and_true]
        have hxor : ∀ p q : Bool, xor p (xor p q) = q := by decide
        rw [hxor]
        exact evalOutput_eq_of_coneInputs hcode (length_mkTwoAssign n u u true true) hx ho
          hcone_len fun i hi => by
            change i ∈ cone at hi
            rw [hcone, List.mem_singleton] at hi
            subst hi
            rw [hxu, getD_mkTwoAssign hu_lt]
            simp
    · have hrest' : rest' = [] := by
        rw [hcone] at hcone_len
        simp only [List.length_cons] at hcone_len
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest'
      have hu_lt : u < n := hc_props.2.2 u (by rw [hcone]; simp)
      have hv_lt : v < n := hc_props.2.2 v (by rw [hcone]; simp)
      have huv : u ≠ v := by
        have hnd := hc_props.1
        rw [hcone, List.nodup_cons] at hnd
        intro h; exact hnd.1 (by simp [h])
      simp only [extractQuadEq, List.length_cons, List.length_nil,
        show (2 == 0) = false by decide, show (2 == 1) = false by decide,
        Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      refine ⟨fun x hx => ?_, fun _ => hu_lt, fun _ => hv_lt, fun _ => ⟨hu_lt, hv_lt, huv⟩⟩
      unfold QuadEq.eval
      dsimp only
      have hmatch (bu bv : Bool) (h1 : x.getD u false = bu) (h2 : x.getD v false = bv) :
          evalOutput (mkTwoAssign n u v bu bv) gates o = evalOutput x gates o := by
        refine evalOutput_eq_of_coneInputs hcode (length_mkTwoAssign n u v bu bv) hx ho
          hcone_len fun i hi => ?_
        change i ∈ cone at hi
        rw [hcone] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · rw [getD_mkTwoAssign hu_lt, h1]
          simp [huv]
        · rw [getD_mkTwoAssign hv_lt, h2]
          simp [huv.symm]
      rw [bool_anf_two]
      cases hxu : x.getD u false <;> cases hxv : x.getD v false
      · exact hmatch false false hxu hxv
      · exact hmatch false true hxu hxv
      · exact hmatch true false hxu hxv
      · exact hmatch true true hxu hxv

/-! ### 3. Iterative quadratic variable locking (`growth = 0`) -/

/-- State of the iterative quadratic-locking loop. Fixed-length bit vectors ensure exact
zero encoding growth across iterations (`length_encLockState_lockStep`). -/
@[ext] structure LockState where
  /-- `isFixed[i] = true` iff input variable `i` has been forced to `fixedVal[i]`. -/
  isFixed : List Bool
  /-- Forced values for input variables. -/
  fixedVal : List Bool
  /-- `isTarget[j] = true` iff output `j` has been fixed to `targetVal[j]`. -/
  isTarget : List Bool
  /-- Target bits for fixed outputs. -/
  targetVal : List Bool
  /-- Current residual 2-local `𝔽₂` polynomials after substituting all fixed variables. -/
  eqs : List QuadEq
  deriving DecidableEq

/-- Framed list encoding of `QuadEq`. -/
abbrev encQuadEqList : List QuadEq ↪ List Bool := encList encQuadEq

/-- Binary encoding of `LockState`. -/
enc_structure encLockState : LockState where
  isFixed : encBits, fixedVal : encBits, isTarget : encBits, targetVal : encBits,
  eqs : encQuadEqList

/-- Find the first unfixed quadratic output index, or `eqs.length` if none remains. -/
@[expose] def findQuadOut (st : LockState) : ℕ :=
  (st.eqs.zipIdx).findIdx fun p => (!st.isTarget.getD p.2 true) && p.1.d

/-- One quadratic-locking step: if an unfixed quadratic output `j` exists, fix output `j` to
`!(c ⊕ (a && b))`, lock variables `u := !b` and `v := !a`, and substitute both into all `eqs`. -/
@[expose] def lockStep (st : LockState) : LockState :=
  let j := findQuadOut st
  if j < st.eqs.length then
    let q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    let yj := !(xor q.c (q.a && q.b))
    let valU := !q.b
    let valV := !q.a
    let isFixed' := (st.isFixed.set q.u true).set q.v true
    let fixedVal' := (st.fixedVal.set q.u valU).set q.v valV
    let isTarget' := st.isTarget.set j true
    let targetVal' := st.targetVal.set j yj
    let eqs' := st.eqs.map fun r => (r.substVar q.u valU).substVar q.v valV
    ⟨isFixed', fixedVal', isTarget', targetVal', eqs'⟩
  else st

private theorem length_encList_encQuadEq_map_subst (u v : ℕ) (vu vv : Bool) (eqs : List QuadEq) :
    (encList encQuadEq (eqs.map fun r => (r.substVar u vu).substVar v vv)).length =
      (encList encQuadEq eqs).length := by
  induction eqs with
  | nil => rfl
  | cons q qs ih =>
    enc_len [List.map_cons, encList_cons, QuadEq.length_enc_substVar]

/-- `lockStep` preserves the exact encoded length of `LockState` (`growth = 0`). -/
private theorem length_encLockState_lockStep (st : LockState) :
    (encLockState (lockStep st)).length = (encLockState st).length := by
  unfold lockStep
  dsimp only
  split_ifs
  · enc_len [encLockState_apply, encQuadEqList, List.length_set, length_encList_encQuadEq_map_subst]
  · rfl

private theorem count_true_set_of_false {l : List Bool} {i : ℕ} (hi : i < l.length)
    (hf : l.getD i false = false) :
    (l.set i true).count true = l.count true + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero] at hf
      subst hf
      simp
    | succ i =>
      simp only [List.length_cons] at hi
      simp only [List.getD_cons_succ] at hf
      simp only [List.set, List.count_cons, ih (by omega) hf]
      omega

/-- Loop invariant for `lockStep` on a circuit with `n` inputs and `m` outputs. -/
private structure LockInv (n m : ℕ) (orig : List QuadEq) (st : LockState) : Prop where
  len_isFixed : st.isFixed.length = n
  len_fixedVal : st.fixedVal.length = n
  len_isTarget : st.isTarget.length = m
  len_targetVal : st.targetVal.length = m
  len_eqs : st.eqs.length = m
  sound : ∀ x : List Bool, x.length = n →
    (∀ j < m, st.isTarget.getD j false = true →
      (orig.getD j ⟨0, 0, false, false, false, false⟩).eval x = st.targetVal.getD j false) →
    ∀ i < n, st.isFixed.getD i false = true → x.getD i false = st.fixedVal.getD i false
  agree : ∀ x : List Bool, x.length = n →
    (∀ i < n, st.isFixed.getD i false = true → x.getD i false = st.fixedVal.getD i false) →
    ∀ j < m, (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).eval x =
      (orig.getD j ⟨0, 0, false, false, false, false⟩).eval x
  clean : ∀ j < m,
    let q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    (q.a = true → q.u < n ∧ st.isFixed.getD q.u false = false) ∧
    (q.b = true → q.v < n ∧ st.isFixed.getD q.v false = false) ∧
    (q.d = true → q.u < n ∧ q.v < n ∧ q.u ≠ q.v ∧
      st.isFixed.getD q.u false = false ∧ st.isFixed.getD q.v false = false)
  gap : n + st.isTarget.count true < m + st.isFixed.count true

private theorem lockInv_step {n m : ℕ} {orig : List QuadEq} {st : LockState}
    (hinv : LockInv n m orig st) :
    LockInv n m orig (lockStep st) ∧
      (findQuadOut st < m → (lockStep st).isFixed.count true = st.isFixed.count true + 2) := by
  unfold lockStep
  by_cases hlt : findQuadOut st < st.eqs.length
  · simp only [hlt, ↓reduceIte]
    set j := findQuadOut st
    have hj_m : j < m := hinv.len_eqs ▸ hlt
    have hj_pred : (!st.isTarget.getD j true) &&
        (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = true := by
      have hj_zip : j < (st.eqs.zipIdx).length := by simpa only [List.length_zipIdx] using hlt
      have hsat : ((!st.isTarget.getD ((st.eqs.zipIdx)[j]'hj_zip).2 true) &&
          ((st.eqs.zipIdx)[j]'hj_zip).1.d) = true :=
        List.findIdx_getElem (p := fun p : QuadEq × ℕ => (!st.isTarget.getD p.2 true) && p.1.d)
          (xs := st.eqs.zipIdx) (w := hj_zip)
      have hget : (st.eqs.zipIdx)[j]'hj_zip = (st.eqs[j]'hlt, j) := by
        simp [List.getElem_zipIdx]
      rw [hget] at hsat
      rwa [List.getD_eq_getElem _ _ hlt]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj_pred
    obtain ⟨hj_unfixed, hqd⟩ := hj_pred
    have hj_unfixed' : st.isTarget.getD j false = false := by
      have hlen_t := hinv.len_isTarget
      rw [List.getD_eq_getElem _ _ (by omega)] at hj_unfixed ⊢
      exact hj_unfixed
    set q := st.eqs.getD j ⟨0, 0, false, false, false, false⟩
    obtain ⟨hu_lt, hv_lt, huv, hu_unfixed, hv_unfixed⟩ := (hinv.clean j hj_m).2.2 hqd
    set yj := !(xor q.c (q.a && q.b))
    set valU := !q.b
    set valV := !q.a
    have hlen_f := hinv.len_isFixed
    have hlen_fv := hinv.len_fixedVal
    have hlen_t := hinv.len_isTarget
    have hlen_tv := hinv.len_targetVal
    have hqu_lt : q.u < st.isFixed.length := by rw [hlen_f]; exact hu_lt
    have hqv_lt : q.v < st.isFixed.length := by rw [hlen_f]; exact hv_lt
    have hqu_fv : q.u < st.fixedVal.length := by rw [hlen_fv]; exact hu_lt
    have hqv_fv : q.v < st.fixedVal.length := by rw [hlen_fv]; exact hv_lt
    have hj_t : j < st.isTarget.length := by rw [hlen_t]; exact hj_m
    have hj_tv : j < st.targetVal.length := by rw [hlen_tv]; exact hj_m
    have hcount_f1 : (st.isFixed.set q.u true).count true = st.isFixed.count true + 1 :=
      count_true_set_of_false hqu_lt hu_unfixed
    have hv_unfixed1 : (st.isFixed.set q.u true).getD q.v false = false := by
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_set]; exact hqv_lt),
        List.getElem_set_ne huv, ← List.getD_eq_getElem _ _ hqv_lt]
      exact hv_unfixed
    have hcount_f2 : ((st.isFixed.set q.u true).set q.v true).count true =
        st.isFixed.count true + 2 := by
      rw [count_true_set_of_false (by simp only [List.length_set]; exact hqv_lt) hv_unfixed1,
        hcount_f1]
    have hcount_t : (st.isTarget.set j true).count true = st.isTarget.count true + 1 :=
      count_true_set_of_false hj_t hj_unfixed'
    refine ⟨?_, fun _ => hcount_f2⟩
    refine
      { len_isFixed := by simp [hlen_f]
        len_fixedVal := by simp [hlen_fv]
        len_isTarget := by simp [hlen_t]
        len_targetVal := by simp [hlen_tv]
        len_eqs := by simp [hinv.len_eqs]
        sound := ?_
        agree := ?_
        clean := ?_
        gap := by dsimp only; rw [hcount_t, hcount_f2]; have := hinv.gap; omega }
    · intro x hx hmatch i hi hfix'
      have hi_f : i < st.isFixed.length := by rw [hlen_f]; exact hi
      have hi_fv : i < st.fixedVal.length := by rw [hlen_fv]; exact hi
      have hmatch_old : ∀ k < m, st.isTarget.getD k false = true →
          (orig.getD k ⟨0, 0, false, false, false, false⟩).eval x = st.targetVal.getD k false := by
        intro k hk htk
        have hk_t : k < st.isTarget.length := by rw [hlen_t]; exact hk
        have hk_tv : k < st.targetVal.length := by rw [hlen_tv]; exact hk
        have hkj : k ≠ j := fun h => by subst h; rw [hj_unfixed'] at htk; cases htk
        have htk' : (st.isTarget.set j true).getD k false = true := by
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_set]; exact hk_t),
            List.getElem_set_ne hkj.symm, ← List.getD_eq_getElem _ _ hk_t]
          exact htk
        have hm := hmatch k hk htk'
        rw [List.getD_eq_getElem (st.targetVal.set j yj) _
            (by simp only [List.length_set]; exact hk_tv),
          List.getElem_set_ne hkj.symm, ← List.getD_eq_getElem _ _ hk_tv] at hm
        exact hm
      have hx_old := hinv.sound x hx hmatch_old
      have hj_hit : q.eval x = yj := by
        rw [hinv.agree x hx hx_old j hj_m]
        have ht_j : (st.isTarget.set j true).getD j false = true := by
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_set]; exact hj_t),
            List.getElem_set_self]
        have hm := hmatch j hj_m ht_j
        rw [List.getD_eq_getElem (st.targetVal.set j yj) _
            (by simp only [List.length_set]; exact hj_tv),
          List.getElem_set_self] at hm
        exact hm
      obtain ⟨hxu, hxv⟩ := QuadEq.lock_forces hqd hj_hit
      by_cases hiv : i = q.v
      · subst hiv
        rw [List.getD_eq_getElem ((st.fixedVal.set q.u valU).set q.v valV) _
            (by simp only [List.length_set]; exact hqv_fv),
          List.getElem_set_self]
        exact hxv
      · by_cases hiu : i = q.u
        · subst hiu
          rw [List.getD_eq_getElem ((st.fixedVal.set q.u valU).set q.v valV) _
              (by simp only [List.length_set]; exact hqu_fv),
            List.getElem_set_ne (Ne.symm hiv), List.getElem_set_self]
          exact hxu
        · have hfix_old : st.isFixed.getD i false = true := by
            rw [List.getD_eq_getElem ((st.isFixed.set q.u true).set q.v true) _
                (by simp only [List.length_set]; exact hi_f),
              List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu),
              ← List.getD_eq_getElem _ _ hi_f] at hfix'
            exact hfix'
          rw [List.getD_eq_getElem ((st.fixedVal.set q.u valU).set q.v valV) _
              (by simp only [List.length_set]; exact hi_fv),
            List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu),
            ← List.getD_eq_getElem _ _ hi_fv]
          exact hx_old i hi hfix_old
    · intro x hx hfix' k hk
      have hxu : x.getD q.u false = valU := by
        have hf : ((st.isFixed.set q.u true).set q.v true).getD q.u false = true := by
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_set]; exact hqu_lt),
            List.getElem_set_ne huv.symm, List.getElem_set_self]
        have hm := hfix' q.u hu_lt hf
        rw [List.getD_eq_getElem ((st.fixedVal.set q.u valU).set q.v valV) _
            (by simp only [List.length_set]; exact hqu_fv),
          List.getElem_set_ne huv.symm, List.getElem_set_self] at hm
        exact hm
      have hxv : x.getD q.v false = valV := by
        have hf : ((st.isFixed.set q.u true).set q.v true).getD q.v false = true := by
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_set]; exact hqv_lt),
            List.getElem_set_self]
        have hm := hfix' q.v hv_lt hf
        rw [List.getD_eq_getElem ((st.fixedVal.set q.u valU).set q.v valV) _
            (by simp only [List.length_set]; exact hqv_fv),
          List.getElem_set_self] at hm
        exact hm
      have hx_old : ∀ i < n, st.isFixed.getD i false = true →
          x.getD i false = st.fixedVal.getD i false := by
        intro i hi hfi
        have hi_f : i < st.isFixed.length := by rw [hlen_f]; exact hi
        have hi_fv : i < st.fixedVal.length := by rw [hlen_fv]; exact hi
        have hiu : i ≠ q.u := fun h => by subst h; rw [hu_unfixed] at hfi; cases hfi
        have hiv : i ≠ q.v := fun h => by subst h; rw [hv_unfixed] at hfi; cases hfi
        have hfi' : ((st.isFixed.set q.u true).set q.v true).getD i false = true := by
          rw [List.getD_eq_getElem _ _ (by simp only [List.length_set]; exact hi_f),
            List.getElem_set_ne hiv.symm, List.getElem_set_ne hiu.symm,
            ← List.getD_eq_getElem _ _ hi_f]
          exact hfi
        have hm := hfix' i hi hfi'
        rw [List.getD_eq_getElem ((st.fixedVal.set q.u valU).set q.v valV) _
            (by simp only [List.length_set]; exact hi_fv),
          List.getElem_set_ne hiv.symm, List.getElem_set_ne hiu.symm,
          ← List.getD_eq_getElem _ _ hi_fv] at hm
        exact hm
      have hk_len : k < st.eqs.length := by have := hinv.len_eqs; omega
      rw [List.getD_eq_getElem _ _ (by simp [hk_len]), List.getElem_map,
        QuadEq.eval_substVar hxv, QuadEq.eval_substVar hxu,
        ← List.getD_eq_getElem _ _ hk_len]
      exact hinv.agree x hx hx_old k hk
    · intro k hk
      have hk_len : k < st.eqs.length := by have := hinv.len_eqs; omega
      set r := st.eqs.getD k ⟨0, 0, false, false, false, false⟩
      have hr_eq : (st.eqs.map fun r => (r.substVar q.u valU).substVar q.v valV).getD k
          ⟨0, 0, false, false, false, false⟩ = (r.substVar q.u valU).substVar q.v valV := by
        rw [List.getD_eq_getElem _ _ (by simp [hk_len]), List.getElem_map,
          ← List.getD_eq_getElem _ _ hk_len]
      rw [hr_eq]
      obtain ⟨hu1, hv1, ha1, hb1, hd1⟩ := QuadEq.substVar_clears (idx := q.u) (val := valU) (q := r)
      obtain ⟨hu2, hv2, ha2, hb2, hd2⟩ :=
        QuadEq.substVar_clears (idx := q.v) (val := valV) (q := r.substVar q.u valU)
      obtain ⟨hca, hcb, hcd⟩ := hinv.clean k hk
      have hget_unfix {w : ℕ} (hw : w < n) (hwu : w ≠ q.u) (hwv : w ≠ q.v)
          (hf : st.isFixed.getD w false = false) :
          ((st.isFixed.set q.u true).set q.v true).getD w false = false := by
        rw [List.getD_eq_getElem _ _ (by simp [hlen_f, hw]),
          List.getElem_set_ne hwv.symm, List.getElem_set_ne hwu.symm,
          ← List.getD_eq_getElem _ _ (by omega)]
        exact hf
      refine ⟨fun ha => ?_, fun hb => ?_, fun hd => ?_⟩
      · obtain ⟨hnev, hcase⟩ := ha2 ha
        rw [hu2, hu1]
        rw [hu1] at hnev
        rcases hcase with ha1' | hd1'
        · obtain ⟨hneu, hcase'⟩ := ha1 ha1'
          rcases hcase' with hra | hrd
          · obtain ⟨hltu, hfu⟩ := hca hra
            exact ⟨hltu, hget_unfix hltu hneu hnev hfu⟩
          · obtain ⟨hltu, -, -, hfu, -⟩ := hcd hrd
            exact ⟨hltu, hget_unfix hltu hneu hnev hfu⟩
        · obtain ⟨hneu, -, hrd⟩ := hd1 hd1'
          obtain ⟨hltu, -, -, hfu, -⟩ := hcd hrd
          exact ⟨hltu, hget_unfix hltu hneu hnev hfu⟩
      · obtain ⟨hnev, hcase⟩ := hb2 hb
        rw [hv2, hv1]
        rw [hv1] at hnev
        rcases hcase with hb1' | hd1'
        · obtain ⟨hneu, hcase'⟩ := hb1 hb1'
          rcases hcase' with hrb | hrd
          · obtain ⟨hltv, hfv⟩ := hcb hrb
            exact ⟨hltv, hget_unfix hltv hneu hnev hfv⟩
          · obtain ⟨-, hltv, -, -, hfv⟩ := hcd hrd
            exact ⟨hltv, hget_unfix hltv hneu hnev hfv⟩
        · obtain ⟨-, hneu, hrd⟩ := hd1 hd1'
          obtain ⟨-, hltv, -, -, hfv⟩ := hcd hrd
          exact ⟨hltv, hget_unfix hltv hneu hnev hfv⟩
      · obtain ⟨hneu2, hnev2, hd1'⟩ := hd2 hd
        obtain ⟨hneu1, hnev1, hrd⟩ := hd1 hd1'
        rw [hu2, hu1, hv2, hv1]
        rw [hu1] at hneu2
        rw [hv1] at hnev2
        obtain ⟨hltu, hltv, hneuv, hfu, hfv⟩ := hcd hrd
        exact ⟨hltu, hltv, hneuv, hget_unfix hltu hneu1 hneu2 hfu,
          hget_unfix hltv hnev1 hnev2 hfv⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨hinv, fun h => absurd h (by have := hinv.len_eqs; omega)⟩

private theorem lockStep_eq_self {st : LockState} (h : ¬ findQuadOut st < st.eqs.length) :
    lockStep st = st := by
  unfold lockStep
  dsimp only
  exact ite_eq_right h

/-- After `n` iterations of `lockStep`, no unfixed quadratic output remains. -/
private theorem lockLoop_no_quad {n m : ℕ} {orig : List QuadEq} {st₀ : LockState}
    (hinv₀ : LockInv n m orig st₀) :
    let st := lockStep^[n] st₀
    LockInv n m orig st ∧
      ∀ j < m, st.isTarget.getD j false = false →
        (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = false := by
  have hiter : ∀ k : ℕ, LockInv n m orig (lockStep^[k] st₀) ∧
      (findQuadOut (lockStep^[k] st₀) < m → 2 * k ≤ (lockStep^[k] st₀).isFixed.count true) := by
    intro k
    induction k with
    | zero => exact ⟨hinv₀, fun _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨hinv_k, hcnt_k⟩ := ih
      rw [Function.iterate_succ_apply']
      obtain ⟨hinv_s, hstep_cnt⟩ := lockInv_step hinv_k
      refine ⟨hinv_s, fun hlt_s => ?_⟩
      by_cases hlt_k : findQuadOut (lockStep^[k] st₀) < m
      · have h2 := hstep_cnt hlt_k
        have h1 := hcnt_k hlt_k
        omega
      · exfalso
        have hfix : lockStep (lockStep^[k] st₀) = lockStep^[k] st₀ :=
          lockStep_eq_self (by have := hinv_k.len_eqs; omega)
        rw [hfix] at hlt_s
        exact hlt_k hlt_s
  obtain ⟨hinv_n, hcnt_n⟩ := hiter n
  refine ⟨hinv_n, fun j hj htarget => ?_⟩
  by_contra hd_ne
  have hd : ((lockStep^[n] st₀).eqs.getD j ⟨0, 0, false, false, false, false⟩).d = true :=
    Bool.eq_true_of_not_eq_false hd_ne
  have hlt_n : findQuadOut (lockStep^[n] st₀) < m := by
    have hzip : findQuadOut (lockStep^[n] st₀) < ((lockStep^[n] st₀).eqs.zipIdx).length := by
      rw [findQuadOut, List.findIdx_lt_length]
      have hj_eqs : j < (lockStep^[n] st₀).eqs.length := by rw [hinv_n.len_eqs]; exact hj
      refine ⟨((lockStep^[n] st₀).eqs[j]'hj_eqs, j), ?_, ?_⟩
      · have hget : ((lockStep^[n] st₀).eqs.zipIdx)[j]'(by simpa using hj_eqs) =
            ((lockStep^[n] st₀).eqs[j]'hj_eqs, j) := by simp [List.getElem_zipIdx]
        rw [← hget]
        exact List.getElem_mem _
      · have htarget' : (lockStep^[n] st₀).isTarget.getD j true = false := by
          rw [List.getD_eq_getElem _ _ (by rw [hinv_n.len_isTarget]; exact hj)] at htarget ⊢
          exact htarget
        rw [List.getD_eq_getElem _ _ hj_eqs] at hd
        dsimp only
        rw [htarget', hd]
        rfl
    simpa [List.length_zipIdx, hinv_n.len_eqs] using hzip
  have h2n := hcnt_n hlt_n
  have hle_n : (lockStep^[n] st₀).isFixed.count true ≤ n :=
    (List.count_le_length ..).trans hinv_n.len_isFixed.le
  obtain ⟨hu_lt, -⟩ := (hinv_n.clean j hj).2.2 hd
  omega

/-! ### 4. Augmented `𝔽₂` Gaussian elimination (`growth = 0`) -/

/-- Dot product over `𝔽₂` of two Boolean lists. -/
@[expose] def xorDot : List Bool → List Bool → Bool
  | b :: bs, x :: xs => xor (b && x) (xorDot bs xs)
  | _, _ => false

private theorem bool_xor_cancel (a b c d e : Bool) :
    xor (xor a b && c) (xor d e) = xor (xor (a && c) d) (xor (b && c) e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem bool_xor_distrib_right (a b c d e : Bool) :
    xor (a && xor b c) (xor d e) = xor (xor (a && b) d) (xor (a && c) e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem bool_xor_pivot (x d1 d2 : Bool) :
    xor (xor (true && x) d1) (xor (true && x) d2) = xor d1 d2 := by
  cases x <;> cases d1 <;> cases d2 <;> decide

private theorem xorDot_xor_left {v w : List Bool} (h : v.length = w.length) (x : List Bool) :
    xorDot (v.zipWith Bool.xor w) x = xor (xorDot v x) (xorDot w x) := by
  induction v generalizing w x with
  | nil => cases w <;> simp_all [xorDot]
  | cons b bs ih =>
    cases w with
    | nil => simp at h
    | cons c cs =>
      cases x with
      | nil => simp [xorDot]
      | cons a xs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zipWith_cons_cons, xorDot, ih h]
        exact bool_xor_cancel b c a (xorDot bs xs) (xorDot cs xs)

private theorem xorDot_xor_right (v : List Bool) {x y : List Bool} (h : x.length = y.length) :
    xorDot v (x.zipWith Bool.xor y) = xor (xorDot v x) (xorDot v y) := by
  induction v generalizing x y with
  | nil => simp [xorDot]
  | cons b bs ih =>
    cases x with
    | nil =>
      cases y with
      | nil => simp [xorDot]
      | cons _ _ => simp at h
    | cons a xs =>
      cases y with
      | nil => simp at h
      | cons c ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zipWith_cons_cons, xorDot, ih h]
        exact bool_xor_distrib_right b a c (xorDot bs xs) (xorDot bs ys)

private theorem xorDot_cons (b : Bool) (bs : List Bool) (a : Bool) (xs : List Bool) :
    xorDot (b :: bs) (a :: xs) = xor (b && a) (xorDot bs xs) := rfl

private theorem xorDot_nil_left (x : List Bool) : xorDot [] x = false := rfl

private theorem xorDot_eq_of_all_false {v : List Bool} (hv : ∀ b ∈ v, b = false) (x : List Bool) :
    xorDot v x = false := by
  induction v generalizing x with
  | nil => rfl
  | cons b bs ih =>
    cases x with
    | nil => rfl
    | cons a xs =>
      rw [xorDot, hv b List.mem_cons_self, Bool.false_and, Bool.false_xor]
      exact ih (fun c hc => hv c (List.mem_cons_of_mem b hc)) xs

/-- One row of augmented `𝔽₂` Gaussian elimination: remaining coefficient columns `coeffs`,
row-combination vector `comb` of length `m_rem`, and pivot flag `used`. -/
@[ext] structure AugRow where
  /-- Remaining active columns of this row (length decreases by 1 each step). -/
  coeffs : List Bool
  /-- Combination of original rows producing `coeffs` (fixed length `m_rem`). -/
  comb : List Bool
  /-- `true` once this row has been chosen as a pivot. -/
  used : Bool
  deriving DecidableEq

/-- Binary encoding of `AugRow`. -/
enc_structure encAugRow : AugRow where
  coeffs : encBits, comb : encBits, used : encBool

/-- Clear column 0 of row `e` using pivot `p`, leaving already-used rows unchanged in `comb`. -/
@[expose] def augClear (p e : AugRow) : AugRow :=
  if e.used then ⟨e.coeffs.tail, e.comb, true⟩
  else if e.coeffs.headD false then
    ⟨e.coeffs.tail.zipWith Bool.xor p.coeffs.tail, e.comb.zipWith Bool.xor p.comb, false⟩
  else ⟨e.coeffs.tail, e.comb, false⟩

/-- One column step of augmented `𝔽₂` Gaussian elimination. -/
@[expose] def augStep (R : List AugRow) : List AugRow :=
  let pIdx := R.findIdx fun e => (!e.used) && e.coeffs.headD false
  if pIdx < R.length then
    let p := R.getD pIdx ⟨[], [], true⟩
    (R.zipIdx).map fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1
  else
    R.map fun e => ⟨e.coeffs.tail, e.comb, e.used⟩

private theorem length_augClear_le (p e : AugRow) :
    (augClear p e).coeffs.length ≤ e.coeffs.length ∧
      (augClear p e).comb.length ≤ e.comb.length := by
  unfold augClear
  split_ifs <;> simp only [List.length_zipWith, List.length_tail]
  · exact ⟨Nat.sub_le _ _, le_rfl⟩
  · exact ⟨(Nat.min_le_left _ _).trans (Nat.sub_le _ _), Nat.min_le_left _ _⟩
  · exact ⟨Nat.sub_le _ _, le_rfl⟩

private theorem length_encList_encAugRow_step_le (R : List AugRow) :
    (encList encAugRow (augStep R)).length ≤ (encList encAugRow R).length := by
  have hmap_le : ∀ (f : AugRow × ℕ → AugRow) (L : List (AugRow × ℕ)),
      (∀ q ∈ L, (f q).coeffs.length ≤ q.1.coeffs.length ∧ (f q).comb.length ≤ q.1.comb.length) →
      (encList encAugRow (L.map f)).length ≤ (encList encAugRow (L.map Prod.fst)).length := by
    intro f L hf
    induction L with
    | nil => exact le_rfl
    | cons q qs ih =>
      obtain ⟨h1, h2⟩ := hf q List.mem_cons_self
      have hih := ih fun z hz => hf z (List.mem_cons_of_mem q hz)
      enc_len [encAugRow_apply, List.map_cons, encList_cons, List.length_singleton] at *
  have hfst_zip : R.zipIdx.map Prod.fst = R :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  have hmap_plain : ∀ (f : AugRow → AugRow) (L : List AugRow),
      (∀ e ∈ L, (f e).coeffs.length ≤ e.coeffs.length ∧ (f e).comb.length ≤ e.comb.length) →
      (encList encAugRow (L.map f)).length ≤ (encList encAugRow L).length := by
    intro f L hf
    induction L with
    | nil => exact le_rfl
    | cons e es ih =>
      obtain ⟨h1, h2⟩ := hf e List.mem_cons_self
      have hih := ih fun z hz => hf z (List.mem_cons_of_mem e hz)
      enc_len [encAugRow_apply, List.map_cons, encList_cons, List.length_singleton] at *
  unfold augStep
  dsimp only
  split_ifs
  · have h := hmap_le
      (fun q => if q.2 == R.findIdx (fun e => (!e.used) && e.coeffs.headD false)
        then ⟨q.1.coeffs.tail, q.1.comb, true⟩
        else augClear (R.getD (R.findIdx fun e => (!e.used) && e.coeffs.headD false) ⟨[], [], true⟩)
          q.1)
      R.zipIdx
      (fun q _ => by
        split_ifs
        · exact ⟨by simp, le_rfl⟩
        · exact length_augClear_le _ _)
    rwa [hfst_zip] at h
  · exact hmap_plain (fun e => ⟨e.coeffs.tail, e.comb, e.used⟩) R fun e _ => ⟨by simp, le_rfl⟩

/-- Invariant for augmented `𝔽₂` Gaussian elimination after `col` steps on an `m × n` matrix `A`. -/
private structure AugInv (n m col : ℕ) (A : List (List Bool)) (R : List AugRow) : Prop where
  len_R : R.length = m
  len_coeffs : ∀ r ∈ R, r.coeffs.length = n - col
  len_comb : ∀ r ∈ R, r.comb.length = m
  used_le : R.countP (fun r => r.used) ≤ col
  diag : ∀ r < m, ∀ r' < m,
    (R.getD r ⟨[], [], true⟩).used = false →
    (R.getD r' ⟨[], [], true⟩).used = false →
    (R.getD r ⟨[], [], true⟩).comb.getD r' false = decide (r = r')
  sem : ∀ r < m, (R.getD r ⟨[], [], true⟩).used = false →
    ∀ x : List Bool, x.length = n →
      xorDot (R.getD r ⟨[], [], true⟩).comb (A.map fun row => xorDot row x) =
        xorDot (R.getD r ⟨[], [], true⟩).coeffs (x.drop col)

private theorem augInv_step {n m col : ℕ} {A : List (List Bool)} {R : List AugRow}
    (hcol : col < n) (hinv : AugInv n m col A R) :
    AugInv n m (col + 1) A (augStep R) := by
  have hsub : n - col - 1 = n - (col + 1) := by omega
  have hlenR : R.length = m := hinv.len_R
  unfold augStep
  set pIdx := R.findIdx fun e => (!e.used) && e.coeffs.headD false
  by_cases hp : pIdx < R.length
  · simp only [hp, ↓reduceIte]
    have hp_m : pIdx < m := hlenR ▸ hp
    set p := R.getD pIdx ⟨[], [], true⟩
    have hp_mem : p ∈ R := by
      dsimp only [p]; rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp
    have hp_sat : (!p.used) && p.coeffs.headD false = true := by
      have hsat : ((!R[pIdx].used) && R[pIdx].coeffs.headD false) = true :=
        List.findIdx_getElem (p := fun e : AugRow => (!e.used) && e.coeffs.headD false)
          (xs := R) (w := hp)
      have hp_eq : p = R[pIdx]'hp := List.getD_eq_getElem _ _ hp
      rw [hp_eq]
      exact hsat
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp_sat
    obtain ⟨hp_unused, hp_head⟩ := hp_sat
    have hp_len_c : p.coeffs.length = n - col := hinv.len_coeffs p hp_mem
    have hp_len_comb : p.comb.length = m := hinv.len_comb p hp_mem
    let stepFn : AugRow × ℕ → AugRow := fun q =>
      if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1
    have hget_step (r : ℕ) (hr : r < m) :
        ((R.zipIdx).map stepFn).getD r ⟨[], [], true⟩ =
          stepFn (R.getD r ⟨[], [], true⟩, r) := by
      have hr' : r < R.length := hlenR.symm ▸ hr
      rw [List.getD_eq_getElem _ _ (by simp [hr']), List.getElem_map,
        List.getElem_zipIdx, Nat.zero_add, List.getD_eq_getElem _ _ hr']
    have hused_count : ((R.zipIdx).map stepFn).countP (fun r => r.used) =
        R.countP (fun r => r.used) + 1 := by
      have haux : ∀ (L : List AugRow) (off : ℕ),
          (∀ j (hj : j < L.length), j + off = pIdx → (L[j]'hj).used = false) →
          ((L.zipIdx off).map stepFn).countP (fun r => r.used) =
            L.countP (fun r => r.used) + (if off ≤ pIdx ∧ pIdx < off + L.length then 1 else 0) := by
        intro L
        induction L with
        | nil => intro off _; simp
        | cons e es ih =>
          intro off hzero
          rw [List.zipIdx_cons, List.map_cons, List.countP_cons, List.countP_cons]
          have hih := ih (off + 1) fun j hj hEq => by
            have := hzero (j + 1) (by simp; omega) (by omega)
            simpa using this
          rw [hih]
          dsimp only [stepFn]
          by_cases hoff : off = pIdx
          · subst hoff
            have he_u : e.used = false := hzero 0 (by simp) (by simp)
            have hnot1 : ¬ (pIdx + 1 ≤ pIdx ∧ pIdx < pIdx + 1 + es.length) := by omega
            have hyes : pIdx ≤ pIdx ∧ pIdx < pIdx + (es.length + 1) := by omega
            simp only [beq_self_eq_true, ↓reduceIte, he_u, List.length_cons,
              Bool.false_eq_true, ite_eq_right hnot1, ite_eq_left hyes]
          · have hneq : (off == pIdx) = false := beq_false_of_ne hoff
            have hu_clear : (augClear p e).used = e.used := by
              unfold augClear; split_ifs <;> simp_all
            have hiff : (off + 1 ≤ pIdx ∧ pIdx < off + 1 + es.length) ↔
                (off ≤ pIdx ∧ pIdx < off + (es.length + 1)) := by omega
            simp only [hneq, Bool.false_eq_true, ↓reduceIte, hu_clear, List.length_cons, hiff]
            omega
      have hres := haux R 0 fun j hj hEq => by
        simp only [Nat.add_zero] at hEq
        subst hEq
        dsimp only [p] at hp_unused
        rwa [List.getD_eq_getElem _ _ hj] at hp_unused
      simpa [hp] using hres
    refine
      { len_R := by simp [hlenR]
        len_coeffs := ?_
        len_comb := ?_
        used_le := by rw [hused_count]; have := hinv.used_le; omega
        diag := ?_
        sem := ?_ }
    · intro row hrow
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrow
      have hq1 : q.1 ∈ R := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hq
        rw [List.getElem_zipIdx] at hget
        have hk' : k < R.length := by simpa using hk
        have hq1_eq : q.1 = R[k]'hk' := by simpa using congrArg Prod.fst hget.symm
        rw [hq1_eq]
        exact List.getElem_mem hk'
      have hqc := hinv.len_coeffs q.1 hq1
      change (stepFn q).coeffs.length = n - (col + 1)
      dsimp only [stepFn]
      split_ifs
      · simp [hqc, hsub]
      · unfold augClear
        split_ifs <;> simp [hqc, hp_len_c, hsub]
    · intro row hrow
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrow
      have hq1 : q.1 ∈ R := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hq
        rw [List.getElem_zipIdx] at hget
        have hk' : k < R.length := by simpa using hk
        have hq1_eq : q.1 = R[k]'hk' := by simpa using congrArg Prod.fst hget.symm
        rw [hq1_eq]
        exact List.getElem_mem hk'
      have hqcomb := hinv.len_comb q.1 hq1
      change (stepFn q).comb.length = m
      dsimp only [stepFn]
      split_ifs
      · exact hqcomb
      · unfold augClear
        split_ifs <;> simp [hqcomb, hp_len_comb]
    · intro r hr r' hr' hr_u hr'_u
      rw [hget_step r hr] at hr_u ⊢
      rw [hget_step r' hr'] at hr'_u
      set er := R.getD r ⟨[], [], true⟩
      set er' := R.getD r' ⟨[], [], true⟩
      have hr_ne_p : r ≠ pIdx := fun h => by subst h; simp [stepFn] at hr_u
      have hr'_ne_p : r' ≠ pIdx := fun h => by subst h; simp [stepFn] at hr'_u
      have hr_old_u : er.used = false := by
        simp only [stepFn, beq_false_of_ne hr_ne_p, Bool.false_eq_true, ↓reduceIte,
          augClear] at hr_u
        split_ifs at hr_u <;> simp_all
      have hr'_old_u : er'.used = false := by
        simp only [stepFn, beq_false_of_ne hr'_ne_p, Bool.false_eq_true, ↓reduceIte,
          augClear] at hr'_u
        split_ifs at hr'_u <;> simp_all
      simp only [stepFn, beq_false_of_ne hr_ne_p, Bool.false_eq_true, ↓reduceIte, augClear,
        hr_old_u]
      split_ifs
      · have her_comb : er.comb.length = m := by
          apply hinv.len_comb
          dsimp only [er]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        rw [List.getD_eq_getElem _ _ (by simp [her_comb, hp_len_comb, hr']), List.getElem_zipWith,
          ← List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem _ _ (by omega)]
        rw [hinv.diag r hr r' hr' hr_old_u hr'_old_u,
          hinv.diag pIdx hp_m r' hr' hp_unused hr'_old_u]
        have hp_ne_r' : decide (pIdx = r') = false := decide_eq_false hr'_ne_p.symm
        rw [hp_ne_r', Bool.xor_false]
      · exact hinv.diag r hr r' hr' hr_old_u hr'_old_u
    · intro r hr hr_u x hx
      rw [hget_step r hr] at hr_u ⊢
      set er := R.getD r ⟨[], [], true⟩
      have hr_ne_p : r ≠ pIdx := fun h => by subst h; simp [stepFn] at hr_u
      have hr_old_u : er.used = false := by
        simp only [stepFn, beq_false_of_ne hr_ne_p, Bool.false_eq_true, ↓reduceIte,
          augClear] at hr_u
        split_ifs at hr_u <;> simp_all
      have hr_R : r < R.length := by omega
      have her_mem : er ∈ R := by
        dsimp only [er]; rw [List.getD_eq_getElem _ _ hr_R]; exact List.getElem_mem hr_R
      have her_c : er.coeffs.length = n - col := hinv.len_coeffs er her_mem
      have her_comb : er.comb.length = m := hinv.len_comb er her_mem
      have hx_drop : x.drop col = x[col] :: x.drop (col + 1) := List.drop_eq_getElem_cons (by omega)
      have hp_cons : p.coeffs = true :: p.coeffs.tail := by
        cases hpc : p.coeffs with
        | nil => rw [hpc] at hp_len_c; simp at hp_len_c; omega
        | cons b bs =>
          rw [hpc] at hp_head
          simp only [List.headD_cons] at hp_head
          subst hp_head
          rfl
      have hsem_r := hinv.sem r hr hr_old_u x hx
      have hsem_p := hinv.sem pIdx hp_m hp_unused x hx
      simp only [stepFn, beq_false_of_ne hr_ne_p, Bool.false_eq_true, ↓reduceIte, augClear,
        hr_old_u]
      split_ifs with hhead
      · have her_cons : er.coeffs = true :: er.coeffs.tail := by
          cases hrc : er.coeffs with
          | nil => rw [hrc] at her_c; simp at her_c; omega
          | cons b bs =>
            rw [hrc] at hhead
            simp only [List.headD_cons] at hhead
            subst hhead
            rfl
        rw [xorDot_xor_left (by omega : er.comb.length = p.comb.length),
          hsem_r, hsem_p, hx_drop, her_cons, hp_cons, xorDot_cons, xorDot_cons,
          xorDot_xor_left (by simp [her_c, hp_len_c])]
        exact bool_xor_pivot x[col] _ _
      · have hhead_f : er.coeffs.headD false = false := Bool.eq_false_of_not_eq_true hhead
        have her_cons : er.coeffs = false :: er.coeffs.tail := by
          cases hrc : er.coeffs with
          | nil => rw [hrc] at her_c; simp at her_c; omega
          | cons b bs =>
            rw [hrc] at hhead_f
            simp only [List.headD_cons] at hhead_f
            subst hhead_f
            rfl
        rw [hsem_r, hx_drop, her_cons, xorDot_cons, Bool.false_and, Bool.false_xor]
        rfl
  · simp only [hp, ↓reduceIte]
    have hall_zero : ∀ r < m, (R.getD r ⟨[], [], true⟩).used = false →
        (R.getD r ⟨[], [], true⟩).coeffs.headD false = false := by
      intro r hr hr_u
      have hr' : r < R.length := hlenR.symm ▸ hr
      have hnot : ∀ e ∈ R, ((!e.used) && e.coeffs.headD false) = false := by
        intro e he
        by_contra hne
        have hlt : pIdx < R.length :=
          List.findIdx_lt_length.mpr ⟨e, he, Bool.eq_true_of_not_eq_false hne⟩
        exact hp hlt
      have hmem : R.getD r ⟨[], [], true⟩ ∈ R := by
        rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem hr'
      have h := hnot _ hmem
      rw [hr_u] at h
      simpa only [Bool.not_false, Bool.true_and] using h
    refine
      { len_R := by simp [hlenR]
        len_coeffs := fun row hrow => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
          simp [hinv.len_coeffs e he, hsub]
        len_comb := fun row hrow => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hrow
          exact hinv.len_comb e he
        used_le := by
          have : (R.map fun e => (⟨e.coeffs.tail, e.comb, e.used⟩ : AugRow)).countP
              (fun r => r.used) = R.countP (fun r => r.used) := by
            rw [List.countP_map]; rfl
          rw [this]; exact hinv.used_le.trans (Nat.le_succ _)
        diag := fun r hr r' hr' hr_u hr'_u => by
          have hr1 : r < R.length := hlenR.symm ▸ hr
          have hr1' : r' < R.length := hlenR.symm ▸ hr'
          have hgetM (k : ℕ) (hk : k < R.length) :
              (R.map fun e => (⟨e.coeffs.tail, e.comb, e.used⟩ : AugRow)).getD k ⟨[], [], true⟩ =
                ⟨(R[k]'hk).coeffs.tail, (R[k]'hk).comb, (R[k]'hk).used⟩ := by
            rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map]
          rw [hgetM r hr1] at hr_u ⊢
          rw [hgetM r' hr1'] at hr'_u
          have := hinv.diag r hr r' hr'
          rw [List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr1'] at this
          exact this hr_u hr'_u
        sem := fun r hr hr_u x hx => by
          have hr1 : r < R.length := hlenR.symm ▸ hr
          rw [List.getD_eq_getElem _ _ (by simp [hr1]), List.getElem_map] at hr_u ⊢
          set er := R.getD r ⟨[], [], true⟩
          have her_eq : R[r]'hr1 = er := (List.getD_eq_getElem _ _ hr1).symm
          rw [her_eq] at hr_u ⊢
          have her_mem : er ∈ R := by
            dsimp only [er]; rw [List.getD_eq_getElem _ _ hr1]; exact List.getElem_mem hr1
          have her_c : er.coeffs.length = n - col := hinv.len_coeffs er her_mem
          have hhead_f := hall_zero r hr hr_u
          have her_cons : er.coeffs = false :: er.coeffs.tail := by
            cases hrc : er.coeffs with
            | nil => rw [hrc] at her_c; simp at her_c; omega
            | cons b bs =>
              rw [hrc] at hhead_f
              simp only [List.headD_cons] at hhead_f
              subst hhead_f
              rfl
          have hx_drop : x.drop col = x[col] :: x.drop (col + 1) :=
            List.drop_eq_getElem_cons (by omega)
          have hsem := hinv.sem r hr hr_u x hx
          rw [hsem, hx_drop, her_cons, xorDot_cons, Bool.false_and, Bool.false_xor]
          rfl }

/-- Initial augmented matrix for an `m × n` `𝔽₂` matrix `A`. -/
@[expose] def initAugRows (m : ℕ) (A : List (List Bool)) : List AugRow :=
  (A.zipIdx).map fun q =>
    ⟨q.1, (List.range m).map fun k => decide (k = q.2), false⟩

private theorem augInv_init {n m : ℕ} {A : List (List Bool)}
    (hA_len : A.length = m) (hA_width : ∀ r ∈ A, r.length = n) :
    AugInv n m 0 A (initAugRows m A) := by
  refine
    { len_R := by simp [initAugRows, hA_len]
      len_coeffs := fun row hrow => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hrow
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hq
        rw [List.getElem_zipIdx] at hget
        have hk' : k < A.length := by simpa using hk
        have hq1 : q.1 = A[k]'hk' := by simpa using congrArg Prod.fst hget.symm
        rw [hq1, Nat.sub_zero]
        exact hA_width _ (List.getElem_mem hk')
      len_comb := fun row hrow => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hrow
        simp
      used_le := by
        have : (initAugRows m A).countP (fun r => r.used) = 0 := by
          simp [initAugRows, List.countP_map]
        omega
      diag := fun r hr r' hr' _ _ => by
        have hr1 : r < A.length := hA_len.symm ▸ hr
        have hcomb_eq : ((initAugRows m A).getD r ⟨[], [], true⟩).comb =
            (List.range m).map fun k => decide (k = r) := by
          unfold initAugRows
          rw [List.getD_eq_getElem _ _ (by simp [hr1]), List.getElem_map, List.getElem_zipIdx]
          simp only [Nat.zero_add]
        rw [hcomb_eq, List.getD_eq_getElem _ _ (by simp [hr']), List.getElem_map,
          List.getElem_range]
        exact decide_eq_decide.mpr eq_comm
      sem := fun r hr _ x _ => by
        have hr1 : r < A.length := hA_len.symm ▸ hr
        unfold initAugRows
        rw [List.getD_eq_getElem _ _ (by simp [hr1]), List.getElem_map, List.getElem_zipIdx]
        dsimp only
        rw [Nat.zero_add, List.drop_zero]
        have hbasis : ∀ (L : List Bool) (k off : ℕ),
            xorDot ((List.range L.length).map fun i => decide (i + off = k)) L =
              if off ≤ k ∧ k < off + L.length then L.getD (k - off) false else false := by
          intro L
          induction L with
          | nil => intro k off; simp [xorDot]
          | cons b bs ih =>
            intro k off
            rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Function.comp_def, Nat.zero_add, xorDot]
            have hshift : (List.range bs.length).map (fun x => decide (x + 1 + off = k)) =
                (List.range bs.length).map (fun x => decide (x + (off + 1) = k)) := by
              refine List.map_congr_left fun x _ => ?_
              exact decide_eq_decide.mpr (by omega)
            rw [hshift, ih k (off + 1)]
            by_cases hko : off = k
            · subst hko
              simp
            · have hdec : decide (off = k) = false := decide_eq_false hko
              rw [hdec, Bool.false_and, Bool.false_xor]
              by_cases hrange : off + 1 ≤ k ∧ k < off + 1 + bs.length
              · have hrange' : off ≤ k ∧ k < off + (bs.length + 1) := by omega
                have hsub : k - off = (k - (off + 1)) + 1 := by omega
                simp only [ite_eq_left hrange, ite_eq_left hrange', hsub, List.getD_cons_succ]
              · have hrange' : ¬ (off ≤ k ∧ k < off + (bs.length + 1)) := by omega
                rw [ite_eq_right hrange, ite_eq_right hrange']
        have hlen_map : (A.map fun row => xorDot row x).length = m := by simp [hA_len]
        have hzero : ((List.range m).map fun k => decide (k = r)) =
            (List.range (A.map fun row => xorDot row x).length).map
              fun k => decide (k + 0 = r) := by
          rw [hlen_map]
          refine List.map_congr_left fun k _ => by simp
        rw [hzero, hbasis]
        have hcond : 0 ≤ r ∧ r < 0 + (A.map fun row => xorDot row x).length := by omega
        rw [ite_eq_left hcond, Nat.sub_zero, List.getD_eq_getElem _ _ (by simp [hr1]),
          List.getElem_map] }

/-- Extract a nonzero linear dependence `λ : List Bool` from an `m × n` `𝔽₂` matrix with `n < m`. -/
@[expose] def findLinDep (n m : ℕ) (A : List (List Bool)) : List Bool :=
  let finalR := augStep^[n] (initAugRows m A)
  let r0 := finalR.findIdx fun row => !row.used
  (finalR.getD r0 ⟨[], [], true⟩).comb

private theorem findLinDep_spec {n m : ℕ} {A : List (List Bool)}
    (hnm : n < m) (hA_len : A.length = m) (hA_width : ∀ r ∈ A, r.length = n) :
    let lam := findLinDep n m A
    lam.length = m ∧
    (∃ r < m, lam.getD r false = true) ∧
    ∀ x : List Bool, x.length = n → xorDot lam (A.map fun row => xorDot row x) = false := by
  have hiter : ∀ k ≤ n, AugInv n m k A (augStep^[k] (initAugRows m A)) := by
    intro k hk
    induction k with
    | zero => exact augInv_init hA_len hA_width
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact augInv_step (by omega) (ih (by omega))
  have hinv := hiter n le_rfl
  set finalR := augStep^[n] (initAugRows m A)
  have hex_unused : ∃ row ∈ finalR, !row.used = true := by
    by_contra hall
    push Not at hall
    have hall_used : ∀ row ∈ finalR, row.used = true := fun row hrow => by
      have := hall row hrow
      cases hu : row.used <;> simp_all
    have hcnt : finalR.countP (fun row => row.used) = finalR.length :=
      List.countP_eq_length.mpr hall_used
    have := hinv.used_le
    have := hinv.len_R
    omega
  set r0 := finalR.findIdx fun row => !row.used
  have hr0_lt : r0 < finalR.length := List.findIdx_lt_length.mpr hex_unused
  have hr0_m : r0 < m := hinv.len_R ▸ hr0_lt
  have hr0_unused : (finalR.getD r0 ⟨[], [], true⟩).used = false := by
    have hsat : (!finalR[r0].used) = true :=
      List.findIdx_getElem (p := fun row : AugRow => !row.used) (xs := finalR) (w := hr0_lt)
    rw [List.getD_eq_getElem _ _ hr0_lt]
    simpa using hsat
  have hr0_mem : finalR.getD r0 ⟨[], [], true⟩ ∈ finalR := by
    rw [List.getD_eq_getElem _ _ hr0_lt]; exact List.getElem_mem hr0_lt
  change (finalR.getD r0 ⟨[], [], true⟩).comb.length = m ∧
    (∃ r < m, (finalR.getD r0 ⟨[], [], true⟩).comb.getD r false = true) ∧
    ∀ x : List Bool, x.length = n →
      xorDot (finalR.getD r0 ⟨[], [], true⟩).comb (A.map fun row => xorDot row x) = false
  refine ⟨hinv.len_comb _ hr0_mem, ⟨r0, hr0_m, ?_⟩, fun x hx => ?_⟩
  · simpa using hinv.diag r0 hr0_m r0 hr0_m hr0_unused hr0_unused
  · rw [hinv.sem r0 hr0_m hr0_unused x hx]
    have hlen0 : (finalR.getD r0 ⟨[], [], true⟩).coeffs.length = 0 := by
      have := hinv.len_coeffs _ hr0_mem; omega
    rw [List.eq_nil_of_length_eq_zero hlen0, xorDot_nil_left]

/-! ### 5. Full GLW22 deterministic solver (`solveTwoLocal`) -/

/-- Build the `m_rem × n_rem` linear matrix `A` for the unfixed outputs `J` and unfixed variables
`I` from the post-locking affine equations `eqs`. -/
@[expose] def buildAffineMatrix (eqs : List QuadEq) (I J : List ℕ) : List (List Bool) :=
  J.map fun j =>
    let q := eqs.getD j ⟨0, 0, false, false, false, false⟩
    I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v))

/-- **Deterministic polynomial-time `NC⁰₂-Avoid` solver** [GuruswamiLyuWang2022]:
extracts 2-variable `𝔽₂` ANFs from backward cones, runs `numInputs` quadratic-locking steps, finds
a nonzero linear dependence over the remaining affine equations via augmented `𝔽₂` Gaussian
elimination, and constructs an output string outside the circuit's range. -/
@[expose] def solveTwoLocal (inst : AvoidInstance) : List Bool :=
  let n := inst.numInputs
  let m := inst.numOutputs
  let cones := coneInputs n inst.code.1
  let eqs0 := (List.range m).map fun j =>
    let o := inst.code.2.getD j 0
    extractQuadEq n inst.code.1 (cones.getD o []) o
  let st0 : LockState :=
    ⟨List.replicate n false, List.replicate n false,
      List.replicate m false, List.replicate m false, eqs0⟩
  let st := lockStep^[n] st0
  let unfixedVars := (List.range n).filter fun i => !st.isFixed.getD i true
  let unfixedOuts := (List.range m).filter fun j => !st.isTarget.getD j true
  let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
  let cVec := unfixedOuts.map fun j =>
    (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
  let lam := findLinDep unfixedVars.length unfixedOuts.length A
  let parityC := xorDot lam cVec
  let rStar := lam.findIdx id
  let jStar := unfixedOuts.getD rStar m
  (List.range m).map fun j =>
    if st.isTarget.getD j false then st.targetVal.getD j false
    else if j == jStar then !parityC
    else false

private theorem count_false_eq_length_filter {l : List Bool} :
    ((List.range l.length).filter fun i => !l.getD i true).length + l.count true = l.length := by
  have h1 : ∀ (k : ℕ) (L : List Bool), k = L.length →
      ((List.range k).filter fun i => !L.getD i true).length + L.count true = k := by
    intro k L hk
    subst hk
    induction L with
    | nil => simp
    | cons b bs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.count_cons]
      have hfilt : (((List.range bs.length).map Nat.succ).filter fun i =>
            !(b :: bs).getD i true) =
          ((List.range bs.length).filter fun i => !bs.getD i true).map Nat.succ := by
        rw [List.filter_map]
        rfl
      rw [hfilt]
      cases b
      · have hft : ((false == true) = true) = False := by decide
        simp only [List.getD_cons_zero, Bool.not_false, ↓reduceIte, List.length_cons,
          List.length_map, hft]
        omega
      · simp only [List.getD_cons_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.length_map, beq_self_eq_true]
        omega
  exact h1 l.length l rfl

private theorem affine_row_dot_eq {q : QuadEq} (hd : q.d = false) {I : List ℕ} (hnd : I.Nodup)
    (hu : q.a = true → q.u ∈ I) (hv : q.b = true → q.v ∈ I) (x : List Bool) :
    xor q.c (xorDot (I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v)))
      (I.map fun i => x.getD i false)) = q.eval x := by
  have hsingle : ∀ (c : Bool) (w : ℕ) (L : List ℕ), L.Nodup → (c = true → w ∈ L) →
      xorDot (L.map fun i => c && decide (i = w)) (L.map fun i => x.getD i false) =
        (c && x.getD w false) := by
    intro c w L
    induction L with
    | nil =>
      intro _ hc
      cases c
      · rfl
      · exfalso; exact List.not_mem_nil (hc rfl)
    | cons i is ih =>
      intro hnd hc
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, xorDot]
      by_cases hiw : i = w
      · subst hiw
        have hzero : ∀ b ∈ (is.map fun j => c && decide (j = i)), b = false := by
          intro b hb
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
          have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
          simp [hji]
        rw [xorDot_eq_of_all_false hzero, Bool.xor_false]
        simp
      · have hdec : decide (i = w) = false := decide_eq_false hiw
        rw [hdec, Bool.and_false, Bool.false_and, Bool.false_xor]
        exact ih hnd.2 fun hc' => by
          rcases List.mem_cons.mp (hc hc') with rfl | hmem
          · exact absurd rfl hiw
          · exact hmem
  have hsplit : (I.map fun i => xor (q.a && decide (i = q.u)) (q.b && decide (i = q.v))) =
      (I.map fun i => q.a && decide (i = q.u)).zipWith Bool.xor
        (I.map fun i => q.b && decide (i = q.v)) := by
    induction I with
    | nil => rfl
    | cons i is ih => simp
  rw [hsplit, xorDot_xor_left (by simp), hsingle q.a q.u I hnd hu, hsingle q.b q.v I hnd hv]
  unfold QuadEq.eval
  dsimp only
  rw [hd, Bool.false_and, Bool.false_and, Bool.xor_false]
  generalize (q.a && x.getD q.u false) = p1
  generalize (q.b && x.getD q.v false) = p2
  cases q.c <;> cases p1 <;> cases p2 <;> decide

/-- **Correctness of `solveTwoLocal`**: for every valid 2-local expanding `AvoidInstance`,
`solveTwoLocal inst` has length `inst.numOutputs` and lies outside the circuit's range. -/
theorem solveTwoLocal_isAvoidSolution (inst : AvoidInstance) (hval : inst.IsValid)
    (h2 : inst.IsTwoLocal) : inst.IsAvoidSolution (solveTwoLocal inst) := by
  have hof := Circuit.isSome_ofCode_iff.mp hval.2
  obtain ⟨hcode, hout_len, hout_lt⟩ := hof
  set n := inst.numInputs
  set m := inst.numOutputs
  have hnm : n < m := hval.1
  set cones := coneInputs n inst.code.1
  set eqs0 := (List.range m).map fun j =>
    let o := inst.code.2.getD j 0
    extractQuadEq n inst.code.1 (cones.getD o []) o
  have heqs0_len : eqs0.length = m := by simp [eqs0]
  have heqs0_spec (j : ℕ) (hj : j < m) :
      let o := inst.code.2.getD j 0
      let q := eqs0.getD j ⟨0, 0, false, false, false, false⟩
      (∀ x : List Bool, x.length = n → q.eval x = evalOutput x inst.code.1 o) ∧
      (q.a = true → q.u < n) ∧ (q.b = true → q.v < n) ∧
      (q.d = true → q.u < n ∧ q.v < n ∧ q.u ≠ q.v) := by
    have hj_out : j < inst.code.2.length := by omega
    have ho_mem : inst.code.2.getD j 0 ∈ inst.code.2 := by
      rw [List.getD_eq_getElem _ _ hj_out]; exact List.getElem_mem hj_out
    have ho_lt : inst.code.2.getD j 0 < n + inst.code.1.length := hout_lt _ ho_mem
    have hcone_le := h2 _ ho_mem
    have hget : eqs0.getD j ⟨0, 0, false, false, false, false⟩ =
        extractQuadEq n inst.code.1 (cones.getD (inst.code.2.getD j 0) [])
          (inst.code.2.getD j 0) := by
      simp only [eqs0]
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    rw [hget]
    exact extractQuadEq_spec hcode ho_lt hcone_le
  set st0 : LockState :=
    ⟨List.replicate n false, List.replicate n false,
      List.replicate m false, List.replicate m false, eqs0⟩
  have hinv0 : LockInv n m eqs0 st0 := by
    refine
      { len_isFixed := List.length_replicate
        len_fixedVal := List.length_replicate
        len_isTarget := List.length_replicate
        len_targetVal := List.length_replicate
        len_eqs := heqs0_len
        sound := fun _ _ _ i hi hf => by
          dsimp only [st0] at hf
          rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate] at hf
          cases hf
        agree := fun _ _ _ _ _ => rfl
        clean := fun j hj => by
          obtain ⟨-, ha, hb, hd⟩ := heqs0_spec j hj
          have hrep (k : ℕ) (hk : k < n) : (List.replicate n false).getD k false = false := by
            rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
          refine ⟨fun h => ⟨ha h, hrep _ (ha h)⟩, fun h => ⟨hb h, hrep _ (hb h)⟩, fun h => ?_⟩
          obtain ⟨hu, hv, huv⟩ := hd h
          exact ⟨hu, hv, huv, hrep _ hu, hrep _ hv⟩
        gap := by simp [st0, List.count_replicate, hnm] }
  obtain ⟨hinv, hno_quad⟩ := lockLoop_no_quad hinv0
  set st := lockStep^[n] st0
  set unfixedVars := (List.range n).filter fun i => !st.isFixed.getD i true
  set unfixedOuts := (List.range m).filter fun j => !st.isTarget.getD j true
  set A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
  set cVec := unfixedOuts.map fun j => (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
  set lam := findLinDep unfixedVars.length unfixedOuts.length A
  set parityC := xorDot lam cVec
  set rStar := lam.findIdx id
  set jStar := unfixedOuts.getD rStar m
  have hlen_y : (solveTwoLocal inst).length = m := by
    unfold solveTwoLocal
    dsimp only
    rw [List.length_map, List.length_range]
  refine ⟨hlen_y, fun x hx => ?_⟩
  have hx_len : (List.ofFn x).length = n := List.length_ofFn
  have hout_val (j : ℕ) (hj : j < m) :
      evalOutput (List.ofFn x) inst.code.1 (inst.code.2.getD j 0) =
        (solveTwoLocal inst).getD j false := by
    have hj_out : j < inst.code.2.length := by omega
    rw [← hx]
    set vals := evalCode Boolean.interpretation false (List.ofFn x) inst.code.1
    change vals.getD (inst.code.2.getD j 0) false =
      (inst.code.2.map fun o => vals.getD o false).getD j false
    rw [List.getD_eq_getElem (inst.code.2.map fun o => vals.getD o false) false
        (by rw [List.length_map]; exact hj_out),
      List.getElem_map, List.getD_eq_getElem inst.code.2 0 hj_out]
  have hmatch_target : ∀ j < m, st.isTarget.getD j false = true →
      (eqs0.getD j ⟨0, 0, false, false, false, false⟩).eval (List.ofFn x) =
        st.targetVal.getD j false := by
    intro j hj ht
    rw [(heqs0_spec j hj).1 (List.ofFn x) hx_len, hout_val j hj]
    change (List.map (fun j => if st.isTarget.getD j false then st.targetVal.getD j false
      else if j == jStar then !parityC else false) (List.range m)).getD j false = _
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hj),
      List.getElem_map, List.getElem_range]
    rw [ht]
    rfl
  have hx_fixed := hinv.sound (List.ofFn x) hx_len hmatch_target
  have hcnt_v : unfixedVars.length + st.isFixed.count true = n := by
    simpa [unfixedVars, hinv.len_isFixed] using count_false_eq_length_filter (l := st.isFixed)
  have hcnt_o : unfixedOuts.length + st.isTarget.count true = m := by
    simpa [unfixedOuts, hinv.len_isTarget] using count_false_eq_length_filter (l := st.isTarget)
  have hrem_lt : unfixedVars.length < unfixedOuts.length := by
    have := hinv.gap; omega
  have hA_len : A.length = unfixedOuts.length := by simp [A, buildAffineMatrix]
  have hA_width : ∀ r ∈ A, r.length = unfixedVars.length := by
    intro r hr
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hr
    simp
  obtain ⟨hlam_len, ⟨r0, hr0_lt, hr0_true⟩, hlam_null⟩ :=
    findLinDep_spec hrem_lt hA_len hA_width
  have hlam_len' : lam.length = unfixedOuts.length := hlam_len
  have hrStar_lt : rStar < unfixedOuts.length := by
    rw [← hlam_len']
    exact List.findIdx_lt_length.mpr ⟨true, by
      rw [← hr0_true, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _, rfl⟩
  have hlam_rStar : lam.getD rStar false = true := by
    have hsat : id lam[rStar] = true :=
      List.findIdx_getElem (p := id) (xs := lam) (w := by omega)
    rwa [List.getD_eq_getElem _ _ (by omega)]
  have hjStar_eq : jStar = unfixedOuts[rStar]'hrStar_lt :=
    List.getD_eq_getElem _ _ hrStar_lt
  have hnd_vars : unfixedVars.Nodup := (List.nodup_range).filter _
  have hnd_outs : unfixedOuts.Nodup := (List.nodup_range).filter _
  set xRem := unfixedVars.map fun i => (List.ofFn x).getD i false
  set yRem := unfixedOuts.map fun j => (solveTwoLocal inst).getD j false
  have hyRem_eq : yRem =
      cVec.zipWith Bool.xor (A.map fun row => xorDot row xRem) := by
    refine List.ext_getElem (by simp [yRem, cVec, A, buildAffineMatrix]) fun r hr1 hr2 => ?_
    have hr_u : r < unfixedOuts.length := by simpa [yRem] using hr1
    set j := unfixedOuts[r]'hr_u
    have hj_mem : j ∈ unfixedOuts := List.getElem_mem hr_u
    obtain ⟨hj_m, hj_unfixed⟩ := List.mem_filter.mp hj_mem
    rw [List.mem_range] at hj_m
    simp only [Bool.not_eq_true'] at hj_unfixed
    have hj_unfixed' : st.isTarget.getD j false = false := by
      rw [List.getD_eq_getElem _ _ (by rw [hinv.len_isTarget]; exact hj_m)] at hj_unfixed ⊢
      exact hj_unfixed
    have hqd : (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).d = false :=
      hno_quad j hj_m hj_unfixed'
    obtain ⟨hca, hcb, -⟩ := hinv.clean j hj_m
    have hmem_var (w : ℕ) (hw : w < n) (hf : st.isFixed.getD w false = false) :
        w ∈ unfixedVars := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hw, ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [hinv.len_isFixed]; exact hw)] at hf ⊢
      simp [hf]
    have haff := affine_row_dot_eq hqd hnd_vars
      (fun ha => hmem_var _ (hca ha).1 (hca ha).2)
      (fun hb => hmem_var _ (hcb hb).1 (hcb hb).2) (List.ofFn x)
    simp only [yRem, cVec, A, buildAffineMatrix, List.getElem_map, List.getElem_zipWith]
    change (solveTwoLocal inst).getD j false =
      xor (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
        (xorDot (unfixedVars.map fun i =>
          xor ((st.eqs.getD j ⟨0, 0, false, false, false, false⟩).a &&
            decide (i = (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).u))
            ((st.eqs.getD j ⟨0, 0, false, false, false, false⟩).b &&
              decide (i = (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).v))) xRem)
    rw [haff, hinv.agree (List.ofFn x) hx_len hx_fixed j hj_m,
      (heqs0_spec j hj_m).1 (List.ofFn x) hx_len, hout_val j hj_m]
  have hrhs : xorDot lam yRem = parityC := by
    rw [hyRem_eq, xorDot_xor_right lam (by simp [cVec, A, buildAffineMatrix]),
      hlam_null xRem (by simp [xRem]), Bool.xor_false]
  have hyRem_get (r : ℕ) (hr : r < unfixedOuts.length) :
      yRem.getD r false = if r = rStar then !parityC else false := by
    set j := unfixedOuts[r]'hr
    have hj_mem : j ∈ unfixedOuts := List.getElem_mem hr
    obtain ⟨hj_m, hj_unfixed⟩ := List.mem_filter.mp hj_mem
    rw [List.mem_range] at hj_m
    simp only [Bool.not_eq_true'] at hj_unfixed
    have hj_unfixed' : st.isTarget.getD j false = false := by
      rw [List.getD_eq_getElem _ _ (by rw [hinv.len_isTarget]; exact hj_m)] at hj_unfixed ⊢
      exact hj_unfixed
    have hyj : yRem.getD r false = (solveTwoLocal inst).getD j false := by
      dsimp only [yRem]
      rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map]
    rw [hyj]
    change (List.map (fun k => if st.isTarget.getD k false then st.targetVal.getD k false
      else if k == jStar then !parityC else false) (List.range m)).getD j false = _
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hj_m),
      List.getElem_map, List.getElem_range]
    rw [hj_unfixed']
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hiff : j = jStar ↔ r = rStar := by
      rw [hjStar_eq]
      exact ⟨fun h =>
        congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_outs)
          (a₁ := ⟨r, hr⟩) (a₂ := ⟨rStar, hrStar_lt⟩) h),
        fun h => by subst h; rfl⟩
    by_cases hrr : r = rStar
    · have hjj : j = jStar := hiff.mpr hrr
      simp [hrr, hjj]
    · have hjj : (j == jStar) = false := beq_false_of_ne (mt hiff.mp hrr)
      simp [hrr, hjj]
  have hlhs : xorDot lam yRem = !parityC := by
    have hsingle_dot : ∀ (l₁ l₂ : List Bool) (k : ℕ) (val : Bool),
        l₁.length = l₂.length → k < l₁.length → l₁.getD k false = true →
        (∀ r < l₂.length, l₂.getD r false = if r = k then val else false) →
        xorDot l₁ l₂ = val := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _ _ hk; simp at hk
      | cons a as ih =>
        intro l₂ k val hlen hk hlk hl2
        cases l₂ with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          cases k with
          | zero =>
            simp only [List.getD_cons_zero] at hlk
            have hb : b = val := by simpa using hl2 0 (by simp)
            have hbs : ∀ c ∈ bs, c = false := by
              intro c hc
              obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
              have h := hl2 (r + 1) (by simp; omega)
              simp only [List.getD_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                ↓reduceIte] at h
              rw [List.getD_eq_getElem _ _ hr] at h
              exact h
            have hzero : xorDot as bs = false := by
              clear ih hlk hb hlen hk hl2
              induction as generalizing bs with
              | nil => rfl
              | cons u us ihu =>
                cases bs with
                | nil => rfl
                | cons v vs =>
                  rw [xorDot, hbs v List.mem_cons_self, Bool.and_false, Bool.false_xor]
                  exact ihu _ (fun z hz => hbs z (List.mem_cons_of_mem v hz))
            rw [xorDot, hlk, hb, Bool.true_and, hzero, Bool.xor_false]
          | succ k =>
            have hb : b = false := by simpa using hl2 0 (by simp)
            rw [xorDot, hb, Bool.and_false, Bool.false_xor]
            refine ih bs k val hlen (by simp at hk; omega) (by simpa using hlk) fun r hr => ?_
            have := hl2 (r + 1) (by simp; omega)
            simpa using this
    exact hsingle_dot lam yRem rStar (!parityC) (by simp [yRem, hlam_len'])
      (by omega) hlam_rStar (by simpa [yRem] using hyRem_get)
  have hcontra := hlhs.symm.trans hrhs
  cases parityC <;> simp at hcontra

/-! ### 6. Native multi-tape `ComputableInPolyTime` certificate for `solveTwoLocal` -/

section PolyTime

open ComputableInPolyTime

private theorem bool_xor_pt {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun a => xor (f a) (g a)) enc encBool :=
  (of_finite (encIn := encProd encBool encBool) (encOut := encBool)
    fun p => xor p.1 p.2).comp (hf.prod hg)

private theorem computableInPolyTime_insertCap3 :
    ComputableInPolyTime (fun p : List ℕ × ℕ => insertCap3 p.1 p.2)
      (encProd (encList encNat) encNat) (encList encNat) := by
  unfold insertCap3 insertCap
  fun_prop

private theorem computableInPolyTime_unionCap3 :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => unionCap3 p.1 p.2)
      (encProd (encList encNat) (encList encNat)) (encList encNat) := by
  unfold unionCap3 unionCap
  have hlen_ins : ∀ (a : List ℕ) (x : ℕ),
      (encList encNat (insertCap 3 a x)).length ≤
        (encList encNat a).length + (2 * (encNat x).length + 1) := by
    intro a x
    unfold insertCap
    split_ifs
    · omega
    · enc_len [encList_append, List.append_nil]
    · omega
  have hlen_fold : ∀ (a b : List ℕ),
      (encList encNat (b.foldl (insertCap 3) a)).length ≤
        (encList encNat a).length + (encList encNat b).length := by
    intro a b
    induction b generalizing a with
    | nil => simp
    | cons y ys ih =>
      have h1 := hlen_ins a y
      have h2 := ih (insertCap 3 a y)
      enc_len [encList_cons, List.foldl_cons] at *
  refine foldl' (encA := encNat) (encB := encList encNat) (encL := encList encNat)
    (snd _ _) (fst _ _) computableInPolyTime_insertCap3
    (B := fun p => (encProd (encList encNat) (encList encNat) p).length)
    (PolyBounded.of_forall_le 1 1 fun p => by simp only [pow_one, one_mul]; omega)
    fun p i _ => ?_
  have h1 := hlen_fold p.1 (p.2.take i)
  have h2 : (encList encNat (p.2.take i)).length ≤ (encList encNat p.2).length := by
    have hsplit : p.2 = p.2.take i ++ p.2.drop i := (List.take_append_drop i p.2).symm
    have hlen_app : (encList encNat p.2).length =
        (encList encNat (p.2.take i)).length + (encList encNat (p.2.drop i)).length := by
      conv_lhs => rw [hsplit]
      rw [encList_append, List.length_append]
    omega
  enc_len at *

private theorem computableInPolyTime_coneInputs :
    ComputableInPolyTime (fun inst : AvoidInstance => coneInputs inst.numInputs inst.code.1)
      encAvoidInstance (encList (encList encNat)) := by
  have hinit : ComputableInPolyTime
      (fun inst : AvoidInstance => (List.range inst.numInputs).map fun i => [i])
      encAvoidInstance (encList (encList encNat)) := by
    have hn : ComputableInPolyTime AvoidInstance.numInputs encAvoidInstance encUnary := by fun_prop
    have hrange : ComputableInPolyTime (fun inst : AvoidInstance => List.range inst.numInputs)
        encAvoidInstance (encList encNat) :=
      ((map unary_to_binary).comp (ComputableInPolyTime.range.comp hn)).of_enc_eq fun inst => by
        simp [Function.comp_def]
    exact (map (cons' id' (const []))).comp hrange
  have hgates : ComputableInPolyTime (fun inst : AvoidInstance => inst.code.1)
      encAvoidInstance (encList encGate) := by fun_prop
  have hcone_step : ComputableInPolyTime
      (fun p : List (List ℕ) × (Boolean.Op × List ℕ) =>
        p.2.2.foldl (fun acc w => unionCap3 acc (p.1.getD w [])) [])
      (encProd (encList (encList encNat)) encGate) (encList encNat) := by
    have hinner : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ =>
          let (parAcc, w) := q
          let (tbl, acc) := parAcc
          unionCap3 acc (tbl.getD w []))
        (encProd (encProd (encList (encList encNat)) (encList encNat)) encNat) (encList encNat) :=
      computableInPolyTime_unionCap3.comp
        ((fst _ _).snd'.prod (listGetD_binary [] (fst _ _).fst' (snd _ _)))
    refine foldlWith (par := Prod.fst) (encP := encList (encList encNat))
      (encA := encNat) (encB := encList encNat) (encL := encList encNat)
      (step := fun tbl acc w => unionCap3 acc (tbl.getD w []))
      (fst _ _) (snd _ _).snd' (const []) hinner
      (B := fun p => (p.2.2.length + 1) * (encList (encList encNat) p.1).length)
      (by
        refine PolyBounded.of_forall_le 1 2 fun p => ?_
        rcases p with ⟨tbl, ⟨op, ws⟩⟩
        have h1 : (encList (encList encNat) tbl).length ≤
            (encProd (encList (encList encNat)) encGate (tbl, (op, ws))).length :=
          length_le_encProd_left _ _ (tbl, (op, ws))
        have h2 : ws.length ≤ (encList encNat ws).length :=
          SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) ws
        have h3 : (encList encNat ws).length ≤
            (encProd (encList (encList encNat)) encGate (tbl, (op, ws))).length := by
          enc_len [encGate]
        nlinarith)
      fun p i _ => ?_
    rcases p with ⟨tbl, ⟨op, ws⟩⟩
    have hlen_union : ∀ (a b : List ℕ),
        (encList encNat (unionCap3 a b)).length ≤
          (encList encNat a).length + (encList encNat b).length := by
      intro a b
      unfold unionCap3 unionCap
      induction b generalizing a with
      | nil => simp
      | cons y ys ih =>
        have h1 : (encList encNat (insertCap 3 a y)).length ≤
            (encList encNat a).length + (2 * (encNat y).length + 1) := by
          unfold insertCap
          split_ifs
          · omega
          · enc_len [encList_append, List.append_nil]
          · omega
        have h2 := ih (insertCap 3 a y)
        enc_len [encList_cons, List.foldl_cons] at *
    have hfold_le : ∀ (us : List ℕ) (acc : List ℕ),
        (encList encNat (us.foldl (fun a w => unionCap3 a (tbl.getD w [])) acc)).length ≤
          (encList encNat acc).length + us.length * (encList (encList encNat) tbl).length := by
      intro us
      induction us with
      | nil => intro acc; simp
      | cons w us ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have hle_elem : (encList encNat (tbl.getD w [])).length ≤
            (encList (encList encNat) tbl).length := by
          by_cases hw : w < tbl.length
          · rw [List.getD_eq_getElem _ _ hw]
            exact SizedListEncoding.length_elem_le (encA := encList encNat)
              (encL := encList (encList encNat)) tbl _ (List.getElem_mem hw)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hw)]
            simp
        have h1 := hlen_union acc (tbl.getD w [])
        have h2 := ih (unionCap3 acc (tbl.getD w []))
        nlinarith
    have hres := hfold_le (ws.take i) []
    have htake : (ws.take i).length ≤ ws.length := by simp
    simp only [encList_nil, List.length_nil, zero_add] at hres
    nlinarith
  have hstep : ComputableInPolyTime
      (fun p : List (List ℕ) × (Boolean.Op × List ℕ) =>
        let (tbl, g) := p
        tbl ++ [g.2.foldl (fun acc w => unionCap3 acc (tbl.getD w [])) []])
      (encProd (encList (encList encNat)) encGate) (encList (encList encNat)) :=
    listAppend' (fst _ _) (cons' hcone_step (const []))
  refine foldl' (encA := encGate) (encB := encList (encList encNat)) (encL := encList encGate)
    hgates hinit hstep
    (B := fun inst => (2 * (encAvoidInstance inst).length + 1) *
      (2 * (3 * (2 * (encAvoidInstance inst).length + 1)) + 1))
    (by
      refine PolyBounded.of_forall_le 24 2 fun inst => by
        set L := (encAvoidInstance inst).length
        nlinarith)
    fun inst i hi => ?_
  change (encList (encList encNat) (coneInputs inst.numInputs (inst.code.1.take i))).length ≤ _
  obtain ⟨hlen_c, hprops_c⟩ := coneInputs_basic inst.numInputs (inst.code.1.take i)
  have hL_n := inst.numInputs_le_length_enc
  have hL_g := inst.gates_length_le_length_enc
  have hbound_elem : ∀ c ∈ coneInputs inst.numInputs (inst.code.1.take i),
      (encList encNat c).length ≤ 3 * (2 * (encAvoidInstance inst).length + 1) := by
    intro c hc
    obtain ⟨-, hclen, hclt⟩ := hprops_c c hc
    have hle := length_encList_le encNat c (b := (encAvoidInstance inst).length) fun u hu =>
      (length_encNat_le_self u).trans (by have := hclt u hu; omega)
    nlinarith
  have htot := length_encList_le (encList encNat)
    (coneInputs inst.numInputs (inst.code.1.take i))
    (b := 3 * (2 * (encAvoidInstance inst).length + 1)) hbound_elem
  have hlen_le : (coneInputs inst.numInputs (inst.code.1.take i)).length ≤
      2 * (encAvoidInstance inst).length + 1 := by
    have := List.length_take_le i inst.code.1
    omega
  exact htot.trans (Nat.mul_le_mul_right _ hlen_le)

private theorem nat_eq_pt {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) enc encBool := by
  have heq : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encProd encNat encNat) encBool := by fun_prop
  exact heq.comp (hf.prod hg)

private theorem computableInPolyTime_mkTwoAssign {α : Type} {enc : α ↪ List Bool}
    {n u v : α → ℕ} {bu bv : α → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat)
    (hbu : ComputableInPolyTime bu enc encBool)
    (hbv : ComputableInPolyTime bv enc encBool) :
    ComputableInPolyTime (fun a => mkTwoAssign (n a) (u a) (v a) (bu a) (bv a)) enc encBits := by
  unfold mkTwoAssign
  refine listToBits.comp (mapWithInput (ComputableInPolyTime.range.comp hn) ?_)
  have hi : ComputableInPolyTime (fun q : α × ℕ => q.2) (encProd enc encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  exact bool_or'
    (bool_and' (nat_eq_pt hi (hu.comp (fst _ _))) (hbu.comp (fst _ _)))
    (bool_and' (nat_eq_pt hi (hv.comp (fst _ _))) (hbv.comp (fst _ _)))

private theorem computableInPolyTime_extractQuadEq {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {gates : α → List (Boolean.Op × List ℕ)} {cone : α → List ℕ} {outWire : α → ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hgates : ComputableInPolyTime gates enc (encList encGate))
    (hcone : ComputableInPolyTime cone enc (encList encNat))
    (ho : ComputableInPolyTime outWire enc encNat) :
    ComputableInPolyTime
      (fun a => extractQuadEq (n a) (gates a) (cone a) (outWire a)) enc encQuadEq := by
  have hu : ComputableInPolyTime (fun a => (cone a).getD 0 0) enc encNat :=
    listGetD_binary 0 hcone (const 0)
  have hv : ComputableInPolyTime (fun a => (cone a).getD 1 0) enc encNat :=
    listGetD_binary 0 hcone (const 1)
  have hrep : ComputableInPolyTime (fun a => List.replicate (n a) false) enc encBits :=
    (bitsReplicate false).comp hn
  have hf0 := computableInPolyTime_evalOutput hrep hgates ho
  have hf1 := computableInPolyTime_evalOutput
    (computableInPolyTime_mkTwoAssign hn hu hu (const true) (const true)) hgates ho
  have hf00 := computableInPolyTime_evalOutput
    (computableInPolyTime_mkTwoAssign hn hu hv (const false) (const false)) hgates ho
  have hf10 := computableInPolyTime_evalOutput
    (computableInPolyTime_mkTwoAssign hn hu hv (const true) (const false)) hgates ho
  have hf01 := computableInPolyTime_evalOutput
    (computableInPolyTime_mkTwoAssign hn hu hv (const false) (const true)) hgates ho
  have hf11 := computableInPolyTime_evalOutput
    (computableInPolyTime_mkTwoAssign hn hu hv (const true) (const true)) hgates ho
  have hlen_cone : ComputableInPolyTime (fun a => (cone a).length) enc encUnary :=
    (length_list encNat).comp hcone
  have h0 : ComputableInPolyTime (fun a => ((cone a).length == 0)) enc encBool :=
    (unary_decide_eq hlen_cone (const 0)).of_enc_eq fun a => by
      by_cases h : (cone a).length = 0 <;> simp [h]
  have h1 : ComputableInPolyTime (fun a => ((cone a).length == 1)) enc encBool :=
    (unary_decide_eq hlen_cone (const 1)).of_enc_eq fun a => by
      by_cases h : (cone a).length = 1 <;> simp [h]
  have hb0 : ComputableInPolyTime
      (fun a =>
        (⟨0, 0, evalOutput (List.replicate (n a) false) (gates a) (outWire a),
          false, false, false⟩ : QuadEq)) enc encQuadEq :=
    ((const 0).prod ((const 0).prod (hf0.prod ((const false).prod
      ((const false).prod (const false)))))).of_enc_eq fun _ => rfl
  have hb1 : ComputableInPolyTime
      (fun a =>
        let u := (cone a).getD 0 0
        let f0 := evalOutput (List.replicate (n a) false) (gates a) (outWire a)
        let f1 := evalOutput (mkTwoAssign (n a) u u true true) (gates a) (outWire a)
        (⟨u, u, f0, xor f0 f1, false, false⟩ : QuadEq)) enc encQuadEq :=
    (hu.prod (hu.prod (hf0.prod ((bool_xor_pt hf0 hf1).prod
      ((const false).prod (const false)))))).of_enc_eq fun _ => rfl
  have hb2 : ComputableInPolyTime
      (fun a =>
        let u := (cone a).getD 0 0
        let v := (cone a).getD 1 0
        let f00 := evalOutput (mkTwoAssign (n a) u v false false) (gates a) (outWire a)
        let f10 := evalOutput (mkTwoAssign (n a) u v true false) (gates a) (outWire a)
        let f01 := evalOutput (mkTwoAssign (n a) u v false true) (gates a) (outWire a)
        let f11 := evalOutput (mkTwoAssign (n a) u v true true) (gates a) (outWire a)
        (⟨u, v, f00, xor f00 f10, xor f00 f01, xor (xor (xor f00 f10) f01) f11⟩ : QuadEq))
      enc encQuadEq :=
    (hu.prod (hv.prod (hf00.prod ((bool_xor_pt hf00 hf10).prod ((bool_xor_pt hf00 hf01).prod
      (bool_xor_pt (bool_xor_pt (bool_xor_pt hf00 hf10) hf01) hf11)))))).of_enc_eq fun _ => rfl
  unfold extractQuadEq
  exact (ite' h0 hb0 (ite' h1 hb1 hb2)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_quadSubst {α : Type} {enc : α ↪ List Bool}
    {idx : α → ℕ} {val : α → Bool} {q : α → QuadEq}
    (hidx : ComputableInPolyTime idx enc encNat)
    (hval : ComputableInPolyTime val enc encBool)
    (hq : ComputableInPolyTime q enc encQuadEq) :
    ComputableInPolyTime (fun a => (q a).substVar (idx a) (val a)) enc encQuadEq := by
  have hbase : ComputableInPolyTime (fun p : (ℕ × Bool) × QuadEq => p.2.substVar p.1.1 p.1.2)
      (encProd (encProd encNat encBool) encQuadEq) encQuadEq := by
    unfold QuadEq.substVar
    fun_prop
  exact (hbase.comp ((hidx.prod hval).prod hq)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_lockStep :
    ComputableInPolyTime lockStep encLockState encLockState := by
  have hIsFixed : ComputableInPolyTime LockState.isFixed encLockState encBits := by fun_prop
  have hFixedVal : ComputableInPolyTime LockState.fixedVal encLockState encBits := by fun_prop
  have hIsTarget : ComputableInPolyTime LockState.isTarget encLockState encBits := by fun_prop
  have hTargetVal : ComputableInPolyTime LockState.targetVal encLockState encBits := by fun_prop
  have hEqs : ComputableInPolyTime LockState.eqs encLockState (encList encQuadEq) := by fun_prop
  have hQu : ComputableInPolyTime QuadEq.u encQuadEq encNat := by fun_prop
  have hQv : ComputableInPolyTime QuadEq.v encQuadEq encNat := by fun_prop
  have hQc : ComputableInPolyTime QuadEq.c encQuadEq encBool := by fun_prop
  have hQa : ComputableInPolyTime QuadEq.a encQuadEq encBool := by fun_prop
  have hQb : ComputableInPolyTime QuadEq.b encQuadEq encBool := by fun_prop
  have hQd : ComputableInPolyTime QuadEq.d encQuadEq encBool := by fun_prop
  have hfind : ComputableInPolyTime findQuadOut encLockState encUnary := by
    unfold findQuadOut
    have hzip : ComputableInPolyTime (fun st : LockState => st.eqs.zipIdx)
        encLockState (encList (encProd encQuadEq encUnary)) := (zipIdx encQuadEq).comp hEqs
    have hpred : ComputableInPolyTime
        (fun p : LockState × (QuadEq × ℕ) => (!p.1.isTarget.getD p.2.2 true) && p.2.1.d)
        (encProd encLockState (encProd encQuadEq encUnary)) encBool :=
      bool_and'
        (bool_not.comp (bitsGetDWithInput (hIsTarget.comp (fst _ _)) (snd _ _).snd' true))
        (hQd.comp (snd _ _).fst')
    exact findIdxWithInput hzip hpred
  have hq : ComputableInPolyTime
      (fun st : LockState => st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩)
      encLockState encQuadEq :=
    listGetDWithInput hEqs hfind _
  have hqu := hQu.comp hq
  have hqv := hQv.comp hq
  have hqc := hQc.comp hq
  have hqa := hQa.comp hq
  have hqb := hQb.comp hq
  have heqs' : ComputableInPolyTime
      (fun st : LockState =>
        let q := st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩
        st.eqs.map fun r => (r.substVar q.u (!q.b)).substVar q.v (!q.a))
      encLockState (encList encQuadEq) := by
    refine mapWithInput hEqs ?_
    have h1 : ComputableInPolyTime (fun p : LockState × QuadEq =>
        let q := p.1.eqs.getD (findQuadOut p.1) ⟨0, 0, false, false, false, false⟩
        p.2.substVar q.u (!q.b))
        (encProd encLockState encQuadEq) encQuadEq :=
      computableInPolyTime_quadSubst (hqu.comp (fst _ _)) (bool_not.comp (hqb.comp (fst _ _)))
        (snd _ _)
    exact computableInPolyTime_quadSubst (hqv.comp (fst _ _)) (bool_not.comp (hqa.comp (fst _ _)))
      h1
  have hcond : ComputableInPolyTime (fun st : LockState => decide (findQuadOut st < st.eqs.length))
      encLockState encBool :=
    unary_lt.comp (hfind.prod ((length_list encQuadEq).comp hEqs))
  have hbitsSet {α : Type} {enc : α ↪ List Bool} {l : α → List Bool} {idx : α → ℕ} {val : α → Bool}
      (hl : ComputableInPolyTime l enc encBits)
      (hidx : ComputableInPolyTime idx enc encNat)
      (hval : ComputableInPolyTime val enc encBool) :
      ComputableInPolyTime (fun a => (l a).set (idx a) (val a)) enc encBits := by
    have hmin : ComputableInPolyTime (fun a => min (l a).length (idx a)) enc encUnary :=
      (binary_min_unary' (length_bits.comp hl) hidx).of_enc_eq fun a => by
        simp [min_comm]
    refine (listToBits.comp (listSetWithInput encBool (bitsToList.comp hl) hmin hval)).of_enc_eq
      fun a => congrArg encBits ?_
    dsimp only [Function.comp_def]
    by_cases hlt : idx a < (l a).length
    · rw [Nat.min_eq_right hlt.le]
    · have hle : (l a).length ≤ idx a := Nat.le_of_not_lt hlt
      rw [Nat.min_eq_left hle, List.set_eq_of_length_le hle, List.set_eq_of_length_le le_rfl]
  have hsetU : ComputableInPolyTime
      (fun st : LockState => (st.isFixed.set
        (st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).u true).set
        (st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).v true)
      encLockState encBits :=
    hbitsSet (hbitsSet hIsFixed hqu (const true)) hqv (const true)
  have hsetFV : ComputableInPolyTime
      (fun st : LockState => (st.fixedVal.set
        (st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).u
          (!(st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).b)).set
        (st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).v
          (!(st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).a))
      encLockState encBits :=
    hbitsSet (hbitsSet hFixedVal hqu (bool_not.comp hqb)) hqv (bool_not.comp hqa)
  have hsetT : ComputableInPolyTime
      (fun st : LockState => st.isTarget.set (findQuadOut st) true)
      encLockState encBits :=
    listToBits.comp (listSetWithInput encBool (bitsToList.comp hIsTarget) hfind (const true))
  have hsetTV : ComputableInPolyTime
      (fun st : LockState => st.targetVal.set (findQuadOut st)
        (!(xor (st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).c
          ((st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).a &&
            (st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩).b))))
      encLockState encBits :=
    listToBits.comp (listSetWithInput encBool (bitsToList.comp hTargetVal) hfind
      (bool_not.comp (bool_xor_pt hqc (bool_and' hqa hqb))))
  have hmk : ComputableInPolyTime
      (fun st : LockState =>
        let q := st.eqs.getD (findQuadOut st) ⟨0, 0, false, false, false, false⟩
        LockState.mk
          ((st.isFixed.set q.u true).set q.v true)
          ((st.fixedVal.set q.u (!q.b)).set q.v (!q.a))
          (st.isTarget.set (findQuadOut st) true)
          (st.targetVal.set (findQuadOut st) (!(xor q.c (q.a && q.b))))
          (st.eqs.map fun r => (r.substVar q.u (!q.b)).substVar q.v (!q.a)))
      encLockState encLockState :=
    (hsetU.prod (hsetFV.prod (hsetT.prod (hsetTV.prod heqs')))).of_enc_eq fun _ => rfl
  unfold lockStep
  exact (ite' hcond hmk id').of_enc_eq fun st => by
    dsimp only [Function.comp_def]
    by_cases h : findQuadOut st < st.eqs.length <;> simp [h]

private theorem computableInPolyTime_augClear :
    ComputableInPolyTime (fun p : AugRow × AugRow => augClear p.1 p.2)
      (encProd encAugRow encAugRow) encAugRow := by
  unfold augClear
  fun_prop

private theorem computableInPolyTime_augStep :
    ComputableInPolyTime augStep (encList encAugRow) (encList encAugRow) := by
  have hpIdx : ComputableInPolyTime
      (fun R : List AugRow => R.findIdx fun e => (!e.used) && e.coeffs.headD false)
      (encList encAugRow) encUnary :=
    findIdxWithInput id' (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun R : List AugRow =>
        decide ((R.findIdx fun e => (!e.used) && e.coeffs.headD false) < R.length))
      (encList encAugRow) encBool :=
    unary_lt.comp (hpIdx.prod (length_list encAugRow))
  have hp : ComputableInPolyTime
      (fun R : List AugRow => R.getD (R.findIdx fun e => (!e.used) && e.coeffs.headD false)
        ⟨[], [], true⟩)
      (encList encAugRow) encAugRow :=
    listGetDWithInput id' hpIdx _
  have hthen : ComputableInPolyTime
      (fun R : List AugRow =>
        let pIdx := R.findIdx fun e => (!e.used) && e.coeffs.headD false
        let p := R.getD pIdx ⟨[], [], true⟩
        (R.zipIdx).map fun q =>
          if q.2 == pIdx then ⟨q.1.coeffs.tail, q.1.comb, true⟩ else augClear p q.1)
      (encList encAugRow) (encList encAugRow) := by
    refine mapWithInput (zipIdx encAugRow) ?_
    have hqcond : ComputableInPolyTime
        (fun s : List AugRow × (AugRow × ℕ) =>
          let (R, q) := s
          decide (q.2 = R.findIdx fun e => (!e.used) && e.coeffs.headD false))
        (encProd (encList encAugRow) (encProd encAugRow encUnary)) encBool :=
      unary_decide_eq (snd _ _).snd' (hpIdx.comp (fst _ _))
    have hpivot : ComputableInPolyTime
        (fun s : List AugRow × (AugRow × ℕ) =>
          let (_, q) := s
          (⟨q.1.coeffs.tail, q.1.comb, true⟩ : AugRow))
        (encProd (encList encAugRow) (encProd encAugRow encUnary)) encAugRow := by fun_prop
    have hclear : ComputableInPolyTime
        (fun s : List AugRow × (AugRow × ℕ) =>
          let (R, q) := s
          augClear (R.getD (R.findIdx fun e => (!e.used) && e.coeffs.headD false)
            ⟨[], [], true⟩) q.1)
        (encProd (encList encAugRow) (encProd encAugRow encUnary)) encAugRow :=
      computableInPolyTime_augClear.comp ((hp.comp (fst _ _)).prod (snd _ _).fst')
    exact (ite' hqcond hpivot hclear).of_enc_eq fun s => by
      rcases s with ⟨R, ⟨e, idx⟩⟩
      by_cases h : idx = R.findIdx fun e => (!e.used) && e.coeffs.headD false <;>
        simp [h]
  have helse : ComputableInPolyTime
      (fun R : List AugRow => R.map fun e => (⟨e.coeffs.tail, e.comb, e.used⟩ : AugRow))
      (encList encAugRow) (encList encAugRow) := by fun_prop
  unfold augStep
  exact (ite' hcond hthen helse).of_enc_eq fun R => by
    dsimp only [Function.comp_def]
    by_cases h : (R.findIdx fun e => !e.used && e.coeffs.headD false) < R.length
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem computableInPolyTime_xorDot :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorDot p.1 p.2)
      (encProd encBits encBits) encBool := by
  have heq : ∀ p : List Bool × List Bool,
      xorDot p.1 p.2 = (p.1.zipWith (fun a b => a && b) p.2).foldl xor false := by
    rintro ⟨v, w⟩
    have hfold : ∀ (l : List Bool) (init : Bool),
        l.foldl xor init = xor init (l.foldl xor false) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons a as ih =>
        intro init
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor init a), ih a]
        generalize as.foldl xor false = r
        cases init <;> cases a <;> cases r <;> decide
    induction v generalizing w with
    | nil => simp [xorDot]
    | cons a as ih =>
      cases w with
      | nil => simp [xorDot]
      | cons b bs =>
        simp only [xorDot, List.zipWith_cons_cons, List.foldl_cons, Bool.false_xor]
        rw [hfold _ (a && b), ← ih bs]
  have hzip : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1.zipWith (fun a b => a && b) p.2)
      (encProd encBits encBits) encBits := by
    fun_prop
  exact (bitsFoldlWithInput xor hzip (const false)).of_enc_eq fun p => congrArg encBool (heq p)

private theorem computableInPolyTime_buildAffineMatrix {α : Type} {enc : α ↪ List Bool}
    {eqs : α → List QuadEq} {vars outs : α → List ℕ}
    (heqs : ComputableInPolyTime eqs enc (encList encQuadEq))
    (hvars : ComputableInPolyTime vars enc (encList encUnary))
    (houts : ComputableInPolyTime outs enc (encList encUnary)) :
    ComputableInPolyTime (fun a => buildAffineMatrix (eqs a) (vars a) (outs a))
      enc (encList encBits) := by
  unfold buildAffineMatrix
  refine mapWithInput houts ?_
  have hq : ComputableInPolyTime
      (fun s : α × ℕ => (eqs s.1).getD s.2 ⟨0, 0, false, false, false, false⟩)
      (encProd enc encUnary) encQuadEq :=
    listGetDWithInput (heqs.comp (fst _ _)) (snd _ _) _
  refine listToBits.comp (mapWithInput (hvars.comp (fst _ _)) ?_)
  have hq' : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ => (eqs p.1.1).getD p.1.2 ⟨0, 0, false, false, false, false⟩)
      (encProd (encProd enc encUnary) encUnary) encQuadEq :=
    hq.comp (fst (encProd enc encUnary) encUnary)
  have hi : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => p.2)
      (encProd (encProd enc encUnary) encUnary) encNat :=
    unary_to_binary.comp (snd (encProd enc encUnary) encUnary)
  exact bool_xor_pt
    (bool_and'
      ((by fun_prop : ComputableInPolyTime QuadEq.a encQuadEq encBool).comp hq')
      (nat_eq_pt hi
        ((by fun_prop : ComputableInPolyTime QuadEq.u encQuadEq encNat).comp hq')))
    (bool_and'
      ((by fun_prop : ComputableInPolyTime QuadEq.b encQuadEq encBool).comp hq')
      (nat_eq_pt hi
        ((by fun_prop : ComputableInPolyTime QuadEq.v encQuadEq encNat).comp hq')))

/-- `solveTwoLocal` is computable in polynomial time on native multi-tape Turing machines without
any oracle. -/
theorem computableInPolyTime_solveTwoLocal :
    ComputableInPolyTime solveTwoLocal encAvoidInstance encBits := by
  have hn : ComputableInPolyTime AvoidInstance.numInputs encAvoidInstance encUnary := by fun_prop
  have hm : ComputableInPolyTime AvoidInstance.numOutputs encAvoidInstance encUnary := by fun_prop
  have hcones := computableInPolyTime_coneInputs
  have heqs0 : ComputableInPolyTime
      (fun inst : AvoidInstance =>
        let cones := coneInputs inst.numInputs inst.code.1
        (List.range inst.numOutputs).map fun j =>
          let o := inst.code.2.getD j 0
          extractQuadEq inst.numInputs inst.code.1 (cones.getD o []) o)
      encAvoidInstance (encList encQuadEq) := by
    refine mapWithInput (ComputableInPolyTime.range.comp hm) ?_
    have ho : ComputableInPolyTime (fun p : AvoidInstance × ℕ => p.1.code.2.getD p.2 0)
        (encProd encAvoidInstance encUnary) encNat :=
      listGetDWithInput (by fun_prop) (snd _ _) 0
    have hcone_o : ComputableInPolyTime
        (fun p : AvoidInstance × ℕ =>
          (coneInputs p.1.numInputs p.1.code.1).getD (p.1.code.2.getD p.2 0) [])
        (encProd encAvoidInstance encUnary) (encList encNat) :=
      listGetD_binary [] (hcones.comp (fst _ _)) ho
    exact computableInPolyTime_extractQuadEq (hn.comp (fst _ _)) (by fun_prop) hcone_o ho
  have hst0 : ComputableInPolyTime
      (fun inst : AvoidInstance =>
        let cones := coneInputs inst.numInputs inst.code.1
        let eqs0 := (List.range inst.numOutputs).map fun j =>
          let o := inst.code.2.getD j 0
          extractQuadEq inst.numInputs inst.code.1 (cones.getD o []) o
        LockState.mk (List.replicate inst.numInputs false) (List.replicate inst.numInputs false)
          (List.replicate inst.numOutputs false) (List.replicate inst.numOutputs false) eqs0)
      encAvoidInstance encLockState :=
    (((bitsReplicate false).comp hn).prod
      (((bitsReplicate false).comp hn).prod
        (((bitsReplicate false).comp hm).prod
          (((bitsReplicate false).comp hm).prod heqs0)))).of_enc_eq fun _ => rfl
  have hst : ComputableInPolyTime
      (fun inst : AvoidInstance =>
        let cones := coneInputs inst.numInputs inst.code.1
        let eqs0 := (List.range inst.numOutputs).map fun j =>
          let o := inst.code.2.getD j 0
          extractQuadEq inst.numInputs inst.code.1 (cones.getD o []) o
        lockStep^[inst.numInputs]
          ⟨List.replicate inst.numInputs false, List.replicate inst.numInputs false,
            List.replicate inst.numOutputs false, List.replicate inst.numOutputs false, eqs0⟩)
      encAvoidInstance encLockState :=
    iterate_of_bounded_growth hn hst0 computableInPolyTime_lockStep (growth := 0)
      fun st => by simpa using (length_encLockState_lockStep st).le
  have hvars : ComputableInPolyTime
      (fun inst : AvoidInstance =>
        let st := lockStep^[inst.numInputs]
          ⟨List.replicate inst.numInputs false, List.replicate inst.numInputs false,
            List.replicate inst.numOutputs false, List.replicate inst.numOutputs false,
            (List.range inst.numOutputs).map fun j =>
              let o := inst.code.2.getD j 0
              extractQuadEq inst.numInputs inst.code.1
                ((coneInputs inst.numInputs inst.code.1).getD o []) o⟩
        (List.range inst.numInputs).filter fun i => !st.isFixed.getD i true)
      encAvoidInstance (encList encUnary) :=
    filterWithInput (ComputableInPolyTime.range.comp hn)
      (bool_not.comp (bitsGetDWithInput
        ((by fun_prop : ComputableInPolyTime LockState.isFixed encLockState encBits).comp
          (hst.comp (fst _ _))) (snd _ _) true))
  have houts : ComputableInPolyTime
      (fun inst : AvoidInstance =>
        let st := lockStep^[inst.numInputs]
          ⟨List.replicate inst.numInputs false, List.replicate inst.numInputs false,
            List.replicate inst.numOutputs false, List.replicate inst.numOutputs false,
            (List.range inst.numOutputs).map fun j =>
              let o := inst.code.2.getD j 0
              extractQuadEq inst.numInputs inst.code.1
                ((coneInputs inst.numInputs inst.code.1).getD o []) o⟩
        (List.range inst.numOutputs).filter fun j => !st.isTarget.getD j true)
      encAvoidInstance (encList encUnary) :=
    filterWithInput (ComputableInPolyTime.range.comp hm)
      (bool_not.comp (bitsGetDWithInput
        ((by fun_prop : ComputableInPolyTime LockState.isTarget encLockState encBits).comp
          (hst.comp (fst _ _))) (snd _ _) true))
  have hinitAug : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => initAugRows p.1 p.2)
      (encProd encUnary (encList encBits)) (encList encAugRow) := by
    unfold initAugRows
    refine mapWithInput ((zipIdx encBits).comp (snd _ _)) ?_
    have hcomb : ComputableInPolyTime
        (fun s : (ℕ × List (List Bool)) × (List Bool × ℕ) =>
          let (mA, rowIdx) := s
          (List.range mA.1).map fun k => decide (k = rowIdx.2))
        (encProd (encProd encUnary (encList encBits)) (encProd encBits encUnary)) encBits :=
      listToBits.comp (mapWithInput (ComputableInPolyTime.range.comp (fst _ _).fst')
        (unary_decide_eq (snd _ _) ((fst _ _).snd'.snd')))
    exact ((snd _ _).fst'.prod (hcomb.prod (const false))).of_enc_eq fun _ => rfl
  have hfindDep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) =>
        let (nm, A) := p
        findLinDep nm.1 nm.2 A)
      (encProd (encProd encUnary encUnary) (encList encBits)) encBits := by
    unfold findLinDep
    have hfinal : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (List Bool) =>
          let (nm, A) := p
          augStep^[nm.1] (initAugRows nm.2 A))
        (encProd (encProd encUnary encUnary) (encList encBits)) (encList encAugRow) :=
      iterate_of_bounded_growth (fst _ _).fst'
        (hinitAug.comp ((fst _ _).snd'.prod (snd _ _)))
        computableInPolyTime_augStep (growth := 0)
        fun R => by simpa using length_encList_encAugRow_step_le R
    have hr0 : ComputableInPolyTime
        (fun R : List AugRow => R.findIdx fun row => !row.used)
        (encList encAugRow) encUnary :=
      findIdxWithInput id' (by fun_prop)
    have hrow : ComputableInPolyTime
        (fun R : List AugRow => R.getD (R.findIdx fun row => !row.used) ⟨[], [], true⟩)
        (encList encAugRow) encAugRow :=
      listGetDWithInput id' hr0 _
    exact ((by fun_prop : ComputableInPolyTime AugRow.comb encAugRow encBits).comp
      (hrow.comp hfinal))
  have hA_inst := computableInPolyTime_buildAffineMatrix
    ((by fun_prop : ComputableInPolyTime LockState.eqs encLockState (encList encQuadEq)).comp hst)
    hvars houts
  have hcVec : ComputableInPolyTime
      (fun inst : AvoidInstance =>
        let st := lockStep^[inst.numInputs]
          ⟨List.replicate inst.numInputs false, List.replicate inst.numInputs false,
            List.replicate inst.numOutputs false, List.replicate inst.numOutputs false,
            (List.range inst.numOutputs).map fun j =>
              let o := inst.code.2.getD j 0
              extractQuadEq inst.numInputs inst.code.1
                ((coneInputs inst.numInputs inst.code.1).getD o []) o⟩
        let unfixedOuts := (List.range inst.numOutputs).filter fun j => !st.isTarget.getD j true
        unfixedOuts.map fun j => (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c)
      encAvoidInstance encBits :=
    listToBits.comp (mapWithInput houts
      ((by fun_prop : ComputableInPolyTime QuadEq.c encQuadEq encBool).comp
        (listGetDWithInput
          ((by fun_prop : ComputableInPolyTime LockState.eqs encLockState (encList encQuadEq)).comp
            (hst.comp (fst _ _))) (snd _ _) _)))
  have hlam := hfindDep.comp ((((length_list encUnary).comp hvars).prod
    ((length_list encUnary).comp houts)).prod hA_inst)
  have hparity := computableInPolyTime_xorDot.comp (hlam.prod hcVec)
  have hrStar : ComputableInPolyTime
      (fun inst : AvoidInstance =>
        let st := lockStep^[inst.numInputs]
          ⟨List.replicate inst.numInputs false, List.replicate inst.numInputs false,
            List.replicate inst.numOutputs false, List.replicate inst.numOutputs false,
            (List.range inst.numOutputs).map fun j =>
              let o := inst.code.2.getD j 0
              extractQuadEq inst.numInputs inst.code.1
                ((coneInputs inst.numInputs inst.code.1).getD o []) o⟩
        let unfixedVars := (List.range inst.numInputs).filter fun i => !st.isFixed.getD i true
        let unfixedOuts := (List.range inst.numOutputs).filter fun j => !st.isTarget.getD j true
        let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
        (findLinDep unfixedVars.length unfixedOuts.length A).findIdx id)
      encAvoidInstance encUnary :=
    findIdxWithInput (bitsToList.comp hlam) (snd _ _)
  have hjStar : ComputableInPolyTime
      (fun inst : AvoidInstance =>
        let st := lockStep^[inst.numInputs]
          ⟨List.replicate inst.numInputs false, List.replicate inst.numInputs false,
            List.replicate inst.numOutputs false, List.replicate inst.numOutputs false,
            (List.range inst.numOutputs).map fun j =>
              let o := inst.code.2.getD j 0
              extractQuadEq inst.numInputs inst.code.1
                ((coneInputs inst.numInputs inst.code.1).getD o []) o⟩
        let unfixedVars := (List.range inst.numInputs).filter fun i => !st.isFixed.getD i true
        let unfixedOuts := (List.range inst.numOutputs).filter fun j => !st.isTarget.getD j true
        let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
        let lam := findLinDep unfixedVars.length unfixedOuts.length A
        unfixedOuts.getD (lam.findIdx id) inst.numOutputs)
      encAvoidInstance encUnary :=
    (ite' (unary_lt.comp (hrStar.prod ((length_list encUnary).comp houts)))
      (listGetDWithInput houts hrStar 0) hm).of_enc_eq fun inst => by
        dsimp only [Function.comp_def]
        set st := lockStep^[inst.numInputs]
          ⟨List.replicate inst.numInputs false, List.replicate inst.numInputs false,
            List.replicate inst.numOutputs false, List.replicate inst.numOutputs false,
            (List.range inst.numOutputs).map fun j =>
              let o := inst.code.2.getD j 0
              extractQuadEq inst.numInputs inst.code.1
                ((coneInputs inst.numInputs inst.code.1).getD o []) o⟩
        set unfixedVars := (List.range inst.numInputs).filter fun i => !st.isFixed.getD i true
        set unfixedOuts := (List.range inst.numOutputs).filter fun j => !st.isTarget.getD j true
        set A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
        set lam := findLinDep unfixedVars.length unfixedOuts.length A
        by_cases hlt : lam.findIdx id < unfixedOuts.length
        · change encUnary (unfixedOuts.getD (lam.findIdx id) inst.numOutputs) =
            encUnary (if decide (lam.findIdx id < unfixedOuts.length) = true
              then unfixedOuts.getD (lam.findIdx id) 0 else inst.numOutputs)
          simp only [hlt, decide_true, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
        · change encUnary (unfixedOuts.getD (lam.findIdx id) inst.numOutputs) =
            encUnary (if decide (lam.findIdx id < unfixedOuts.length) = true
              then unfixedOuts.getD (lam.findIdx id) 0 else inst.numOutputs)
          simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
  unfold solveTwoLocal
  refine listToBits.comp (mapWithInput (ComputableInPolyTime.range.comp hm) ?_)
  have hcondT : ComputableInPolyTime
      (fun p : AvoidInstance × ℕ =>
        let st := lockStep^[p.1.numInputs]
          ⟨List.replicate p.1.numInputs false, List.replicate p.1.numInputs false,
            List.replicate p.1.numOutputs false, List.replicate p.1.numOutputs false,
            (List.range p.1.numOutputs).map fun j =>
              let o := p.1.code.2.getD j 0
              extractQuadEq p.1.numInputs p.1.code.1
                ((coneInputs p.1.numInputs p.1.code.1).getD o []) o⟩
        st.isTarget.getD p.2 false)
      (encProd encAvoidInstance encUnary) encBool :=
    bitsGetDWithInput
      ((by fun_prop : ComputableInPolyTime LockState.isTarget encLockState encBits).comp
        (hst.comp (fst _ _))) (snd _ _) false
  have hvalT : ComputableInPolyTime
      (fun p : AvoidInstance × ℕ =>
        let st := lockStep^[p.1.numInputs]
          ⟨List.replicate p.1.numInputs false, List.replicate p.1.numInputs false,
            List.replicate p.1.numOutputs false, List.replicate p.1.numOutputs false,
            (List.range p.1.numOutputs).map fun j =>
              let o := p.1.code.2.getD j 0
              extractQuadEq p.1.numInputs p.1.code.1
                ((coneInputs p.1.numInputs p.1.code.1).getD o []) o⟩
        st.targetVal.getD p.2 false)
      (encProd encAvoidInstance encUnary) encBool :=
    bitsGetDWithInput
      ((by fun_prop : ComputableInPolyTime LockState.targetVal encLockState encBits).comp
        (hst.comp (fst _ _))) (snd _ _) false
  have hcondStar : ComputableInPolyTime
      (fun p : AvoidInstance × ℕ =>
        let st := lockStep^[p.1.numInputs]
          ⟨List.replicate p.1.numInputs false, List.replicate p.1.numInputs false,
            List.replicate p.1.numOutputs false, List.replicate p.1.numOutputs false,
            (List.range p.1.numOutputs).map fun j =>
              let o := p.1.code.2.getD j 0
              extractQuadEq p.1.numInputs p.1.code.1
                ((coneInputs p.1.numInputs p.1.code.1).getD o []) o⟩
        let unfixedVars := (List.range p.1.numInputs).filter fun i => !st.isFixed.getD i true
        let unfixedOuts := (List.range p.1.numOutputs).filter fun j => !st.isTarget.getD j true
        let A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
        let lam := findLinDep unfixedVars.length unfixedOuts.length A
        decide (p.2 = unfixedOuts.getD (lam.findIdx id) p.1.numOutputs))
      (encProd encAvoidInstance encUnary) encBool :=
    unary_decide_eq (snd _ _) (hjStar.comp (fst _ _))
  exact (ite' hcondT hvalT
    (ite' hcondStar (bool_not.comp (hparity.comp (fst _ _))) (const false))).of_enc_eq fun p => by
      dsimp only [Function.comp_def]
      set st := lockStep^[p.1.numInputs]
        ⟨List.replicate p.1.numInputs false, List.replicate p.1.numInputs false,
          List.replicate p.1.numOutputs false, List.replicate p.1.numOutputs false,
          (List.range p.1.numOutputs).map fun j =>
            let o := p.1.code.2.getD j 0
            extractQuadEq p.1.numInputs p.1.code.1
              ((coneInputs p.1.numInputs p.1.code.1).getD o []) o⟩
      set unfixedVars := (List.range p.1.numInputs).filter fun i => !st.isFixed.getD i true
      set unfixedOuts := (List.range p.1.numOutputs).filter fun j => !st.isTarget.getD j true
      set A := buildAffineMatrix st.eqs unfixedVars unfixedOuts
      set cVec := unfixedOuts.map fun j => (st.eqs.getD j ⟨0, 0, false, false, false, false⟩).c
      set lam := findLinDep unfixedVars.length unfixedOuts.length A
      set parityC := xorDot lam cVec
      set jStar := unfixedOuts.getD (lam.findIdx id) p.1.numOutputs
      change encBool (if st.isTarget.getD p.2 false = true then st.targetVal.getD p.2 false
          else if (p.2 == jStar) = true then !parityC else false) =
        encBool (if st.isTarget.getD p.2 false = true then st.targetVal.getD p.2 false
          else if decide (p.2 = jStar) = true then !parityC else false)
      by_cases h1 : st.isTarget.getD p.2 false = true
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : p.2 = jStar
        · simp only [h2, beq_self_eq_true, decide_true, ↓reduceIte]
        · have h2f : decide (p.2 = jStar) = false := decide_eq_false h2
          simp only [beq_false_of_ne h2, h2f, Bool.false_eq_true, ↓reduceIte]

end PolyTime

/-- **Guruswami–Lyu–Wang (`NC⁰₂-Avoid ∈ FP`)** [GuruswamiLyuWang2022]: there is a deterministic
polynomial-time algorithm (no oracle) solving Range Avoidance on every valid expanding 2-local
De Morgan circuit. -/
theorem exists_twoLocal_avoid_computableInPolyTime :
    ∃ f : AvoidInstance → List Bool,
      ComputableInPolyTime f encAvoidInstance encBits ∧
      ∀ inst : AvoidInstance, inst.IsValid → inst.IsTwoLocal → inst.IsAvoidSolution (f inst) :=
  ⟨solveTwoLocal, computableInPolyTime_solveTwoLocal, solveTwoLocal_isAvoidSolution⟩

end Cslib.Complexity.RangeAvoidance
