/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluckCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Deterministic Locally-Pruned Weighted-Max Spread Plucking (`WPluck`)

Iterates the elementary spread-plucking step from
`CslibFrontier.Computability.Circuit.Monotone.RealWPluck.WPluckCore` by strong induction on
`familyPotential` to assemble a complete `WPluckTrace` (`exists_wpluck_trace`) and proves the
upward-error probability bound (`lemma2_wpluck`) under product Bernoulli distributions
`Ber(p)^U`, extending set-system spread plucking [CavalarKumarRossman2022] to real-valued
weighted-max monotone approximators [Razborov1985], [Pudlak1997].

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.exists_wpluck_trace`: every weighted family of width `≤ ℓ`
  admits a deterministic `WPluckTrace` of at most `familyPotential F_init.dom` steps into a pruned
  `r`-unspread family (`r > 0`).
* `Cslib.Circuits.Monotone.RealWPluck.lemma2_wpluck`: pairs a `WPluckTrace` with zero downward
  error and the factored `Ber(p)^U` upward-error union bound over the `r`-spread link families.

## References

* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds for the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open Cslib.Combinatorics.BernoulliSubset
open scoped BigOperators

private def chainSeq {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U) :
    Fin (steps.length + 1) → WeightedFamily U :=
  fun i => if h : i.val < steps.length then (steps[i.val]'h).famBefore else F_end

private theorem build_wpluck_chain {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 < r) :
    ∀ (F : WeightedFamily U), F.IsPruned → (∀ T ∈ F.dom, T.card ≤ ℓ) →
      ∃ (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U),
        steps.length ≤ familyPotential F.dom ∧
        chainSeq steps F_end 0 = F ∧
        F_end.IsPruned ∧
        (∀ T ∈ F_end.dom, T.card ≤ ℓ) ∧
        IsUnspread r ℓ F_end.dom ∧
        ∀ j : Fin steps.length,
          (steps[j.val]'j.isLt).famBefore =
            chainSeq steps F_end ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ∧
          (steps[j.val]'j.isLt).famAfter =
            chainSeq steps F_end ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
  intro F
  induction hpot : familyPotential F.dom using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    intro hpruned hwidth
    by_cases hun : IsUnspread r ℓ F.dom
    · refine ⟨[], F, Nat.zero_le _, rfl, hpruned, hwidth, hun, fun j => Fin.elim0 j⟩
    · obtain ⟨st, hst_before⟩ := exists_wpluck_step hr F hpruned hwidth hun
      have hdrop : familyPotential st.famAfter.dom < n := by
        have hpd := st.pot_drop
        rw [hst_before, hpot] at hpd
        omega
      obtain ⟨rest, F_end, hlen, hseq0, hend_p, hend_w, hend_u, hlink⟩ :=
        ih (familyPotential st.famAfter.dom) hdrop st.famAfter rfl st.after_pruned st.after_width
      refine ⟨st :: rest, F_end, ?_, ?_, hend_p, hend_w, hend_u, ?_⟩
      · have hpd := st.pot_drop
        rw [hst_before] at hpd
        simp only [List.length_cons]
        omega
      · simp only [chainSeq, Fin.val_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
          List.getElem_cons_zero, hst_before]
      · rintro ⟨jval, hj⟩
        cases jval with
        | zero =>
          constructor
          · simp only [chainSeq, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
              List.getElem_cons_zero]
          · simp only [Nat.zero_add, List.getElem_cons_zero]
            have h1 : chainSeq (st :: rest) F_end ⟨1, Nat.succ_lt_succ hj⟩ =
                chainSeq rest F_end 0 := by
              unfold chainSeq
              by_cases h0 : 0 < rest.length
              · have h1' : 1 < (st :: rest).length := by rw [List.length_cons]; omega
                simp only [h1', h0, Fin.val_zero, ↓reduceDIte, List.getElem_cons_succ]
              · have h1' : ¬ (1 < (st :: rest).length) := by rw [List.length_cons]; omega
                simp only [h1', h0, Fin.val_zero, ↓reduceDIte]
            rw [h1, hseq0]
        | succ k =>
          have hk : k < rest.length := by
            simp only [List.length_cons] at hj
            omega
          obtain ⟨_, hlk_after⟩ := hlink ⟨k, hk⟩
          constructor
          · simp only [List.getElem_cons_succ]
            unfold chainSeq
            have hlt : k + 1 < (st :: rest).length := by
              simp only [List.length_cons]
              omega
            simp only [hlt, ↓reduceDIte, List.getElem_cons_succ]
          · simp only [List.getElem_cons_succ]
            rw [hlk_after]
            unfold chainSeq
            by_cases hk1 : k + 1 < rest.length
            · have hlt : k + 2 < (st :: rest).length := by
                simp only [List.length_cons]
                omega
              simp only [hlt, hk1, ↓reduceDIte, List.getElem_cons_succ]
            · have hlt : ¬ (k + 2 < (st :: rest).length) := by
                simp only [List.length_cons]
                omega
              simp only [hlt, hk1, ↓reduceDIte]

private theorem chain_theta_antitone {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U)
    (hlink : ∀ j : Fin steps.length,
      chainSeq steps F_end ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = (steps[j.val]'j.isLt).famBefore ∧
      chainSeq steps F_end ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = (steps[j.val]'j.isLt).famAfter)
    (i j : Fin steps.length) (hij : i ≤ j) :
    (steps[j.val]'j.isLt).theta ≤ (steps[i.val]'i.isLt).theta := by
  have hinv : ∀ k (hk : k < steps.length), i.val ≤ k →
      IsUnspread r ℓ ((steps[k]'hk).famBefore.dom.filter
        (fun T => (steps[i.val]'i.isLt).theta < (steps[k]'hk).famBefore.weight T)) ∧
      (steps[k]'hk).theta ≤ (steps[i.val]'i.isLt).theta := by
    intro k
    induction k with
    | zero =>
      intro hk hik
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (by dsimp only; omega)
      subst hi0
      exact ⟨(steps[0]'hk).strict_gt_unspread, le_rfl⟩
    | succ k ih =>
      intro hk hik
      by_cases heq : i.val = k + 1
      · have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext heq
        subst hi_eq
        exact ⟨(steps[k + 1]'hk).strict_gt_unspread, le_rfl⟩
      · have hk' : k < steps.length := by omega
        obtain ⟨hun_k, hth_k⟩ := ih hk' (by omega)
        have heq_fam : (steps[k + 1]'hk).famBefore = (steps[k]'hk').famAfter := by
          rw [← (hlink ⟨k + 1, hk⟩).left, (hlink ⟨k, hk'⟩).right]
        have hsub : (steps[k + 1]'hk).famBefore.dom.filter
            (fun T => (steps[i.val]'i.isLt).theta < (steps[k + 1]'hk).famBefore.weight T) ⊆
            (steps[k]'hk').famBefore.dom.filter
              (fun T => (steps[i.val]'i.isLt).theta < (steps[k]'hk').famBefore.weight T) := by
          intro T hT
          rw [heq_fam] at hT
          obtain ⟨hTdom, hTgt⟩ := Finset.mem_filter.mp hT
          obtain ⟨hTbefore, hweq⟩ := (steps[k]'hk').gt_step_sub T hTdom (lt_of_le_of_lt hth_k hTgt)
          exact Finset.mem_filter.mpr ⟨hTbefore, hweq ▸ hTgt⟩
        have hun_k1 := isUnspread_subset hsub hun_k
        exact ⟨hun_k1, (steps[k + 1]'hk).theta_le_of_unspread _ hun_k1⟩
  exact (hinv j.val j.isLt hij).right

private theorem chain_core_injective {U : Type*} [DecidableEq U] {ℓ : ℕ} {r : ℝ}
    (steps : List (StepData U ℓ r)) (F_end : WeightedFamily U)
    (hlink : ∀ j : Fin steps.length,
      chainSeq steps F_end ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = (steps[j.val]'j.isLt).famBefore ∧
      chainSeq steps F_end ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = (steps[j.val]'j.isLt).famAfter)
    (hseq_mono : ∀ (a b : Fin (steps.length + 1)), a ≤ b →
      ∀ x, (chainSeq steps F_end a).eval x ≤ (chainSeq steps F_end b).eval x) :
    Function.Injective (fun j : Fin steps.length => (steps[j.val]'j.isLt).core) := by
  have hlt_ne : ∀ i j : Fin steps.length, i < j →
      (steps[i.val]'i.isLt).core ≠ (steps[j.val]'j.isLt).core := by
    intro i j hij heq_core
    have hth_le := chain_theta_antitone steps F_end hlink i j (le_of_lt hij)
    have hge1 : (steps[i.val]'i.isLt).theta ≤
        (chainSeq steps F_end ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).eval
          (steps[i.val]'i.isLt).core := by
      rw [(hlink i).right]
      exact (steps[i.val]'i.isLt).after_eval_core
    have hge2 := hseq_mono ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (show i.val + 1 ≤ j.val from hij)
      (steps[i.val]'i.isLt).core
    have hge_eval : (steps[i.val]'i.isLt).theta ≤
        (steps[j.val]'j.isLt).famBefore.eval (steps[j.val]'j.isLt).core := by
      rw [← (hlink j).left, ← heq_core]
      exact le_trans hge1 hge2
    have hne_j : ((steps[j.val]'j.isLt).famBefore.dom.filter
        (fun T => T ⊆ (steps[j.val]'j.isLt).core)).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr
        ⟨(steps[j.val]'j.isLt).famBefore.empty_mem, Finset.empty_subset _⟩⟩
    obtain ⟨K', hK'mem, hK'eq⟩ :=
      Finset.exists_mem_eq_sup' hne_j (steps[j.val]'j.isLt).famBefore.weight
    obtain ⟨hK'dom, hK'sub⟩ := Finset.mem_filter.mp hK'mem
    obtain ⟨Tsup, hTsup_dom, hcore_ssub, hTsup_w⟩ := (steps[j.val]'j.isLt).exists_sup_theta
    have hlt_pruned := (steps[j.val]'j.isLt).before_pruned K' hK'dom Tsup hTsup_dom
      (lt_of_le_of_lt hK'sub hcore_ssub)
    have hK'ge : (steps[i.val]'i.isLt).theta ≤ (steps[j.val]'j.isLt).famBefore.weight K' := by
      unfold WeightedFamily.eval at hge_eval; rw [← hK'eq]; exact hge_eval
    linarith
  intro i j heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hlt_ne i j hlt)
  · rfl
  · exact absurd heq.symm (hlt_ne j i hgt)

/-- Every weighted family `F_init` of width `≤ ℓ` admits a complete deterministic `WPluckTrace`
of at most `familyPotential F_init.dom` elementary steps into a pruned `r`-unspread family
(`r > 0`). -/
theorem exists_wpluck_trace {U : Type*} [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 < r)
    (F_init : WeightedFamily U) (hwidth : ∀ T ∈ F_init.dom, T.card ≤ ℓ) :
    Nonempty (WPluckTrace ℓ r F_init) := by
  let F₀ := pruneFamily F_init
  have hF₀_pruned : F₀.IsPruned := pruneFamily_isPruned F_init
  have hF₀_width : ∀ T ∈ F₀.dom, T.card ≤ ℓ := fun T hT => hwidth T (pruneFamily_dom_sub F_init hT)
  obtain ⟨steps, F_end, hlen, hseq0, hend_p, hend_w, hend_u, hlink⟩ :=
    build_wpluck_chain hr F₀ hF₀_pruned hF₀_width
  set seq := chainSeq steps F_end
  have hseq_end : seq ⟨steps.length, Nat.lt_succ_self _⟩ = F_end := by
    simp only [seq, chainSeq, lt_self_iff_false, ↓reduceDIte]
  have hseq_lt : ∀ (i : Fin (steps.length + 1)) (hi : i.val < steps.length),
      seq i = (steps[i.val]'hi).famBefore := fun i hi => by
    simp only [seq, chainSeq, hi, ↓reduceDIte]
  have hseq_ge : ∀ (i : Fin (steps.length + 1)), ¬ (i.val < steps.length) → seq i = F_end := by
    intro i hi
    rw [show i = ⟨steps.length, Nat.lt_succ_self _⟩ from Fin.ext (by dsimp only; omega), hseq_end]
  have hdom_sub_init : ∀ i : Fin (steps.length + 1), ∀ T ∈ (seq i).dom,
      ∃ T₀ ∈ F_init.dom, T ⊆ T₀ := by
    intro i
    induction hi : i.val generalizing i with
    | zero =>
      rw [show i = 0 from Fin.ext hi, hseq0]
      exact fun T hT => ⟨T, pruneFamily_dom_sub F_init hT, Finset.Subset.refl T⟩
    | succ k ih =>
      intro T hT
      have hk : k < steps.length := by omega
      obtain ⟨hlk_before, hlk_after⟩ := hlink ⟨k, hk⟩
      rw [show i = ⟨k + 1, Nat.succ_lt_succ hk⟩ from Fin.ext hi, ← hlk_after] at hT
      obtain ⟨T₁, hT₁, hTT₁⟩ := (steps[k]'hk).after_sub_before T hT
      rw [hlk_before] at hT₁
      obtain ⟨T₀, hT₀, hT₁T₀⟩ := ih ⟨k, Nat.lt_succ_of_lt hk⟩ rfl T₁ hT₁
      exact ⟨T₀, hT₀, Finset.Subset.trans hTT₁ hT₁T₀⟩
  have hstep_mono : ∀ j : Fin steps.length, ∀ x : Finset U,
      (seq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).eval x ≤
        (seq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).eval x := fun j x => by
    obtain ⟨hlk_before, hlk_after⟩ := hlink j
    rw [← hlk_before, ← hlk_after]
    exact (steps[j.val]'j.isLt).step_mono x
  have hseq_mono : ∀ (a b : Fin (steps.length + 1)), a ≤ b →
      ∀ x, (seq a).eval x ≤ (seq b).eval x := by
    intro a b hab x
    induction hb : b.val generalizing b with
    | zero =>
      have ha_le : a.val ≤ b.val := hab
      rw [show a = b from Fin.ext (by omega)]
    | succ k ih =>
      by_cases hlt : a.val ≤ k
      · have hk : k < steps.length := by omega
        rw [show b = ⟨k + 1, Nat.succ_lt_succ hk⟩ from Fin.ext hb]
        exact le_trans (ih ⟨k, Nat.lt_succ_of_lt hk⟩ hlt rfl) (hstep_mono ⟨k, hk⟩ x)
      · have ha_le : a.val ≤ b.val := hab
        rw [show a = b from Fin.ext (by omega)]
  have hlink' : ∀ j : Fin steps.length,
      chainSeq steps F_end ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = (steps[j.val]'j.isLt).famBefore ∧
      chainSeq steps F_end ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = (steps[j.val]'j.isLt).famAfter :=
    fun j => ⟨(hlink j).left.symm, (hlink j).right.symm⟩
  refine ⟨{
    steps := steps.length
    seq := seq
    core := fun j => (steps[j.val]'j.isLt).core
    link := fun j => (steps[j.val]'j.isLt).link
    linkSize := fun j => (steps[j.val]'j.isLt).linkSize
    theta := fun j => (steps[j.val]'j.isLt).theta
    steps_le := le_trans hlen (pruneFamily_potential_le F_init)
    init_eval := fun x => by rw [hseq0]; exact pruneFamily_eval F_init x
    seq_pruned := fun i => by
      by_cases hi : i.val < steps.length
      · rw [hseq_lt i hi]; exact (steps[i.val]'hi).before_pruned
      · rw [hseq_ge i hi]; exact hend_p
    seq_width := fun i => by
      by_cases hi : i.val < steps.length
      · rw [hseq_lt i hi]; exact (steps[i.val]'hi).before_width
      · rw [hseq_ge i hi]; exact hend_w
    dom_sub_init := hdom_sub_init
    out_unspread := by rw [hseq_end]; exact hend_u
    step_mono := hstep_mono
    core_card_lt := fun j => (steps[j.val]'j.isLt).core_card_lt
    linkSize_ge := fun j => (steps[j.val]'j.isLt).linkSize_ge
    linkSize_le := fun j => (steps[j.val]'j.isLt).linkSize_le
    link_disjoint := fun j => (steps[j.val]'j.isLt).link_disjoint
    link_uniform := fun j => (steps[j.val]'j.isLt).link_uniform
    link_spread := fun j => (steps[j.val]'j.isLt).link_spread
    step_upward := fun j y hlt => by
      obtain ⟨hlk_before, hlk_after⟩ := hlink j
      rw [← hlk_before, ← hlk_after] at hlt
      exact (steps[j.val]'j.isLt).step_upward y hlt
    theta_antitone := chain_theta_antitone steps F_end hlink'
    core_injective := chain_core_injective steps F_end hlink' hseq_mono
  }⟩

private theorem exists_step_lt_of_lt {m : ℕ} (f : Fin (m + 1) → ℝ)
    (hlt : f 0 < f ⟨m, Nat.lt_succ_self m⟩) :
    ∃ j : Fin m, f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ <
      f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
  induction m with
  | zero => exact absurd hlt (lt_irrefl _)
  | succ m ih =>
    by_cases hlast :
        f ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ < f ⟨m + 1, Nat.lt_succ_self _⟩
    · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
    · push Not at hlast
      let f' : Fin (m + 1) → ℝ := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hlt' : f' 0 < f' ⟨m, Nat.lt_succ_self m⟩ := lt_of_lt_of_le hlt hlast
      obtain ⟨j, hj⟩ := ih f' hlt'
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩

/-- **Deterministic Locally-Pruned Weighted-Max Spread Plucking (`WPluck`).**
Every weighted family `F_init` of width `≤ ℓ` admits a `WPluckTrace` of `L ≤ Φ(F_init)`
elementary steps into a pruned `r`-unspread weighted family `F_out` with zero downward error,
`r`-spread upward-error links, monotone thresholds, pairwise distinct cores, and the `Ber(p)^U`
upward-error probability bound. -/
theorem lemma2_wpluck {U : Type*} [Fintype U] [DecidableEq U]
    {ℓ : ℕ} {r : ℝ} (hr : 0 < r)
    (F_init : WeightedFamily U) (hwidth : ∀ T ∈ F_init.dom, T.card ≤ ℓ) :
    ∃ tr : WPluckTrace ℓ r F_init,
      (∀ x : Finset U, F_init.eval x ≤ (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval x) ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        bernProb Finset.univ p
            (fun Y => F_init.eval Y < (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval Y) ≤
          ∑ j : Fin tr.steps,
            p ^ (tr.core j).card *
              bernProb Finset.univ p (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y) := by
  obtain ⟨tr⟩ := exists_wpluck_trace hr F_init hwidth
  have hmono_all : ∀ (m : ℕ) (hm : m ≤ tr.steps) (x : Finset U),
      (tr.seq 0).eval x ≤ (tr.seq ⟨m, Nat.lt_succ_of_le hm⟩).eval x := by
    intro m
    induction m with
    | zero => intro _ _; exact le_rfl
    | succ m ih =>
      intro hm x
      exact le_trans (ih (Nat.le_of_succ_le hm) x) (tr.step_mono ⟨m, hm⟩ x)
  refine ⟨tr, fun x => ?_, fun p hp0 hp1 => ?_⟩
  · rw [← tr.init_eval x]
    exact hmono_all tr.steps le_rfl x
  · have himp : ∀ Y : Finset U,
        F_init.eval Y < (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval Y →
        ∃ j : Fin tr.steps, tr.core j ⊆ Y ∧ ∀ A ∈ tr.link j, ¬ A ⊆ Y := by
      intro Y hlt
      rw [← tr.init_eval Y] at hlt
      obtain ⟨j, hj⟩ := exists_step_lt_of_lt (fun i => (tr.seq i).eval Y) hlt
      exact ⟨j, tr.step_upward j Y hj⟩
    calc bernProb Finset.univ p
          (fun Y => F_init.eval Y < (tr.seq ⟨tr.steps, Nat.lt_succ_self _⟩).eval Y)
        ≤ bernProb Finset.univ p
            (fun Y => ∃ j : Fin tr.steps, tr.core j ⊆ Y ∧ ∀ A ∈ tr.link j, ¬ A ⊆ Y) :=
          bernProb_mono hp0 hp1 fun Y _ => himp Y
      _ ≤ ∑ j : Fin tr.steps,
            bernProb Finset.univ p (fun Y => tr.core j ⊆ Y ∧ ∀ A ∈ tr.link j, ¬ A ⊆ Y) :=
          (bernProb_congr fun _ _ => by simp only [Finset.mem_univ, true_and]).symm.trans_le
            (bernProb_exists_le Finset.univ Finset.univ hp0 hp1 _)
      _ = ∑ j : Fin tr.steps,
            p ^ (tr.core j).card *
              bernProb Finset.univ p (fun Y => ∀ A ∈ tr.link j, ¬ A ⊆ Y) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact bernProb_subset_and_of_forall_insert (Finset.subset_univ _) p fun v hv R =>
            forall₂_congr fun A hA => not_congr
              (Finset.subset_insert_iff_of_notMem
                (Finset.disjoint_right.mp (tr.link_disjoint j A hA) hv))

end Cslib.Circuits.Monotone.RealWPluck
