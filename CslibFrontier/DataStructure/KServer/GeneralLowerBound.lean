/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.KServer.LowerBound
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# General `(k, h)` lower bound for the `k`-server problem

This file formalizes Theorem 6 of [Manasse, McGeoch and Sleator, *Competitive algorithms for server
problems*][ManasseMcGeochSleator1990] in its full `(k, h)` generality: on any metric space with at
least `k + 1` points, no deterministic online `k`-server algorithm can achieve a competitive ratio
smaller than `k / (k - h + 1)` against an offline adversary with `1 ≤ h ≤ k` servers, regardless
of the additive constant (`exists_ratio_violation_kh`, `not_competitive_kh_of_lt`,
`not_isCompetitiveAnyInit_kh_of_lt`). When `h = k`, this specializes to the ratio `k` of
`CslibFrontier.DataStructure.KServer.LowerBound`.

## Proof structure

1. **Lazy online adversary.** Fix a `(k + 1)`-point set `S = {z} ∪ image s₀`. Reusing `lazify`,
   `uncovered`, and `lazy_costFrom_ge` from `KServer.LowerBound`, any online algorithm `A`
   pays at least `pathLen M z reqs.tail` and at least `n + 1` on `n + 1` adaptive requests.
2. **The `C(k, h - 1)` offline `h`-server ensemble (`shadowSet`, `shadowHCost`).** For each
   `h`-element subset `C ⊆ S` containing the previous request `q`, `shadowStates` from an injective
   enumeration of `C` stays on `C` when a request hits `C` and otherwise moves the server at `q` to
   the new request `r` (`shadowStates_spec_set`). This step rule induces an involution between
   `shadowSet S h q` and `shadowSet S h r`, and summing step costs gives exact total cost
   `C(k - 1, h - 1) * pathLen M z rest` (`sum_shadowHCost`).
3. **Binomial averaging (`exists_shadowH_le`, `exists_ratio_violation_kh`).** On `z :: rest` from
   any `h`-server start `t₀`, moving to the minimizing subset `C ∈ shadowSet S h z` on step `z` and
   following `shadowStates` thereafter costs at most `(C(k - 1, h - 1) / C(k, h - 1)) * pathLen`
   plus an initial transition constant. By `Nat.choose_mul_succ_eq`,
   `C(k - 1, h - 1) / C(k, h - 1) = (k - h + 1) / k`, yielding the `k / (k - h + 1)` lower bound.

## References

* [M. S. Manasse, L. A. McGeoch and D. D. Sleator, *Competitive algorithms for server
  problems*][ManasseMcGeochSleator1990], Theorem 6
* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998],
  Chapter 10
-/

public section

namespace Cslib.DataStructure.KServer

open Cslib.DataStructure.Online

variable {α : Type} (M : NatMetric α) {k : Nat}

/-! ### `h`-server shadow ensemble -/

section GeneralShadow

variable [DecidableEq α]

/-- The `C(k, h - 1)` subsets of `S` of cardinality `h` that contain the active request `q`. -/
@[expose]
def shadowSet (S : Finset α) (h : Nat) (q : α) : Finset (Finset α) :=
  (S.powersetCard h).filter (q ∈ ·)

/-- One set-level shadow transition from `C` (covering `q`) upon request `r`: stay if `r ∈ C`,
otherwise replace `q` by `r`. -/
@[expose]
def shadowStepSet (C : Finset α) (q r : α) : Finset α :=
  if r ∈ C then C else insert r (C.erase q)

/-- Total cost of the `h`-server shadow schedule on `C` after previous request `q`. -/
@[expose]
def shadowHCost (C : Finset α) (q : α) : List α → Nat
  | [] => 0
  | r :: rs =>
    if r ∈ C then shadowHCost C r rs
    else M.dist q r + shadowHCost (insert r (C.erase q)) r rs

/-- Every `h`-server injective configuration covering `C` executes `shadowStates` validly with
cost `shadowHCost M C q rs`. -/
theorem shadowStates_spec_set {h : Nat} {rs : List α} :
    ∀ {s : Fin h → α} {C : Finset α} {q : α}, Function.Injective s →
      (∀ x, (∃ i, s i = x) ↔ x ∈ C) → q ∈ C →
      (problem M h).ValidSchedule s rs (shadowStates s q rs) ∧
        (problem M h).scheduleCost s rs (shadowStates s q rs) = shadowHCost M C q rs := by
  induction rs with
  | nil => intro s C q _ _ _; exact ⟨trivial, rfl⟩
  | cons r rs ih =>
    intro s C q hs hrange hqC
    have hq : ∃ i, s i = q := (hrange q).2 hqC
    by_cases hrC : r ∈ C
    · have hcov : ∃ i, s i = r := (hrange r).2 hrC
      obtain ⟨hv, hc⟩ := ih hs hrange hrC
      simp only [shadowStates, hcov, ↓reduceIte, shadowHCost, hrC]
      refine ⟨⟨hcov, hv⟩, ?_⟩
      change moveCost M s s + _ = _
      rw [moveCost_self, hc, Nat.zero_add]
    · have hcov : ¬ ∃ i, s i = r := fun hc => hrC ((hrange r).1 hc)
      have hnot : ∀ i, s i ≠ r := fun i hi => hcov ⟨i, hi⟩
      have hinj := relocate_injective hs (q := q) hnot
      have hrange' : ∀ x, (∃ i, relocate s q r i = x) ↔ x ∈ insert r (C.erase q) := fun x => by
        rw [mem_range_relocate_iff hq, Finset.mem_insert, Finset.mem_erase, hrange x]
      obtain ⟨hv, hc⟩ := ih hinj hrange' (Finset.mem_insert_self r (C.erase q))
      simp only [shadowStates, hcov, ↓reduceIte, shadowHCost, hrC]
      refine ⟨⟨(mem_range_relocate_iff hq).2 (Or.inl rfl), hv⟩, ?_⟩
      change moveCost M s (relocate s q r) + _ = _
      rw [moveCost_relocate M hs hq, hc]

private theorem card_shadowSet {T : Finset α} {h : Nat} {q : α} (hq : q ∈ T) (hh : 1 ≤ h) :
    (shadowSet T h q).card = (T.card - 1).choose (h - 1) := by
  have hbij : (shadowSet T h q).card = ((T.erase q).powersetCard (h - 1)).card := by
    refine Finset.card_bij (fun C _ => C.erase q) ?_ ?_ ?_
    · intro C hC
      simp only [shadowSet, Finset.mem_filter, Finset.mem_powersetCard] at hC
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase q hC.1.1, by rw [Finset.card_erase_of_mem hC.2, hC.1.2]⟩
    · intro C₁ hC₁ C₂ hC₂ heq
      simp only [shadowSet, Finset.mem_filter] at hC₁ hC₂
      rw [← Finset.insert_erase hC₁.2, ← Finset.insert_erase hC₂.2, heq]
    · intro D hD
      rw [Finset.mem_powersetCard] at hD
      have hqD : q ∉ D := fun hmem => (Finset.mem_erase.1 (hD.1 hmem)).1 rfl
      refine ⟨insert q D, ?_, Finset.erase_insert hqD⟩
      simp only [shadowSet, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset_iff.2 ⟨hq, hD.1.trans (Finset.erase_subset q T)⟩, ?_⟩,
        Finset.mem_insert_self q D⟩
      rw [Finset.card_insert_of_notMem hqD, hD.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hq]

private theorem shadowStepSet_mem {S : Finset α} {h : Nat} {q r : α} (hrS : r ∈ S)
    {C : Finset α} (hC : C ∈ shadowSet S h q) :
    shadowStepSet C q r ∈ shadowSet S h r := by
  simp only [shadowSet, Finset.mem_filter, Finset.mem_powersetCard] at hC ⊢
  unfold shadowStepSet
  split_ifs with hrC
  · exact ⟨hC.1, hrC⟩
  · refine ⟨⟨Finset.insert_subset_iff.2 ⟨hrS, (Finset.erase_subset q C).trans hC.1.1⟩, ?_⟩,
      Finset.mem_insert_self r _⟩
    have hqnr : r ∉ C.erase q := fun hmem => hrC (Finset.erase_subset q C hmem)
    rw [Finset.card_insert_of_notMem hqnr, Finset.card_erase_of_mem hC.2, hC.1.2]
    have : 1 ≤ C.card := Finset.card_pos.2 ⟨q, hC.2⟩
    omega

private theorem shadowStepSet_involutive {S : Finset α} {h : Nat} {q r : α}
    {C : Finset α} (hC : C ∈ shadowSet S h q) :
    shadowStepSet (shadowStepSet C q r) r q = C := by
  have hqC : q ∈ C := (Finset.mem_filter.1 hC).2
  by_cases hrC : r ∈ C
  · simp only [shadowStepSet, hrC, hqC, ↓reduceIte]
  · have hqr : q ≠ r := fun h => hrC (h ▸ hqC)
    have hqnr : r ∉ C.erase q := fun hmem => hrC (Finset.erase_subset q C hmem)
    have hq_not_mem : q ∉ insert r (C.erase q) := fun hmem => by
      rcases Finset.mem_insert.1 hmem with rfl | hmem
      · exact hqr rfl
      · exact (Finset.mem_erase.1 hmem).1 rfl
    simp only [shadowStepSet, hrC, hq_not_mem, ↓reduceIte, Finset.erase_insert hqnr,
      Finset.insert_erase hqC]

/-- Exact combinatorial step sum: summing `shadowHCost` over all `h`-subsets of the `(k + 1)`-point
set `S` containing `q` gives `C(k - 1, h - 1) * pathLen M q rs`. -/
theorem sum_shadowHCost (S : Finset α) (hS : S.card = k + 1) {h : Nat} (hh1 : 1 ≤ h)
    {rs : List α} (hrs : ∀ r ∈ rs, r ∈ S) :
    ∀ {q : α}, q ∈ S →
      ∑ C ∈ shadowSet S h q, shadowHCost M C q rs = (k - 1).choose (h - 1) * pathLen M q rs := by
  induction rs with
  | nil => intro q _; simp only [shadowHCost, pathLen, Nat.mul_zero, Finset.sum_const_zero]
  | cons r rs ih =>
    intro q hqS
    have hrS := hrs r List.mem_cons_self
    have ih' := ih (fun x hx => hrs x (List.mem_cons_of_mem r hx)) hrS
    have hstep_sum :
        ∑ C ∈ shadowSet S h q, shadowHCost M (shadowStepSet C q r) r rs =
          ∑ C' ∈ shadowSet S h r, shadowHCost M C' r rs := by
      refine Finset.sum_nbij' (fun C => shadowStepSet C q r) (fun C' => shadowStepSet C' r q)
        (fun _ hC => shadowStepSet_mem hrS hC) (fun _ hC' => shadowStepSet_mem hqS hC')
        (fun _ hC => shadowStepSet_involutive hC) (fun _ hC' => shadowStepSet_involutive hC')
        fun _ _ => rfl
    have hsplit :
        ∑ C ∈ shadowSet S h q, shadowHCost M C q (r :: rs) =
          (∑ C ∈ shadowSet S h q, if r ∈ C then 0 else M.dist q r) +
            ∑ C ∈ shadowSet S h q, shadowHCost M (shadowStepSet C q r) r rs := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C _ => ?_
      simp only [shadowHCost, shadowStepSet]
      split_ifs <;> omega
    rw [hsplit, hstep_sum, ih']
    have hfirst :
        ∑ C ∈ shadowSet S h q, (if r ∈ C then 0 else M.dist q r) =
          (k - 1).choose (h - 1) * M.dist q r := by
      by_cases hrq : r = q
      · subst hrq
        have hzero : ∀ C ∈ shadowSet S h r, (if r ∈ C then 0 else M.dist r r) = 0 := fun C hC =>
          ite_eq_left (Finset.mem_filter.1 hC).2
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, M.dist_self, Nat.mul_zero]
      · have hfilt : (shadowSet S h q).filter (r ∉ ·) = shadowSet (S.erase r) h q := by
          ext C
          simp only [shadowSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
          tauto
        have hsum_ite :
            ∑ C ∈ shadowSet S h q, (if r ∈ C then 0 else M.dist q r) =
              ((shadowSet S h q).filter (r ∉ ·)).card * M.dist q r := by
          rw [Finset.sum_ite, Finset.sum_const_zero, Nat.zero_add, Finset.sum_const, smul_eq_mul]
        rw [hsum_ite, hfilt, card_shadowSet (Finset.mem_erase.2 ⟨Ne.symm hrq, hqS⟩) hh1,
          Finset.card_erase_of_mem hrS, hS]
        rfl
    rw [hfirst, pathLen, Nat.mul_add]

private noncomputable def shadowConfig {h : Nat} (C : Finset α) (hC : C.card = h) :
    Fin h → α :=
  fun j => ((C.equivFinOfCardEq hC).symm j).val

omit [DecidableEq α] in
private theorem shadowConfig_spec {h : Nat} {C : Finset α} (hC : C.card = h) :
    Function.Injective (shadowConfig C hC) ∧
      ∀ x, (∃ j, shadowConfig C hC j = x) ↔ x ∈ C := by
  refine ⟨Subtype.val_injective.comp (C.equivFinOfCardEq hC).symm.injective, fun x => ?_⟩
  constructor
  · rintro ⟨j, rfl⟩
    exact ((C.equivFinOfCardEq hC).symm j).property
  · intro hx
    refine ⟨C.equivFinOfCardEq hC ⟨x, hx⟩, ?_⟩
    simp only [shadowConfig, Equiv.symm_apply_apply]

omit [DecidableEq α] in
private theorem moveCost_le_dist_sum {h : Nat} (t₀ s₁ : Fin h → α) {S : Finset α} (z : α)
    (hs₁_inj : Function.Injective s₁) (hs₁S : ∀ j, s₁ j ∈ S) :
    moveCost M t₀ s₁ ≤ (∑ j : Fin h, M.dist (t₀ j) z) + ∑ x ∈ S, M.dist z x := by
  classical
  calc
    moveCost M t₀ s₁ ≤ ∑ j : Fin h, (M.dist (t₀ j) z + M.dist z (s₁ j)) :=
      Finset.sum_le_sum fun j _ => M.dist_triangle _ _ _
    _ = (∑ j : Fin h, M.dist (t₀ j) z) + ∑ j : Fin h, M.dist z (s₁ j) := Finset.sum_add_distrib
    _ ≤ (∑ j : Fin h, M.dist (t₀ j) z) + ∑ x ∈ S, M.dist z x := by
      refine Nat.add_le_add_left ?_ _
      rw [← Finset.sum_image (f := fun x => M.dist z x) (g := s₁) fun _ _ _ _ h => hs₁_inj h]
      exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun j _ => hs₁S j)

/-- Averaging over the `C(k, h - 1)` shadow schedules: from any `h`-server start `t₀`, on
`z :: rest` with requests in `S = insert z (image s₀)`, some valid offline `h`-server schedule
satisfies `C(k, h - 1) * cost ≤ C(k, h - 1) * initBound + C(k - 1, h - 1) * pathLen M z rest`. -/
theorem exists_shadowH_le {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) {h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (t₀ : Fin h → α)
    {rest : List α} (hrest : ∀ r ∈ rest, r ∈ insert z (Finset.univ.image s₀)) :
    ∃ offStates, (problem M h).ValidSchedule t₀ (z :: rest) offStates ∧
      k.choose (h - 1) * (problem M h).scheduleCost t₀ (z :: rest) offStates ≤
        k.choose (h - 1) *
            ((∑ j : Fin h, M.dist (t₀ j) z) +
              ∑ x ∈ insert z (Finset.univ.image s₀), M.dist z x) +
          (k - 1).choose (h - 1) * pathLen M z rest := by
  set S := insert z (Finset.univ.image s₀)
  have hS := card_insert_image hs₀ hz
  have hzS : z ∈ S := Finset.mem_insert_self _ _
  have hcard : (shadowSet S h z).card = k.choose (h - 1) := by
    rw [card_shadowSet hzS hh1, hS, Nat.add_sub_cancel]
  have hpos : 0 < (shadowSet S h z).card := by
    rw [hcard]
    exact Nat.choose_pos (by omega)
  obtain ⟨C₀, hC₀mem, hC₀min⟩ :=
    Finset.exists_min_image (shadowSet S h z) (fun C => shadowHCost M C z rest)
      (Finset.card_pos.1 hpos)
  have hC₀ : C₀ ⊆ S ∧ C₀.card = h ∧ z ∈ C₀ := by
    simpa only [shadowSet, Finset.mem_filter, Finset.mem_powersetCard, and_assoc] using hC₀mem
  obtain ⟨hinj, hrange⟩ := shadowConfig_spec hC₀.2.1
  set s₁ := shadowConfig C₀ hC₀.2.1
  obtain ⟨hv, hc⟩ := shadowStates_spec_set M (rs := rest) hinj hrange hC₀.2.2
  refine ⟨s₁ :: shadowStates s₁ z rest, ⟨(hrange z).2 hC₀.2.2, hv⟩, ?_⟩
  change k.choose (h - 1) * (moveCost M t₀ s₁ + (problem M h).scheduleCost s₁ rest _) ≤ _
  rw [hc, Nat.mul_add]
  have hinit := Nat.mul_le_mul_left (k.choose (h - 1))
    (moveCost_le_dist_sum M t₀ s₁ z hinj fun j => hC₀.1 ((hrange (s₁ j)).1 ⟨j, rfl⟩))
  have havg : k.choose (h - 1) * shadowHCost M C₀ z rest ≤
      (k - 1).choose (h - 1) * pathLen M z rest := by
    rw [← sum_shadowHCost M S hS hh1 hrest hzS, ← hcard]
    calc
      (shadowSet S h z).card * shadowHCost M C₀ z rest
        = ∑ _C ∈ shadowSet S h z, shadowHCost M C₀ z rest := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ C ∈ shadowSet S h z, shadowHCost M C z rest :=
          Finset.sum_le_sum fun C hC => hC₀min C hC
  exact Nat.add_le_add hinit havg

end GeneralShadow

/-! ### The general `(k, h)` lower bound -/

/-- **Manasse–McGeoch–Sleator lower bound, general `(k, h)` rational form**
([ManasseMcGeochSleator1990], Theorem 6): let `s₀` place `k` online servers on distinct points and
let `z` be a further point. For every `1 ≤ h ≤ k`, every offline initial configuration `t₀`, every
deterministic online `k`-server strategy `A`, every rational ratio `p / q < k / (k - h + 1)`, and
every additive constant `b`, some request sequence and valid `h`-server offline schedule from `t₀`
satisfy `p * OPT_h + b < q * cost_A`. -/
theorem exists_ratio_violation_kh {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) {h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (t₀ : Fin h → α)
    (A : DetStrategy (problem M k)) {p q : Nat} (hpq : p * (k - h + 1) < k * q) (b : Nat) :
    ∃ reqs offStates, (problem M h).ValidSchedule t₀ reqs offStates ∧
      p * (problem M h).scheduleCost t₀ reqs offStates + b < q * A.cost s₀ reqs := by
  classical
  have hk : 0 < k := Nat.lt_of_lt_of_le hh1 hhk
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun hq0 => by subst hq0; omega
  set S := insert z (Finset.univ.image s₀)
  have hS := card_insert_image hs₀ hz
  have hs₀S : ∀ i, s₀ i ∈ S := fun i => ((range_iff_insert_image hz (s₀ i)).1 ⟨i, rfl⟩).1
  have hu : uncovered S z s₀ = z := by
    obtain ⟨h1, h2⟩ := uncovered_spec hS z s₀
    exact uncovered_unique hS hs₀ hs₀S h1 (Finset.mem_insert_self _ _) h2 hz
  set N := k.choose (h - 1)
  set K := (k - 1).choose (h - 1)
  have hNpos : 0 < N := Nat.choose_pos (by omega)
  have hbinom : K * k = N * (k - h + 1) := by
    have hmul := Nat.choose_mul_succ_eq (k - 1) (h - 1)
    have hk1 : k - 1 + 1 = k := by omega
    have hkh : k - (h - 1) = k - h + 1 := by omega
    rwa [hk1, hkh] at hmul
  set I := (∑ j : Fin h, M.dist (t₀ j) z) + ∑ x ∈ S, M.dist z x
  set D := N * (k - h + 1)
  set n := p * (k * q * (N * I) + D * b) + b
  set reqs := (lazify M A).adaptiveRequests (uncovered S z) s₀ (n + 1)
  have hmem : ∀ r ∈ reqs, r ∈ S := fun r hr =>
    (lazify M A).mem_adaptiveRequests (Q := (· ∈ S))
      (fun {_} _ => (uncovered_spec hS z _).1) trivial hr
  have hhead : reqs = z :: reqs.tail := congrArg (· :: reqs.tail) hu
  obtain ⟨off, hv, hoff⟩ := exists_shadowH_le M hs₀ hz hh1 hhk t₀ (rest := reqs.tail)
    fun r hr => hmem r (List.mem_of_mem_tail hr)
  rw [← hhead] at hv hoff
  obtain ⟨h1, h2⟩ := lazy_costFrom_ge M hS z A (n + 1) (A.init s₀) s₀
    (A.valid_init trivial).1 hs₀ hs₀S
  rw [hu] at h1
  have hA := ((lazify M A).cost_eq_costFrom trivial reqs).symm.trans_le (cost_lazify_le M A s₀ reqs)
  refine ⟨reqs, off, hv, ?_⟩
  set O := (problem M h).scheduleCost t₀ reqs off
  set C := A.cost s₀ reqs
  have hO : N * O ≤ N * I + K * C := hoff.trans (Nat.add_le_add_left (Nat.mul_le_mul_left K
    (h1.trans hA)) _)
  have hqO : k * q * (N * O) ≤ k * q * (N * I) + D * (q * C) := by
    have hmul := Nat.mul_le_mul_left (k * q) hO
    rw [Nat.mul_add] at hmul
    refine hmul.trans_eq ?_
    congr 1
    calc
      k * q * (K * C) = (K * k) * (q * C) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q K C, ← Nat.mul_assoc, Nat.mul_comm k K]
      _ = D * (q * C) := by rw [hbinom]
  have hpO : (p * (k - h + 1) + 1) * (N * O) ≤ k * q * (N * O) :=
    Nat.mul_le_mul_right (N * O) hpq
  by_contra hcon
  have hqC : q * C ≤ p * O + b := Nat.le_of_not_lt hcon
  have hD : D * (q * C) ≤ D * (p * O + b) := Nat.mul_le_mul_left D hqC
  have hNO : N * O ≤ k * q * (N * I) + D * b := by
    have h1' : (p * (k - h + 1) + 1) * (N * O) = p * (D * O) + N * O := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc p (k - h + 1) (N * O),
        Nat.mul_left_comm (k - h + 1) N O, ← Nat.mul_assoc N (k - h + 1) O]
    have h2' : D * (p * O + b) = p * (D * O) + D * b := by
      rw [Nat.mul_add, Nat.mul_left_comm D p O]
    omega
  have hO_le : O ≤ k * q * (N * I) + D * b := (Nat.le_mul_of_pos_left O hNpos).trans hNO
  have hn_le : n + 1 ≤ C := h2.trans hA
  have hqn : n + 1 ≤ q * C := hn_le.trans (Nat.le_mul_of_pos_left C hqpos)
  have hp_le : p * O ≤ p * (k * q * (N * I) + D * b) := Nat.mul_le_mul_left p hO_le
  omega

/-- From `k` distinct initial positions avoiding some further point, no deterministic online
`k`-server strategy achieves competitive ratio `c` against `h` offline servers (`1 ≤ h ≤ k`) when
`c * (k - h + 1) < k`, whatever the additive constant `b`. -/
theorem not_competitive_kh_of_lt {s₀ : Fin k → α} (hs₀ : Function.Injective s₀) {z : α}
    (hz : ∀ i, s₀ i ≠ z) {h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (t₀ : Fin h → α)
    (A : DetStrategy (problem M k)) {c : Nat} (hc : c * (k - h + 1) < k) (b : Nat) :
    ¬ ∀ reqs offStates, (problem M h).ValidSchedule t₀ reqs offStates →
      A.cost s₀ reqs ≤ c * (problem M h).scheduleCost t₀ reqs offStates + b := by
  intro hcomp
  obtain ⟨reqs, off, hv, hlt⟩ := exists_ratio_violation_kh M hs₀ hz hh1 hhk t₀ A (p := c) (q := 1)
    (by simpa only [Nat.mul_one] using hc) b
  exact Nat.not_le_of_gt (by simpa only [Nat.one_mul] using hlt) (hcomp reqs off hv)

/-- On any metric with `k + 1` distinct points, no deterministic online `k`-server strategy
achieves competitive ratio `c` against `h` offline servers (`1 ≤ h ≤ k`) across arbitrary initial
configurations when `c * (k - h + 1) < k`. -/
theorem not_isCompetitiveAnyInit_kh_of_lt {s : Fin (k + 1) → α} (hs : Function.Injective s)
    {h : Nat} (hh1 : 1 ≤ h) (hhk : h ≤ k) (A : DetStrategy (problem M k)) {c : Nat}
    (hc : c * (k - h + 1) < k) (b : Nat) :
    ¬ ∀ s₀ t₀ reqs offStates, (problem M h).ValidSchedule t₀ reqs offStates →
      A.cost s₀ reqs ≤ c * (problem M h).scheduleCost t₀ reqs offStates + b := by
  intro hcomp
  refine not_competitive_kh_of_lt M (s₀ := s ∘ Fin.castSucc) (hs.comp (Fin.castSucc_injective k))
    (z := s (Fin.last k)) (fun i hi => (Fin.castSucc_lt_last i).ne (hs hi)) hh1 hhk
    (fun j => s (Fin.castLE (Nat.le_succ_of_le hhk) j)) A hc b ?_
  exact hcomp _ _

end Cslib.DataStructure.KServer
