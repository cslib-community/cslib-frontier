/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.DijkstraRing.Defs
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deadlock-freedom, circulation, and finite stabilization of Dijkstra's `K`-state token ring

This module proves deadlock-freedom, the two-plateau characterization of legitimate configurations,
closure under both daemons, exact `n`-step round-robin token circulation, and worst-case
finite-horizon convergence and self-stabilization for Dijkstra's `K`-state token ring under both
the simultaneous atomic-subset model (`dijkstraDistRing n K`, for `2 ≤ n ≤ K`) and the central
daemon (`dijkstraRing n K`, for `2 ≤ n`, `2 ≤ K`, `n - 1 ≤ K`, Note 1 on p. 644 of
[Dijkstra][Dijkstra1974]), using a discrepancy potential bounding steps between firings of the
bottom machine `0`.

## Main results

* `Cslib.Distributed.SelfStabilization.exists_dijkstraPrivileged`,
  `Cslib.Distributed.SelfStabilization.dijkstraRing_not_isTerminal`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing_not_isTerminal`: deadlock-freedom on every
  configuration.
* `Cslib.Distributed.SelfStabilization.dijkstraPrivilegedSet_eq_singleton_iff`,
  `Cslib.Distributed.SelfStabilization.dijkstraPrivilegedSet_tokenConfig`,
  `Cslib.Distributed.SelfStabilization.dijkstraPrivilegedSet_step_of_eq_singleton`: explicit
  two-plateau characterization of unique-privilege configurations and one-step clockwise rotation
  of the privilege from `p` to `p + 1`.
* `Cslib.Distributed.SelfStabilization.dijkstraRing_legitimate_closed`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing_tr_iff_dijkstraRing_of_legitimate`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing_legitimate_closed`,
  `Cslib.Distributed.SelfStabilization.dijkstraRing_token_circulates`: closure of
  `DijkstraLegitimate` under central and simultaneous atomic-subset transitions, their coincidence
  on legitimate configurations, and exact `n`-step round-robin token circulation.
* `Cslib.Distributed.SelfStabilization.dijkstraDistRing_mTr_legitimate_of_le`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing_selfStabilizing_of_le`,
  `Cslib.Distributed.SelfStabilization.dijkstraRing_mTr_legitimate_of_le`: original explicit
  `K * (n * (n - 1) / 2) + K` stabilization bounds for `2 ≤ n ≤ K` in the simultaneous
  atomic-subset and central-daemon models.
* `Cslib.Distributed.SelfStabilization.dijkstraRing_selfStabilizing_of_pred_le`: central-daemon
  self-stabilization for `n - 1 ≤ K` ([Dijkstra][Dijkstra1974], p. 644, Note 1).

## References

* [E. W. Dijkstra, *Self-stabilization in Spite of Distributed Control* (EWD391)][Dijkstra1973]
* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

open Cslib

/-! ### Modular `Fin` arithmetic helpers and deadlock-freedom -/

private theorem fin_add_one_val {n : ℕ} [NeZero n] (x : Fin n) :
    (x + 1).val = if x.val + 1 = n then 0 else x.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem fin_add_one_ne_self {K : ℕ} [NeZero K] (hK : 2 ≤ K) (x : Fin K) :
    x + 1 ≠ x := fun h => by
  have hval := congrArg Fin.val h
  rw [fin_add_one_val] at hval
  split_ifs at hval <;> omega

private theorem eq_of_unprivileged_range {n K : ℕ} [NeZero n]
    {s : Fin n → Fin K} {a b : ℕ} (ha : a < n)
    (hunpriv : ∀ i : Fin n, a < i.val → i.val < b → ¬ dijkstraPrivileged s i) :
    ∀ i : Fin n, a ≤ i.val → i.val < b → s i = s ⟨a, ha⟩ := by
  intro ⟨k, hkn⟩ hka hkb
  dsimp only at hka hkb
  obtain ⟨d, rfl⟩ : ∃ d, k = a + d := ⟨k - a, by omega⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    have hnz : a + (d + 1) ≠ 0 := by omega
    have hnot := hunpriv ⟨a + (d + 1), hkn⟩ (by dsimp only; omega) hkb
    simp only [dijkstraPrivileged, hnz, ↓reduceIte, not_not] at hnot
    have hsub : (⟨a + (d + 1), hkn⟩ : Fin n) - 1 = ⟨a + d, by omega⟩ :=
      Fin.ext (by
        rw [Fin.val_sub_one_of_ne_zero (mt (congrArg Fin.val) hnz)]
        dsimp only
        omega)
    rw [hsub] at hnot
    exact hnot.trans (ih (by omega) (by omega) (by omega))

/-- Every ring configuration has at least one privileged machine: if no machine `i > 0` differs
from its left neighbour, then all machines equal `s 0`, so bottom machine `0` is privileged. -/
theorem exists_dijkstraPrivileged {n K : ℕ} [NeZero n] (s : Fin n → Fin K) :
    ∃ i : Fin n, dijkstraPrivileged s i := by
  by_cases hall : ∀ i : Fin n, 0 < i.val → ¬ dijkstraPrivileged s i
  · refine ⟨0, ?_⟩
    have hconst := eq_of_unprivileged_range (b := n) (NeZero.pos n) fun i hi _ => hall i hi
    simp only [dijkstraPrivileged, Fin.val_zero, ↓reduceIte]
    exact (hconst ((0 : Fin n) - 1) (Nat.zero_le _) ((0 : Fin n) - 1).isLt).symm
  · push Not at hall
    obtain ⟨i, _, hi⟩ := hall
    exact ⟨i, hi⟩

/-- Dijkstra's `K`-state ring has no terminal configurations under a central daemon. -/
theorem dijkstraRing_not_isTerminal {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) : ¬ (dijkstraRing n K).IsTerminal s := by
  intro hterm
  obtain ⟨i, hi⟩ := exists_dijkstraPrivileged s
  exact hterm i (dijkstraStep s i) ⟨hi, rfl⟩

/-- Dijkstra's `K`-state ring has no terminal configurations in the simultaneous atomic-subset
transition system `dijkstraDistRing n K`. -/
theorem dijkstraDistRing_not_isTerminal {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) : ¬ (dijkstraDistRing n K).IsTerminal s := by
  intro hterm
  obtain ⟨i, hi⟩ := exists_dijkstraPrivileged s
  exact hterm {i} (dijkstraDistStep s {i}) ⟨Finset.singleton_nonempty i, by simp [hi], rfl⟩

/-! ### Plateau characterization, closure, and round-robin circulation -/

/-- Explicit characterization of configurations whose unique privileged machine is `p`:
constant configurations when `p = 0`, and two-plateau configurations jumping at `p` when `p > 0`. -/
theorem dijkstraPrivilegedSet_eq_singleton_iff {n K : ℕ} [NeZero n]
    (s : Fin n → Fin K) (p : Fin n) :
    dijkstraPrivilegedSet s = {p} ↔
      (if p.val = 0 then
        ∀ j : Fin n, s j = s 0
      else
        s p ≠ s 0 ∧ (∀ j : Fin n, j.val < p.val → s j = s 0) ∧
          (∀ j : Fin n, p.val ≤ j.val → s j = s p)) := by
  constructor
  · intro heq
    have hmem (i : Fin n) : dijkstraPrivileged s i ↔ i = p := by
      simpa [dijkstraPrivilegedSet] using Finset.ext_iff.mp heq i
    split_ifs with hp0
    · exact fun j => eq_of_unprivileged_range (b := n) (NeZero.pos n)
        (fun i hi _ hpriv => by
          have := congrArg Fin.val ((hmem i).mp hpriv)
          omega)
        j (Nat.zero_le _) j.isLt
    · have hlt := eq_of_unprivileged_range (b := p.val) (NeZero.pos n)
        fun i _ hil hpriv => Nat.ne_of_lt hil (congrArg Fin.val ((hmem i).mp hpriv))
      have hge := eq_of_unprivileged_range (b := n) p.isLt
        fun i hig _ hpriv => Nat.ne_of_gt hig (congrArg Fin.val ((hmem i).mp hpriv))
      have hp_priv : s p ≠ s (p - 1) := by
        simpa only [dijkstraPrivileged, hp0, ↓reduceIte] using (hmem p).mpr rfl
      have hp_pred : s (p - 1) = s 0 :=
        hlt (p - 1) (Nat.zero_le _) (by
          rw [Fin.val_sub_one_of_ne_zero (mt (congrArg Fin.val) hp0)]
          omega)
      exact ⟨hp_pred ▸ hp_priv, fun j hj => hlt j (Nat.zero_le _) hj, fun j hj => hge j hj j.isLt⟩
  · intro hplat
    ext i
    simp only [dijkstraPrivilegedSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    split_ifs at hplat with hp0
    · obtain rfl : p = 0 := Fin.ext hp0
      by_cases hi0 : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        simp [dijkstraPrivileged, hplat]
      · have hi_ne : i ≠ 0 := fun h => hi0 (by
          rw [h]
          rfl)
        simp [dijkstraPrivileged, hi0, hi_ne, hplat]
    · obtain ⟨hne, hlt, hge⟩ := hplat
      by_cases hi0 : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        have hlast : s ((0 : Fin n) - 1) = s p :=
          hge _ (by
            rw [fin_sub_one_val_zero]
            have := p.isLt
            omega)
        simp only [dijkstraPrivileged, Fin.val_zero, ↓reduceIte, hlast,
          show (0 : Fin n) ≠ p from fun h => hp0 (h ▸ rfl), iff_false]
        exact hne.symm
      · have hleft_val : (i - 1).val = i.val - 1 :=
          Fin.val_sub_one_of_ne_zero (mt (congrArg Fin.val) hi0)
        by_cases hip : i = p
        · subst hip
          simp only [dijkstraPrivileged, hi0, ↓reduceIte, iff_true,
            hlt (i - 1) (by omega)]
          exact hne
        · simp only [dijkstraPrivileged, hi0, ↓reduceIte, hip, iff_false, not_not]
          by_cases hilt : i.val < p.val
          · rw [hlt i hilt, hlt (i - 1) (by omega)]
          · have hne_val : i.val ≠ p.val := fun h => hip (Fin.ext h)
            rw [hge i (by omega), hge (i - 1) (by omega)]

/-- Every canonical plateau configuration `dijkstraTokenConfig n K p c` has `p` as its unique
privileged machine when `2 ≤ K`. -/
theorem dijkstraPrivilegedSet_tokenConfig {n K : ℕ} [NeZero n] [NeZero K]
    (hK : 2 ≤ K) (p : Fin n) (c : Fin K) :
    dijkstraPrivilegedSet (dijkstraTokenConfig n K p c) = {p} := by
  rw [dijkstraPrivilegedSet_eq_singleton_iff]
  have hzero_val : (0 : Fin n).val = 0 := rfl
  split_ifs with hp0
  · intro j
    simp [dijkstraTokenConfig, hp0]
  · have hpos : 0 < p.val := Nat.pos_of_ne_zero hp0
    refine ⟨?_, ?_, ?_⟩
    · simp only [dijkstraTokenConfig, hp0, ↓reduceIte, lt_irrefl, hzero_val, hpos, ne_eq]
      exact (fin_add_one_ne_self hK c).symm
    · intro j hj
      simp [dijkstraTokenConfig, hp0, hj, hpos]
    · intro j hj
      have hnot_lt : ¬ j.val < p.val := Nat.not_lt.mpr hj
      simp [dijkstraTokenConfig, hp0, hnot_lt]

/-- Firing the unique privileged machine `p` in a legitimate configuration transfers the unique
privilege to `p + 1` ([Dijkstra][Dijkstra1974], p. 644). -/
theorem dijkstraPrivilegedSet_step_of_eq_singleton {n K : ℕ} [NeZero n] [NeZero K]
    (hK : 2 ≤ K) {s : Fin n → Fin K} {p : Fin n}
    (hs : dijkstraPrivilegedSet s = {p}) :
    dijkstraPrivilegedSet (dijkstraStep s p) = {p + 1} := by
  have hplat := (dijkstraPrivilegedSet_eq_singleton_iff s p).mp hs
  rw [dijkstraPrivilegedSet_eq_singleton_iff]
  by_cases hp0 : p.val = 0
  · simp only [hp0, ↓reduceIte] at hplat
    obtain rfl : p = 0 := Fin.ext hp0
    by_cases hn1 : n = 1
    · simp only [show ((0 : Fin n) + 1).val = 0 by simp [hn1], ↓reduceIte]
      intro j
      exact congrArg _ (Fin.ext (by
        have := j.isLt
        omega))
    · have hr_val : ((0 : Fin n) + 1).val = 1 := by
        rw [fin_add_one_val]
        simp [show 1 ≠ n by omega]
      simp only [hr_val, Nat.one_ne_zero, ↓reduceIte]
      have hs'0 : dijkstraStep s 0 0 = s 0 + 1 := by simp [dijkstraStep, dijkstraNextVal]
      have hs'_pos (j : Fin n) (hj : 0 < j.val) : dijkstraStep s 0 j = s 0 := by
        rw [dijkstraStep, Function.update_of_ne (fun h => by simp [h] at hj), hplat j]
      refine ⟨?_, fun j hj => congrArg _ (Fin.ext (by omega)), fun j hj => by
        rw [hs'_pos j (by omega), hs'_pos (0 + 1) (by omega)]⟩
      rw [hs'0, hs'_pos (0 + 1) (by omega)]
      exact (fin_add_one_ne_self hK (s 0)).symm
  · simp only [hp0, ↓reduceIte] at hplat
    obtain ⟨hne, hlt, hge⟩ := hplat
    have hnext_p : dijkstraNextVal s p = s 0 := by
      simp only [dijkstraNextVal, hp0, ↓reduceIte]
      exact hlt (p - 1) (by
        rw [Fin.val_sub_one_of_ne_zero (mt (congrArg Fin.val) hp0)]
        omega)
    have hs'_lt (j : Fin n) (hj : j.val ≤ p.val) : dijkstraStep s p j = s 0 := by
      by_cases hjp : j = p
      · rw [hjp, dijkstraStep, Function.update_self, hnext_p]
      · rw [dijkstraStep, Function.update_of_ne hjp,
          hlt j (Nat.lt_of_le_of_ne hj fun h => hjp (Fin.ext h))]
    have hs'_gt (j : Fin n) (hj : p.val < j.val) : dijkstraStep s p j = s p := by
      rw [dijkstraStep, Function.update_of_ne (fun h => Nat.ne_of_gt hj (congrArg Fin.val h)),
        hge j (Nat.le_of_lt hj)]
    by_cases hlast : p.val + 1 = n
    · simp only [show (p + 1).val = 0 by simp [fin_add_one_val, hlast], ↓reduceIte]
      intro j
      rw [hs'_lt j (by
        have := j.isLt
        omega), hs'_lt 0 (Nat.zero_le _)]
    · have hr_val : (p + 1).val = p.val + 1 := by simp [fin_add_one_val, hlast]
      simp only [hr_val, Nat.succ_ne_zero, ↓reduceIte]
      refine ⟨?_, fun j hj => by rw [hs'_lt j (by omega), hs'_lt 0 (Nat.zero_le _)],
        fun j hj => by rw [hs'_gt j (by omega), hs'_gt (p + 1) (by omega)]⟩
      rw [hs'_gt (p + 1) (by omega), hs'_lt 0 (Nat.zero_le _)]
      exact hne

private theorem eq_of_privileged_of_eq_singleton {n K : ℕ} [NeZero n] {s : Fin n → Fin K}
    {p i : Fin n} (hs : dijkstraPrivilegedSet s = {p}) (hi : dijkstraPrivileged s i) : i = p := by
  rw [← Finset.mem_singleton, ← hs]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩

/-- Closure of `DijkstraLegitimate n K` under central-daemon transitions (`2 ≤ K`). -/
theorem dijkstraRing_legitimate_closed {n K : ℕ} [NeZero n] [NeZero K] (hK : 2 ≤ K)
    {s s' : Fin n → Fin K} {i : Fin n}
    (hs : s ∈ DijkstraLegitimate n K) (htr : (dijkstraRing n K).Tr s i s') :
    s' ∈ DijkstraLegitimate n K := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs
  obtain ⟨hpriv, rfl⟩ := htr
  obtain rfl := eq_of_privileged_of_eq_singleton hp hpriv
  simp [DijkstraLegitimate, dijkstraPrivilegedSet_step_of_eq_singleton hK hp]

/-- On `DijkstraLegitimate n K`, simultaneous atomic-subset transitions (`dijkstraDistRing`)
coincide with central-daemon transitions (`dijkstraRing`) since only one machine is privileged. -/
theorem dijkstraDistRing_tr_iff_dijkstraRing_of_legitimate {n K : ℕ} [NeZero n] [NeZero K]
    {s s' : Fin n → Fin K} (hs : s ∈ DijkstraLegitimate n K) (S : Finset (Fin n)) :
    (dijkstraDistRing n K).Tr s S s' ↔ ∃ i, S = {i} ∧ (dijkstraRing n K).Tr s i s' := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs
  constructor
  · rintro ⟨hne, hpriv, rfl⟩
    obtain rfl : S = {p} := hne.subset_singleton_iff.mp fun i hi =>
      Finset.mem_singleton.mpr (eq_of_privileged_of_eq_singleton hp (hpriv i hi))
    exact ⟨p, rfl, hpriv p (Finset.mem_singleton_self p), dijkstraDistStep_singleton s p⟩
  · rintro ⟨i, rfl, htr⟩
    exact (dijkstraRing_tr_iff_distRing_singleton s i s').mp htr

/-- Original closure theorem for the simultaneous atomic-subset model: `DijkstraLegitimate n K` is
closed under `dijkstraDistRing n K` transitions when `2 ≤ K`. -/
theorem dijkstraDistRing_legitimate_closed {n K : ℕ} [NeZero n] [NeZero K] (hK : 2 ≤ K)
    {s s' : Fin n → Fin K} {S : Finset (Fin n)}
    (hs : s ∈ DijkstraLegitimate n K) (htr : (dijkstraDistRing n K).Tr s S s') :
    s' ∈ DijkstraLegitimate n K := by
  obtain ⟨i, _, htr'⟩ := (dijkstraDistRing_tr_iff_dijkstraRing_of_legitimate hs S).mp htr
  exact dijkstraRing_legitimate_closed hK hs htr'

/-- Round-robin token circulation: along any multistep execution from a legitimate configuration
with unique privilege at `p`, the `k`-th step fires `(p + k) mod n` and the final configuration has
unique privilege at `(p + μs.length) mod n`. In particular, over any `n` consecutive steps every
machine fires once. -/
theorem dijkstraRing_token_circulates {n K : ℕ} [NeZero n] [NeZero K] (hK : 2 ≤ K)
    {s s' : Fin n → Fin K} {p : Fin n} {μs : List (Fin n)}
    (hs : dijkstraPrivilegedSet s = {p}) (hmtr : (dijkstraRing n K).MTr s μs s') :
    dijkstraPrivilegedSet s' =
        {⟨(p.val + μs.length) % n, Nat.mod_lt _ (NeZero.pos n)⟩} ∧
      ∀ k (hk : k < μs.length),
        μs[k] = ⟨(p.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  induction hmtr generalizing p with
  | refl =>
    refine ⟨?_, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
    simpa [Nat.mod_eq_of_lt p.isLt] using hs
  | @stepL s₁ i s₂ μs s₃ htr _ ih =>
    obtain ⟨hpriv, rfl⟩ := htr
    obtain rfl := eq_of_privileged_of_eq_singleton hs hpriv
    obtain ⟨hfinal, hsteps⟩ := ih (dijkstraPrivilegedSet_step_of_eq_singleton hK hs)
    have hr_mod : ∀ m, ((i + 1).val + m) % n = (i.val + (m + 1)) % n := fun m => by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc,
        Nat.add_comm 1 m]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hfinal]
      congr 1
      ext
      exact hr_mod μs.length
    · rcases k with _ | k
      · simp [Nat.mod_eq_of_lt i.isLt]
      · rw [List.getElem_cons_succ, hsteps k (Nat.succ_lt_succ_iff.mp hk)]
        ext
        exact hr_mod k

private theorem fin_sub_one_zero_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (0 : Fin n) - 1 ≠ 0 := fun h => by
  have hv := congrArg Fin.val h
  rw [fin_sub_one_val_zero, Fin.val_zero] at hv
  omega

private theorem dijkstraRing_mTr_to_distRing {n K : ℕ} [NeZero n] [NeZero K]
    {s s' : Fin n → Fin K} {μs : List (Fin n)}
    (hmtr : (dijkstraRing n K).MTr s μs s') :
    (dijkstraDistRing n K).MTr s (μs.map fun i => {i}) s' := by
  induction hmtr with
  | refl => exact .refl
  | stepL htr _ ih =>
    exact .stepL ((dijkstraRing_tr_iff_distRing_singleton _ _ _).mp htr) ih

/-! ### Discrepancy potential and worst-case finite stabilization -/

private def dijkstraPotential {n K : ℕ} [NeZero n] (s : Fin n → Fin K) : ℕ :=
  ∑ i : Fin n, if 0 < i.val ∧ s i ≠ s (i - 1) then n - i.val else 0

private theorem dijkstraPotential_le {n K : ℕ} [NeZero n] (s : Fin n → Fin K) :
    dijkstraPotential s ≤ n * (n - 1) / 2 := by
  let rev : Fin n → Fin n := fun i =>
    ⟨if i.val = 0 then 0 else n - i.val, by split_ifs <;> omega⟩
  have hbij : Function.Bijective rev := by
    refine (Fintype.bijective_iff_injective_and_card rev).mpr ⟨fun i j hij => ?_, rfl⟩
    have hval := congrArg Fin.val hij
    simp only [rev] at hval
    ext
    split_ifs at hval <;> omega
  have hle : dijkstraPotential s ≤ ∑ i : Fin n, (rev i).val := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [rev]
    split_ifs <;> omega
  have hsum : ∑ i : Fin n, (rev i).val = ∑ j : Fin n, j.val :=
    Fintype.sum_bijective rev hbij _ _ fun _ => rfl
  have hrange : 2 * ∑ j : Fin n, j.val = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) n, Nat.mul_comm 2, Finset.sum_range_id_mul_two]
  omega

private theorem dijkstraPotential_distStep_le {n K : ℕ} [NeZero n] [NeZero K]
    {s s' : Fin n → Fin K} {S : Finset (Fin n)}
    (htr : (dijkstraDistRing n K).Tr s S s') (h0 : (0 : Fin n) ∉ S) :
    dijkstraPotential s' + S.card ≤ dijkstraPotential s := by
  obtain ⟨_, hpriv, rfl⟩ := htr
  let d (u : Fin n → Fin K) (k : ℕ) : ℕ :=
    if hk : 0 < k ∧ k < n then if u ⟨k, hk.2⟩ ≠ u (⟨k, hk.2⟩ - 1) then 1 else 0 else 0
  let inS (k : ℕ) : ℕ :=
    if hk : k < n then (if (⟨k, hk⟩ : Fin n) ∈ S then 1 else 0) else 0
  have hinS0 : inS 0 = 0 := by
    simp [inS, NeZero.pos n, show (⟨0, NeZero.pos n⟩ : Fin n) = 0 from rfl, h0]
  have hpt : ∀ k < n, d (dijkstraDistStep s S) k + inS k ≤ d s k + inS (k - 1) := by
    intro k hkn
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [d]
    have hk_sub : k - 1 < n := by omega
    let ik : Fin n := ⟨k, hkn⟩
    let ik_prev : Fin n := ⟨k - 1, hk_sub⟩
    have hik_nz : ik.val ≠ 0 := by
      dsimp [ik]
      omega
    have hleft_eq : ik - 1 = ik_prev :=
      Fin.ext (Fin.val_sub_one_of_ne_zero (mt (congrArg Fin.val) hik_nz))
    simp only [d, inS, hk_pos, hkn, hk_sub, and_self, ↓reduceDIte]
    change (if dijkstraDistStep s S ik ≠ dijkstraDistStep s S (ik - 1) then 1 else 0) +
        (if ik ∈ S then 1 else 0) ≤
      (if s ik ≠ s (ik - 1) then 1 else 0) + (if ik_prev ∈ S then 1 else 0)
    rw [hleft_eq]
    by_cases hik : ik ∈ S
    · have hp_ik : s ik ≠ s ik_prev := by
        simpa only [dijkstraPrivileged, hik_nz, ↓reduceIte, hleft_eq] using hpriv ik hik
      have hstep_ik : dijkstraDistStep s S ik = s ik_prev := by
        simp [dijkstraDistStep, hik, dijkstraNextVal, hik_nz, hleft_eq]
      by_cases hprev : ik_prev ∈ S
      · simp only [hik, hprev, ↓reduceIte, hp_ik, ne_eq, not_false_eq_true]
        split_ifs <;> omega
      · simp [hstep_ik,
          show dijkstraDistStep s S ik_prev = s ik_prev by simp [dijkstraDistStep, hprev],
          hik, hprev, hp_ik]
    · by_cases hprev : ik_prev ∈ S
      · simp only [hik, hprev, ↓reduceIte]
        split_ifs <;> omega
      · simp [dijkstraDistStep, hik, hprev]
  have hphi_eq (u : Fin n → Fin K) :
      dijkstraPotential u = ∑ k ∈ Finset.range n, (n - k) * d u k := by
    rw [dijkstraPotential, ← Fin.sum_univ_eq_sum_range (fun k => (n - k) * d u k) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi0 : 0 < i.val
    · by_cases hne : u i = u (i - 1) <;> simp [d, hi0, i.isLt, hne]
    · simp [d, hi0]
  have hcard_eq : S.card = ∑ k ∈ Finset.range n, inS k := by
    rw [← Fin.sum_univ_eq_sum_range inS n]
    simp [inS]
  have htele : ∀ (N : ℕ) (f : ℕ → ℕ), f 0 = 0 →
      ∑ k ∈ Finset.range N, (N - k) * f (k - 1) + ∑ k ∈ Finset.range N, f k =
        ∑ k ∈ Finset.range N, (N - k) * f k := by
    rintro (_ | m) f hf
    · simp
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ m, Finset.sum_range_succ _ m]
    simp only [Nat.add_sub_add_right, Nat.add_sub_cancel, Nat.zero_sub, hf, mul_zero, add_zero,
      show m + 1 - m = 1 by omega, one_mul, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show m + 1 - k = m - k + 1 by
      have := Finset.mem_range.mp hk
      omega]
    ring
  have hwsum := Finset.sum_le_sum fun k (hk : k ∈ Finset.range n) =>
    Nat.mul_le_mul_left (n - k) (hpt k (Finset.mem_range.mp hk))
  simp only [mul_add, Finset.sum_add_distrib, ← hphi_eq] at hwsum
  have := htele n inS hinS0
  omega

private def bottomSteps {n : ℕ} [NeZero n] (μs : List (Finset (Fin n))) : ℕ :=
  (μs.filter fun S => decide ((0 : Fin n) ∈ S)).length

private theorem bottomSteps_append {n : ℕ} [NeZero n] (l₁ l₂ : List (Finset (Fin n))) :
    bottomSteps (l₁ ++ l₂) = bottomSteps l₁ + bottomSteps l₂ := by
  simp [bottomSteps, List.filter_append]

private theorem mTr_length_le_of_bottomSteps {n K : ℕ} [NeZero n] [NeZero K]
    {s s' : Fin n → Fin K} {μs : List (Finset (Fin n))}
    (hmtr : (dijkstraDistRing n K).MTr s μs s') :
    μs.length + dijkstraPotential s' ≤
      dijkstraPotential s + bottomSteps μs * (n * (n - 1) / 2 + 1) := by
  induction hmtr with
  | refl => simp [bottomSteps]
  | @stepL s₁ S s₂ μs s₃ htr _ ih =>
    by_cases h0 : (0 : Fin n) ∈ S
    · have hb : bottomSteps (S :: μs) = bottomSteps μs + 1 := by simp [bottomSteps, h0]
      have hphi := dijkstraPotential_le s₂
      rw [List.length_cons, hb, Nat.add_mul, one_mul]
      omega
    · have hb : bottomSteps (S :: μs) = bottomSteps μs := by simp [bottomSteps, h0]
      have hcard : 1 ≤ S.card := Finset.card_pos.mpr htr.1
      have hdec := dijkstraPotential_distStep_le htr h0
      rw [List.length_cons, hb]
      omega

private def modDist {K : ℕ} (x v : Fin K) : ℕ :=
  (v.val + K - x.val) % K

private theorem modDist_eq {K : ℕ} (x v : Fin K) :
    modDist x v = if x.val ≤ v.val then v.val - x.val else v.val + K - x.val := by
  simp only [modDist]
  split_ifs with h
  · rw [show v.val + K - x.val = K + (v.val - x.val) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem dijkstraDistStep_ne_of_ge {n K : ℕ} [NeZero n] [NeZero K]
    {s : Fin n → Fin K} {S : Finset (Fin n)} {v : Fin K} {m : ℕ}
    (hge : ∀ i : Fin n, m ≤ i.val → s i ≠ v) :
    ∀ i : Fin n, m + 1 ≤ i.val → dijkstraDistStep s S i ≠ v := fun i hi => by
  by_cases hiS : i ∈ S
  · have hnz : i.val ≠ 0 := by omega
    simp only [dijkstraDistStep, hiS, ↓reduceIte, dijkstraNextVal, hnz]
    exact hge (i - 1) (by
      rw [Fin.val_sub_one_of_ne_zero (mt (congrArg Fin.val) hnz)]
      omega)
  · simp only [dijkstraDistStep, hiS, ↓reduceIte]
    exact hge i (by omega)

private def OnlyZeroPrefix {n K : ℕ} (v : Fin K) (s : Fin n → Fin K) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ m < n ∧
    (∀ i : Fin n, i.val < m → s i = v) ∧
    (∀ i : Fin n, m ≤ i.val → s i ≠ v)

private theorem not_legit_bottomSteps_eq_zero_of_onlyZeroPrefix {n K : ℕ} [NeZero n] [NeZero K]
    (hK : 2 ≤ K) (v : Fin K) {s s' : Fin n → Fin K} {μs : List (Finset (Fin n))}
    (hmtr : (dijkstraDistRing n K).MTr s μs s')
    (hpref : OnlyZeroPrefix v s)
    (hs' : s' ∉ DijkstraLegitimate n K) :
    bottomSteps μs = 0 := by
  induction hmtr with
  | refl => rfl
  | @stepL s₁ S s₂ μs s₃ htr hmtr' ih =>
    obtain ⟨m, hm1, hmn, hlt, hge⟩ := hpref
    have hs₁0 : s₁ 0 = v := hlt 0 (by simp only [Fin.val_zero]; omega)
    have hnot_priv0 : ¬ dijkstraPrivileged s₁ 0 := fun heq => by
      simp only [dijkstraPrivileged, Fin.val_zero, ↓reduceIte] at heq
      exact hge (0 - 1) ((fin_sub_one_val_zero (n := n)).symm ▸ Nat.le_sub_one_of_lt hmn)
        (heq.symm.trans hs₁0)
    have h0 : (0 : Fin n) ∉ S := fun h => hnot_priv0 (htr.2.1 0 h)
    rw [show bottomSteps (S :: μs) = bottomSteps μs by simp [bottomSteps, h0]]
    obtain ⟨_, hpriv, rfl⟩ := htr
    have hlt_keep (i : Fin n) (hi : i.val < m) : dijkstraDistStep s₁ S i = v := by
      by_cases hi0 : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        simp [dijkstraDistStep, h0, hs₁0]
      · have hiS : i ∉ S := fun h => by
          have hp := hpriv i h
          simp only [dijkstraPrivileged, hi0, ↓reduceIte] at hp
          exact hp ((hlt i hi).trans
            (hlt (i - 1) ((Fin.val_sub_one_of_ne_zero (mt (congrArg Fin.val) hi0)).symm ▸
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi)).symm)
        simp [dijkstraDistStep, hiS, hlt i hi]
    let im : Fin n := ⟨m, hmn⟩
    by_cases him : im ∈ S
    · have hnz : im.val ≠ 0 := Nat.ne_of_gt hm1
      have hm_val : dijkstraDistStep s₁ S im = v := by
        simp only [dijkstraDistStep, him, ↓reduceIte, dijkstraNextVal, hnz]
        exact hlt (im - 1) ((Fin.val_sub_one_of_ne_zero (mt (congrArg Fin.val) hnz)).symm ▸
          Nat.sub_lt hm1 Nat.one_pos)
      have hpref' (i : Fin n) (hi : i.val < m + 1) : dijkstraDistStep s₁ S i = v :=
        if hil : i.val < m then hlt_keep i hil
        else (Fin.ext (show i.val = m by omega) : i = im) ▸ hm_val
      by_cases hmn' : m + 1 = n
      · have hps : dijkstraPrivilegedSet (dijkstraDistStep s₁ S) = {0} :=
          (dijkstraPrivilegedSet_eq_singleton_iff _ 0).mpr (by
            simp only [Fin.val_zero, ↓reduceIte]
            exact fun i => (hpref' i (hmn'.symm ▸ i.isLt)).trans
              (hpref' 0 (by simp only [Fin.val_zero]; omega)).symm)
        exact (hs' ((dijkstraDistRing n K).mtrInv_of_trInv
          (fun _ _ _ h hp => dijkstraDistRing_legitimate_closed hK hp h) _ _ _ hmtr'
          (by simp [DijkstraLegitimate, hps]))).elim
      · exact ih ⟨m + 1, by omega, by omega, hpref', dijkstraDistStep_ne_of_ge hge⟩ hs'
    · refine ih ⟨m, hm1, hmn, hlt_keep, fun i hi => ?_⟩ hs'
      rcases hi.eq_or_lt with h | h
      · rw [show i = im from Fin.ext h.symm]
        simp [dijkstraDistStep, him, hge im le_rfl]
      · exact dijkstraDistStep_ne_of_ge hge i h

private theorem not_legit_bottomSteps_le_of_avoids {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) (v : Fin K) {s s' : Fin n → Fin K}
    {μs : List (Finset (Fin n))}
    (hmtr : (dijkstraDistRing n K).MTr s μs s')
    (hav : ∀ i : Fin n, s i ≠ v)
    (hs' : s' ∉ DijkstraLegitimate n K) :
    bottomSteps μs ≤ modDist (s 0) v := by
  induction hmtr with
  | refl => simp [bottomSteps]
  | @stepL s₁ S s₂ μs s₃ htr hmtr' ih =>
    obtain ⟨_, _, rfl⟩ := htr
    have hpos_ne : ∀ i : Fin n, 0 < i.val → dijkstraDistStep s₁ S i ≠ v :=
      dijkstraDistStep_ne_of_ge fun i _ => hav i
    by_cases h0 : (0 : Fin n) ∈ S
    · have hs₂0 : dijkstraDistStep s₁ S 0 = s₁ 0 + 1 := by
        simp [dijkstraDistStep, h0, dijkstraNextVal]
      have hb_cons : bottomSteps (S :: μs) = bottomSteps μs + 1 := by simp [bottomSteps, h0]
      have hne0 : (s₁ 0).val ≠ v.val := fun h => hav 0 (Fin.ext h)
      have hdist_pos : 0 < modDist (s₁ 0) v := by
        rw [modDist_eq]
        split_ifs <;> omega
      by_cases hhit : s₁ 0 + 1 = v
      · have hpref : OnlyZeroPrefix v (dijkstraDistStep s₁ S) :=
          ⟨1, le_rfl, hn, fun i hi => by
            rw [show i = 0 from Fin.ext (by
              rw [Fin.val_zero]
              omega), hs₂0, hhit],
            fun i hi => hpos_ne i hi⟩
        have hb0 := not_legit_bottomSteps_eq_zero_of_onlyZeroPrefix hK v hmtr' hpref hs'
        omega
      · have hav' (i : Fin n) : dijkstraDistStep s₁ S i ≠ v := by
          by_cases hi0 : i.val = 0
          · rw [show i = 0 from Fin.ext hi0, hs₂0]
            exact hhit
          · exact hpos_ne i (Nat.pos_of_ne_zero hi0)
        have hdist_dec : modDist (s₁ 0 + 1) v + 1 = modDist (s₁ 0) v := by
          have hne_succ : (s₁ 0 + 1).val ≠ v.val := fun h => hhit (Fin.ext h)
          have hval : (s₁ 0 + 1).val = if (s₁ 0).val + 1 = K then 0 else (s₁ 0).val + 1 :=
            fin_add_one_val (s₁ 0)
          have := (s₁ 0).isLt
          have := v.isLt
          rw [modDist_eq, modDist_eq, hval]
          rw [hval] at hne_succ
          split_ifs at hne_succ ⊢ <;> omega
        have ih' := ih hav' hs'
        rw [hs₂0] at ih'
        omega
    · have hs₂0 : dijkstraDistStep s₁ S 0 = s₁ 0 := by simp [dijkstraDistStep, h0]
      have hav' (i : Fin n) : dijkstraDistStep s₁ S i ≠ v := by
        by_cases hi0 : i.val = 0
        · rw [show i = 0 from Fin.ext hi0, hs₂0]
          exact hav 0
        · exact hpos_ne i (Nat.pos_of_ne_zero hi0)
      have ih' := ih hav' hs'
      rw [hs₂0] at ih'
      have hb_cons : bottomSteps (S :: μs) = bottomSteps μs := by simp [bottomSteps, h0]
      omega

private theorem refute_not_legit_of_missing_pos {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) (w : Fin K) {u s' : Fin n → Fin K}
    {μs : List (Finset (Fin n))}
    (hw : ∀ j : Fin n, 0 < j.val → u j ≠ w)
    (hmtr : (dijkstraDistRing n K).MTr u μs s')
    (hs' : s' ∉ DijkstraLegitimate n K)
    (hb : K ≤ bottomSteps μs) : False := by
  by_cases hu0 : u 0 = w
  · have hpref : OnlyZeroPrefix w u := by
      refine ⟨1, le_rfl, hn, fun i hi => ?_, fun i hi => hw i (by omega)⟩
      have hi0 : i = 0 := Fin.ext (show i.val = 0 by omega)
      rw [hi0, hu0]
    have hb0 := not_legit_bottomSteps_eq_zero_of_onlyZeroPrefix hK w hmtr hpref hs'
    omega
  · have hav : ∀ j : Fin n, u j ≠ w := fun j => by
      by_cases hj0 : j.val = 0
      · have hjeq : j = 0 := Fin.ext hj0
        rwa [hjeq]
      · exact hw j (Nat.pos_of_ne_zero hj0)
    have hbub := not_legit_bottomSteps_le_of_avoids hn hK w hmtr hav hs'
    have hlt : modDist (u 0) w < K := Nat.mod_lt _ (NeZero.pos K)
    omega

private theorem exists_missing_of_priv_zero {n K : ℕ} [NeZero n]
    (hn : 2 ≤ n) (hnK : n ≤ K) {s : Fin n → Fin K}
    (hpriv0 : dijkstraPrivileged s 0) :
    ∃ v : Fin K, ∀ i : Fin n, s i ≠ v := by
  simp only [dijkstraPrivileged, Fin.val_zero, ↓reduceIte] at hpriv0
  let last : Fin n := (0 : Fin n) - 1
  have hlast_ne0 : last ≠ 0 := fin_sub_one_zero_ne_zero hn
  have himg_sub : Finset.univ.image s ⊆ (Finset.univ.erase last).image s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hil : i = last
    · rw [hil, ← hpriv0]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨hlast_ne0.symm, Finset.mem_univ _⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hil, Finset.mem_univ _⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin K, v ∉ Finset.univ.image s := by finset_card
  exact ⟨v, fun i hi => hv (hi ▸ Finset.mem_image_of_mem s (Finset.mem_univ i))⟩

private theorem bottomSteps_ge_of_length_ge {n K : ℕ} [NeZero n] [NeZero K]
    {s₀ s' : Fin n → Fin K} {μs : List (Finset (Fin n))} {b : ℕ}
    (hmtr : (dijkstraDistRing n K).MTr s₀ μs s')
    (hlen : b * (n * (n - 1) / 2) + b ≤ μs.length) :
    b ≤ bottomSteps μs := by
  have hlen_ub := mTr_length_le_of_bottomSteps hmtr
  have hphi_ub := dijkstraPotential_le s₀
  by_contra hlt
  have := Nat.mul_le_mul_right (n * (n - 1) / 2 + 1) (Nat.succ_le_of_lt (not_le.mp hlt))
  nlinarith

private theorem mTr_split_first_bottom {n K : ℕ} [NeZero n] [NeZero K]
    {s s' : Fin n → Fin K} {μs : List (Finset (Fin n))}
    (hmtr : (dijkstraDistRing n K).MTr s μs s') (hb : 1 ≤ bottomSteps μs) :
    ∃ s₁ S₁ s₂ μs₁ μs₂,
      μs = μs₁ ++ S₁ :: μs₂ ∧
      bottomSteps μs₁ = 0 ∧
      (0 : Fin n) ∈ S₁ ∧
      (dijkstraDistRing n K).MTr s μs₁ s₁ ∧
      (dijkstraDistRing n K).Tr s₁ S₁ s₂ ∧
      (dijkstraDistRing n K).MTr s₂ μs₂ s' := by
  induction hmtr with
  | refl => simp [bottomSteps] at hb
  | @stepL s₀ S s₁ μs' s' htr hmtr' ih =>
    by_cases h0 : (0 : Fin n) ∈ S
    · exact ⟨s₀, S, s₁, [], μs', rfl, rfl, h0, .refl, htr, hmtr'⟩
    · have hb' : 1 ≤ bottomSteps μs' := by simpa [bottomSteps, h0] using hb
      obtain ⟨u₁, S₁, u₂, μs₁, μs₂, rfl, hb₁, h0₁, hm₁, htr₁, hm₂⟩ := ih hb'
      refine ⟨u₁, S₁, u₂, S :: μs₁, μs₂, rfl, ?_, h0₁, .stepL htr hm₁, htr₁, hm₂⟩
      rw [show bottomSteps (S :: μs₁) = bottomSteps μs₁ by simp [bottomSteps, h0]]
      exact hb₁

/-- Original explicit worst-case convergence bound in the simultaneous atomic-subset model
`dijkstraDistRing n K`: when `2 ≤ n ≤ K`, every execution of length at least
`K * (n * (n - 1) / 2) + K` ends in `DijkstraLegitimate n K`, with zero fairness assumptions. -/
theorem dijkstraDistRing_mTr_legitimate_of_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hnK : n ≤ K) {s₀ s' : Fin n → Fin K} {μs : List (Finset (Fin n))}
    (hmtr : (dijkstraDistRing n K).MTr s₀ μs s')
    (hlen : K * (n * (n - 1) / 2) + K ≤ μs.length) :
    s' ∈ DijkstraLegitimate n K := by
  have hK : 2 ≤ K := le_trans hn hnK
  by_contra hs'
  have hb_ge_K : K ≤ bottomSteps μs := bottomSteps_ge_of_length_ge hmtr hlen
  obtain ⟨s₁, S₁, s₂, μs₁, μs₂, rfl, hb₁, h0₁, _, htr₁, hmtr₂⟩ :=
    mTr_split_first_bottom hmtr (by omega)
  have hb_tail : bottomSteps (S₁ :: μs₂) = bottomSteps (μs₁ ++ S₁ :: μs₂) := by
    rw [bottomSteps_append, hb₁, zero_add]
  obtain ⟨v, hav⟩ := exists_missing_of_priv_zero hn hnK (htr₁.2.1 0 h0₁)
  have hb_ub :=
    not_legit_bottomSteps_le_of_avoids hn hK v (.stepL htr₁ hmtr₂) hav hs'
  have hdist_lt : modDist (s₁ 0) v < K := Nat.mod_lt _ (NeZero.pos K)
  omega

/-- Original convergence theorem for the simultaneous atomic-subset model: whenever `2 ≤ n` and
`n ≤ K`, `dijkstraDistRing n K` is self-stabilizing to `DijkstraLegitimate n K`. -/
theorem dijkstraDistRing_selfStabilizing_of_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hnK : n ≤ K) :
    SelfStabilizing (dijkstraDistRing n K) (DijkstraLegitimate n K) :=
  SelfStabilizing.of_mTr_bound (K * (n * (n - 1) / 2) + K)
    (fun _ hs _ _ htr => dijkstraDistRing_legitimate_closed (le_trans hn hnK) hs htr)
    dijkstraDistRing_not_isTerminal
    (fun _ _ _ hmtr hlen => dijkstraDistRing_mTr_legitimate_of_le hn hnK hmtr hlen)

/-- Original explicit worst-case convergence bound under a central daemon when `2 ≤ n ≤ K`
(quantitative refinement of [Dijkstra][Dijkstra1974], p. 644). -/
theorem dijkstraRing_mTr_legitimate_of_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hnK : n ≤ K) {s₀ s' : Fin n → Fin K} {μs : List (Fin n)}
    (hmtr : (dijkstraRing n K).MTr s₀ μs s')
    (hlen : K * (n * (n - 1) / 2) + K ≤ μs.length) :
    s' ∈ DijkstraLegitimate n K :=
  dijkstraDistRing_mTr_legitimate_of_le hn hnK (dijkstraRing_mTr_to_distRing hmtr)
    (by simpa using hlen)

private theorem dijkstraRing_selfStabilizing_of_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hnK : n ≤ K) :
    SelfStabilizing (dijkstraRing n K) (DijkstraLegitimate n K) :=
  SelfStabilizing.of_subLTS (dijkstraDistRing_selfStabilizing_of_le hn hnK)
    (fun _ i _ htr => ⟨{i}, (dijkstraRing_tr_iff_distRing_singleton _ i _).mp htr⟩)
    dijkstraRing_not_isTerminal

/-- Note 1 of [Dijkstra][Dijkstra1974] (p. 644): under a central daemon, `n - 1 ≤ K` (`K ≥ N` for
`n = N + 1` machines, with `2 ≤ n` and `2 ≤ K`) suffices for self-stabilization, within at most
`(K + 1) * (n * (n - 1) / 2) + (K + 1)` steps. -/
theorem dijkstraRing_selfStabilizing_of_pred_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) (hnK : n - 1 ≤ K) :
    SelfStabilizing (dijkstraRing n K) (DijkstraLegitimate n K) := by
  by_cases hle : n ≤ K
  · exact dijkstraRing_selfStabilizing_of_le hn hle
  · have hnk_eq : n = K + 1 := by omega
    refine SelfStabilizing.of_mTr_bound ((K + 1) * (n * (n - 1) / 2) + (K + 1))
      (fun _ hs _ _ htr => dijkstraRing_legitimate_closed hK hs htr)
      dijkstraRing_not_isTerminal ?_
    intro s₀ μs s' hmtr hlen
    by_contra hs'
    have hdist := dijkstraRing_mTr_to_distRing hmtr
    have hb_ge : K + 1 ≤ bottomSteps (μs.map fun i => {i}) :=
      bottomSteps_ge_of_length_ge hdist (by simpa only [List.length_map] using hlen)
    obtain ⟨s₁, S₁, s₂, μs₁, μs₂, hmap_eq, hb₁, h0₁, _, htr₁, hmtr₂⟩ :=
      mTr_split_first_bottom hdist (by omega)
    have hsing {S : Finset (Fin n)} (hS : S ∈ μs₁ ++ S₁ :: μs₂) : ∃ i : Fin n, S = {i} := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hmap_eq ▸ hS)
      exact ⟨i, rfl⟩
    obtain ⟨i₁, rfl⟩ := hsing (List.mem_append_right _ List.mem_cons_self)
    obtain rfl : i₁ = 0 := (Finset.mem_singleton.mp h0₁).symm
    have hb_m₂ : K ≤ bottomSteps μs₂ := by
      rw [hmap_eq, bottomSteps_append, hb₁, zero_add] at hb_ge
      have hcons : bottomSteps (({0} : Finset (Fin n)) :: μs₂) = bottomSteps μs₂ + 1 := by
        simp [bottomSteps]
      omega
    obtain ⟨hpriv₀, rfl⟩ := (dijkstraRing_tr_iff_distRing_singleton s₁ 0 s₂).mpr htr₁
    let s₂' := dijkstraStep s₁ 0
    let posSet : Finset (Fin n) := Finset.univ.erase 0
    have hcard_pos : posSet.card = K := by
      simp [posSet, Finset.card_erase_of_mem (Finset.mem_univ _), hnk_eq]
    by_cases hsurj : posSet.image s₂' = Finset.univ
    · cases hmtr₂ with
      | refl =>
        simp [bottomSteps] at hb_m₂
        omega
      | @stepL _ S₂ s₃ μs₃ _ htr₂ hmtr₃ =>
        obtain ⟨i, rfl⟩ :=
          hsing (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨hpriv_i, rfl⟩ := (dijkstraRing_tr_iff_distRing_singleton s₂' i s₃).mpr htr₂
        simp only [dijkstraPrivileged, Fin.val_zero, ↓reduceIte] at hpriv₀
        have hi_ne0 : i ≠ 0 := by
          rintro rfl
          have hs₂'0 : s₂' 0 = s₁ 0 + 1 := by simp [s₂', dijkstraStep, dijkstraNextVal]
          have hs₂'_last : s₂' (0 - 1) = s₁ 0 := by
            change dijkstraStep s₁ 0 (0 - 1) = s₁ 0
            rw [dijkstraStep, Function.update_of_ne (fin_sub_one_zero_ne_zero hn), hpriv₀.symm]
          simp only [dijkstraPrivileged, Fin.val_zero, ↓reduceIte, hs₂'0, hs₂'_last] at hpriv_i
          exact fin_add_one_ne_self hK (s₁ 0) hpriv_i
        have hb_m₃ : K ≤ bottomSteps μs₃ := by
          simpa [bottomSteps, show (0 : Fin n) ∉ ({i} : Finset (Fin n)) by simp [Ne.symm hi_ne0]]
            using hb_m₂
        have hinj : Set.InjOn s₂' (posSet : Set (Fin n)) := Finset.injOn_of_card_image_eq
          (by rw [hsurj, Finset.card_univ, Fintype.card_fin, hcard_pos])
        have hw (j : Fin n) (hj : 0 < j.val) : dijkstraStep s₂' i j ≠ s₂' i := by
          by_cases hji : j = i
          · subst hji
            have hi_nz : j.val ≠ 0 := fun h => hi_ne0 (Fin.ext h)
            simp only [dijkstraPrivileged, hi_nz, ↓reduceIte] at hpriv_i
            simp only [dijkstraStep, Function.update_self, dijkstraNextVal, hi_nz, ↓reduceIte]
            exact hpriv_i.symm
          · rw [dijkstraStep, Function.update_of_ne hji]
            intro heq
            exact hji (hinj (by simp [posSet, show j ≠ 0 from fun h => by simp [h] at hj])
              (by simp [posSet, hi_ne0]) heq)
        exact refute_not_legit_of_missing_pos hn hK (s₂' i) hw hmtr₃ hs' hb_m₃
    · have hcard_lt : (posSet.image s₂').card < (Finset.univ : Finset (Fin K)).card :=
        Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ _) hsurj)
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      exact refute_not_legit_of_missing_pos hn hK w
        (fun j hj heq => hw (heq ▸ Finset.mem_image_of_mem s₂'
          (by simp [posSet, show j ≠ 0 from fun h => by simp [h] at hj])))
        hmtr₂ hs' hb_m₂

end Cslib.Distributed.SelfStabilization
