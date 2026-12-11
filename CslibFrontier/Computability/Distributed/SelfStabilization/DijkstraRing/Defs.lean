/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.SelfStabilization.Basic
public import Mathlib.Data.Finset.Card

/-!
# Dijkstra's `K`-state token ring: definitions, deadlock-freedom, and circulation

This module defines Dijkstra's first self-stabilizing mutual-exclusion / token-circulation protocol
on a directed ring of `n` finite-state machines with `K` states per machine under a central daemon
([Dijkstra][Dijkstra1974], pp. 643–644; [Dijkstra][Dijkstra1973]), together with the original
simultaneous atomic-subset transition model (`dijkstraDistRing`), deadlock-freedom, the two-plateau
characterization of legitimate configurations, closure under both daemons, and exact `n`-step
round-robin token circulation.

## Main definitions

* `Cslib.Distributed.SelfStabilization.dijkstraPrivileged`,
  `Cslib.Distributed.SelfStabilization.dijkstraNextVal`,
  `Cslib.Distributed.SelfStabilization.dijkstraStep`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistStep`: local privilege predicate, central
  single-machine update, and original simultaneous atomic-subset update for Dijkstra's `K`-state
  ring.
* `Cslib.Distributed.SelfStabilization.dijkstraRing`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing`: central-daemon ([Dijkstra][Dijkstra1974],
  pp. 643–644) and original simultaneous atomic-subset labelled transition systems.
* `Cslib.Distributed.SelfStabilization.dijkstraPrivilegedSet`,
  `Cslib.Distributed.SelfStabilization.DijkstraLegitimate`,
  `Cslib.Distributed.SelfStabilization.dijkstraTokenConfig`: privileged set, unique-privilege
  legitimate configurations, and canonical two-plateau configurations.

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

## References

* [E. W. Dijkstra, *Self-stabilization in Spite of Distributed Control* (EWD391)][Dijkstra1973]
* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

open Cslib

/-! ### Modular `Fin` arithmetic helpers and Dijkstra's `K`-state token ring -/

private theorem fin_add_one_eq {n : ℕ} [NeZero n] (i : Fin n) :
    i + 1 = if h : i.val + 1 = n then
      ⟨0, NeZero.pos n⟩
    else
      ⟨i.val + 1, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) h⟩ := by
  ext
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem fin_add_one_mod {K : ℕ} [NeZero K] (x : Fin K) :
    x + 1 = ⟨(x.val + 1) % K, Nat.mod_lt _ (NeZero.pos K)⟩ :=
  Fin.ext (by rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod])

private theorem fin_add_one_ne_self {K : ℕ} [NeZero K] (hK : 2 ≤ K) (x : Fin K) :
    x + 1 ≠ x := by
  intro h
  have hval := congrArg Fin.val h
  rw [fin_add_one_mod] at hval
  dsimp only at hval
  rcases Nat.lt_or_ge (x.val + 1) K with hx | hx
  · rw [Nat.mod_eq_of_lt hx] at hval
    omega
  · rw [show x.val + 1 = K by omega, Nat.mod_self] at hval
    omega

private theorem fin_sub_one_val_zero {n : ℕ} [NeZero n] : ((0 : Fin n) - 1).val = n - 1 := by
  rcases n with _ | _ | m
  · exact absurd rfl (NeZero.ne 0)
  · simp
  · simp [Fin.sub_def]

private theorem fin_sub_one_val_of_ne_zero {n : ℕ} [NeZero n] {i : Fin n} (hi : i.val ≠ 0) :
    (i - 1).val = i.val - 1 :=
  Fin.val_sub_one_of_ne_zero fun h => hi (congrArg Fin.val h)

/-- Machine `i` is privileged in configuration `s` iff `s 0 = s (0 - 1)` when `i = 0`, and
`s i ≠ s (i - 1)` when `i > 0` ([Dijkstra][Dijkstra1974], p. 644, "Solution with K-state
Machines"). -/
@[expose] def dijkstraPrivileged {n K : ℕ} [NeZero n] (s : Fin n → Fin K) (i : Fin n) : Prop :=
  if i.val = 0 then s i = s (i - 1) else s i ≠ s (i - 1)

instance {n K : ℕ} [NeZero n] (s : Fin n → Fin K) (i : Fin n) :
    Decidable (dijkstraPrivileged s i) :=
  inferInstanceAs (Decidable (if i.val = 0 then s i = s (i - 1) else s i ≠ s (i - 1)))

/-- Next local value of machine `i` when firing: `s 0 + 1` (`(s 0 + 1) mod K`) for bottom machine
`0`, and `s (i - 1)` for `i > 0` ([Dijkstra][Dijkstra1974], p. 644). -/
@[expose] def dijkstraNextVal {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (i : Fin n) : Fin K :=
  if i.val = 0 then s i + 1 else s (i - 1)

/-- Single-machine configuration update when machine `i` moves. -/
@[expose] def dijkstraStep {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (i : Fin n) : Fin n → Fin K :=
  Function.update s i (dijkstraNextVal s i)

/-- Original simultaneous atomic-subset configuration update: every machine in `S` evaluates
`dijkstraNextVal` on the same pre-step configuration `s` and updates simultaneously. -/
@[expose] def dijkstraDistStep {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (S : Finset (Fin n)) : Fin n → Fin K :=
  fun j => if j ∈ S then dijkstraNextVal s j else s j

/-- Central-daemon labelled transition system for Dijkstra's `K`-state ring on `Fin n`
([Dijkstra][Dijkstra1974], pp. 643–644): each transition selects one privileged machine `i`. -/
@[expose] def dijkstraRing (n K : ℕ) [NeZero n] [NeZero K] :
    LTS (Fin n → Fin K) (Fin n) where
  Tr s i s' := dijkstraPrivileged s i ∧ s' = dijkstraStep s i

/-- Original simultaneous atomic-subset labelled transition system for Dijkstra's `K`-state ring on
`Fin n`: each transition selects a nonempty set `S` of privileged machines and updates them
atomically from the pre-step configuration `s` (distinct from [Dijkstra][Dijkstra1974], p. 643,
which excludes a distributed daemon, and from the separate read/adjust discussion in
[Dijkstra][Dijkstra1973]). -/
@[expose] def dijkstraDistRing (n K : ℕ) [NeZero n] [NeZero K] :
    LTS (Fin n → Fin K) (Finset (Fin n)) where
  Tr s S s' := S.Nonempty ∧ (∀ i ∈ S, dijkstraPrivileged s i) ∧ s' = dijkstraDistStep s S

/-- Set of privileged machines in configuration `s`. -/
@[expose] def dijkstraPrivilegedSet {n K : ℕ} [NeZero n]
    (s : Fin n → Fin K) : Finset (Fin n) :=
  Finset.univ.filter (dijkstraPrivileged s)

/-- Legitimate configurations of Dijkstra's token ring: configurations in which *exactly one*
machine is privileged ([Dijkstra][Dijkstra1974], p. 644). -/
@[expose] def DijkstraLegitimate (n K : ℕ) [NeZero n] : Set (Fin n → Fin K) :=
  { s | (dijkstraPrivilegedSet s).card = 1 }

/-- Canonical two-plateau configuration placing the unique privilege at `p` with base value `c`. -/
@[expose] def dijkstraTokenConfig (n K : ℕ) [NeZero K]
    (p : Fin n) (c : Fin K) : Fin n → Fin K :=
  fun j => if p.val = 0 then c else if j.val < p.val then c + 1 else c

@[simp]
theorem dijkstraDistStep_singleton {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (i : Fin n) :
    dijkstraDistStep s {i} = dijkstraStep s i := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [dijkstraDistStep, dijkstraStep]
  · simp [dijkstraDistStep, dijkstraStep, hji]

/-- A central-daemon step of machine `i` coincides with the singleton distributed-daemon step
`{i}`. -/
theorem dijkstraRing_tr_iff_distRing_singleton {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) (i : Fin n) (s' : Fin n → Fin K) :
    (dijkstraRing n K).Tr s i s' ↔ (dijkstraDistRing n K).Tr s {i} s' := by
  simp [dijkstraRing, dijkstraDistRing]

/-! ### Deadlock-freedom -/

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
        rw [fin_sub_one_val_of_ne_zero (by dsimp only; omega)]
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
          rw [fin_sub_one_val_of_ne_zero hp0]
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
      · have hleft_val : (i - 1).val = i.val - 1 := fin_sub_one_val_of_ne_zero hi0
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
    · simp only [show ((0 : Fin n) + 1).val = 0 by simp [fin_add_one_eq, hn1], ↓reduceIte]
      intro j
      exact congrArg _ (Fin.ext (by
        have := j.isLt
        omega))
    · have hr_val : ((0 : Fin n) + 1).val = 1 := by simp [fin_add_one_eq, show 0 + 1 ≠ n by omega]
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
        rw [fin_sub_one_val_of_ne_zero hp0]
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
    · simp only [show (p + 1).val = 0 by simp [fin_add_one_eq, hlast], ↓reduceIte]
      intro j
      rw [hs'_lt j (by
        have := j.isLt
        omega), hs'_lt 0 (Nat.zero_le _)]
    · have hr_val : (p + 1).val = p.val + 1 := by simp [fin_add_one_eq, hlast]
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
      simp only [fin_add_one_mod, Nat.mod_add_mod]
      rw [Nat.add_assoc, Nat.add_comm 1 m]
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

end Cslib.Distributed.SelfStabilization
