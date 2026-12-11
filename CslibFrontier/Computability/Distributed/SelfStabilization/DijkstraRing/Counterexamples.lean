/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.DijkstraRing.Defs
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Sharpness counterexamples for Dijkstra's `K`-state token ring

This module constructs original explicit periodic non-stabilizing executions proving the sharpness
of the threshold bounds for Dijkstra's `K`-state token ring:

* Under a central daemon (`dijkstraRing n K`), when `2 ≤ K` and `K + 1 < n` (`K < N`), an explicit
  `n`-step block execution shifted by `+1` per round never enters `DijkstraLegitimate n K`
  (`dijkstraRing_not_selfStabilizing_of_lt_pred`).
* In the simultaneous atomic-subset model (`dijkstraDistRing n K`), when `2 ≤ K` and `K < n`,
  the synchronous execution from `(0, K - 1, K - 2, …, 1, 0)` at `n = K + 1` (and reduction to the
  central daemon for `K + 1 < n`) refutes `SelfStabilizing`
  (`dijkstraDistRing_not_selfStabilizing_of_lt`).

## Main results

* `Cslib.Distributed.SelfStabilization.dijkstraRing_not_selfStabilizing_of_lt_pred`: explicit
  periodic non-stabilizing central-daemon execution when `K + 1 < n`.
* `Cslib.Distributed.SelfStabilization.dijkstraDistRing_not_selfStabilizing_of_lt`: explicit
  periodic non-stabilizing simultaneous atomic-subset execution when `K < n`.

## References

* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

open Cslib Fin.NatCast

/-! ### Value-shift symmetry via `Fin K` arithmetic -/

private theorem fin_sub_one_eq {n : ℕ} [NeZero n] (i : Fin n) :
    i - 1 = if h : i.val = 0 then
      ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    else
      ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) i.isLt⟩ := by
  ext
  split_ifs with h
  · obtain rfl : i = 0 := Fin.ext h
    rw [zero_sub, Fin.val_neg', Fin.val_one']
    by_cases h1 : n = 1
    · simp [h1]
    · have hpos := NeZero.pos n
      rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  · exact Fin.val_sub_one_of_ne_zero fun hi => h (congrArg Fin.val hi)

private theorem fin_sub_one_val_zero {n : ℕ} [NeZero n] : ((0 : Fin n) - 1).val = n - 1 := by
  rw [fin_sub_one_eq]
  simp

private theorem fin_sub_one_val_of_ne_zero {n : ℕ} [NeZero n] {i : Fin n} (hi : i.val ≠ 0) :
    (i - 1).val = i.val - 1 := by
  simp [fin_sub_one_eq, hi]

private def shiftVal {n K : ℕ} (c : Fin K) (s : Fin n → Fin K) : Fin n → Fin K :=
  fun i => s i + c

private theorem shiftVal_add {n K : ℕ} (a b : Fin K) (s : Fin n → Fin K) :
    shiftVal a (shiftVal b s) = shiftVal (b + a) s :=
  funext fun i => add_assoc (s i) b a

private theorem dijkstraPrivileged_shiftVal {n K : ℕ} [NeZero n]
    (c : Fin K) (s : Fin n → Fin K) (i : Fin n) :
    dijkstraPrivileged (shiftVal c s) i ↔ dijkstraPrivileged s i := by
  simp only [dijkstraPrivileged, shiftVal, ne_eq, add_right_cancel_iff]

private theorem mem_dijkstraLegitimate_shiftVal {n K : ℕ} [NeZero n]
    (c : Fin K) (s : Fin n → Fin K) :
    shiftVal c s ∈ DijkstraLegitimate n K ↔ s ∈ DijkstraLegitimate n K := by
  have hps : dijkstraPrivilegedSet (shiftVal c s) = dijkstraPrivilegedSet s := by
    ext i
    simp [dijkstraPrivilegedSet, dijkstraPrivileged_shiftVal]
  simp [DijkstraLegitimate, hps]

private theorem dijkstraDistStep_shiftVal {n K : ℕ} [NeZero n] [NeZero K]
    (c : Fin K) (s : Fin n → Fin K) (S : Finset (Fin n)) :
    dijkstraDistStep (shiftVal c s) S = shiftVal c (dijkstraDistStep s S) := by
  funext j
  by_cases hjS : j ∈ S
  · simp only [dijkstraDistStep, hjS, ↓reduceIte, shiftVal, dijkstraNextVal]
    split_ifs
    · exact add_right_comm (s j) c 1
    · rfl
  · simp [dijkstraDistStep, shiftVal, hjS]

private theorem dijkstraStep_shiftVal {n K : ℕ} [NeZero n] [NeZero K]
    (c : Fin K) (s : Fin n → Fin K) (i : Fin n) :
    dijkstraStep (shiftVal c s) i = shiftVal c (dijkstraStep s i) := by
  rw [← dijkstraDistStep_singleton, dijkstraDistStep_shiftVal, dijkstraDistStep_singleton]

/-! ### Explicit periodic non-stabilizing executions -/

/-- Value of machine `i` in the `r`-th configuration of the central-daemon cycle (`K + 2 ≤ n`):
`1` on the prefix already reached by the bottom's increment, `0` below `n - K`, and the
descending tail `K - 1, …, 1, 0` above it, whose last `r` entries have each moved by one. -/
private def centralCycleVal (n K r i : ℕ) : ℕ :=
  if (i = 0 ∧ r ≠ 0) ∨ i + K < r then 1
  else if i + K < n then 0
  else if n < i + r then (if i + K = n then 0 else n - i)
  else n - 1 - i

/-- `centralCycleVal` unfolded into the linear case split that `omega` consumes. -/
private theorem centralCycleVal_cases (n K r i : ℕ) :
    ((i = 0 ∧ r ≠ 0 ∨ i + K < r) ∧ centralCycleVal n K r i = 1) ∨
      (¬(i = 0 ∧ r ≠ 0 ∨ i + K < r) ∧ i + K < n ∧ centralCycleVal n K r i = 0) ∨
      (¬(i = 0 ∧ r ≠ 0 ∨ i + K < r) ∧ ¬i + K < n ∧ n < i + r ∧ i + K = n ∧
        centralCycleVal n K r i = 0) ∨
      (¬(i = 0 ∧ r ≠ 0 ∨ i + K < r) ∧ ¬i + K < n ∧ n < i + r ∧ i + K ≠ n ∧
        centralCycleVal n K r i = n - i) ∨
      (¬(i = 0 ∧ r ≠ 0 ∨ i + K < r) ∧ ¬i + K < n ∧ ¬n < i + r ∧
        centralCycleVal n K r i = n - 1 - i) := by
  unfold centralCycleVal
  split_ifs with h₁ h₂ h₃ h₄
  · exact .inl ⟨h₁, rfl⟩
  · exact .inr (.inl ⟨h₁, h₂, rfl⟩)
  · exact .inr (.inr (.inl ⟨h₁, h₂, h₃, h₄, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨h₁, h₂, h₃, h₄, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h₁, h₂, h₃, rfl⟩)))

private def centralCycleState (n K : ℕ) [NeZero K] (r : ℕ) : Fin n → Fin K :=
  fun i => ⟨centralCycleVal n K r i % K, Nat.mod_lt _ (NeZero.pos K)⟩

private def centralCycleSched (n K : ℕ) [NeZero n] (hn : K + 2 ≤ n) (r : ℕ) : Fin n :=
  if h0 : r = 0 then ⟨0, NeZero.pos n⟩
  else if hK : r ≤ K then ⟨n - r, by omega⟩
  else if hr : r < n then ⟨r - K, by omega⟩
  else ⟨0, NeZero.pos n⟩

private theorem centralCycleState_val {n K : ℕ} [NeZero K] (hK : 2 ≤ K) (r : ℕ) (i : Fin n) :
    (centralCycleState n K r i).val = centralCycleVal n K r i :=
  Nat.mod_eq_of_lt (by
    have := i.isLt
    have := centralCycleVal_cases n K r i
    omega)

private theorem centralCycleState_privileged_iff {n K : ℕ} [NeZero n] [NeZero K] (hK : 2 ≤ K)
    (r : ℕ) (i : Fin n) :
    dijkstraPrivileged (centralCycleState n K r) i ↔
      if i.val = 0 then centralCycleVal n K r 0 = centralCycleVal n K r (n - 1)
      else centralCycleVal n K r i ≠ centralCycleVal n K r (i - 1) := by
  rw [dijkstraPrivileged, fin_sub_one_eq]
  split_ifs with h <;> simp [Fin.ext_iff, centralCycleState_val hK, h]

private theorem not_mem_dijkstraLegitimate_of_ne {n K : ℕ} [NeZero n] {u : Fin n → Fin K}
    {p₁ p₂ : Fin n} (hp₁ : dijkstraPrivileged u p₁) (hp₂ : dijkstraPrivileged u p₂)
    (hne : p₁ ≠ p₂) : u ∉ DijkstraLegitimate n K := fun hleg =>
  (Finset.one_lt_card.mpr ⟨p₁, by simp [dijkstraPrivilegedSet, hp₁], p₂,
    by simp [dijkstraPrivilegedSet, hp₂], hne⟩).ne' hleg

private theorem centralCycleState_step {n K : ℕ} [NeZero n] [NeZero K]
    (hK : 2 ≤ K) (hn : K + 2 ≤ n) {r : ℕ} (hr : r < n) :
    (dijkstraRing n K).Tr (centralCycleState n K r)
      (centralCycleSched n K hn r) (centralCycleState n K (r + 1)) ∧
      centralCycleState n K r ∉ DijkstraLegitimate n K := by
  set p := centralCycleSched n K hn r
  have hp : (r = 0 ∧ p.val = 0) ∨ (r ≠ 0 ∧ r ≤ K ∧ p.val = n - r) ∨ (K < r ∧ p.val = r - K) := by
    simp only [p, centralCycleSched]
    split_ifs <;> dsimp only <;> omega
  have hpriv : dijkstraPrivileged (centralCycleState n K r) p := by
    rw [centralCycleState_privileged_iff hK]
    split_ifs
    · have := centralCycleVal_cases n K r 0
      have := centralCycleVal_cases n K r (n - 1)
      omega
    · have := centralCycleVal_cases n K r p
      have := centralCycleVal_cases n K r (p - 1)
      omega
  refine ⟨⟨hpriv, ?_⟩, ?_⟩
  · funext i
    apply Fin.ext
    by_cases hip : i = p
    · subst hip
      simp only [dijkstraStep, Function.update_self, dijkstraNextVal]
      split_ifs with hp0
      · obtain rfl : r = 0 := by omega
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        simp only [centralCycleState_val hK, centralCycleVal, hp0]
        simp [show K < n by omega, Nat.mod_eq_of_lt (by omega : 1 < K)]
      · simp only [fin_sub_one_eq, hp0, ↓reduceDIte, centralCycleState_val hK]
        have := centralCycleVal_cases n K (r + 1) p
        have := centralCycleVal_cases n K r (p - 1)
        omega
    · have hip' : i.val ≠ p.val := fun h => hip (Fin.ext h)
      rw [dijkstraStep, Function.update_of_ne hip, centralCycleState_val hK,
        centralCycleState_val hK]
      have := i.isLt
      have := centralCycleVal_cases n K (r + 1) i
      have := centralCycleVal_cases n K r i
      omega
  -- A second privileged machine: the last one at `r = 0`, machine `1` at `r = 1`, else the bottom.
  obtain ⟨q, hq⟩ : ∃ q : Fin n,
      (r = 0 ∧ q.val = n - 1) ∨ (r = 1 ∧ q.val = 1) ∨ (1 < r ∧ q.val = 0) := by
    by_cases h0 : r = 0
    · exact ⟨⟨n - 1, by omega⟩, .inl ⟨h0, rfl⟩⟩
    · by_cases h1 : r = 1
      · exact ⟨⟨1, by omega⟩, .inr (.inl ⟨h1, rfl⟩)⟩
      · exact ⟨⟨0, by omega⟩, .inr (.inr ⟨by omega, rfl⟩)⟩
  refine not_mem_dijkstraLegitimate_of_ne (p₁ := q) ?_ hpriv fun h => ?_
  · clear hpriv
    rw [centralCycleState_privileged_iff hK]
    split_ifs
    · have := centralCycleVal_cases n K r 0
      have := centralCycleVal_cases n K r (n - 1)
      omega
    · have := centralCycleVal_cases n K r q
      have := centralCycleVal_cases n K r (q - 1)
      omega
  · have := congrArg Fin.val h
    omega

private theorem centralCycleState_end {n K : ℕ} [NeZero K] (hK : 2 ≤ K) (hn : K + 2 ≤ n) :
    centralCycleState n K n = shiftVal 1 (centralCycleState n K 0) := by
  funext i
  apply Fin.ext
  have := i.isLt
  have := centralCycleVal_cases n K n i
  have := centralCycleVal_cases n K 0 i
  simp only [shiftVal, Fin.val_add, Fin.val_one', Nat.add_mod_mod, centralCycleState_val hK]
  by_cases hi : i.val + K = n
  · rw [show centralCycleVal n K 0 i + 1 = K by omega, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Original converse counterexample showing sharpness of Note 1 of [Dijkstra][Dijkstra1974]
(p. 644): when `2 ≤ K` and `K + 1 < n` (`K < N`), Dijkstra's `K`-state ring admits an explicit
periodic central-daemon execution that never enters `DijkstraLegitimate n K`, so
`dijkstraRing n K` is not self-stabilizing. -/
theorem dijkstraRing_not_selfStabilizing_of_lt_pred {n K : ℕ} [NeZero n] [NeZero K]
    (hK : 2 ≤ K) (hKn : K + 1 < n) :
    ¬ SelfStabilizing (dijkstraRing n K) (DijkstraLegitimate n K) := by
  have hn : K + 2 ≤ n := by omega
  refine not_selfStabilizing_of_block_exec (NeZero.pos n)
    (fun q r => shiftVal (q : Fin K) (centralCycleState n K r))
    (fun _ r => centralCycleSched n K hn r)
    (fun q r hr => ?_) (fun q => ?_) (fun q r hr => ?_)
  · obtain ⟨hpriv, hnext⟩ := (centralCycleState_step hK hn hr).1
    exact ⟨(dijkstraPrivileged_shiftVal (q : Fin K) _ _).mpr hpriv, by
      rw [dijkstraStep_shiftVal, ← hnext]⟩
  · rw [centralCycleState_end hK hn, shiftVal_add, Nat.cast_add, Nat.cast_one, add_comm (1 : Fin K)]
  · rw [mem_dijkstraLegitimate_shiftVal]
    exact (centralCycleState_step hK hn hr).2

/-- Original converse counterexample in the simultaneous atomic-subset model `dijkstraDistRing`:
when `2 ≤ K` and `K < n`, `dijkstraDistRing n K` is not self-stabilizing (at `n = K + 1`,
synchronous execution from `(0, K - 1, K - 2, …, 1, 0)` cycles through `K` states in each of which
all `n ≥ 3` machines are privileged). -/
theorem dijkstraDistRing_not_selfStabilizing_of_lt {n K : ℕ} [NeZero n] [NeZero K]
    (hK : 2 ≤ K) (hKn : K < n) :
    ¬ SelfStabilizing (dijkstraDistRing n K) (DijkstraLegitimate n K) := by
  by_cases hpred : K + 1 < n
  · intro hss
    exact dijkstraRing_not_selfStabilizing_of_lt_pred hK hpred
      (SelfStabilizing.of_subLTS hss
        (fun _ i _ htr => ⟨{i}, (dijkstraRing_tr_iff_distRing_singleton _ i _).mp htr⟩)
        dijkstraRing_not_isTerminal)
  · have hnk : n = K + 1 := by omega
    let s₀ : Fin n → Fin K := fun i =>
      ⟨if i.val = 0 ∨ i.val = K then 0 else K - i.val, by split_ifs <;> omega⟩
    have hpriv_all (i : Fin n) : dijkstraPrivileged s₀ i := by
      by_cases hi0 : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        simp only [dijkstraPrivileged, Fin.val_zero, ↓reduceIte]
        apply Fin.ext
        simp only [s₀, Fin.val_zero, fin_sub_one_val_zero, show n - 1 = K by omega,
          true_or, or_true, ↓reduceIte]
      · simp only [dijkstraPrivileged, hi0, ↓reduceIte]
        intro heq
        have hv := congrArg Fin.val heq
        simp only [s₀, fin_sub_one_val_of_ne_zero hi0] at hv
        have := i.isLt
        split_ifs at hv <;> omega
    have hstep_univ : dijkstraDistStep s₀ Finset.univ = shiftVal 1 s₀ := by
      funext i
      apply Fin.ext
      by_cases hi0 : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        simp [dijkstraDistStep, dijkstraNextVal, shiftVal, s₀]
      · simp only [dijkstraDistStep, Finset.mem_univ, ↓reduceIte, dijkstraNextVal, hi0, shiftVal,
          Fin.val_add, Fin.val_one', Nat.add_mod_mod, s₀, fin_sub_one_val_of_ne_zero hi0]
        have := i.isLt
        rcases show i.val = 1 ∨ i.val = K ∨ (1 < i.val ∧ i.val < K) by omega with h | h | ⟨h1, h2⟩
        · simp [h, show 1 ≠ K by omega, show K - 1 + 1 = K by omega]
        · simp [h, show K - 1 ≠ 0 by omega, show K - 1 ≠ K by omega,
            Nat.mod_eq_of_lt (show 1 < K by omega)]
          omega
        · simp [show i.val ≠ K by omega, show i.val - 1 ≠ 0 by omega, show i.val - 1 ≠ K by omega,
            Nat.mod_eq_of_lt (show K - i.val + 1 < K by omega)]
          omega
    refine not_selfStabilizing_of_omegaExecution
      (ss := ⟨fun t => shiftVal (t : Fin K) s₀⟩) (μs := ⟨fun _ => Finset.univ⟩)
      (fun t => ?_) (fun t => ?_)
    · refine ⟨Finset.univ_nonempty,
        fun i _ => (dijkstraPrivileged_shiftVal (t : Fin K) s₀ i).mpr (hpriv_all i), ?_⟩
      change shiftVal ((t + 1 : ℕ) : Fin K) s₀ =
        dijkstraDistStep (shiftVal (t : Fin K) s₀) Finset.univ
      rw [dijkstraDistStep_shiftVal, hstep_univ, shiftVal_add, Nat.cast_add, Nat.cast_one,
        add_comm (1 : Fin K)]
    · change shiftVal (t : Fin K) s₀ ∉ DijkstraLegitimate n K
      rw [mem_dijkstraLegitimate_shiftVal]
      exact not_mem_dijkstraLegitimate_of_ne (hpriv_all 0) (hpriv_all ⟨1, by omega⟩)
        (by simp [Fin.ext_iff])

end Cslib.Distributed.SelfStabilization
