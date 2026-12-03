/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.LampHistory
public import Mathlib.InformationTheory.Coding.PrefixFree
import CslibFrontier.Foundations.Data.BitString.List.PrefixConcat
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Foundations.Data.List.UnaryCode

/-!
# A prefix code for the schedule of lamp additions

This is the schedule-data step in the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1],
“Coding the physical displacement.” The manuscript drops holds, records the number of lamp
additions in unary and includes the interval after the last addition. The formal code has a
fixed schedule length `t` and writes one tag at every time. A hold or cell move writes `0`.
A lamp addition writes `1`, the fixed-width address, and the unary move count of each cell
since the previous addition. Trailing cell counts are unnecessary for the translation.

For each fixed `t`, the range of the code is prefix-free. Equal codewords give the same
translation of the lamps for any fixed reservoir histories. If there are `S` additions
among `t` steps, the code has length at most `2t + S(⌈log₂ m⌉ + r)` for `m` lamps and
`r` cells. The translation result assumes the histories are supplied separately.

## Main definitions

* `Cslib.Probability.MarkovChain.Lamp.schedCode`: a binary description of the lamp schedule.

## Main results

* `Cslib.Probability.MarkovChain.Lamp.isPrefixFree_schedCode`: prefix-freeness at a fixed horizon.
* `Cslib.Probability.MarkovChain.Lamp.zOf_eq_of_schedCode_eq`: the code determines translation
  for fixed histories.
* `Cslib.Probability.MarkovChain.Lamp.length_schedCode_le`: the per-schedule length bound.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1, “Coding the physical displacement”][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset InformationTheory Cslib.BitString

namespace Cslib.Probability.MarkovChain.Lamp

variable {r m : ℕ}

/-- The lamp of a move, if it is a lamp addition. -/
@[expose] def isLamp : Option (Move r m) → Option (Fin m)
  | some t => if t.kind.val = 0 then some t.lamp else none
  | none => none

/-- The number of steps up to and including the last lamp addition before step `k` (or `0`). -/
private def prevLampEnd {t : ℕ} (ω : Fin t → Option (Move r m)) (k : ℕ) : ℕ :=
  (univ.filter fun σ : Fin t => σ.val < k ∧ (isLamp (ω σ)).isSome).sup fun σ => σ.val + 1

/-- The number of moves of cell `c` since the last lamp addition before step `τ`. -/
private def inc {t : ℕ} (ω : Fin t → Option (Move r m)) (τ : ℕ) (c : Fin r) :
    ℕ :=
  nMovesBefore ω c τ - nMovesBefore ω c (prevLampEnd ω τ)

/-- The block of a lamp addition: its lamp and the moves of each cell since the previous one. -/
private def lampBlock (j : Fin m) (d : Fin r → ℕ) : List Bool :=
  true :: (finIdxBits m j ++ (List.ofFn fun c => List.unaryCode (d c)).flatten)

/-- The block of step `τ`. -/
private def stepBlock {t : ℕ} (ω : Fin t → Option (Move r m)) (τ : Fin t) :
    List Bool :=
  match isLamp (ω τ) with
  | some j => lampBlock j (inc ω τ)
  | none => [false]

/-- The code of a schedule. -/
def schedCode {t : ℕ} (ω : Fin t → Option (Move r m)) : List Bool :=
  (List.ofFn (stepBlock ω)).flatten

/-- The possible blocks. -/
private def blockSet (r m : ℕ) : Set (List Bool) :=
  {[false]} ∪ Set.range fun p : Fin m × (Fin r → ℕ) => lampBlock p.1 p.2

private theorem isPrefixFree_lampBody :
    IsPrefixFree (Set.range fun p : Fin m × (Fin r → ℕ) =>
      finIdxBits m p.1 ++ (List.ofFn fun c => List.unaryCode (p.2 c)).flatten) := by
  refine (((isPrefixFree_range_finIdxBits m).bind_append
    (T := fun _ => concatSet (Set.range List.unaryCode) r)
    fun _ _ => isPrefixFree_flatten_ofFn List.isPrefixFree_range_unaryCode r)).anti ?_
  rintro _ ⟨⟨j, d⟩, rfl⟩
  exact ⟨finIdxBits m j, ⟨j, rfl⟩, _, ⟨fun c => List.unaryCode (d c), fun c => ⟨_, rfl⟩, rfl⟩, rfl⟩

private theorem isPrefixFree_blockSet : IsPrefixFree (blockSet r m) := by
  rintro u (hu | ⟨⟨j, d⟩, rfl⟩) v (hv | ⟨⟨j', d'⟩, rfl⟩) hp
  · rw [Set.mem_singleton_iff] at hu hv
    rw [hu, hv]
  · rw [Set.mem_singleton_iff] at hu
    subst hu
    simp [lampBlock] at hp
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    simp [lampBlock] at hp
  · simp only [lampBlock, List.cons_prefix_cons, true_and] at hp
    have := isPrefixFree_lampBody (r := r) (m := m) _ ⟨(j, d), rfl⟩ _ ⟨(j', d'), rfl⟩ hp
    simp only [lampBlock, this]

private theorem stepBlock_mem {t : ℕ} (ω : Fin t → Option (Move r m)) (τ : Fin t) :
    stepBlock ω τ ∈ blockSet r m := by
  unfold stepBlock
  split
  · exact Or.inr ⟨(_, _), rfl⟩
  · exact Or.inl rfl

/-- **The code of schedules is prefix-free.** -/
theorem isPrefixFree_schedCode (t : ℕ) :
    IsPrefixFree (Set.range fun ω : Fin t → Option (Move r m) => schedCode ω) :=
  ((isPrefixFree_flatten_ofFn isPrefixFree_blockSet t)).anti fun _ ⟨ω, hω⟩ =>
    ⟨stepBlock ω, stepBlock_mem ω, hω.symm⟩

private theorem lampBlock_injective {j j' : Fin m} {d d' : Fin r → ℕ}
    (h : lampBlock j d = lampBlock j' d') : j = j' ∧ d = d' := by
  simp only [lampBlock, List.cons.injEq, true_and] at h
  obtain ⟨hj, hd⟩ := append_inj_of_isPrefixFree (isPrefixFree_range_finIdxBits m)
    (Set.mem_range_self j) (Set.mem_range_self j') h
  refine ⟨finIdxBits_injective m hj, ?_⟩
  have := flatten_ofFn_injective List.isPrefixFree_range_unaryCode
    (fun c => ⟨_, rfl⟩) (fun c => ⟨_, rfl⟩)
    hd
  funext c
  exact List.unaryCode_injective (congrFun this c)

/-- **Equal codes give equal blocks.** -/
private theorem stepBlock_eq_of_schedCode_eq {t : ℕ} {ω ω' : Fin t → Option (Move r m)}
    (h : schedCode ω = schedCode ω') : stepBlock ω = stepBlock ω' :=
  flatten_ofFn_injective isPrefixFree_blockSet (stepBlock_mem ω) (stepBlock_mem ω') h

/-! ### Telescoping the increments -/

variable {t : ℕ} (ω : Fin t → Option (Move r m))

private theorem moveOf_eq_none_of_isLamp {x : Option (Move r m)}
    (h : (isLamp x).isSome) : moveOf x = none := by
  cases x with
  | none => rfl
  | some tr =>
    simp only [isLamp] at h
    split_ifs at h with hk
    · simp [moveOf, hk]
    · simp at h

private theorem prevLampEnd_zero : prevLampEnd ω 0 = 0 := by
  simp [prevLampEnd]

private theorem prevLampEnd_le (k : ℕ) : prevLampEnd ω k ≤ k :=
  Finset.sup_le fun _ hσ => Nat.succ_le_of_lt (mem_filter.1 hσ).2.1

private theorem prevLampEnd_succ (k : ℕ) (hk : k < t) :
    prevLampEnd ω (k + 1) =
      if (isLamp (ω ⟨k, hk⟩)).isSome then k + 1 else prevLampEnd ω k := by
  classical
  have hfilter : (univ.filter fun σ : Fin t => σ.val < k + 1 ∧ (isLamp (ω σ)).isSome) =
      (univ.filter fun σ : Fin t => σ.val < k ∧ (isLamp (ω σ)).isSome) ∪
        (univ.filter fun σ : Fin t => σ.val = k ∧ (isLamp (ω σ)).isSome) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      exacts [Or.inl ⟨h, h2⟩, Or.inr ⟨h, h2⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨by omega, h2⟩, ⟨by omega, h2⟩]
  rw [prevLampEnd, hfilter, Finset.sup_union]
  split_ifs with hl
  · have h2 : (univ.filter fun σ : Fin t => σ.val = k ∧ (isLamp (ω σ)).isSome) = {⟨k, hk⟩} := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h, -⟩
        exact Fin.ext h
      · rintro rfl; exact ⟨rfl, hl⟩
    rw [h2, Finset.sup_singleton]
    exact max_eq_right (prevLampEnd_le ω k |>.trans (Nat.le_succ k))
  · have h2 : (univ.filter fun σ : Fin t => σ.val = k ∧ (isLamp (ω σ)).isSome) = ∅ := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      rintro h
      have : σ = ⟨k, hk⟩ := Fin.ext h
      subst this
      exact hl
    rw [h2, Finset.sup_empty, max_eq_left bot_le]
    rfl

private theorem nMovesBefore_succ (c : Fin r) (k : ℕ) (hk : k < t) :
    nMovesBefore ω c (k + 1) =
      nMovesBefore ω c k + if moveOf (ω ⟨k, hk⟩) = some c then 1 else 0 := by
  classical
  rw [nMovesBefore, nMovesBefore, ← sum_erase_add _ _ (mem_univ (⟨k, hk⟩ : Fin t)),
    ← sum_erase_add _ _ (mem_univ (⟨k, hk⟩ : Fin t))]
  simp only [lt_irrefl, false_and, ite_false, lt_add_one, true_and, add_zero]
  congr 1
  refine sum_congr rfl fun σ hσ => ?_
  have hne : σ.val ≠ k := fun h => (ne_of_mem_erase hσ) (Fin.ext h)
  have : σ.val < k + 1 ↔ σ.val < k := by omega
  simp only [this]

/-- **The increments telescope**: up to step `k`, the increments of the lamp additions sum to the
move count at the end of the last lamp addition. -/
private theorem sum_inc_eq (c : Fin r) {k : ℕ} (hk : k ≤ t) :
    ∑ σ : Fin t, (if σ.val < k ∧ (isLamp (ω σ)).isSome then inc ω σ c else 0) =
      nMovesBefore ω c (prevLampEnd ω k) := by
  classical
  induction k with
  | zero => simp [prevLampEnd_zero, nMovesBefore]
  | succ k ih =>
    have hk' : k < t := hk
    have hsplit : ∑ σ : Fin t, (if σ.val < k + 1 ∧ (isLamp (ω σ)).isSome then inc ω σ c else 0) =
        ∑ σ : Fin t, (if σ.val < k ∧ (isLamp (ω σ)).isSome then inc ω σ c else 0) +
          if (isLamp (ω ⟨k, hk'⟩)).isSome then inc ω k c else 0 := by
      rw [← sum_erase_add _ _ (mem_univ (⟨k, hk'⟩ : Fin t)),
        ← sum_erase_add (s := univ) (f := fun σ : Fin t =>
          if σ.val < k ∧ (isLamp (ω σ)).isSome then inc ω σ c else 0) (mem_univ (⟨k, hk'⟩ : Fin t))]
      simp only [lt_add_one, true_and, lt_irrefl, false_and, ite_false, add_zero]
      congr 1
      refine sum_congr rfl fun σ hσ => ?_
      have hne : σ.val ≠ k := fun h => (ne_of_mem_erase hσ) (Fin.ext h)
      have : σ.val < k + 1 ↔ σ.val < k := by omega
      simp only [this]
    rw [hsplit, ih (Nat.le_of_succ_le hk), prevLampEnd_succ ω k hk']
    split_ifs with hl
    · rw [nMovesBefore_succ ω c k hk', moveOf_eq_none_of_isLamp hl]
      simp only [reduceCtorEq, ite_false, add_zero, inc]
      have := nMovesBefore_mono ω c (prevLampEnd_le ω k)
      omega
    · rw [add_zero]

/-- At a lamp addition, the move count is the sum of the increments up to it. -/
private theorem nMovesBefore_eq_sum_inc (c : Fin r) (τ : Fin t) :
    nMovesBefore ω c τ =
      ∑ σ : Fin t, (if σ.val < τ.val ∧ (isLamp (ω σ)).isSome then inc ω σ c else 0) +
        inc ω τ c := by
  rw [sum_inc_eq ω c τ.isLt.le, inc]
  have := nMovesBefore_mono ω c (prevLampEnd_le ω τ)
  omega

/-! ### Equal codes, equal translations -/

private theorem stepBlock_info {ω' : Fin t → Option (Move r m)} (τ : Fin t)
    (h : stepBlock ω τ = stepBlock ω' τ) :
    isLamp (ω τ) = isLamp (ω' τ) ∧ ((isLamp (ω τ)).isSome → inc ω τ = inc ω' τ) := by
  unfold stepBlock at h
  rcases h1 : isLamp (ω τ) with _ | j <;> rcases h2 : isLamp (ω' τ) with _ | j' <;>
    rw [h1, h2] at h
  · exact ⟨rfl, by simp⟩
  · simp [lampBlock] at h
  · simp [lampBlock] at h
  · obtain ⟨hj, hd⟩ := lampBlock_injective h
    exact ⟨by rw [hj], fun _ => hd⟩

private theorem nMovesBefore_eq_of_schedCode_eq {ω' : Fin t → Option (Move r m)}
    (h : schedCode ω = schedCode ω') (c : Fin r) (τ : Fin t) (hτ : (isLamp (ω τ)).isSome) :
    nMovesBefore ω c τ = nMovesBefore ω' c τ := by
  have hb := stepBlock_eq_of_schedCode_eq h
  have hinfo := fun σ => stepBlock_info ω σ (congrFun hb σ)
  rw [nMovesBefore_eq_sum_inc ω c τ, nMovesBefore_eq_sum_inc ω' c τ,
    (hinfo τ).2 hτ]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [(hinfo σ).1]
  split_ifs with hσ
  · rw [(hinfo σ).2 (by rw [(hinfo σ).1]; exact hσ.2)]
  · rfl

variable {V A : Type} [AddCommGroup A]

/-- Express a move’s lamp increment using its optional lamp address. -/
theorem lampInc_eq (hash : (Fin r → V) → A) (x : Option (Move r m))
    (u : Fin r → V) : lampInc hash x u = (isLamp x).elim 0 fun j => Pi.single j (hash u) := by
  cases x with
  | none => rfl
  | some tr =>
    simp only [lampInc, isLamp]
    split_ifs <;> rfl

/-- **Equal codes give equal translations** of the lamps, for the same histories. -/
theorem zOf_eq_of_schedCode_eq (T : ℕ) (hash : (Fin r → V) → A)
    {ω' : Fin t → Option (Move r m)} (h : schedCode ω = schedCode ω')
    (H : Fin r → Fin (T + 1) → V) : zOf T hash ω H = zOf T hash ω' H := by
  have hb := stepBlock_eq_of_schedCode_eq h
  refine sum_congr rfl fun τ _ => ?_
  rw [lampInc_eq, lampInc_eq, (stepBlock_info ω τ (congrFun hb τ)).1]
  rcases hl : isLamp (ω' τ) with _ | j
  · rfl
  · have hτ : (isLamp (ω τ)).isSome := by
      rw [(stepBlock_info ω τ (congrFun hb τ)).1, hl]
      rfl
    simp only [Option.elim]
    congr 2
    funext c
    rw [nMovesBefore_eq_of_schedCode_eq ω h c τ hτ]

/-! ### The length of the code -/

/-- The number of lamp additions of a schedule. -/
@[expose] def nLamps (ω : Fin t → Option (Move r m)) : ℕ :=
  ∑ τ : Fin t, if (isLamp (ω τ)).isSome then 1 else 0

/-- **The length of the code**: at most `2t` plus `⌈log₂ m⌉ + r` per lamp addition. -/
theorem length_schedCode_le :
    (schedCode ω).length ≤ 2 * t + nLamps ω * (Nat.clog 2 m + r) := by
  classical
  have hblock : ∀ τ, (stepBlock ω τ).length =
      if (isLamp (ω τ)).isSome then 1 + Nat.clog 2 m + r + ∑ c, inc ω τ c else 1 := by
    intro τ
    unfold stepBlock
    rcases isLamp (ω τ) with _ | j
    · rfl
    · simp only [Option.isSome_some, ite_true, lampBlock, List.length_cons, List.length_append,
        length_finIdxBits, List.length_flatten, List.map_ofFn, Function.comp_def,
        List.length_unaryCode, List.sum_ofFn, sum_add_distrib, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      ring
  have hlen : (schedCode ω).length = ∑ τ : Fin t, (stepBlock ω τ).length := by
    simp [schedCode, List.length_flatten, List.sum_ofFn]
  have hinc : ∑ τ : Fin t, (if (isLamp (ω τ)).isSome then ∑ c, inc ω τ c else 0) ≤ t := by
    calc ∑ τ : Fin t, (if (isLamp (ω τ)).isSome then ∑ c, inc ω τ c else 0)
        = ∑ c, ∑ τ : Fin t, (if τ.val < t ∧ (isLamp (ω τ)).isSome then inc ω τ c else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun τ _ => ?_
          simp only [τ.isLt, true_and]
          split_ifs <;> simp
      _ = ∑ c, nMovesBefore ω c (prevLampEnd ω t) :=
          sum_congr rfl fun c _ => sum_inc_eq ω c le_rfl
      _ ≤ ∑ c, nMoves ω c := sum_le_sum fun c _ => nMovesBefore_mono ω c (prevLampEnd_le ω t)
      _ ≤ t := sum_nMoves_le ω
  rw [hlen, sum_congr rfl fun τ _ => hblock τ]
  calc ∑ τ : Fin t, (if (isLamp (ω τ)).isSome then 1 + Nat.clog 2 m + r + ∑ c, inc ω τ c else 1)
      ≤ ∑ τ : Fin t, (1 + (if (isLamp (ω τ)).isSome then 1 else 0) * (Nat.clog 2 m + r) +
          if (isLamp (ω τ)).isSome then ∑ c, inc ω τ c else 0) :=
        sum_le_sum fun τ _ => by split_ifs <;> omega
    _ = t + nLamps ω * (Nat.clog 2 m + r) +
          ∑ τ : Fin t, (if (isLamp (ω τ)).isSome then ∑ c, inc ω τ c else 0) := by
        rw [sum_add_distrib, sum_add_distrib, nLamps, sum_mul]
        simp
    _ ≤ 2 * t + nLamps ω * (Nat.clog 2 m + r) := by omega

end Cslib.Probability.MarkovChain.Lamp
