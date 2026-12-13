/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.StableMatching.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Algorithms.Lean.StableMatching.DeferredAcceptance
import CslibFrontier.Foundations.Data.Finset.Involution
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-!
# Stable roommates problem

This module formalizes the non-bipartite **stable roommates** extension of two-sided stable
matching ([GaleShapley1962]; [SchummerVohra2007], Section 10.4.3, pp. 261–262;
[GusfieldIrving1989]).

`n` agents indexed by `Fin n` each hold a strict complete preference list (`RoommatesInstance.pref`)
over `Fin n`; since matchings are fixed-point-free involutions (`RoommatesMatching n`) and blocking
pairs consist of distinct agents `i ≠ j`, stability depends only on each agent's strict ranking of
the other `n - 1` agents.

## Main definitions

* `Cslib.Algorithms.Lean.StableMatching.RoommatesMatching`: a fixed-point-free involution pairing
  the `n` agents into disjoint roommate pairs.
* `Cslib.Algorithms.Lean.StableMatching.RoommatesInstance`: strict preference lists for `n` agents.
* `RoommatesInstance.IsBlockingPair`, `RoommatesInstance.IsStable`: blocking pairs and stability.
* `RoommatesMatching.ofMatching`, `Instance.toRoommates`: bipartite embedding of a two-sided
  `Instance n` into a `RoommatesInstance (2 * n)`.
* `RoommatesInstance.cyclicInstance`, `RoommatesInstance.galeShapleyFour`: the cyclic nonexistence
  family for every `n ≥ 4` and the `4`-agent example of [GaleShapley1962] and [SchummerVohra2007],
  Section 10.4.3, pp. 261–262 (with the p. 262 column `≻_4` printed typo `2, 1, 4` corrected to
  `2, 1, 3`, and noting that nonexistence holds regardless of agent `3`'s preferences).

## Main results

* `RoommatesMatching.even`, `isEmpty_roommatesMatching_of_odd`: a roommates matching exists only
  for even `n`.
* `RoommatesMatching.eq_two`, `RoommatesInstance.exists_isStable_two`: for `n = 2`, the unique
  roommates matching is stable for every preference profile.
* `Instance.isStable_toRoommates_ofMatching_iff`, `Instance.exists_isStable_toRoommates`: every
  bipartite roommates instance arising from a two-sided market `Instance n` admits a stable
  roommates matching (via Gale–Shapley deferred acceptance).
* `RoommatesInstance.isBlockingPair_cyclicInstance_zero`,
  `RoommatesInstance.isBlockingPair_cyclicInstance_one`,
  `RoommatesInstance.isBlockingPair_cyclicInstance_two`: explicit blocking pairs whenever agent
  `0`, `1`, or `2` is matched outside `{0, 1, 2}` (matching [SchummerVohra2007], p. 262).
* `RoommatesInstance.not_exists_isStable_cyclicInstance`,
  `RoommatesInstance.not_exists_isStable_galeShapleyFour`,
  `RoommatesInstance.exists_not_exists_isStable_of_four_le`: unlike bipartite stable matching, a
  stable roommates matching need not exist for any `n ≥ 4` (in particular for every even `n ≥ 4`).

## References

* [GaleShapley1962] (primary PDF unverified)
* [GusfieldIrving1989] (primary PDF unverified)
* [SchummerVohra2007], Section 10.4.3, pp. 261–262
-/

public section

namespace Cslib.Algorithms.Lean.StableMatching

/-! ### Roommates matchings -/

/-- A perfect roommates matching on `Fin n`: a fixed-point-free involution pairing agents into
disjoint pairs. -/
@[ext]
structure RoommatesMatching (n : ℕ) where
  /-- Partner assigned to agent `i`. -/
  partner : Fin n → Fin n
  /-- No agent is matched to itself. -/
  no_fixed : ∀ i, partner i ≠ i
  /-- Pairing is symmetric: if `i` is matched to `j`, then `j` is matched to `i`. -/
  involutive : Function.Involutive partner

instance {n : ℕ} : DecidableEq (RoommatesMatching n) :=
  fun μ ν => decidable_of_iff (μ.partner = ν.partner)
    ⟨RoommatesMatching.ext, congrArg RoommatesMatching.partner⟩

namespace RoommatesMatching

variable {n : ℕ}

/-- View a roommates matching as a permutation of `Fin n`. -/
@[expose] def toPerm (μ : RoommatesMatching n) : Equiv.Perm (Fin n) :=
  μ.involutive.toPerm

@[simp] theorem toPerm_apply (μ : RoommatesMatching n) (i : Fin n) :
    μ.toPerm i = μ.partner i := rfl

@[simp] theorem partner_partner (μ : RoommatesMatching n) (i : Fin n) :
    μ.partner (μ.partner i) = i :=
  μ.involutive i

theorem partner_injective (μ : RoommatesMatching n) : Function.Injective μ.partner :=
  μ.involutive.injective

theorem partner_eq_iff (μ : RoommatesMatching n) {i j : Fin n} :
    μ.partner i = j ↔ μ.partner j = i :=
  ⟨fun h => by rw [← h, μ.partner_partner], fun h => by rw [← h, μ.partner_partner]⟩

/-- Any `n` admitting a roommates matching must be even. -/
theorem even (μ : RoommatesMatching n) : Even n := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.even_card_of_involution (T := Finset.univ) μ.partner
      (fun _ _ => Finset.mem_univ _) (fun i _ => μ.involutive i) (fun i _ => μ.no_fixed i)

/-- The unique roommates matching on `2` agents, pairing `0` with `1`. -/
@[expose] def two : RoommatesMatching 2 where
  partner := ![1, 0]
  no_fixed i := by fin_cases i <;> decide
  involutive i := by fin_cases i <;> rfl

/-- On `2` agents, every roommates matching equals `RoommatesMatching.two`. -/
theorem eq_two (μ : RoommatesMatching 2) : μ = two := by
  ext i
  have hne : (μ.partner i).val ≠ i.val := Fin.val_ne_of_ne (μ.no_fixed i)
  have htwo : (two.partner i).val = 1 - i.val := by fin_cases i <;> rfl
  omega

end RoommatesMatching

/-- No roommates matching exists when the number of agents is odd. -/
theorem isEmpty_roommatesMatching_of_odd {n : ℕ} (h : Odd n) :
    IsEmpty (RoommatesMatching n) :=
  ⟨fun μ => (Nat.not_even_iff_odd.mpr h) μ.even⟩

/-! ### Stable roommates instances and stability -/

/-- A stable roommates instance with `n` agents indexed by `Fin n`. `pref i k` is agent `i`'s
`k`-th choice (rank `0` is most preferred). Stability inspects only pairs of distinct agents, so
each agent's ranking of the other `n - 1` agents is strict and complete. -/
structure RoommatesInstance (n : ℕ) where
  /-- Agent `i`'s preference list, from most to least preferred. -/
  pref : Fin n → Equiv.Perm (Fin n)

namespace RoommatesInstance

variable {n : ℕ} (I : RoommatesInstance n)

/-- The rank of agent `j` in agent `i`'s preference list (`0` is most preferred). -/
@[expose] def rank (i j : Fin n) : Fin n := (I.pref i).symm j

/-- Agent `i` strictly prefers agent `j` to agent `j'`. -/
@[expose] def Prefers (i j j' : Fin n) : Prop := I.rank i j < I.rank i j'

instance (i j j' : Fin n) : Decidable (I.Prefers i j j') :=
  inferInstanceAs (Decidable (_ < _))

/-- Distinct agents `(i, j)` block `μ` when each strictly prefers the other to its assigned
roommate in `μ`. -/
@[expose] def IsBlockingPair (μ : RoommatesMatching n) (i j : Fin n) : Prop :=
  i ≠ j ∧ I.Prefers i j (μ.partner i) ∧ I.Prefers j i (μ.partner j)

/-- A roommates matching is stable when no pair of distinct agents blocks it. -/
@[expose] def IsStable (μ : RoommatesMatching n) : Prop :=
  ∀ i j, ¬ I.IsBlockingPair μ i j

instance (μ : RoommatesMatching n) (i j : Fin n) : Decidable (I.IsBlockingPair μ i j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (μ : RoommatesMatching n) : Decidable (I.IsStable μ) :=
  inferInstanceAs (Decidable (∀ _, _))

theorem rank_injective (i : Fin n) : Function.Injective (I.rank i) :=
  (I.pref i).symm.injective

theorem isBlockingPair_symm (μ : RoommatesMatching n) (i j : Fin n) :
    I.IsBlockingPair μ i j ↔ I.IsBlockingPair μ j i :=
  ⟨fun ⟨hne, hij, hji⟩ => ⟨hne.symm, hji, hij⟩,
    fun ⟨hne, hji, hij⟩ => ⟨hne.symm, hij, hji⟩⟩

variable {I} in
/-- In a stable roommates matching, if `i` strictly prefers `j ≠ i` to its partner `μ.partner i`,
then `j` strictly prefers its own partner `μ.partner j` to `i`. -/
theorem IsStable.rank_lt {μ : RoommatesMatching n} (hμ : I.IsStable μ) {i j : Fin n}
    (hne : i ≠ j) (hi : I.rank i j < I.rank i (μ.partner i)) :
    I.rank j (μ.partner j) < I.rank j i := by
  rcases lt_trichotomy (I.rank j (μ.partner j)) (I.rank j i) with h | h | h
  · exact h
  · have hji : μ.partner j = i := I.rank_injective j h
    have hij : μ.partner i = j := (μ.partner_eq_iff).mpr hji
    rw [hij] at hi
    exact absurd hi (lt_irrefl _)
  · exact absurd ⟨hne, hi, h⟩ (hμ i j)

/-! ### `n = 2`: unique stable roommates matching -/

/-- For `n = 2`, the unique roommates matching `RoommatesMatching.two` is stable for every
preference profile. -/
theorem isStable_two (I : RoommatesInstance 2) : I.IsStable RoommatesMatching.two := by
  intro i j ⟨hne, hi, _⟩
  fin_cases i <;> fin_cases j
  · exact hne rfl
  · exact lt_irrefl _ hi
  · exact lt_irrefl _ hi
  · exact hne rfl

/-- Every `2`-agent roommates instance admits a stable roommates matching. -/
theorem exists_isStable_two (I : RoommatesInstance 2) :
    ∃ μ : RoommatesMatching 2, I.IsStable μ :=
  ⟨RoommatesMatching.two, I.isStable_two⟩

end RoommatesInstance

/-! ### Bipartite embedding of two-sided stable matching -/

section BipartiteEmbedding

variable {n : ℕ}

/-- Embed proposer `p : Fin n` as index `p.val` in `Fin (2 * n)`. -/
@[expose] def proposerIdx (p : Fin n) : Fin (2 * n) := ⟨p.val, by omega⟩

/-- Embed receiver `r : Fin n` as index `n + r.val` in `Fin (2 * n)`. -/
@[expose] def receiverIdx (r : Fin n) : Fin (2 * n) := ⟨n + r.val, by omega⟩

private def bipartiteEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Embed a two-sided matching `μ : Matching n` as a bipartite roommates matching on `2 * n`
agents, pairing `proposerIdx p` with `receiverIdx (μ p)`. -/
@[expose] def RoommatesMatching.ofMatching (μ : Matching n) : RoommatesMatching (2 * n) where
  partner i :=
    if h : i.val < n then
      receiverIdx (μ ⟨i.val, h⟩)
    else
      proposerIdx (μ.symm ⟨i.val - n, by omega⟩)
  no_fixed i := by
    intro heq
    have hv := congrArg Fin.val heq
    split_ifs at hv <;> simp only [proposerIdx, receiverIdx] at hv <;> omega
  involutive i := by
    dsimp only
    by_cases h1 : i.val < n
    · have hnot : ¬ (receiverIdx (μ ⟨i.val, h1⟩)).val < n := by simp [receiverIdx]
      simp only [h1, hnot, ↓reduceDIte]
      ext
      have heq : (⟨(receiverIdx (μ ⟨i.val, h1⟩)).val - n, by omega⟩ : Fin n) =
          μ ⟨i.val, h1⟩ := Fin.ext (by simp [receiverIdx])
      simp only [proposerIdx, heq, Equiv.symm_apply_apply]
    · have hlt : (proposerIdx (μ.symm ⟨i.val - n, by omega⟩)).val < n :=
        (μ.symm ⟨i.val - n, by omega⟩).isLt
      simp only [h1, hlt, ↓reduceDIte]
      ext
      simp only [receiverIdx, proposerIdx, Fin.eta, Equiv.apply_symm_apply]
      omega

@[simp] theorem RoommatesMatching.ofMatching_proposerIdx (μ : Matching n) (p : Fin n) :
    (RoommatesMatching.ofMatching μ).partner (proposerIdx p) = receiverIdx (μ p) := by
  simp [RoommatesMatching.ofMatching, proposerIdx]

@[simp] theorem RoommatesMatching.ofMatching_receiverIdx (μ : Matching n) (r : Fin n) :
    (RoommatesMatching.ofMatching μ).partner (receiverIdx r) = proposerIdx (μ.symm r) := by
  simp [RoommatesMatching.ofMatching, receiverIdx]

/-- Embed a two-sided stable matching market `I : Instance n` into a bipartite
`RoommatesInstance (2 * n)`: proposers (`0 .. n - 1`) rank all receivers (`n .. 2n - 1`) in
`I.propPref` order strictly above all proposers, and receivers rank all proposers in `I.recvPref`
order strictly above all receivers. -/
def Instance.toRoommates (I : Instance n) : RoommatesInstance (2 * n) where
  pref i :=
    match (bipartiteEquiv n).symm i with
    | Sum.inl p =>
      (bipartiteEquiv n).permCongr
        ((Equiv.sumCongr (I.propPref p) (Equiv.refl (Fin n))).trans
          (Equiv.sumComm (Fin n) (Fin n)))
    | Sum.inr r =>
      (bipartiteEquiv n).permCongr (Equiv.sumCongr (I.recvPref r) (Equiv.refl (Fin n)))

private theorem toRoommates_rank (I : Instance n) (x y : Fin n ⊕ Fin n) :
    I.toRoommates.rank (bipartiteEquiv n x) (bipartiteEquiv n y) =
      bipartiteEquiv n (match x, y with
        | Sum.inl p, Sum.inr r => Sum.inl (I.propRank p r)
        | Sum.inl _, Sum.inl p' => Sum.inr p'
        | Sum.inr r, Sum.inl p => Sum.inl (I.recvRank r p)
        | Sum.inr _, Sum.inr r' => Sum.inr r') := by
  cases x <;> cases y <;>
    simp [RoommatesInstance.rank, Instance.toRoommates, Instance.propRank, Instance.recvRank,
      Equiv.permCongr, Equiv.equivCongr]

/-- Stability of the embedded matching `RoommatesMatching.ofMatching μ` in `I.toRoommates` is
equivalent to two-sided stability of `μ` in `I`. -/
theorem Instance.isStable_toRoommates_ofMatching_iff (I : Instance n) (μ : Matching n) :
    I.toRoommates.IsStable (RoommatesMatching.ofMatching μ) ↔ I.IsStable μ := by
  have hop (p : Fin n) :
      (RoommatesMatching.ofMatching μ).partner (bipartiteEquiv n (Sum.inl p)) =
        bipartiteEquiv n (Sum.inr (μ p)) :=
    RoommatesMatching.ofMatching_proposerIdx μ p
  have hor (r : Fin n) :
      (RoommatesMatching.ofMatching μ).partner (bipartiteEquiv n (Sum.inr r)) =
        bipartiteEquiv n (Sum.inl (μ.symm r)) :=
    RoommatesMatching.ofMatching_receiverIdx μ r
  have hpr (p r : Fin n) :
      I.toRoommates.IsBlockingPair (RoommatesMatching.ofMatching μ)
          (bipartiteEquiv n (Sum.inl p)) (bipartiteEquiv n (Sum.inr r)) ↔
        I.IsBlockingPair μ p r := by
    have hne : bipartiteEquiv n (Sum.inl p) ≠ bipartiteEquiv n (Sum.inr r) :=
      (bipartiteEquiv n).injective.ne Sum.inl_ne_inr
    simp only [RoommatesInstance.IsBlockingPair, RoommatesInstance.Prefers, hne, ne_eq,
      not_false_eq_true, true_and, hop, hor, toRoommates_rank, Instance.IsBlockingPair,
      Instance.PropPrefers, Instance.RecvPrefers]
    rfl
  have hnot (a b : Fin n) : ¬ bipartiteEquiv n (Sum.inr a) < bipartiteEquiv n (Sum.inl b) := by
    change ¬ n + a.val < b.val
    omega
  refine ⟨fun hstab p r h => hstab _ _ ((hpr p r).mpr h), fun hstab i j hblk => ?_⟩
  rcases (bipartiteEquiv n).surjective i with ⟨p | r, rfl⟩ <;>
    rcases (bipartiteEquiv n).surjective j with ⟨p' | r', rfl⟩
  · have hij := hblk.2.1
    rw [RoommatesInstance.Prefers, hop, toRoommates_rank, toRoommates_rank] at hij
    exact hnot _ _ hij
  · exact hstab p r' ((hpr p r').mp hblk)
  · exact hstab p' r ((hpr p' r).mp ((I.toRoommates.isBlockingPair_symm _ _ _).mp hblk))
  · have hij := hblk.2.1
    rw [RoommatesInstance.Prefers, hor, toRoommates_rank, toRoommates_rank] at hij
    exact hnot _ _ hij

/-- Every bipartite roommates instance `I.toRoommates` admits a stable roommates matching,
witnessed by Gale–Shapley deferred acceptance on `I`. -/
theorem Instance.exists_isStable_toRoommates (I : Instance n) :
    ∃ μ : RoommatesMatching (2 * n), I.toRoommates.IsStable μ :=
  ⟨RoommatesMatching.ofMatching I.deferredAcceptance,
    (I.isStable_toRoommates_ofMatching_iff I.deferredAcceptance).mpr I.isStable_deferredAcceptance⟩

end BipartiteEmbedding

/-! ### Nonexistence for `n ≥ 4` (Gale–Shapley 1962; NRTV §10.4.3, pp. 261–262) -/

namespace RoommatesInstance

/-- Cyclic roommates preference family on `n ≥ 4` agents generalizing the `4`-agent example of
[GaleShapley1962] and [SchummerVohra2007], Section 10.4.3, pp. 261–262:

* agent `0` ranks `2 > 1 > {3, …, n - 1}` (via `Equiv.swap 0 2`),
* agent `1` ranks `0 > 2 > {3, …, n - 1}` (via `Equiv.swap 1 2`),
* agent `2` ranks `1 > 0 > {3, …, n - 1}` (via `Equiv.swap 0 1`),
* every agent `i ≥ 3` holds an arbitrary preference list `rest i`. -/
@[expose] def cyclicInstance (n : ℕ) (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) : RoommatesInstance n where
  pref i :=
    if i.val = 0 then Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
    else if i.val = 1 then Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
    else if i.val = 2 then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    else rest i

private theorem isBlockingPair_cyclicInstance {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) (μ : RoommatesMatching n) (k : Fin 3)
    (hk : 3 ≤ (μ.partner (Fin.castLE (by omega) k)).val) :
    (cyclicInstance n hn rest).IsBlockingPair μ
      (Fin.castLE (by omega) k) (Fin.castLE (by omega) (k + 1)) := by
  set I := cyclicInstance n hn rest
  set a : Fin n := Fin.castLE (by omega) k
  set b : Fin n := Fin.castLE (by omega) (k + 1)
  have hab : a ≠ b := (Fin.castLE_injective (by omega)).ne (by fin_cases k <;> decide)
  have hrab : (I.rank a b).val = 1 := by
    fin_cases k <;> simp [I, a, b, rank, cyclicInstance, Equiv.swap_apply_def, Fin.ext_iff]
  have hne_lt (c : Fin 3) : μ.partner a ≠ Fin.castLE (by omega) c :=
    fun h => Nat.not_le_of_lt c.isLt (congrArg Fin.val h ▸ hk)
  have hrax : I.rank a (μ.partner a) = μ.partner a := by
    fin_cases k
    · exact Equiv.swap_apply_of_ne_of_ne (hne_lt 0) (hne_lt 2)
    · exact Equiv.swap_apply_of_ne_of_ne (hne_lt 1) (hne_lt 2)
    · exact Equiv.swap_apply_of_ne_of_ne (hne_lt 0) (hne_lt 1)
  have hrba : I.rank b a = ⟨0, by omega⟩ := by
    fin_cases k <;> simp [I, a, b, rank, cyclicInstance, Equiv.swap_apply_def, Fin.ext_iff]
  refine ⟨hab, ?_, ?_⟩
  · rw [Prefers, Fin.lt_def, hrab, hrax]
    omega
  · rw [Prefers, Fin.lt_def, hrba]
    exact Nat.pos_of_ne_zero fun h0 =>
      hne_lt (k + 1) (μ.partner_eq_iff.mpr (I.rank_injective b ((Fin.ext h0).trans hrba.symm)))

/-- In `cyclicInstance n hn rest`, any matching pairing agent `0` outside `{0, 1, 2}` is blocked
by `(0, 1)` (cf. [SchummerVohra2007], p. 262: pairing agent 1 with 4 is blocked by `(1, 2)`). -/
theorem isBlockingPair_cyclicInstance_zero {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) (μ : RoommatesMatching n)
    (h0 : 3 ≤ (μ.partner ⟨0, by omega⟩).val) :
    (cyclicInstance n hn rest).IsBlockingPair μ ⟨0, by omega⟩ ⟨1, by omega⟩ :=
  isBlockingPair_cyclicInstance hn rest μ 0 h0

/-- In `cyclicInstance n hn rest`, any matching pairing agent `1` outside `{0, 1, 2}` is blocked
by `(1, 2)` (cf. [SchummerVohra2007], p. 262: pairing agent 2 with 4 is blocked by `(2, 3)`). -/
theorem isBlockingPair_cyclicInstance_one {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) (μ : RoommatesMatching n)
    (h1 : 3 ≤ (μ.partner ⟨1, by omega⟩).val) :
    (cyclicInstance n hn rest).IsBlockingPair μ ⟨1, by omega⟩ ⟨2, by omega⟩ :=
  isBlockingPair_cyclicInstance hn rest μ 1 h1

/-- In `cyclicInstance n hn rest`, any matching pairing agent `2` outside `{0, 1, 2}` is blocked
by `(2, 0)` (cf. [SchummerVohra2007], p. 262: pairing agent 3 with 4 is blocked by `(3, 1)`). -/
theorem isBlockingPair_cyclicInstance_two {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) (μ : RoommatesMatching n)
    (h2 : 3 ≤ (μ.partner ⟨2, by omega⟩).val) :
    (cyclicInstance n hn rest).IsBlockingPair μ ⟨2, by omega⟩ ⟨0, by omega⟩ :=
  isBlockingPair_cyclicInstance hn rest μ 2 h2

/-- No stable roommates matching exists for `cyclicInstance n hn rest`, for any `n ≥ 4` and any
choice of preference lists `rest` for agents `3, …, n - 1`. -/
theorem not_exists_isStable_cyclicInstance {n : ℕ} (hn : 4 ≤ n)
    (rest : Fin n → Equiv.Perm (Fin n)) :
    ¬ ∃ μ : RoommatesMatching n, (cyclicInstance n hn rest).IsStable μ := by
  rintro ⟨μ, hstab⟩
  have hclosed (i : Fin n) (hi : i ∈ Finset.Iio (⟨3, by omega⟩ : Fin n)) :
      μ.partner i ∈ Finset.Iio (⟨3, by omega⟩ : Fin n) := by
    rw [Finset.mem_Iio] at hi ⊢
    by_contra hge
    exact hstab _ _ (isBlockingPair_cyclicInstance hn rest μ ⟨i.val, hi⟩ (not_lt.mp hge))
  have heven := Finset.even_card_of_involution μ.partner hclosed
    (fun i _ => μ.involutive i) (fun i _ => μ.no_fixed i)
  rw [Fin.card_Iio] at heven
  exact (by decide : ¬ Even 3) heven

/-- The `4`-agent stable roommates nonexistence example of [GaleShapley1962] and
[SchummerVohra2007], Section 10.4.3, pp. 261–262 (with `0, 1, 2, 3` indexing agents `1, 2, 3, 4`
and the printed p. 262 typo `2, 1, 4` in column `≻_4` corrected to `2, 1, 3`, i.e., `1 > 0 > 2`).
-/
@[expose] def galeShapleyFour : RoommatesInstance 4 :=
  cyclicInstance 4 le_rfl (fun _ => permOfInjective ![1, 0, 2, 3])

/-- Gale–Shapley's `4`-agent roommates instance admits no stable matching. -/
theorem not_exists_isStable_galeShapleyFour :
    ¬ ∃ μ : RoommatesMatching 4, galeShapleyFour.IsStable μ :=
  not_exists_isStable_cyclicInstance le_rfl _

/-- For every `n ≥ 4` (in particular, for every even market size `n ≥ 4`), there exists a
`RoommatesInstance n` admitting no stable roommates matching. -/
theorem exists_not_exists_isStable_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    ∃ I : RoommatesInstance n, ¬ ∃ μ : RoommatesMatching n, I.IsStable μ :=
  ⟨cyclicInstance n hn (fun _ => Equiv.refl _), not_exists_isStable_cyclicInstance hn _⟩

end RoommatesInstance

end Cslib.Algorithms.Lean.StableMatching
