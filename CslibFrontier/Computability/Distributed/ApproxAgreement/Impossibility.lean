/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ApproxAgreement.Model
public import Mathlib.Algebra.Order.Archimedean.Basic
import CslibFrontier.Computability.Distributed.AsyncByzantine.Impossibility
import CslibFrontier.Computability.Distributed.Byzantine.NodeBound
import Mathlib.Tactic.Linarith

/-!
# Synchronous and Asynchronous `2 ≤ |P| ≤ 3 * t` Impossibility for Approximate Agreement

This module proves the `2 ≤ Fintype.card P ≤ 3 * t` unit-interval (`ε < 1`) covering/split-brain
impossibility bounds for both synchronous (`not_solvesUnitSyncApproxAgreement`) and asynchronous
(`AsyncProtocol.not_solvesUnitAsyncApproxAgreement`) approximate Byzantine agreement, together with
the sharp synchronous threshold characterization `exists_solvesUnitSyncApproxAgreement_iff` (after
[Fischer, Lynch and Merritt][FischerLynchMerritt1985] and Section 7 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]).

## Main results

* `Cslib.Distributed.ApproxAgreement.not_solvesUnitSyncApproxAgreement_of_partition`,
  `Cslib.Distributed.ApproxAgreement.not_solvesUnitSyncApproxAgreement`: unit-interval synchronous
  impossibility for `2 ≤ Fintype.card P ≤ 3 * t` and `ε < 1`.
* `Cslib.Distributed.ApproxAgreement.exists_solvesUnitSyncApproxAgreement_iff`: sharp threshold
  `Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P` for `SolvesUnitSyncApproxAgreement` (`0 < ε < 1`).
* `Cslib.Distributed.ApproxAgreement.AsyncProtocol.not_solvesUnitAsyncApproxAgreement_of_partition`,
  `Cslib.Distributed.ApproxAgreement.AsyncProtocol.not_solvesUnitAsyncApproxAgreement`:
  unit-interval asynchronous split-brain impossibility for `2 ≤ Fintype.card P ≤ 3 * t` and
  `ε < 1`.

## References

* [D. Dolev, N. A. Lynch, S. S. Pinter, E. W. Stark, W. E. Weihl, *Reaching approximate agreement
  in the presence of faults*][DolevLynchPinterStarkWeihl1986]
* [M. J. Fischer, N. A. Lynch, M. Merritt, *Easy impossibility proofs for distributed consensus
  problems*][FischerLynchMerritt1985]
-/

public section

namespace Cslib.Distributed.ApproxAgreement

open Cslib Cslib.ωSequence Cslib.Distributed.AsyncByzantine
open Cslib.Distributed.Byzantine (SyncProtocol)

/-! ### Synchronous `2 ≤ |P| ≤ 3 * t` covering impossibility and sharp threshold -/

section SyncImpossibility

variable {P K S M : Type*} [DecidableEq P] [Field K] [LinearOrder K]
  (πK : SyncProtocol P K K S M)

/-- **Covering impossibility for unit-interval synchronous `ε`-approximate Byzantine agreement**
(`ε < 1`): if `P` splits into three groups of size at most `t` with witnesses `a` in group `0` and
`c` in group `2`, no protocol achieves `SolvesUnitSyncApproxAgreement πK t R ε` for `ε < 1` (in
particular for `ε < 1 / 2`), adapting [Fischer, Lynch and Merritt][FischerLynchMerritt1985]. -/
theorem not_solvesUnitSyncApproxAgreement_of_partition [Fintype P] [IsStrictOrderedRing K]
    {t R : ℕ} {ε : K} (hε : ε < 1) (g : P → Fin 3)
    (hcard : ∀ k : Fin 3, (Finset.univ.filter fun i => g i = k).card ≤ t)
    {a c : P} (ha : g a = 0) (hc : g c = 2) :
    ¬ SolvesUnitSyncApproxAgreement πK t R ε := by
  intro h
  obtain ⟨adv₀, adv₁, adv₂, hst₂, hst₀⟩ := πK.exists_hexagon_adv g (0 : K) 1
  have hmem (k j) : j ∉ ({i | g i = k} : Finset P) ↔ g j ≠ k := by simp
  have h₀ := h.validity _ (hcard 0) adv₀ (fun _ => 0) 0 0
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => ⟨le_rfl, le_rfl⟩) c ((hmem 0 c).2 (by simp [hc]))
  have h₂ := h.validity _ (hcard 2) adv₂ (fun _ => 1) 1 1
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => ⟨le_rfl, le_rfl⟩) a ((hmem 2 a).2 (by simp [ha]))
  have h₁ := h.agreement _ (hcard 1) adv₁ (fun j => if g j = 0 then (1 : K) else 0)
    (fun _ _ => by split_ifs <;> simp) a ((hmem 1 a).2 (by simp [ha]))
    c ((hmem 1 c).2 (by simp [hc]))
  have hc0 := le_antisymm h₀.2 h₀.1
  have ha1 := le_antisymm h₂.2 h₂.1
  simp only [SyncProtocol.decision] at hc0 ha1 h₁
  rw [← hst₀ R a ha, ← hst₂ R c hc, ha1, hc0, sub_zero, abs_one] at h₁
  linarith

/-- **No unit-interval synchronous `ε`-approximate Byzantine agreement for `2 ≤ |P| ≤ 3 * t` and
`ε < 1`:** adapts the `3t + 1` covering lower bound proved in
[Fischer, Lynch and Merritt][FischerLynchMerritt1985] (and cited in Section 7, p. 515 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]) to
`SolvesUnitSyncApproxAgreement` (including `|P| = 2` via an empty middle group). -/
theorem not_solvesUnitSyncApproxAgreement [Fintype P] [IsStrictOrderedRing K]
    {t R : ℕ} {ε : K} (h2 : 2 ≤ Fintype.card P) (h3 : Fintype.card P ≤ 3 * t) (hε : ε < 1) :
    ¬ SolvesUnitSyncApproxAgreement πK t R ε := by
  obtain ⟨g, a, c, hcard, ha, hc⟩ := Byzantine.exists_three_partition h2 h3
  exact not_solvesUnitSyncApproxAgreement_of_partition πK hε g hcard ha hc

end SyncImpossibility

/-- **Sharp threshold for unit-interval, fixed-horizon synchronous approximate Byzantine agreement**
(milestone step toward `#7116`, after Section 3 and Section 7, p. 515 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986], rather than that paper's
unbounded-input, dynamically halting Theorem 1): over any Archimedean linearly ordered field `K` and
accuracy `0 < ε < 1`, a deterministic synchronous protocol on `P` solving
`SolvesUnitSyncApproxAgreement t R ε` for some fixed horizon `R` exists **if and only if**
`Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P`. The degenerate `|P| ≤ 1` branch is witnessed by
`SyncProtocol.ownInput`; `3 * t < |P|` sufficiency is witnessed by `syncApproxProtocol`; and
necessity for `2 ≤ |P| ≤ 3 * t` follows from `not_solvesUnitSyncApproxAgreement`
adapting [Fischer, Lynch and Merritt][FischerLynchMerritt1985]. -/
theorem exists_solvesUnitSyncApproxAgreement_iff.{u} (P : Type*) (K : Type u)
    [Fintype P] [DecidableEq P]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    (t : ℕ) {ε : K} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ (S M : Type u) (π : SyncProtocol P K K S M) (R : ℕ),
      SolvesUnitSyncApproxAgreement π t R ε) ↔
      Fintype.card P ≤ 1 ∨ 3 * t < Fintype.card P := by
  constructor
  · rintro ⟨S, M, π, R, hsol⟩
    by_contra! h
    exact not_solvesUnitSyncApproxAgreement π (by omega) h.2 hε1 hsol
  · rintro (h1 | h3t)
    · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h1
      exact ⟨K, PUnit.{u + 1}, SyncProtocol.ownInput P K, 0,
        solvesUnitSyncApproxAgreement_ownInput t 0 hε0.le⟩
    · obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε0 (by norm_num : (1 / 2 : K) < 1)
      exact ⟨K, K, syncApproxProtocol P K t, R,
        solvesUnitSyncApproxAgreement_syncApprox h3t (one_div_pow (2 : K) R ▸ hR.le)⟩

/-! ### Asynchronous `2 ≤ |P| ≤ 3 * t` split-brain impossibility -/

namespace AsyncProtocol

variable {P S M K : Type*} [DecidableEq P] [DecidableEq M]
  [Field K] [LinearOrder K] (πK : AsyncProtocol P K S M)

/-- **Split-brain impossibility for unit-interval asynchronous `ε`-approximate Byzantine agreement**
(`ε < 1`): if `P` is partitioned into pairwise disjoint groups `A, B, C` each of size at most `t`
with `a₀ ∈ A` and `c₀ ∈ C` (`B` may be empty), no protocol solves
`SolvesUnitAsyncApproxAgreement t ε` for `ε < 1`. -/
theorem not_solvesUnitAsyncApproxAgreement_of_partition [Fintype P] [IsStrictOrderedRing K]
    {t : ℕ} {ε : K} (hε : ε < 1)
    (A B C : Finset P)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcover : ∀ p : P, p ∈ A ∨ p ∈ B ∨ p ∈ C)
    (hA : A.card ≤ t) (hB : B.card ≤ t) (hC : C.card ≤ t)
    {a₀ c₀ : P} (ha₀ : a₀ ∈ A) (hc₀ : c₀ ∈ C) :
    ¬ πK.SolvesUnitAsyncApproxAgreement t ε := by
  intro hsol
  have hc₀_not_A : c₀ ∉ A := Finset.disjoint_right.mp hAC hc₀
  have ha₀_not_C : a₀ ∉ C := Finset.disjoint_left.mp hAC ha₀
  have ha₀_not_B : a₀ ∉ B := Finset.disjoint_left.mp hAB ha₀
  have hc₀_not_B : c₀ ∉ B := Finset.disjoint_right.mp hBC hc₀
  have hcoverA : ∀ p, p ∉ A → p ∈ B ∨ p ∈ C := fun p hp => (hcover p).resolve_left hp
  have hcoverC : ∀ p, p ∉ C → p ∈ B ∨ p ∈ A := fun p hp =>
    (hcover p).elim Or.inr fun h => h.elim Or.inl (absurd · hp)
  let x_split : P → K := fun p => if p ∈ A then 1 else 0
  -- A fair honest run with faulty set `G` and constant input `c ∈ [0, 1]`: `q ∉ G` decides `c`.
  have hrun (G : Finset P) (c : K) (q : P) (hG : G.card ≤ t) (hq : q ∉ G) (hc : c ∈ Set.Icc 0 1) :
      ∃ (ss : ωSequence (State P S M K)) (xs : ωSequence (Action P M)) (n : ℕ),
        (∀ k, (xs k).IsHonest) ∧ (ss n).ProcDecided q c ∧
        ((πK.toBroadcast (fun _ => c) a₀).lts G).MTr
          ((πK.toBroadcast (fun _ => c) a₀).start G none) (xs.extract 0 n) (ss n) := by
    obtain ⟨ss, xs, ha_bc, hhon⟩ :=
      (πK.toBroadcast (fun _ => c) a₀).exists_honest_admissibleRun G none
    have ha_run := (πK.admissibleRun_iff_toBroadcast G (fun _ => c) a₀ ss xs).mpr ha_bc
    obtain ⟨n, v, hdec⟩ := hsol.termination G hG _ (fun _ _ => hc) ss xs ha_run q hq
    have hm := hsol.validity G hG _ c c (fun _ _ => hc) (fun _ _ => ⟨le_rfl, le_rfl⟩) (ss n)
      (πK.admissibleRun_reachable ha_run n) q hq v hdec
    obtain rfl := le_antisymm hm.2 hm.1
    exact ⟨ss, xs, n, hhon, hdec, ha_bc.1 ▸ ha_bc.2.1.extract_mTr (Nat.zero_le n)⟩
  -- Run 1 (`A` silent faulty, all inputs `0`): `c₀ ∈ C` decides `0`.
  obtain ⟨ss₀, xs₀, n₀, hhon₀, hdec₀, hmtr₀⟩ := hrun A 0 c₀ hA hc₀_not_A ⟨le_rfl, zero_le_one⟩
  -- Run 2 (`C` silent faulty, all inputs `1`): `a₀ ∈ A` decides `1`.
  obtain ⟨ss₁, xs₁, n₁, hhon₁, hdec₁, hmtr₁⟩ := hrun C 1 a₀ hC ha₀_not_C ⟨zero_le_one, le_rfl⟩
  -- Run 3 (`B` equivocating faulty, `x_split`): replay `C` from Run 1, then `A` from Run 2.
  let u₀ := πK.start B x_split
  have hreplay (G F_other : Finset P) (c : K) (u : State P S M K)
      {n : ℕ} {ss : ωSequence (State P S M K)} {xs : ωSequence (Action P M)}
      (hBG : Disjoint B G) (hFG : Disjoint F_other G)
      (hcovG : ∀ p, p ∉ F_other → p ∈ B ∨ p ∈ G)
      (hxG : ∀ p ∈ G, x_split p = c)
      (hprocG : ∀ p ∈ G, u.proc p = u₀.proc p)
      (hmsgG : ∀ e : Envelope P M, e.src ∈ G → u₀.msgs.count e ≤ u.msgs.count e)
      (hmtr : ((πK.toBroadcast (fun _ => c) a₀).lts F_other).MTr
        ((πK.toBroadcast (fun _ => c) a₀).start F_other none) (xs.extract 0 n) (ss n))
      (hhon : ∀ k, (xs k).IsHonest) :
      ∃ yl u', (πK.lts B).MTr u yl u' ∧
        (∀ p ∈ G, u'.proc p = (ss n).proc p) ∧
        (∀ p ∉ G, u'.proc p = u.proc p) ∧
        (∀ e : Envelope P M, e.src ∉ G → u'.msgs.count e = u.msgs.count e) := by
    refine (πK.toBroadcast (fun _ => c) a₀).replay_subset_mTr hBG hmtr
      (forall_mem_extract fun j _ => hhon j)
      (fun e he => hcovG e.src
        ((πK.toBroadcast (fun _ => c) a₀).start_msgs_src_notMem F_other none he))
      hcovG (fun p hpG => ?_) (fun e heG _ => ?_)
    · rw [hprocG p hpG, πK.toBroadcast_start F_other (fun _ => c) a₀ none]
      simp only [u₀, start, hxG p hpG]
    · have hnotF : e.src ∉ F_other := Finset.disjoint_right.mp hFG heG
      have hnotB : e.src ∉ B := Finset.disjoint_right.mp hBG heG
      refine le_trans ?_ (hmsgG e heG)
      dsimp only [u₀]
      rw [πK.toBroadcast_start F_other (fun _ => c) a₀ none, start, start,
        count_bind_tagSender_ite F_other _ hnotF, count_bind_tagSender_ite B _ hnotB, hxG e.src heG]
  obtain ⟨yl₀, u₁, hyl₀, hu₁_C, hu₁_out, hu₁_msg⟩ :=
    hreplay C A 0 u₀ hBC hAC hcoverA
      (fun p hpC => ite_eq_right (Finset.disjoint_right.mp hAC hpC))
      (fun _ _ => rfl) (fun _ _ => le_rfl) hmtr₀ hhon₀
  obtain ⟨yl₁, u₂, hyl₁, hu₂_A, hu₂_out, _⟩ :=
    hreplay A C 1 u₁ hAB.symm hAC.symm hcoverC
      (fun p hpA => ite_eq_left hpA)
      (fun p hpA => hu₁_out p (Finset.disjoint_left.mp hAC hpA))
      (fun e heA => le_of_eq (hu₁_msg e (Finset.disjoint_left.mp hAC heA)).symm) hmtr₁ hhon₁
  have hreach : πK.Reachable B x_split u₂ := ⟨yl₀ ++ yl₁, LTS.MTr.comp (πK.lts B) hyl₀ hyl₁⟩
  have ha_dec : u₂.ProcDecided a₀ 1 :=
    (congrArg ProcState.out (hu₂_A a₀ ha₀)).trans hdec₁
  have hc_dec : u₂.ProcDecided c₀ 0 :=
    (congrArg ProcState.out ((hu₂_out c₀ hc₀_not_A).trans (hu₁_C c₀ hc₀))).trans hdec₀
  have hx_split_Icc : ∀ k ∉ B, x_split k ∈ Set.Icc (0 : K) 1 := fun k _ => by
    by_cases hkA : k ∈ A <;> simp [x_split, hkA]
  have habs := hsol.agreement B hB x_split hx_split_Icc u₂ hreach
    a₀ ha₀_not_B c₀ hc₀_not_B 1 0 ha_dec hc_dec
  rw [sub_zero, abs_one] at habs
  linarith

/-- **No unit-interval asynchronous `ε`-approximate Byzantine agreement for `2 ≤ |P| ≤ 3 * t` and
`ε < 1`:** asynchronous split-brain analogue of the `3t + 1` bound of
[Fischer, Lynch and Merritt][FischerLynchMerritt1985] (cited in Section 7, p. 515 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]). Covers both `n = 2`
(empty middle group) and `3 ≤ n ≤ 3 * t`, and in particular every `ε < 1 / 2`. -/
theorem not_solvesUnitAsyncApproxAgreement [Fintype P] [IsStrictOrderedRing K]
    {t : ℕ} {ε : K} (h2 : 2 ≤ Fintype.card P) (h3 : Fintype.card P ≤ 3 * t) (hε : ε < 1) :
    ¬ πK.SolvesUnitAsyncApproxAgreement t ε := by
  obtain ⟨g, a₀, c₀, hcard, ha₀, hc₀⟩ := Byzantine.exists_three_partition h2 h3
  let grp : Fin 3 → Finset P := fun k => Finset.univ.filter fun i => g i = k
  have hdisj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → Disjoint (grp k₁) (grp k₂) := fun k₁ k₂ hne =>
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => hne (h₁.symm.trans h₂)
  have hcov : ∀ p : P, p ∈ grp 0 ∨ p ∈ grp 1 ∨ p ∈ grp 2 := fun p => by
    match h : g p with | 0 | 1 | 2 => simp [grp, h]
  exact πK.not_solvesUnitAsyncApproxAgreement_of_partition hε (grp 0) (grp 1) (grp 2)
    (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 1 2 (by decide))
    hcov (hcard 0) (hcard 1) (hcard 2)
    (a₀ := a₀) (c₀ := c₀)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩)

end AsyncProtocol

end Cslib.Distributed.ApproxAgreement
