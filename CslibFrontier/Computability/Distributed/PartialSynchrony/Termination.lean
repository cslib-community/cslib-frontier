/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineProtocol
public import CslibFrontier.Computability.Distributed.PartialSynchrony.OmissionSafety
public import CslibFrontier.Computability.Distributed.RoundRobin
import CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineSafety
import CslibFrontier.Tactic.FinsetCard

/-!
# Post-GST Bounded Termination Under Partial Synchrony

Post-stabilization termination of `byzQuorumProtocol` (`3 * t < Fintype.card P`, within
`gst + 6 * (t + 2)` rounds) and `omissionQuorumProtocol` (`2 * t < Fintype.card P`, within
`gst + 3 * (t + 2)` rounds) under the shared round-robin `Cslib.Distributed.rotatingCoordinator`
([Dwork, Lynch and Stockmeyer, §§3.2.1, 3.2.3][DworkLynchStockmeyer1988]).

## Main results

* `Cslib.Distributed.PartialSynchrony.byzQuorum_terminates_in_honest_view`,
  `Cslib.Distributed.PartialSynchrony.byzQuorum_terminates_after_gst`,
  `Cslib.Distributed.PartialSynchrony.solvesByzantinePartialSync_byzQuorumProtocol`: post-`GST`
  bounded termination and full consensus correctness of `byzQuorumProtocol` for `3 * t < |P|`.
* `Cslib.Distributed.PartialSynchrony.omission_terminates_in_honest_view`,
  `Cslib.Distributed.PartialSynchrony.omission_terminates_after_gst`,
  `Cslib.Distributed.PartialSynchrony.solvesOmissionPartialSync_omissionQuorumProtocol`: post-`GST`
  bounded termination and full consensus correctness of `omissionQuorumProtocol` for `2 * t < |P|`.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
-/

public section

namespace Cslib.Distributed.PartialSynchrony

open Finset

/-! ### Shared post-GST quorum and rotating-coordinator termination helpers -/

private theorem card_sub_le_filter_of_compl {P : Type*} [Fintype P]
    {F : Finset P} {t : ℕ} (hF : F.card ≤ t) {p : P → Prop} [DecidablePred p]
    (h : ∀ j ∉ F, p j) : Fintype.card P - t ≤ (Finset.univ.filter p).card := by
  classical
  have : Finset.univ \ F ⊆ Finset.univ.filter p := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ j, h j (Finset.mem_sdiff.1 hj).2⟩
  finset_card

private theorem findQuorumVal_of_compl {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) {F : Finset P} {t : ℕ} (hF : F.card ≤ t)
    (hn : 2 * t < Fintype.card P) {f : P → Option V} {v : V} (h : ∀ j ∉ F, f j = some v) :
    findQuorumVal procs (Fintype.card P - t) f = some v :=
  (findQuorumVal_eq_some_iff hprocs (by omega) f v).2 (card_sub_le_filter_of_compl hF h)

/-- Lift single-honest-view termination of a `k`-subround irrevocable protocol under
`rotatingCoordinator` to uniform post-`GST` termination by round `gst + k * (t + 2)`. -/
private theorem terminates_after_gst_of_honest_view {P V : Type*} [Fintype P] [DecidableEq P]
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    {F : Finset P} {t k : ℕ} (hk : 0 < k) (hF : F.card ≤ t) (ht : t < Fintype.card P)
    {deliver : ℕ → P → P → Bool} {gst : ℕ} (hgst : IsGST deliver F gst)
    {dec : ℕ → P → Option V}
    (hirrev : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ i val, dec r₁ i = some val → dec r₂ i = some val)
    (hview : ∀ vStar, rotatingCoordinator procs fallback vStar ∉ F →
      (∀ r, k * vStar ≤ r → r < k * (vStar + 1) → ∀ j ∉ F, ∀ i ∉ F, deliver r j i = true) →
      ∀ i ∉ F, (dec (k * (vStar + 1)) i).isSome = true) :
    ∀ i ∉ F, (dec (gst + k * (t + 2)) i).isSome = true := by
  let v₀ := (gst + (k - 1)) / k
  obtain ⟨vStar, hv₀_le, hvStar_le, hl⟩ :=
    exists_rotatingCoordinator_notMem hprocs fallback hF ht v₀
  have hgst_le_kv₀ : gst ≤ k * v₀ := by
    have hlt : gst + (k - 1) < k * (v₀ + 1) := Nat.lt_mul_div_succ (gst + (k - 1)) hk
    have hmul : k * (v₀ + 1) = k * v₀ + k := Nat.mul_succ k v₀
    omega
  have hkv₀_le : k * v₀ ≤ gst + (k - 1) := Nat.mul_div_le (gst + (k - 1)) k
  have hkvStar_ge : gst ≤ k * vStar := hgst_le_kv₀.trans (Nat.mul_le_mul_left k hv₀_le)
  have hkvStar_le : k * (vStar + 1) ≤ gst + k * (t + 2) := by
    have h1 : k * (vStar + 1) ≤ k * (v₀ + (t + 1)) := Nat.mul_le_mul_left k (by omega)
    rw [Nat.mul_add k v₀] at h1
    have h2 : k * (t + 2) = k * (t + 1) + k := Nat.mul_succ k (t + 1)
    omega
  have hdec := hview vStar hl fun r hr_ge _ j hj i hi => hgst r (hkvStar_ge.trans hr_ge) j hj i hi
  intro i hi
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 (hdec i hi)
  exact Option.isSome_iff_exists.2 ⟨val, hirrev hkvStar_le i val hval⟩

/-! ### Post-GST bounded termination of `byzQuorumProtocol` (`3 * t < Fintype.card P`) -/

section ByzLiveness

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {procs : List P} (leader : ℕ → P) {t : ℕ}

/-- Subround 0 lock-witness completeness: if view `v*` has reliable correct-to-correct delivery in
round `6 * v*` and some process `p` holds `locked = some lk` at round `6 * v*`, then every correct
process `i ∉ F` records `lk ∈ certPairs` at round `6 * v* + 1` and `lk.view < v*`. -/
private theorem subround0_lock_in_certPairs {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    {vStar : ℕ} (hdel0 : ∀ j ∉ F, ∀ i ∉ F, deliver (6 * vStar) j i = true)
    {p : P} {lk : ViewLock V}
    (hlk : ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * vStar) p).locked = some lk) :
    lk.view < vStar ∧ ∀ i ∉ F,
      lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
        F deliver adv x (6 * vStar + 1) i).certPairs := by
  obtain ⟨hlt_r, hwit⟩ := byzState_locked_witness leader hprocs hn hF (6 * vStar) p hlk
  have hlt : lk.view < vStar := by omega
  refine ⟨hlt, fun i hi => ?_⟩
  rw [byzQuorum_state_succ]
  simp only [byzUpdate, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (Nat.succ_pos 5),
    computeCertPairs, List.mem_filter, List.mem_dedup,
    List.mem_flatMap, decide_eq_true_eq, rawVoteCount, hlt, ↓reduceIte]
  have hW_mem : ∀ h ∈ (Finset.univ \ F).filter (fun h =>
      lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
        F deliver adv x (6 * vStar) h).votedViews),
      lk ∈ extractRawVotes
        (byzIncoming procs leader t F deliver adv x (6 * vStar) i h) := fun h hh => by
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hh
    simpa only [byzIncoming, hh.1, ↓reduceIte, hdel0 h hh.1 i hi, byzSend, Nat.mul_mod_right,
      extractRawVotes] using hh.2
  obtain ⟨h₀, hh₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hwit)
  refine ⟨⟨h₀, hprocs h₀, hW_mem h₀ hh₀⟩, ?_⟩
  rw [length_filter_dedup_eq_card hprocs]
  refine le_trans (by omega) (hwit.trans (Finset.card_le_card fun h hh => ?_))
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] using hW_mem h hh

/-- Subround 0 input-properness completeness: when round `6 * v*` delivers between all correct
processes, either some value `w₀` appears in `properReport.freqVals` at every correct process, or
`properReport.allProper = true` at every correct process. -/
private theorem subround0_proper_complete {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    {vStar : ℕ} (hdel0 : ∀ j ∉ F, ∀ i ∉ F, deliver (6 * vStar) j i = true) :
    (∃ w₀, ∀ i ∉ F, w₀ ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * vStar + 1) i).properReport.freqVals) ∨
    (∀ i ∉ F, ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * vStar + 1) i).properReport.allProper = true) := by
  have hH_init : ∀ i ∉ F, ∀ h ∉ F,
      extractRawInit (byzIncoming procs leader t F deliver adv x (6 * vStar) i h) = some (x h) :=
    fun i hi h hhF => by
      simp only [byzIncoming, hhF, ↓reduceIte, hdel0 h hhF i hi, byzSend,
        Nat.mul_mod_right, extractRawInit, byzState_input_eq]
  by_cases hex : ∃ w₀ : V, t + 1 ≤ ((Finset.univ \ F).filter fun h => x h = w₀).card
  · obtain ⟨w₀, hw₀⟩ := hex
    refine Or.inl ⟨w₀, fun i hi => ?_⟩
    rw [byzQuorum_state_succ]
    simp only [byzUpdate, Nat.mul_mod_right, computeProperReport,
      List.mem_filter, List.mem_dedup, List.mem_filterMap, decide_eq_true_eq]
    obtain ⟨h₀, hh₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hw₀)
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hh₀
    refine ⟨⟨h₀, hprocs h₀, ?_⟩, ?_⟩
    · rw [hH_init i hi h₀ hh₀.1, hh₀.2]
    · rw [countVal_eq_card hprocs]
      refine le_trans hw₀ (Finset.card_le_card fun h hh => ?_)
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hh ⊢
      rw [hH_init i hi h hh.1, hh.2]
  · refine Or.inr fun i hi => ?_
    rw [byzQuorum_state_succ]
    simp only [byzUpdate, Nat.mul_mod_right, computeProperReport, decide_eq_true_eq]
    constructor
    · rw [length_filter_dedup_eq_card hprocs]
      refine le_trans (by omega) (card_sub_le_filter_of_compl hF fun h hhF => ?_)
      rw [hH_init i hi h hhF, Option.isSome_some]
    · intro j hj
      simp only [List.mem_filter, List.mem_dedup] at hj
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hj.2
      rw [List.filter_filter, length_filter_dedup_eq_card hprocs]
      have hlt := Nat.lt_of_not_ge fun hge => hex ⟨w, hge⟩
      refine le_trans (by finset_card) (Finset.card_le_card (s := (Finset.univ \ F) \
        (Finset.univ \ F).filter fun h => x h = w) fun h hh => ?_)
      obtain ⟨hhH, hhnot⟩ := Finset.mem_sdiff.1 hh
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hhH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, hH_init i hi h hhH, Option.isSome_some, hw, ne_eq, Option.some.injEq,
        and_true]
      exact fun hx => hhnot (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ h, hhH⟩, hx⟩)

/-- Subround 1 honest-relay amplification: when round `6 * v* + 1` delivers between all correct
processes, any Boolean predicate `Q` on `(ProperReport, certPairs)` observed by `leader v* ∉ F`
from at least `|P| - t` senders is backed by at least `t + 1` correct relays (`3 * t < |P|`), and
therefore observed by every correct voter `i ∉ F` from at least `t + 1` senders. -/
private theorem subround1_certStatus_relay {F : Finset P}
    (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    {vStar : ℕ} (hl : leader vStar ∉ F)
    (hdel1 : ∀ j ∉ F, ∀ i ∉ F, deliver (6 * vStar + 1) j i = true)
    (Q : ProperReport V → List (ViewLock V) → Bool)
    (hcnt : Fintype.card P - t ≤ (Finset.univ.filter fun j =>
      (match extractCertStatus (byzIncoming procs leader t F deliver adv x (6 * vStar + 1)
          (leader vStar) j) with
        | some (rep, cp) => Q rep cp
        | none => false) = true).card)
    {i : P} (hi : i ∉ F) :
    (∃ j₀, (match extractCertStatus (byzIncoming procs leader t F deliver adv x (6 * vStar + 1)
          i j₀) with
        | some (rep, cp) => Q rep cp
        | none => false) = true) ∧
      t + 1 ≤ (Finset.univ.filter fun j =>
        (match extractCertStatus (byzIncoming procs leader t F deliver adv x (6 * vStar + 1)
            i j) with
          | some (rep, cp) => Q rep cp
          | none => false) = true).card := by
  let m1 := byzIncoming procs leader t F deliver adv x (6 * vStar + 1)
  have hm1_hon : ∀ r ∉ F, ∀ j ∉ F,
      extractCertStatus (m1 r j) =
        some (((byzQuorumProtocol P V procs leader t).byzantineState
            F deliver adv x (6 * vStar + 1) j).properReport,
          ((byzQuorumProtocol P V procs leader t).byzantineState
            F deliver adv x (6 * vStar + 1) j).certPairs) := fun r hr j hj => by
    simp only [m1, byzIncoming, hj, ↓reduceIte, hdel1 j hj r hr, byzSend,
      show (6 * vStar + 1) % 6 = 1 by omega, extractCertStatus]
  let S := (Finset.univ.filter fun j =>
    (match extractCertStatus (m1 (leader vStar) j) with
      | some (rep, cp) => Q rep cp
      | none => false) = true) \ F
  have hS_card : t + 1 ≤ S.card := by finset_card
  have hS_sub : S ⊆ Finset.univ.filter fun j =>
      (match extractCertStatus (m1 i j) with
        | some (rep, cp) => Q rep cp
        | none => false) = true := by
    intro j hj
    simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [hm1_hon i hi j hj.2, ← hm1_hon (leader vStar) hl j hj.2]
    exact hj.1
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) hS_card)
  exact ⟨⟨j₀, (Finset.mem_filter.1 (hS_sub hj₀)).2⟩, hS_card.trans (Finset.card_le_card hS_sub)⟩

private lemma mod_div_of_lt {m v k : ℕ} (hk : k < m) :
    (m * v + k) % m = k ∧ (m * v + k) / m = v := by
  simp [Nat.mod_eq_of_lt hk, Nat.mul_add_div (Nat.zero_lt_of_lt hk), Nat.div_eq_of_lt hk]

private lemma deliver_of_view_sync {P : Type*} {F : Finset P} {deliver : ℕ → P → P → Bool}
    {m vStar k : ℕ}
    (hsync : ∀ r, m * vStar ≤ r → r < m * (vStar + 1) → ∀ j ∉ F, ∀ i ∉ F, deliver r j i = true)
    (hk : k < m) {j i : P} (hj : j ∉ F) (hi : i ∉ F) :
    deliver (m * vStar + k) j i = true :=
  hsync _ (Nat.le_add_right _ _) (by rw [Nat.mul_succ]; omega) j hj i hi

/-- **Single-honest-view termination (`byzQuorum_terminates_in_honest_view`):** when
`3 * t < Fintype.card P`, `F.card ≤ t`, the view coordinator `leader v*` is correct (`∉ F`), and
all 6 subrounds `6 * v* .. 6 * v* + 5` of view `v*` deliver every message between correct
processes, every correct process `i ∉ F` has decided (`isSome = true`) at `6 * (v* + 1)`. -/
theorem byzQuorum_terminates_in_honest_view {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} {adv : ℕ → P → P → Option (ByzViewMsg V)} (x : P → V)
    {vStar : ℕ} (hl : leader vStar ∉ F)
    (hsync : ∀ r, 6 * vStar ≤ r → r < 6 * (vStar + 1) → ∀ j ∉ F, ∀ i ∉ F, deliver r j i = true) :
    ∀ i ∉ F, ((byzQuorumProtocol P V procs leader t).byzantineDecision
      F deliver adv x (6 * (vStar + 1)) i).isSome = true := by
  have hlen : procs.dedup.length = Fintype.card P := dedup_length_eq_card hprocs
  have hmd (k : ℕ) (hk : k < 6 := by decide) := mod_div_of_lt (m := 6) (v := vStar) hk
  have hdel (k : ℕ) {j i : P} (hj : j ∉ F) (hi : i ∉ F) (hk : k < 6 := by decide) :=
    deliver_of_view_sync hsync hk hj hi
  let st := (byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x
  have hlk_2_eq_0 (i : P) : (st (6 * vStar + 2) i).locked = (st (6 * vStar) i).locked :=
    (byzState_locked_unchanged_of_ne_four leader F deliver adv x (6 * vStar + 1) (by omega) i).trans
      (byzState_locked_unchanged_of_ne_four leader F deliver adv x (6 * vStar) (by omega) i)
  -- Step 1 (end of Subround 1): honest leader prepares `some prop` accepted by every `i ∉ F`.
  have hprop_ok : ∃ prop : Proposal V,
      (st (6 * vStar + 2) (leader vStar)).leaderProposal = some prop ∧
      ∀ i ∉ F, acceptsProposal t (st (6 * vStar + 2) i) prop = true := by
    let m1 := byzIncoming procs leader t F deliver adv x (6 * vStar + 1)
    have hm1_hon : ∀ i ∉ F, ∀ j ∉ F, extractCertStatus (m1 i j) =
        some ((st (6 * vStar + 1) j).properReport, (st (6 * vStar + 1) j).certPairs) :=
      fun _ hi _ hj => by
        simp only [m1, byzIncoming, hj, ↓reduceIte, hdel 1 hj hi, byzSend, (hmd 1).1,
          extractCertStatus, st]
    let allCandsL := (procs.dedup.flatMap fun j =>
      ((extractCertStatus (m1 (leader vStar) j)).map Prod.snd).getD []).dedup
    let lCerts := allCandsL.filter fun lk =>
      decide (procs.dedup.length - t ≤ certSupportCount procs vStar (m1 (leader vStar)) lk)
    have hlock_in_lCerts : ∀ p lk, (st (6 * vStar) p).locked = some lk → lk ∈ lCerts :=
      fun p lk hplk => by
        obtain ⟨hlt, hcp⟩ :=
          subround0_lock_in_certPairs leader hprocs hn hF (fun _ hj _ hi => hdel 0 hj hi) hplk
        simp only [lCerts, allCandsL, List.mem_filter, List.mem_dedup, List.mem_flatMap,
          decide_eq_true_eq, certSupportCount, hlt, ↓reduceIte, hlen,
          length_filter_dedup_eq_card hprocs]
        refine ⟨⟨leader vStar, hprocs _, by
            simpa only [hm1_hon _ hl _ hl, Option.map_some, Option.getD_some] using hcp _ hl⟩,
          card_sub_le_filter_of_compl hF fun j hjF => by
            simpa only [hm1_hon _ hl j hjF, decide_eq_true_eq] using hcp j hjF⟩
    cases hpm : pickMaxLock lCerts with
    | some best =>
      refine ⟨⟨best.val, some best.view⟩, ?_, fun i hi => ?_⟩
      · dsimp only [st, lCerts, allCandsL, m1] at hpm ⊢
        rw [byzQuorum_state_succ]
        simp only [byzUpdate, (hmd 1).1, (hmd 1).2, hpm]
      · have hcntL := of_decide_eq_true (List.mem_filter.1 (pickMaxLock_mem hpm)).2
        simp only [certSupportCount] at hcntL
        split_ifs at hcntL with hbv_lt
        · rw [hlen, length_filter_dedup_eq_card hprocs] at hcntL
          obtain ⟨⟨j₀, hj₀⟩, hcard_i⟩ := subround1_certStatus_relay leader hn hF hl
            (fun _ hj _ hi => hdel 1 hj hi) (fun _ cp => decide (best ∈ cp)) hcntL hi
          have hbest_vc : best ∈ (st (6 * vStar + 2) i).voterCerts := by
            dsimp only [st]
            rw [byzQuorum_state_succ]
            simp only [byzUpdate, (hmd 1).1, (hmd 1).2, List.mem_filter, List.mem_dedup,
              List.mem_flatMap, decide_eq_true_eq, certSupportCount, hbv_lt, ↓reduceIte,
              length_filter_dedup_eq_card hprocs]
            refine ⟨⟨j₀, hprocs j₀, ?_⟩, hcard_i⟩
            rcases hex : extractCertStatus (byzIncoming procs leader t F deliver adv x
                (6 * vStar + 1) i j₀) with _ | ⟨_, _⟩
            · simp only [hex, Bool.false_eq_true] at hj₀
            · simpa only [hex, Option.map_some, Option.getD_some, decide_eq_true_eq] using hj₀
          cases hilk : (st (6 * vStar) i).locked with
          | none => simp [acceptsProposal, hlk_2_eq_0 i, hilk, hbest_vc]
          | some lk =>
            simp [acceptsProposal, hlk_2_eq_0 i, hilk, hbest_vc,
              pickMaxLock_le hpm lk (hlock_in_lCerts i lk hilk)]
        · omega
    | none =>
      have hunlocked (i : P) : (st (6 * vStar) i).locked = none :=
        Option.eq_none_iff_forall_ne_some.2 fun lk hilk => by
          simpa only [pickMaxLock_eq_none_iff.1 hpm, List.not_mem_nil] using
            hlock_in_lCerts i lk hilk
      let snapsL := procs.dedup.filterMap fun j =>
        (extractCertStatus (m1 (leader vStar) j)).map Prod.fst
      let valCands := ((st (6 * vStar + 1) (leader vStar)).input ::
        snapsL.flatMap ProperReport.freqVals).dedup
      have hprop_cnt (w : V) : procs.dedup.length - t ≤ properSupportCount snapsL w ↔
          Fintype.card P - t ≤ (Finset.univ.filter fun j =>
            (match extractCertStatus (m1 (leader vStar) j) with
              | some (rep, _) => rep.allProper || decide (w ∈ rep.freqVals)
              | none => false) = true).card := by
        simp only [snapsL, properSupportCount, filterMap_fst_filter_length, hlen,
          length_filter_dedup_eq_card hprocs]
        rfl
      cases hwStar : valCands.find? fun w =>
          decide (procs.dedup.length - t ≤ properSupportCount snapsL w) with
      | none =>
        rw [List.find?_eq_none] at hwStar
        have hsat (w : V) (hw : ∀ j ∉ F, (st (6 * vStar + 1) j).properReport.allProper = true ∨
            w ∈ (st (6 * vStar + 1) j).properReport.freqVals) :
            decide (procs.dedup.length - t ≤ properSupportCount snapsL w) = true :=
          decide_eq_true ((hprop_cnt w).2 (card_sub_le_filter_of_compl hF fun j hjF => by
            simpa only [hm1_hon _ hl j hjF, Bool.or_eq_true, decide_eq_true_eq] using hw j hjF))
        rcases subround0_proper_complete leader hprocs hn hF (adv := adv) (x := x)
            (fun _ hj _ hi => hdel 0 hj hi) with ⟨w₀, hw₀⟩ | hall
        · exact absurd (hsat w₀ fun j hj => Or.inr (hw₀ j hj)) (hwStar w₀ (by
            simp only [valCands, List.mem_dedup, List.mem_cons, List.mem_flatMap, snapsL,
              List.mem_filterMap]
            exact Or.inr ⟨_, ⟨leader vStar, hprocs _, by rw [hm1_hon _ hl _ hl]; rfl⟩, hw₀ _ hl⟩))
        · exact absurd (hsat _ fun j hj => Or.inl (hall j hj))
            (hwStar _ (List.mem_dedup.2 List.mem_cons_self))
      | some wStar =>
        refine ⟨⟨wStar, none⟩, ?_, fun i hi => ?_⟩
        · dsimp only [st, lCerts, allCandsL, valCands, snapsL, m1] at hpm hwStar ⊢
          rw [byzQuorum_state_succ]
          simp only [byzUpdate, (hmd 1).1, (hmd 1).2, hpm, hwStar, Option.map_some]
        · simp only [acceptsProposal, hlk_2_eq_0 i, hunlocked i, Option.isNone_none,
            Bool.true_and, decide_eq_true_eq]
          dsimp only [st]
          rw [byzQuorum_state_succ]
          simp only [byzUpdate, (hmd 1).1, (hmd 1).2, properSupportCount,
            filterMap_fst_filter_length, length_filter_dedup_eq_card hprocs]
          exact (subround1_certStatus_relay leader hn hF hl (fun _ hj _ hi => hdel 1 hj hi)
            (fun rep _ => rep.allProper || decide (wStar ∈ rep.freqVals))
            ((hprop_cnt wStar).1 (by simpa only [decide_eq_true_eq] using List.find?_some hwStar))
            hi).2
  obtain ⟨prop, hpropL, hpropV⟩ := hprop_ok
  -- Step 2 (Subround 2 → 3): every correct `i ∉ F` sets `myEcho = some prop.val`.
  have hecho3 (i : P) (hi : i ∉ F) : (st (6 * vStar + 3) i).myEcho = some prop.val := by
    have hacc := hpropV i hi
    dsimp only [st] at hpropL hacc ⊢
    rw [byzQuorum_state_succ]
    simp only [byzUpdate, (hmd 2).1, (hmd 2).2, byzIncoming, hl, ↓reduceIte, hdel 2 hl hi,
      byzSend, hpropL, true_and, hacc]
  -- Steps 3–5 (Subrounds 3 → 4 → 5 → `6 * (vStar + 1)`): quorum propagation to `decided`.
  have hquorum (k : ℕ) (hk : k < 6) (ext : Option (ByzViewMsg V) → Option V) {i : P} (hi : i ∉ F)
      (h : ∀ j ∉ F,
        ext (some (byzSend leader (6 * vStar + k) j (st (6 * vStar + k) j))) = some prop.val) :
      findQuorumVal procs (procs.dedup.length - t)
        (fun j => ext (byzIncoming procs leader t F deliver adv x (6 * vStar + k) i j)) =
          some prop.val :=
    hlen ▸ findQuorumVal_of_compl hprocs hF (by omega) fun j hjF => by
      simpa only [byzIncoming, hjF, ↓reduceIte, hdel k hjF hi hk] using h j hjF
  have hvote4 (i : P) (hi : i ∉ F) : (st (6 * vStar + 4) i).myVote = some prop.val := by
    dsimp only [st]
    rw [byzQuorum_state_succ]
    simp only [byzUpdate, (hmd 3).1, (hmd 3).2, hquorum 3 (by omega) (extractEcho vStar) hi
      fun j hjF => by simp only [byzSend, (hmd 3).1, (hmd 3).2, hecho3 j hjF, extractEcho,
        ↓reduceIte]]
  have hcommit5 (i : P) (hi : i ∉ F) : (st (6 * vStar + 5) i).myCommit = some prop.val := by
    dsimp only [st]
    rw [byzQuorum_state_succ]
    simp only [byzUpdate, (hmd 4).1, (hmd 4).2, hquorum 4 (by omega) (extractVote vStar) hi
      fun j hjF => by simp only [byzSend, (hmd 4).1, (hmd 4).2, hvote4 j hjF, extractVote,
        ↓reduceIte]]
  intro i hi
  change (st ((6 * vStar + 5) + 1) i).decided.isSome = true
  dsimp only [st]
  rw [byzQuorum_state_succ]
  simp only [byzUpdate, (hmd 5).1, (hmd 5).2, hquorum 5 (by omega) (extractCommit vStar) hi
    fun j hjF => by simp only [byzSend, (hmd 5).1, (hmd 5).2, hcommit5 j hjF, extractCommit,
      ↓reduceIte]]
  cases ((byzQuorumProtocol P V procs leader t).byzantineState
    F deliver adv x (6 * vStar + 5) i).decided <;> rfl

/-- **Post-GST bounded termination (`byzQuorum_terminates_after_gst`):** under
`rotatingCoordinator`, once `IsGST deliver F gst` holds with `3 * t < Fintype.card P` and
`F.card ≤ t`, every correct process `i ∉ F` has decided by round `gst + 6 * (t + 2)` (`O(t)` rounds
after `GST`, cf.
[Dwork, Lynch and Stockmeyer, §3.2.3, Remark 1, p. 302][DworkLynchStockmeyer1988]). -/
theorem byzQuorum_terminates_after_gst {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} {gst : ℕ} (hgst : IsGST deliver F gst)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) :
    ∀ i ∉ F,
      ((byzQuorumProtocol P V procs (rotatingCoordinator procs fallback) t).byzantineDecision
        F deliver adv x (gst + 6 * (t + 2)) i).isSome = true :=
  terminates_after_gst_of_honest_view hprocs fallback (k := 6) (by omega) hF (by omega) hgst
    (fun hr i val h => byzQuorum_irrevocable _ F deliver adv x hr i val h)
    fun _ hl hsync => byzQuorum_terminates_in_honest_view _ hprocs hn hF (adv := adv) x hl hsync

/-- `byzQuorumProtocol` with `rotatingCoordinator` solves unauthenticated Byzantine
partial-synchrony consensus whenever `3 * t < Fintype.card P` (witnessing the existence half of
[Dwork, Lynch and Stockmeyer, Theorem 3.3, p. 302][DworkLynchStockmeyer1988] in the §3.1 basic round
model via a six-subround rotating-coordinator view-locking protocol). -/
theorem solvesByzantinePartialSync_byzQuorumProtocol
    (hprocs : ∀ p : P, p ∈ procs) (fallback : P) (hn : 3 * t < Fintype.card P) :
    (byzQuorumProtocol P V procs (rotatingCoordinator procs fallback) t).SolvesByzantinePartialSync
      t where
  irrevocable F _ deliver adv x _ _ hr i _ val hdec :=
    byzQuorum_irrevocable (rotatingCoordinator procs fallback) F deliver adv x hr i val hdec
  agreement _ hF deliver adv x _ _ _ _ _ _ _ _ h₁ h₂ :=
    byzQuorum_agreement (rotatingCoordinator procs fallback) hprocs hn hF deliver adv x h₁ h₂
  validity _ hF deliver adv _ _ hv r i _ _ hw :=
    byzQuorum_validity (rotatingCoordinator procs fallback) hprocs hn hF deliver adv hv r i hw
  termination _ hF _ gst adv x hgst i hi :=
    ⟨gst + 6 * (t + 2), byzQuorum_terminates_after_gst hprocs fallback hn hF hgst adv x i hi⟩

end ByzLiveness

/-! ### Post-GST bounded termination of `omissionQuorumProtocol` (`2 * t < Fintype.card P`) -/

section OmissionLiveness

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {procs : List P} (leader : ℕ → P) {t : ℕ}

/-- **Single-honest-view omission termination (`omission_terminates_in_honest_view`):** if
`2 * t < Fintype.card P`, `F.card ≤ t`, `leader v* ∉ F`, and all 3 subrounds `3 * v* .. 3 * v* + 2`
deliver every message between correct processes, then every correct process `i ∉ F` has decided at
round `3 * (v* + 1)`. -/
theorem omission_terminates_in_honest_view {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 2 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} (x : P → V) {vStar : ℕ} (hl : leader vStar ∉ F)
    (hsync : ∀ r, 3 * vStar ≤ r → r < 3 * (vStar + 1) → ∀ j ∉ F, ∀ i ∉ F, deliver r j i = true) :
    ∀ i ∉ F, ((omissionQuorumProtocol P V procs leader t).omissionDecision
      deliver x (3 * (vStar + 1)) i).isSome = true := by
  have hlen : procs.dedup.length = Fintype.card P := dedup_length_eq_card hprocs
  have hmd (k : ℕ) (hk : k < 3 := by decide) := mod_div_of_lt (m := 3) (v := vStar) hk
  have hdel (k : ℕ) {j i : P} (hj : j ∉ F) (hi : i ∉ F) (hk : k < 3 := by decide) :=
    deliver_of_view_sync hsync hk hj hi
  have hdel0 {j i : P} (hj : j ∉ F) (hi : i ∉ F) : deliver (3 * vStar) j i = true := hdel 0 hj hi
  let st := (omissionQuorumProtocol P V procs leader t).omissionState deliver x
  -- Subround 0 → 1: `leader vStar` receives ≥ `n - t` `.status` messages and prepares `some prop`
  -- compatible with every correct voter's lock.
  have hprop : ∃ prop : Proposal V,
      (st (3 * vStar + 1) (leader vStar)).leaderProposal = some prop ∧
      ∀ i ∉ F, acceptsOmissionProposal vStar vStar (st (3 * vStar + 1) i) prop = true := by
    let m0 := omissionIncoming procs leader t deliver x (3 * vStar) (leader vStar)
    have hcnt : procs.dedup.length - t ≤
        (procs.dedup.filter fun j => isOmissionStatus (m0 j)).length := by
      rw [hlen, length_filter_dedup_eq_card hprocs]
      refine card_sub_le_filter_of_compl hF fun j hjF => ?_
      simp only [m0, omissionIncoming, hdel0 hjF hl, ↓reduceIte, omissionSend,
        Nat.mul_mod_right, isOmissionStatus]
    have hlk1_eq_0 (i : P) : (st (3 * vStar + 1) i).locked = (st (3 * vStar) i).locked :=
      omission_locked_unchanged_of_ne_one leader deliver x (3 * vStar) (by omega) i
    let locks := procs.dedup.filterMap fun j => extractStatusLock (m0 j)
    have hlock_in (i : P) (hi : i ∉ F) (lk : ViewLock V)
        (hilk : (st (3 * vStar) i).locked = some lk) : lk ∈ locks :=
      List.mem_filterMap.2 ⟨i, List.mem_dedup.2 (hprocs i), by
        simp only [m0, omissionIncoming, hdel0 hi hl, ↓reduceIte, omissionSend, Nat.mul_mod_right]
        change extractStatusLock (some (.status (st (3 * vStar) i).input
          (st (3 * vStar) i).locked)) = some lk
        rw [hilk, extractStatusLock]⟩
    have hlProp_eq : (st (3 * vStar + 1) (leader vStar)).leaderProposal =
        some (match pickMaxLock locks with
          | some best => ⟨best.val, some best.view⟩
          | none => ⟨(st (3 * vStar) (leader vStar)).input, none⟩) := by
      dsimp only [st, locks, m0] at hcnt ⊢
      rw [omissionQuorum_state_succ]
      simp only [omissionUpdate, Nat.mul_mod_right, hcnt, ↓reduceIte]
      cases pickMaxLock _ <;> rfl
    refine ⟨_, hlProp_eq, fun i hi => ?_⟩
    simp only [acceptsOmissionProposal, decide_true, Bool.true_and, hlk1_eq_0 i]
    cases hilk : (st (3 * vStar) i).locked with
    | none => rfl
    | some lk =>
      have hmem := hlock_in i hi lk hilk
      cases hpm : pickMaxLock locks with
      | some best => simp [pickMaxLock_le hpm lk hmem]
      | none => simp only [pickMaxLock_eq_none_iff.1 hpm, List.not_mem_nil] at hmem
  obtain ⟨prop, hpropL, hpropV⟩ := hprop
  -- Subround 1 → 2: every correct `i ∉ F` sets `myAck = some prop.val`.
  have hack2 (i : P) (hi : i ∉ F) : (st (3 * vStar + 2) i).myAck = some prop.val := by
    have hacc := hpropV i hi
    dsimp only [st] at hpropL hacc ⊢
    rw [omissionQuorum_state_succ]
    simp only [omissionUpdate, (hmd 1).1, (hmd 1).2, omissionIncoming, hdel 1 hl hi,
      ↓reduceIte, omissionSend, hpropL, hacc]
  -- Subround 2 → `3 * (vStar + 1)`: every correct `i ∉ F` observes `≥ n - t` acks and decides.
  intro i hi
  dsimp only [st] at hack2
  change ((omissionQuorumProtocol P V procs leader t).omissionState
    deliver x ((3 * vStar + 2) + 1) i).decided.isSome = true
  rw [omissionQuorum_state_succ]
  simp only [omissionUpdate, (hmd 2).1, (hmd 2).2, hlen]
  rw [findQuorumVal_of_compl hprocs hF hn (v := prop.val) fun j hjF => by
    simp only [omissionIncoming, hdel 2 hjF hi, ↓reduceIte, omissionSend, (hmd 2).1, (hmd 2).2,
      hack2 j hjF, extractAck]]
  cases ((omissionQuorumProtocol P V procs leader t).omissionState
    deliver x (3 * vStar + 2) i).decided <;> rfl

/-- **Post-GST bounded omission termination (`omission_terminates_after_gst`):** under
`rotatingCoordinator`, once `IsGST deliver F gst` holds with `2 * t < Fintype.card P` and
`F.card ≤ t`, every correct process `i ∉ F` has decided by round `gst + 3 * (t + 2)`. -/
theorem omission_terminates_after_gst {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    (hn : 2 * t < Fintype.card P) (hF : F.card ≤ t)
    {deliver : ℕ → P → P → Bool} {gst : ℕ} (hgst : IsGST deliver F gst) (x : P → V) :
    ∀ i ∉ F,
      ((omissionQuorumProtocol P V procs (rotatingCoordinator procs fallback) t).omissionDecision
        deliver x (gst + 3 * (t + 2)) i).isSome = true :=
  terminates_after_gst_of_honest_view hprocs fallback (k := 3) (by omega) hF (by omega) hgst
    (fun hr i val h => omission_irrevocable _ deliver x hr i val h)
    fun _ hl hsync => omission_terminates_in_honest_view _ hprocs hn hF x hl hsync

/-- `omissionQuorumProtocol` with `rotatingCoordinator` solves crash/omission partial-synchrony
consensus whenever `2 * t < Fintype.card P` (witnessing the existence half of
[Dwork, Lynch and Stockmeyer, Theorem 3.1, p. 297][DworkLynchStockmeyer1988] in the §3.1 basic round
model via a three-subround rotating-coordinator view-locking protocol). -/
theorem solvesOmissionPartialSync_omissionQuorumProtocol
    (hprocs : ∀ p : P, p ∈ procs) (fallback : P) (hn : 2 * t < Fintype.card P) :
    (omissionQuorumProtocol P V procs
      (rotatingCoordinator procs fallback) t).SolvesOmissionPartialSync t where
  irrevocable deliver x _ _ hr i val hdec :=
    omission_irrevocable (rotatingCoordinator procs fallback) deliver x hr i val hdec
  agreement _ _ deliver x _ _ _ _ _ _ _ _ h₁ h₂ :=
    omission_agreement (rotatingCoordinator procs fallback) hprocs hn deliver x h₁ h₂
  validity deliver _ _ hv r i _ hw :=
    omission_validity (rotatingCoordinator procs fallback) hprocs hn deliver hv r i hw
  termination _ hF _ gst x hgst i hi :=
    ⟨gst + 3 * (t + 2), omission_terminates_after_gst hprocs fallback hn hF hgst x i hi⟩

end OmissionLiveness

end Cslib.Distributed.PartialSynchrony
