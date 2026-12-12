/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint
public import CslibFrontier.Computability.Distributed.AsyncByzantine.Basic
public import CslibFrontier.Computability.Distributed.Byzantine.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Contraction Engine, Synchronous Protocol, and Asynchronous Model for Approximate Agreement

This module provides the shared foundation for unit-interval, fixed-horizon synchronous (`3t < n`)
and single-hop asynchronous (`5t < n`) approximate Byzantine agreement (milestone steps toward
`#7116` and `#3261`, after [Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]):

* `exists_Icc_of_roundMidTrim`: the inductive multi-round contraction engine shared by both
  `syncApproxProtocol` (`m = |P|`, `3t < |P|`) and `asyncApproxProtocol` (`m = |P| - t`,
  `5t < |P|`).
* `SolvesUnitSyncApproxAgreement` and `syncApproxProtocol`: unit-interval fixed-horizon synchronous
  specification, single-process `ownInput` witness, and `3t < |P|` validity/contraction theorems.
* `AsyncProtocol` and `AsyncProtocol.SolvesUnitAsyncApproxAgreement`: deterministic multi-input
  asynchronous Byzantine protocol model reusing `Cslib.Distributed.AsyncByzantine`'s authenticated
  LTS configurations, together with its `toBroadcast` embedding and single-process `ownInput`
  witness.

## Main definitions

* `Cslib.Distributed.ApproxAgreement.SolvesUnitSyncApproxAgreement`: unit-interval (`x k ∈ [0, 1]`),
  fixed-horizon (`R`-round) synchronous `ε`-approximate Byzantine agreement.
* `Cslib.Distributed.ApproxAgreement.syncApproxProtocol`: fixed-horizon synchronous iterative
  `multisetMidTrim` protocol (`3 * t < Fintype.card P`), after Algorithm $S_0$ of
  [DolevLynchPinterStarkWeihl1986].
* `Cslib.Distributed.ApproxAgreement.AsyncProtocol`: deterministic multi-input asynchronous
  Byzantine protocol reusing `Cslib.Distributed.AsyncByzantine`'s authenticated LTS configurations.
* `Cslib.Distributed.ApproxAgreement.AsyncProtocol.SolvesUnitAsyncApproxAgreement`: unit-interval
  (`x k ∈ [0, 1]`) asynchronous `ε`-approximate Byzantine agreement under fair delivery.

## Main results

* `Cslib.Distributed.ApproxAgreement.exists_Icc_of_roundMidTrim`: shared multi-round `(hi - lo) /
  2 ^ r` contraction engine for `multisetMidTrim`.
* `Cslib.Distributed.ApproxAgreement.syncApproxProtocol_decision_mem_Icc`,
  `Cslib.Distributed.ApproxAgreement.syncApproxProtocol_abs_decision_sub_le`,
  `Cslib.Distributed.ApproxAgreement.solvesUnitSyncApproxAgreement_syncApprox`: arbitrary-interval
  convex-hull validity, `(hi - lo) / 2 ^ R` contraction, and unit-interval solvability of
  `syncApproxProtocol` for `3 * t < Fintype.card P`.

## References

* [D. Dolev, N. A. Lynch, S. S. Pinter, E. W. Stark, W. E. Weihl, *Reaching approximate agreement
  in the presence of faults*][DolevLynchPinterStarkWeihl1986]
-/

public section

namespace Cslib.Distributed.ApproxAgreement

open Cslib Cslib.ωSequence Cslib.Distributed.AsyncByzantine
open Cslib.Distributed.Byzantine (SyncProtocol)

/-! ### Shared multi-round contraction engine -/

section SharedEngine

/-- Inductive multi-round contraction engine shared by the synchronous (`m = |P|`, `3t < |P|`) and
asynchronous (`m = |P| - t`, `5t < |P|`) protocols: if round-`0` honest proposals lie in `[lo, hi]`
and each round-`(r + 1)` honest proposal is `multisetMidTrim t (S.val.map f)` over a sender set `S`
of size at least `m` (with `|P| + 3t < 2m`) agreeing with round-`r` honest proposals on `S \ F`,
then at every round `r` all honest proposals lie in a subinterval `[lo_r, hi_r] ⊆ [lo, hi]` of
width at most `(hi - lo) / 2 ^ r`. -/
theorem exists_Icc_of_roundMidTrim {P K : Type*} [Fintype P]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {F : Finset P} {t m : ℕ} (hF : F.card ≤ t) (hm : Fintype.card P + 3 * t < 2 * m)
    {prop : ℕ → P → Option K} {lo hi : K} (hlh : lo ≤ hi)
    (hbase : ∀ p ∉ F, ∀ v, prop 0 p = some v → v ∈ Set.Icc lo hi)
    (hstep : ∀ r, ∀ p ∉ F, ∀ w, prop (r + 1) p = some w →
      ∃ (S : Finset P) (f : P → K), m ≤ S.card ∧ w = multisetMidTrim t (S.val.map f) ∧
        ∀ q ∈ S, q ∉ F → ∃ v, prop r q = some v ∧ f q = v) :
    ∀ r, ∃ lo_r hi_r : K,
      lo ≤ lo_r ∧ lo_r ≤ hi_r ∧ hi_r ≤ hi ∧
      hi_r - lo_r ≤ (hi - lo) / 2 ^ r ∧
      ∀ p ∉ F, ∀ v, prop r p = some v → v ∈ Set.Icc lo_r hi_r := by
  classical
  intro r
  induction r with
  | zero => exact ⟨lo, hi, le_rfl, hlh, le_rfl, by rw [pow_zero, div_one], hbase⟩
  | succ r ih =>
    obtain ⟨lo_r, hi_r, hlo_r, hlh_r, hhi_r, hwidth_r, hmem_r⟩ := ih
    let H : Finset P := Finset.univ.filter fun p => p ∉ F ∧ (prop (r + 1) p).isSome
    have hmemH : ∀ p ∉ F, ∀ w, prop (r + 1) p = some w → p ∈ H := fun p hpF w hw => by
      simp [H, hpF, hw]
    by_cases hH : H.Nonempty
    swap
    · refine ⟨lo_r, lo_r, hlo_r, le_rfl, hlh_r.trans hhi_r, ?_,
        fun p hpF w hw => absurd ⟨p, hmemH p hpF w hw⟩ hH⟩
      simpa only [sub_self] using div_nonneg (sub_nonneg.mpr hlh) (by positivity)
    let wOf : P → K := fun p => (prop (r + 1) p).getD lo_r
    let val : P → K := fun q => (prop r q).getD lo_r
    have hval_mem : ∀ q ∉ F, val q ∈ Set.Icc lo_r hi_r := fun q hqF => by
      cases hq : prop r q with
      | none => simp [val, hq, hlh_r]
      | some v => simpa [val, hq] using hmem_r q hqF v hq
    have hw_spec : ∀ p ∈ H, ∃ (S : Finset P) (f : P → K),
        m ≤ S.card ∧ wOf p = multisetMidTrim t (S.val.map f) ∧ ∀ q ∈ S, q ∉ F → f q = val q := by
      intro p hp
      obtain ⟨hpF, hsome⟩ := (Finset.mem_filter.mp hp).2
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨S, f, hScard, rfl, hf⟩ := hstep r p hpF w hw
      refine ⟨S, f, hScard, by simp only [wOf, hw, Option.getD_some], fun q hqS hqF => ?_⟩
      obtain ⟨v, hv, hfq⟩ := hf q hqS hqF
      simp only [val, hv, Option.getD_some, hfq]
    have hw_mem : ∀ p ∈ H, wOf p ∈ Set.Icc lo_r hi_r := fun p hp => by
      obtain ⟨S, f, hScard, hweq, hf⟩ := hw_spec p hp
      rw [hweq]
      have hS_gt : 2 * t < S.card := by
        have := Finset.card_le_univ S
        omega
      exact multisetMidTrim_map_mem_Icc hF hS_gt fun q hqS hqF => hf q hqS hqF ▸ hval_mem q hqF
    obtain ⟨p_min, hp_min, hmin⟩ := Finset.exists_mem_eq_inf' hH wOf
    obtain ⟨p_max, hp_max, hmax⟩ := Finset.exists_mem_eq_sup' hH wOf
    have hdiff : wOf p_max - wOf p_min ≤ (hi_r - lo_r) / 2 := by
      obtain ⟨S₁, f₁, hS₁, hw₁, hf₁⟩ := hw_spec p_max hp_max
      obtain ⟨S₂, f₂, hS₂, hw₂, hf₂⟩ := hw_spec p_min hp_min
      rw [hw₁, hw₂]
      exact (le_abs_self _).trans (abs_multisetMidTrim_map_sub_le hF (by omega) hval_mem hf₁ hf₂)
    refine ⟨wOf p_min, wOf p_max, hlo_r.trans (hw_mem _ hp_min).1,
      hmin ▸ Finset.inf'_le wOf hp_max, (hw_mem _ hp_max).2.trans hhi_r, ?_, fun p hpF w hw => ?_⟩
    · calc wOf p_max - wOf p_min ≤ (hi_r - lo_r) / 2 := hdiff
        _ ≤ (hi - lo) / 2 ^ r / 2 := by gcongr
        _ = (hi - lo) / 2 ^ (r + 1) := by rw [pow_succ, div_div]
    · have hpH := hmemH p hpF w hw
      obtain rfl : w = wOf p := by simp only [wOf, hw, Option.getD_some]
      exact ⟨hmin ▸ Finset.inf'_le wOf hpH, hmax ▸ Finset.le_sup' wOf hpH⟩

end SharedEngine

/-! ### Part 1: Synchronous approximate Byzantine agreement (`3 * t < |P|`) -/

section SyncSpec

variable {P K S M : Type*} [DecidableEq P] [Field K] [LinearOrder K]
  (πK : SyncProtocol P K K S M)

/-- Unit-interval, fixed-horizon synchronous `ε`-approximate Byzantine agreement (a
`[0, 1]`-bounded, fixed-round milestone step toward `#7116`, after Section 3 and Section 7, p. 516
of [Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986], rather than that
paper's unbounded-input, dynamically halting Theorem 1): whenever `F.card ≤ t` and all correct
inputs lie in `[0, 1]`, after the fixed round horizon `R`:
* **validity** (convex hull): for every closed interval `[lo, hi]` containing all correct inputs,
  every correct process's decision lies in `[lo, hi]`;
* **agreement** (`ε`-closeness): any two correct processes' decisions differ by at most `ε`. -/
structure SolvesUnitSyncApproxAgreement (t R : ℕ) (ε : K) : Prop where
  /-- Convex-hull validity: decisions remain within every `[lo, hi]` containing correct inputs. -/
  validity : ∀ F : Finset P, F.card ≤ t → ∀ (adv : ℕ → P → P → M) (x : P → K) (lo hi : K),
    (∀ k ∉ F, x k ∈ Set.Icc 0 1) → (∀ k ∉ F, x k ∈ Set.Icc lo hi) →
    ∀ i ∉ F, πK.decision F adv x R i ∈ Set.Icc lo hi
  /-- Approximate agreement: correct decisions lie within `ε` of each other. -/
  agreement : ∀ F : Finset P, F.card ≤ t → ∀ (adv : ℕ → P → P → M) (x : P → K),
    (∀ k ∉ F, x k ∈ Set.Icc 0 1) →
    ∀ i ∉ F, ∀ j ∉ F, |πK.decision F adv x R i - πK.decision F adv x R j| ≤ ε

theorem SolvesUnitSyncApproxAgreement.mono {πK : SyncProtocol P K K S M} {t t' R : ℕ} {ε ε' : K}
    (h : SolvesUnitSyncApproxAgreement πK t R ε) (ht : t' ≤ t) (hε : ε ≤ ε') :
    SolvesUnitSyncApproxAgreement πK t' R ε' where
  validity F hF := h.validity F (hF.trans ht)
  agreement F hF adv x hx i hi j hj := (h.agreement F (hF.trans ht) adv x hx i hi j hj).trans hε

/-- Unit-interval fixed-horizon synchronous approximate agreement guarantees also hold against
rushing adversaries. -/
theorem SolvesUnitSyncApproxAgreement.adaptive {πK : SyncProtocol P K K S M} {t R : ℕ} {ε : K}
    (h : SolvesUnitSyncApproxAgreement πK t R ε) {F : Finset P} (hF : F.card ≤ t)
    (strat : ℕ → (P → S) → P → P → M) (x : P → K) (hx : ∀ k ∉ F, x k ∈ Set.Icc 0 1) :
    (∀ lo hi, (∀ k ∉ F, x k ∈ Set.Icc lo hi) →
      ∀ i ∉ F, πK.output i (πK.adaptiveState F strat x R i) ∈ Set.Icc lo hi) ∧
    (∀ i ∉ F, ∀ j ∉ F,
      |πK.output i (πK.adaptiveState F strat x R i) -
        πK.output j (πK.adaptiveState F strat x R j)| ≤ ε) := by
  rw [πK.adaptiveState_eq_state F strat x R]
  exact ⟨fun lo hi hIcc => h.validity F hF _ x lo hi hx hIcc, h.agreement F hF _ x hx⟩

theorem solvesUnitSyncApproxAgreement_ownInput [IsStrictOrderedRing K] [Subsingleton P]
    (t R : ℕ) {ε : K} (hε : 0 ≤ ε) :
    SolvesUnitSyncApproxAgreement (SyncProtocol.ownInput P K) t R ε := by
  have hstate (F adv) (x : P → K) (r) :
      ∀ i, (SyncProtocol.ownInput P K).state F adv x r i = x i := by
    induction r with | zero => exact fun _ => rfl | succ _ ih => exact ih
  refine ⟨fun F _ adv x _ _ _ hIcc i hi => ?_, fun _ _ _ _ _ i _ j _ =>
    by simpa only [Subsingleton.elim i j, sub_self, abs_zero] using hε⟩
  rw [SyncProtocol.decision, hstate]
  exact hIcc i hi

end SyncSpec

/-- **Fixed-horizon synchronous iterative trimmed-midpoint protocol** (step after the nonterminating
Algorithm $S_0$ in Section 3, p. 506 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986], using `multisetMidTrim t`
in place of `f_{t, t}` and evaluated at a caller-chosen horizon `R` rather than Algorithm $S$'s
input-dependent halting tag): in each round every process broadcasts its current estimate, collects
the `|P|` values received, and moves to `multisetMidTrim t`. -/
@[expose] def syncApproxProtocol (P K : Type*) [Fintype P] [Field K] [LinearOrder K] (t : ℕ) :
    SyncProtocol P K K K K where
  init _ v := v
  send _ _ s _ := s
  update _ _ _ m := multisetMidTrim t (Finset.univ.val.map m)
  output _ s := s

section SyncTheorems

variable {P K : Type*} [Fintype P] [DecidableEq P]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma syncApprox_exists_Icc {t : ℕ} (h3t : 3 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) (adv : ℕ → P → P → K) (x : P → K)
    {lo hi : K} (hlh : lo ≤ hi) (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi) (R : ℕ) :
    ∃ lo_R hi_R : K,
      lo ≤ lo_R ∧ lo_R ≤ hi_R ∧ hi_R ≤ hi ∧
      hi_R - lo_R ≤ (hi - lo) / 2 ^ R ∧
      ∀ i ∉ F, (syncApproxProtocol P K t).decision F adv x R i ∈ Set.Icc lo_R hi_R := by
  let prop : ℕ → P → Option K := fun r p =>
    some ((syncApproxProtocol P K t).state F adv x r p)
  obtain ⟨lo_R, hi_R, hlo, hlh_R, hhi, hw, hmem⟩ :=
    exists_Icc_of_roundMidTrim (P := P) (K := K) (F := F) (t := t) (m := Fintype.card P)
      hF (by omega) (prop := prop) hlh
      (fun p hpF v hv => by
        simp only [prop, SyncProtocol.state, syncApproxProtocol, Option.some.injEq] at hv
        exact hv ▸ hx p hpF)
      (fun r p _ w hw => by
        simp only [prop, SyncProtocol.state, syncApproxProtocol, Option.some.injEq] at hw
        refine ⟨Finset.univ,
          fun j => if j ∈ F then adv r j p else (syncApproxProtocol P K t).state F adv x r j,
          by simp only [Finset.card_univ, le_rfl], hw.symm, fun q _ hqF => ?_⟩
        exact ⟨_, rfl, by simp only [hqF, ↓reduceIte]⟩)
      R
  exact ⟨lo_R, hi_R, hlo, hlh_R, hhi, hw, fun i hiF => hmem i hiF _ rfl⟩

/-- **Synchronous convex-hull validity:** for `3 * t < Fintype.card P`, if all correct inputs lie
in `[lo, hi]`, then after every round `R` every correct process's output in `syncApproxProtocol`
lies in `[lo, hi]`. -/
theorem syncApproxProtocol_decision_mem_Icc {t : ℕ} (h3t : 3 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) (adv : ℕ → P → P → K) (x : P → K)
    {lo hi : K} (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi) (R : ℕ)
    {i : P} (hiF : i ∉ F) :
    (syncApproxProtocol P K t).decision F adv x R i ∈ Set.Icc lo hi := by
  have hlh : lo ≤ hi := (hx i hiF).1.trans (hx i hiF).2
  obtain ⟨lo_R, hi_R, hlo, _, hhi, _, hmem⟩ := syncApprox_exists_Icc h3t hF adv x hlh hx R
  exact ⟨hlo.trans (hmem i hiF).1, (hmem i hiF).2.trans hhi⟩

/-- **Synchronous multi-round contraction:** for `3 * t < Fintype.card P`, if all correct inputs
lie in `[lo, hi]`, then after `R` rounds any two correct processes' outputs in
`syncApproxProtocol` differ by at most `(hi - lo) / 2 ^ R`. -/
theorem syncApproxProtocol_abs_decision_sub_le {t : ℕ} (h3t : 3 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) (adv : ℕ → P → P → K) (x : P → K)
    {lo hi : K} (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi) (R : ℕ)
    {i j : P} (hiF : i ∉ F) (hjF : j ∉ F) :
    |(syncApproxProtocol P K t).decision F adv x R i -
      (syncApproxProtocol P K t).decision F adv x R j| ≤ (hi - lo) / 2 ^ R := by
  have hlh : lo ≤ hi := (hx i hiF).1.trans (hx i hiF).2
  obtain ⟨lo_R, hi_R, _, _, _, hw, hmem⟩ := syncApprox_exists_Icc h3t hF adv x hlh hx R
  obtain ⟨hi_lo, hi_hi⟩ := hmem i hiF
  obtain ⟨hj_lo, hj_hi⟩ := hmem j hjF
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Unit-interval, fixed-horizon step toward `#7116` (after Section 3 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]): when
`3 * t < Fintype.card P` and `(1 : K) / 2 ^ R ≤ ε`, `syncApproxProtocol` achieves
`SolvesUnitSyncApproxAgreement t R ε`. -/
theorem solvesUnitSyncApproxAgreement_syncApprox {t R : ℕ} {ε : K}
    (h3t : 3 * t < Fintype.card P) (hR : (1 : K) / 2 ^ R ≤ ε) :
    SolvesUnitSyncApproxAgreement (syncApproxProtocol P K t) t R ε where
  validity _ hF adv x _ _ _ hIcc _ hiF :=
    syncApproxProtocol_decision_mem_Icc h3t hF adv x hIcc R hiF
  agreement _ hF adv x hx _ hiF _ hjF :=
    le_trans (by simpa only [sub_zero] using
      syncApproxProtocol_abs_decision_sub_le h3t hF adv x hx R hiF hjF) hR

end SyncTheorems

/-! ### Part 2: Asynchronous protocol model (`AsyncProtocol`) -/

/-- A deterministic multi-party asynchronous authenticated message-passing protocol on `P` with
inputs and write-once outputs in `V`, local states `S`, and message payloads `M`. Global states
(`AsyncByzantine.State`), authenticated envelopes (`Cslib.Distributed.Envelope`), transition actions
(`AsyncByzantine.Action`), and fairness (`AsyncByzantine.Protocol.Fair`) are reused directly from
`Cslib.Distributed.AsyncByzantine`. -/
structure AsyncProtocol (P V S M : Type*) where
  /-- Initial internal state of process `p` with input `v : V`. -/
  init : P → V → S
  /-- Initial outgoing `(dest, body)` messages emitted by process `p` with input `v : V`. -/
  initMsgs : P → V → Multiset (P × M)
  /-- State transition when `dest` receives `body` from `src`. -/
  next : P → ProcState S V → P → M → S
  /-- Outgoing messages `(q, m)` emitted when `dest` receives `body` from `src`. -/
  send : P → ProcState S V → P → M → Multiset (P × M)
  /-- Write-once output value (`some v`) delivered when `dest` receives `body` from `src`. -/
  out : P → ProcState S V → P → M → Option V

namespace AsyncProtocol

variable {P V S M : Type*} [DecidableEq P] [DecidableEq M] (π : AsyncProtocol P V S M)

/-- Embed `π` with fixed input vector `x : P → V` and any witness process `d : P` as an
`AsyncByzantine.Protocol`, sharing the exact same LTS transitions and initial configuration. -/
@[expose] def toBroadcast (x : P → V) (d : P) :
    AsyncByzantine.Protocol P S M V d where
  init p := π.init p (x p)
  initDealer _ := π.init d (x d)
  initMsgs p := π.initMsgs p (x p)
  initDealerMsgs _ := π.initMsgs d (x d)
  next := π.next
  send := π.send
  out := π.out

/-- Initial global configuration for static faulty set `F` and input vector `x : P → V`. -/
@[expose] def start [Fintype P] (F : Finset P) (x : P → V) : State P S M V where
  msgs := Finset.univ.val.bind fun p =>
    if p ∈ F then 0 else (π.initMsgs p (x p)).map (tagSender p)
  proc p := ⟨π.init p (x p), none⟩

/-- Local write-once state update upon message delivery. -/
@[expose] def updateProc (dest src : P) (body : M) (st : ProcState S V) : ProcState S V :=
  ⟨π.next dest st src body, if st.out.isNone then π.out dest st src body else st.out⟩

/-- Core global transition shared by authentic delivery and Byzantine injection. -/
@[expose] def recvCore (src dest : P) (body : M) (msgsBase : Multiset (Envelope P M))
    (s : State P S M V) : State P S M V where
  msgs := msgsBase + (π.send dest (s.proc dest) src body).map (tagSender dest)
  proc q := if q = dest then π.updateProc dest src body (s.proc dest) else s.proc q

/-- State resulting from delivering authentic in-flight envelope `e` to `e.dest`. -/
@[expose] def recvHonest (e : Envelope P M) (s : State P S M V) : State P S M V :=
  π.recvCore e.src e.dest e.body (s.msgs.erase e) s

/-- State resulting from delivering adversary-injected `(src, body)` to `dest`. -/
@[expose] def recvByz (src dest : P) (body : M) (s : State P S M V) : State P S M V :=
  π.recvCore src dest body s.msgs s

/-- Labelled transition system of `π` for static Byzantine set `F`. -/
@[expose] def lts (F : Finset P) : LTS (State P S M V) (Action P M) where
  Tr s a s' := match a with
    | .deliver e => e ∈ s.msgs ∧ e.dest ∉ F ∧ s' = π.recvHonest e s
    | .byzRecv src dest body => src ∈ F ∧ dest ∉ F ∧ s' = π.recvByz src dest body s
    | .stutter => s' = s

/-- Reachability from `π.start F x` under `π.lts F`. -/
@[expose] def Reachable [Fintype P] (F : Finset P) (x : P → V) (s : State P S M V) : Prop :=
  (π.lts F).CanReach (π.start F x) s

/-- Admissible infinite execution of `π` for static faulty set `F` and inputs `x : P → V`. -/
@[expose] def AdmissibleRun [Fintype P] (F : Finset P) (x : P → V)
    (ss : ωSequence (State P S M V)) (xs : ωSequence (Action P M)) : Prop :=
  ss 0 = π.start F x ∧ (π.lts F).OmegaExecution ss xs ∧ AsyncByzantine.Protocol.Fair F ss xs

@[simp]
theorem toBroadcast_lts (x : P → V) (d : P) (F : Finset P) :
    (π.toBroadcast x d).lts F = π.lts F := rfl

omit [DecidableEq M] in
theorem toBroadcast_start [Fintype P] (F : Finset P) (x : P → V) (d : P)
    (inp : Option V) :
    (π.toBroadcast x d).start F inp = π.start F x := by
  ext1
  · simp only [AsyncByzantine.Protocol.start, start, AsyncByzantine.Protocol.initSend, toBroadcast]
    refine congrArg (Multiset.bind Finset.univ.val) (funext fun p => ?_)
    by_cases hpd : p = d <;> simp [hpd]
  · ext p <;> simp only [AsyncByzantine.Protocol.start, start, AsyncByzantine.Protocol.initState,
      toBroadcast]
    by_cases hpd : p = d <;> simp [hpd]

theorem admissibleRun_iff_toBroadcast [Fintype P] (F : Finset P) (x : P → V) (d : P)
    (ss : ωSequence (State P S M V)) (xs : ωSequence (Action P M)) :
    π.AdmissibleRun F x ss xs ↔ (π.toBroadcast x d).AdmissibleRun F none ss xs := by
  simp only [AdmissibleRun, AsyncByzantine.Protocol.AdmissibleRun,
    toBroadcast_start, toBroadcast_lts]

theorem admissibleRun_reachable [Fintype P] {F : Finset P} {x : P → V}
    {ss : ωSequence (State P S M V)} {xs : ωSequence (Action P M)}
    (ha : π.AdmissibleRun F x ss xs) (k : ℕ) : π.Reachable F x (ss k) :=
  ⟨xs.extract 0 k, ha.1 ▸ ha.2.1.extract_mTr (Nat.zero_le k)⟩

theorem procDecided_stable {F : Finset P} {s s' : State P S M V} {p : P} {v : V}
    (hd : s.ProcDecided p v) (hreach : (π.lts F).CanReach s s') : s'.ProcDecided p v :=
  (π.toBroadcast (fun _ => v) p).procDecided_stable hd hreach

theorem omega_procDecided_stable {F : Finset P} {ss : ωSequence (State P S M V)}
    {xs : ωSequence (Action P M)} (he : (π.lts F).OmegaExecution ss xs)
    {k j : ℕ} (hkj : k ≤ j) {p : P} {v : V} (hd : (ss k).ProcDecided p v) :
    (ss j).ProcDecided p v :=
  (π.toBroadcast (fun _ => v) p).omega_procDecided_stable he hkj hd

/-- Every transition of `π.lts F` is either a stutter or a `recvCore` step. -/
theorem tr_eq_or_recvCore {F : Finset P} {s s' : State P S M V} {a : Action P M}
    (h : (π.lts F).Tr s a s') :
    s' = s ∨ ∃ src dest body base, s' = π.recvCore src dest body base s := by
  cases a with
  | deliver e => exact .inr ⟨_, _, _, _, h.2.2⟩
  | byzRecv src dest body => exact .inr ⟨_, _, _, _, h.2.2⟩
  | stutter => exact .inl h

/-- Trivial single-process asynchronous protocol: each process sends a unit self-message at start
and outputs its own input upon receiving any message. Uses `ULift` on local state so `State` lives
in `Type (max u v)` for independent process and value universes. -/
@[expose] def ownInput.{u, v} (P : Type u) (V : Type v) :
    AsyncProtocol P V (ULift.{u} V) PUnit.{v + 1} where
  init _ v := ⟨v⟩
  initMsgs p _ := {(p, .unit)}
  next _ st _ _ := st.state
  send _ _ _ _ := 0
  out _ st _ _ := some st.state.down

section Spec

variable {K : Type*} [Field K] [LinearOrder K] (πK : AsyncProtocol P K S M)

/-- Unit-interval asynchronous `ε`-approximate Byzantine agreement (a `[0, 1]`-bounded milestone
step toward `#7116` and `#3261`, after Section 4 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986], rather than that paper's
unbounded-input Theorem 2): whenever `F.card ≤ t` and all correct inputs lie in `[0, 1]`,
* **termination**: in every fair execution, every correct process eventually outputs a value;
* **validity**: for every `[lo, hi]` containing all correct inputs, every value output by a correct
  process in any reachable state lies in `[lo, hi]`;
* **agreement**: in any reachable state, any two values output by correct processes differ by at
  most `ε`. -/
structure SolvesUnitAsyncApproxAgreement [Fintype P] (t : ℕ) (ε : K) : Prop where
  /-- Fair-delivery termination: every correct process eventually decides. -/
  termination : ∀ F : Finset P, F.card ≤ t → ∀ x : P → K,
    (∀ k ∉ F, x k ∈ Set.Icc 0 1) →
    ∀ ss xs, πK.AdmissibleRun F x ss xs → ∀ i ∉ F, ∃ n v, (ss n).ProcDecided i v
  /-- Convex-hull validity across all reachable states. -/
  validity : ∀ F : Finset P, F.card ≤ t → ∀ (x : P → K) (lo hi : K),
    (∀ k ∉ F, x k ∈ Set.Icc 0 1) → (∀ k ∉ F, x k ∈ Set.Icc lo hi) →
    ∀ s, πK.Reachable F x s → ∀ i ∉ F, ∀ v, s.ProcDecided i v → v ∈ Set.Icc lo hi
  /-- Approximate `ε`-agreement across all reachable states. -/
  agreement : ∀ F : Finset P, F.card ≤ t → ∀ x : P → K,
    (∀ k ∉ F, x k ∈ Set.Icc 0 1) →
    ∀ s, πK.Reachable F x s → ∀ i ∉ F, ∀ j ∉ F, ∀ v₁ v₂,
    s.ProcDecided i v₁ → s.ProcDecided j v₂ → |v₁ - v₂| ≤ ε

theorem SolvesUnitAsyncApproxAgreement.mono [Fintype P] {πK : AsyncProtocol P K S M}
    {t t' : ℕ} {ε ε' : K}
    (h : πK.SolvesUnitAsyncApproxAgreement t ε) (ht : t' ≤ t) (hε : ε ≤ ε') :
    πK.SolvesUnitAsyncApproxAgreement t' ε' where
  termination F hF := h.termination F (hF.trans ht)
  validity F hF := h.validity F (hF.trans ht)
  agreement F hF x hx s hr i hi j hj v₁ v₂ h₁ h₂ :=
    (h.agreement F (hF.trans ht) x hx s hr i hi j hj v₁ v₂ h₁ h₂).trans hε

/-- Unit-interval agreement along any admissible run at arbitrary decision steps `n₁, n₂`. -/
theorem SolvesUnitAsyncApproxAgreement.agreement_admissible [Fintype P]
    {πK : AsyncProtocol P K S M} {t : ℕ} {ε : K}
    (h : πK.SolvesUnitAsyncApproxAgreement t ε) {F : Finset P} (hF : F.card ≤ t)
    {x : P → K} (hx : ∀ k ∉ F, x k ∈ Set.Icc 0 1)
    {ss : ωSequence (State P S M K)} {xs : ωSequence (Action P M)}
    (ha : πK.AdmissibleRun F x ss xs) {i j : P} (hi : i ∉ F) (hj : j ∉ F)
    {n₁ n₂ : ℕ} {v₁ v₂ : K}
    (h₁ : (ss n₁).ProcDecided i v₁) (h₂ : (ss n₂).ProcDecided j v₂) :
    |v₁ - v₂| ≤ ε :=
  h.agreement F hF x hx (ss (max n₁ n₂)) (πK.admissibleRun_reachable ha (max n₁ n₂))
    i hi j hj v₁ v₂
    (πK.omega_procDecided_stable ha.2.1 (le_max_left _ _) h₁)
    (πK.omega_procDecided_stable ha.2.1 (le_max_right _ _) h₂)

theorem solvesUnitAsyncApproxAgreement_ownInput.{u, v} {P : Type u} {K : Type v}
    [DecidableEq P] [Fintype P] [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Subsingleton P]
    (t : ℕ) {ε : K} (hε : 0 ≤ ε) :
    (ownInput P K).SolvesUnitAsyncApproxAgreement t ε := by
  have hinv : ∀ (F : Finset P) (x : P → K) (s : State P (ULift.{u} K) PUnit.{v + 1} K),
      (ownInput P K).Reachable F x s →
      ∀ p ∉ F, (s.proc p).state.down = x p ∧ ∀ v, s.ProcDecided p v → v = x p := by
    intro F x s ⟨xl, hxl⟩
    have htrInv : ((ownInput P K).lts F).TrInv
        (fun st => ∀ p ∉ F, (st.proc p).state.down = x p ∧ ∀ v, st.ProcDecided p v → v = x p) := by
      intro s₁ a s₂ htr ih p hpF
      rcases (ownInput P K).tr_eq_or_recvCore htr with rfl | ⟨src, dest, body, base, rfl⟩
      · exact ih p hpF
      simp only [State.ProcDecided, recvCore, updateProc, ownInput]
      split_ifs with hp hnone
      · subst hp
        exact ⟨(ih _ hpF).1, fun v hv => Option.some.inj hv ▸ (ih _ hpF).1⟩
      · exact hp ▸ ih _ hpF
      · exact ih p hpF
    exact LTS.mtrInv_of_trInv htrInv _ _ _ hxl fun _ _ => ⟨rfl, by simp [State.ProcDecided, start]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro F _ x _ ss xs ha i hiF
    let e : Envelope P PUnit.{v + 1} := ⟨i, i, .unit⟩
    have he0 : e ∈ (ss 0).msgs := ha.1 ▸ Multiset.mem_bind.2
      ⟨i, Finset.mem_univ _, by simp [hiF, ownInput, tagSender, e]⟩
    obtain ⟨j, _, hj⟩ := ha.2.2 e hiF 0 he0
    have htr : ((ownInput P K).lts F).Tr (ss j) (.deliver e) (ss (j + 1)) := hj ▸ ha.2.1 j
    obtain ⟨_, _, hnext⟩ := htr
    refine ⟨j + 1, x i, ?_⟩
    have hj_inv := hinv F x (ss j) ((ownInput P K).admissibleRun_reachable ha j) i hiF
    simp only [State.ProcDecided, hnext, recvHonest, recvCore, updateProc, ownInput, e, ↓reduceIte]
    cases hout : ((ss j).proc i).out with
    | none => simp [hj_inv.1]
    | some v => simpa using hj_inv.2 v hout
  · intro F _ x lo hi _ hIcc s hr i hiF v hv
    rw [(hinv F x s hr i hiF).2 v hv]
    exact hIcc i hiF
  · intro F _ x _ s hr i hiF j hjF v₁ v₂ h₁ h₂
    rw [(hinv F x s hr i hiF).2 v₁ h₁, (hinv F x s hr j hjF).2 v₂ h₂,
      Subsingleton.elim i j, sub_self, abs_zero]
    exact hε

end Spec

end AsyncProtocol

end Cslib.Distributed.ApproxAgreement
