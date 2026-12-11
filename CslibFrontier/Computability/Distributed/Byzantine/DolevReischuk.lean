/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.Byzantine.Basic
public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong
public import Mathlib.Data.Finset.Card

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring

/-!
# Fixed-Round Quadratic (`Ω(t²)`) Message Lower Bounds for Byzantine Broadcast and Agreement

This module formalizes an intermediate fixed-round step motivated by
[Dolev and Reischuk][DolevReischuk1985]: any deterministic synchronous protocol solving
authenticated Byzantine broadcast (`AuthProtocol`) or unauthenticated Byzantine agreement
(`SyncProtocol`) over a nontrivial value domain `V` against up to `t` faults in a fixed number of
rounds `R` on `n ≥ t + 2` processes admits an adversary of size at most `t` that forces at least
`(t + 1) ^ 2 / 4` honest inter-process (`i ≠ j`) point-to-point transmissions.

## Scope relative to Dolev–Reischuk (1985)

* **Fixed decision round `R`:** matching `Cslib.Distributed.Byzantine.Basic` and `DolevStrong`,
  termination is fixed at round `R` rather than arbitrary or early-stopping termination.
* **`Ω(t²)` honest inter-process message bound:** both lower bounds establish the quadratic
  `(t + 1) ^ 2 / 4` honest inter-process (`i ≠ j`) message lower bound using only omission /
  silent-trace isolation faults (without cryptographic or silence-on-false assumptions). They do
  not formalize the paper's `Ω(n + t²)` authenticated message bound, `Ω(nt)` signature bound, or
  `Ω(nt)` unauthenticated message bound.
* **Registration status:** this module is an intermediate fixed-round step; primary-source
  locator verification against the published journal PDF of [Dolev and Reischuk][DolevReischuk1985]
  and `register_result` registration remain open.

## Main definitions

* `Cslib.Distributed.Byzantine.honestMessagesSent`: total inter-process (`i ≠ j`) non-`silent`
  point-to-point messages emitted by honest processes in `SyncProtocol` over `R` rounds.
* `Cslib.Distributed.Byzantine.honestAuthNonemptySends`: total inter-process (`i ≠ j`) honest
  `(round, sender, target)` triples emitting at least one `SignedChain` in `AuthProtocol`.

## Main results

* `Cslib.Distributed.Byzantine.honestAuthNonemptySends_le_correctMessagesSent`: non-empty honest
  inter-process sends are bounded above by `AuthProtocol.correctMessagesSent`.
* `Cslib.Distributed.Byzantine.dolevReischuk_authBroadcast_message_lb`: fixed-round
  `(t + 1) ^ 2 / 4` lower bound on honest inter-process non-empty sends and signed chains for
  `AuthProtocol P V S dealer` with `[Nontrivial V]` and `n ≥ t + 2`.
* `Cslib.Distributed.Byzantine.dolevReischuk_byzantineAgreement_message_lb`: fixed-round
  `(t + 1) ^ 2 / 4` lower bound on honest inter-process non-`silent` messages for
  `SyncProtocol P V V S M` with `[Nontrivial V]` and `n ≥ t + 2`.
* `Cslib.Distributed.Byzantine.dolevReischuk_vs_dolevStrong_tight`: pairs
  `dolevReischuk_authBroadcast_message_lb` with `dolevStrong_correctMessagesSent_le` (`O(n²)`) on
  the same execution.

## References

* [D. Dolev, R. Reischuk,
  *Bounds on information exchange for Byzantine agreement*][DolevReischuk1985]
* [D. Dolev, H. R. Strong,
  *Authenticated algorithms for Byzantine agreement*][DolevStrong1983]
-/

public section

namespace Cslib.Distributed.Byzantine

/-! ### Public message-counting definitions -/

/-- Total inter-process (`i ≠ j`) non-`silent` point-to-point messages sent by honest processes
`j ∉ F` over the first `R` rounds of a `SyncProtocol` execution. -/
@[expose] noncomputable def honestMessagesSent {P In Out S M : Type*} [Fintype P] [DecidableEq P]
    (π : SyncProtocol P In Out S M) (silent : M)
    (F : Finset P) (adv : ℕ → P → P → M) (x : P → In) (R : ℕ) : ℕ :=
  open Classical in
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ.erase j,
    if π.send r j (π.state F adv x r j) i = silent then 0 else 1

/-- Total inter-process (`i ≠ j`) `(round, sender, target)` triples with `round < R` and honest
`sender ∉ F` in which at least one signed chain is emitted (`send ... ≠ []`). -/
@[expose] def honestAuthNonemptySends {P V S : Type*} {dealer : P} [Fintype P] [DecidableEq P]
    (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) : ℕ :=
  ∑ r ∈ Finset.range R, ∑ j ∈ Finset.univ \ F, ∑ i ∈ Finset.univ.erase j,
    if (π.send r j (π.state F adv input r j) i).isEmpty then 0 else 1

/-- Every non-empty inter-process list emission contributes at most its length to
`AuthProtocol.correctMessagesSent`. -/
theorem honestAuthNonemptySends_le_correctMessagesSent {P V S : Type*} {dealer : P}
    [Fintype P] [DecidableEq P] (π : AuthProtocol P V S dealer) (F : Finset P)
    (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) :
    honestAuthNonemptySends π F adv input R ≤ π.correctMessagesSent F adv input R := by
  unfold honestAuthNonemptySends AuthProtocol.correctMessagesSent
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => ?_
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j Finset.univ)
      fun _ _ _ => Nat.zero_le _)
  cases π.send r j (π.state F adv input r j) i <;> simp

/-! ### Shared combinatorial and silent-trace isolation machinery -/

private lemma bound_eq_sq_div_four (t : ℕ) :
    ((t + 1) / 2) * (t / 2 + 1) = (t + 1) ^ 2 / 4 := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k) / 2 = k := by omega
    have hsq : (k + k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    rw [h1, h2, hsq]
    omega
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have hsq : (2 * k + 1 + 1) ^ 2 = 4 * ((k + 1) * (k + 1)) := by ring
    rw [h1, h2, hsq]
    omega

private lemma exists_subset_majority_bool {P : Type*}
    (U : Finset P) (f : P → Bool) {t : ℕ} (hU : t + 1 ≤ U.card) :
    ∃ (v_bad : Bool) (A : Finset P),
      A ⊆ U ∧ A.card = (t + 1) / 2 ∧ ∀ a ∈ A, f a = v_bad := by
  classical
  let Utrue := U.filter fun a => f a = true
  let Ufalse := U.filter fun a => f a = false
  have hpart : Utrue.card + Ufalse.card = U.card := by
    simpa [Utrue, Ufalse] using
      Finset.card_filter_add_card_filter_not (s := U) (p := fun a => f a = true)
  by_cases h : (t + 1) / 2 ≤ Utrue.card
  · obtain ⟨A, hAU, hcard⟩ := Finset.exists_subset_card_eq h
    exact ⟨true, A, hAU.trans (Finset.filter_subset _ _), hcard,
      fun a ha => (Finset.mem_filter.1 (hAU ha)).2⟩
  · obtain ⟨A, hAU, hcard⟩ := Finset.exists_subset_card_eq (show (t + 1) / 2 ≤ Ufalse.card by omega)
    exact ⟨false, A, hAU.trans (Finset.filter_subset _ _), hcard,
      fun a ha => (Finset.mem_filter.1 (hAU ha)).2⟩

private lemma exists_honest_outside_insert {P : Type*} [Fintype P]
    {F : Finset P} {t : ℕ} (hF : F.card ≤ t) (ht : t + 2 ≤ Fintype.card P) (a : P) :
    ∃ h : P, h ≠ a ∧ h ∉ F := by
  classical
  have hins : (insert a F).card ≤ t + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hF 1)
  have hlt_n : (insert a F).card < (Finset.univ : Finset P).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨h, hh⟩ := Finset.card_pos.1 (show 0 < (Finset.univ \ insert a F).card by finset_card)
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hh
  exact ⟨h, hh.2.1, hh.2.2⟩

private lemma decide_value_contradiction {V : Type*} {v₀ v₁ d : V} (hv_ne : v₀ ≠ v₁)
    (b : Bool) (h_eq : (if b then v₁ else v₀) = d)
    (h_dec : (open Classical in decide (d = v₀)) = b) : False := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h_eq h_dec
    exact h_dec h_eq.symm
  · simp only [↓reduceIte, decide_eq_true_eq] at h_eq h_dec
    exact hv_ne (h_eq.trans h_dec).symm

section SharedSyncIsolation

variable {P In Out S M : Type*} [DecidableEq P]

private def silentTrace (π : SyncProtocol P In Out S M) (silent : M) (a : P) (input : In) : ℕ → S
  | 0 => π.init a input
  | r + 1 => π.update r a (silentTrace π silent a input r)
      (fun src => if src = a then π.send r a (silentTrace π silent a input r) a else silent)

private def silentDecision (π : SyncProtocol P In Out S M) (silent : M) (a : P) (input : In)
    (R : ℕ) : Out :=
  π.output a (silentTrace π silent a input R)

private def syncSilentAdv (π : SyncProtocol P In Out S M) (silent : M) (v₀ : In) :
    ℕ → P → P → M :=
  fun r p i => π.send r p (silentTrace π silent p v₀ r) i

private noncomputable def syncIsolatedIn [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    (A : Finset P) (v₀ v_in : In) (R : ℕ) (a_star : P) : Finset P :=
  open Classical in
  (Finset.univ \ A).filter fun j =>
    ∃ r ∈ Finset.range R,
      π.send r j (π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r j) a_star ≠ silent

private noncomputable def syncIsolatedSet [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    (A : Finset P) (v₀ v_in : In) (R : ℕ) (a_star : P) : Finset P :=
  (A.erase a_star) ∪ syncIsolatedIn π silent A v₀ v_in R a_star

private def syncIsolatedAdv (π : SyncProtocol P In Out S M) (silent : M)
    (A : Finset P) (v₀ v_in : In) (R : ℕ) (a_star : P) : ℕ → P → P → M :=
  fun r j i =>
    if r < R then
      if i = a_star then silent
      else if j ∈ A.erase a_star then syncSilentAdv π silent v₀ r j i
      else π.send r j (π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r j) i
    else silent

private lemma notMem_syncIsolatedSet_self [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    {A : Finset P} (v₀ v_in : In) (R : ℕ) {a_star : P} (ha_star : a_star ∈ A) :
    a_star ∉ syncIsolatedSet π silent A v₀ v_in R a_star := by
  classical
  intro hmem
  rcases Finset.mem_union.1 hmem with h1 | h1
  · exact (Finset.mem_erase.1 h1).1 rfl
  · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h1).1).2 ha_star

private lemma mem_syncIsolatedSet_of_mem_A [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    {A : Finset P} (v₀ v_in : In) (R : ℕ) {a_star p : P} (hpA : p ∈ A) (hpa : p ≠ a_star) :
    p ∈ syncIsolatedSet π silent A v₀ v_in R a_star :=
  Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hpa, hpA⟩)

private lemma syncIsolatedSet_card_le [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    {A : Finset P} {v₀ v_in : In} {R t : ℕ} {a_star : P} (ha_star : a_star ∈ A)
    (hA_le : A.card ≤ t) (hS : (syncIsolatedIn π silent A v₀ v_in R a_star).card ≤ t - A.card) :
    (syncIsolatedSet π silent A v₀ v_in R a_star).card ≤ t := by
  have h1 : (A.erase a_star).card + (syncIsolatedIn π silent A v₀ v_in R a_star).card ≤
      (A.card - 1) + (t - A.card) := by
    rw [Finset.card_erase_of_mem ha_star]
    exact Nat.add_le_add_left hS _
  exact (Finset.card_union_le _ _).trans (h1.trans (by omega))

private lemma exists_low_indegree_target [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    (A : Finset P) (v₀ v_in : In) {R t : ℕ}
    (hlt : honestMessagesSent π silent A (syncSilentAdv π silent v₀) (fun _ => v_in) R <
      A.card * (t - A.card + 1)) :
    ∃ a ∈ A, (syncIsolatedIn π silent A v₀ v_in R a).card ≤ t - A.card := by
  open Classical in
  let H : Finset P := Finset.univ \ A
  let S_of : P → Finset P := syncIsolatedIn π silent A v₀ v_in R
  let f : ℕ → P → P → ℕ := fun r j i =>
    if π.send r j (π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r j) i = silent
    then 0 else 1
  have hsum_S : ∑ a ∈ A, (S_of a).card ≤
      ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ i ∈ Finset.univ.erase j, f r j i := by
    have hstep : ∀ a ∈ A, (S_of a).card ≤ ∑ j ∈ H, ∑ r ∈ Finset.range R, f r j a := by
      intro a _
      calc (S_of a).card
          = ∑ _j ∈ S_of a, 1 := by simp
        _ ≤ ∑ j ∈ H, ∑ r ∈ Finset.range R, f r j a := by
            dsimp only [S_of, syncIsolatedIn]
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hj
            · obtain ⟨r, hrR, hrne⟩ := hj
              calc 1 = f r j a := by simp [f, hrne]
                _ ≤ _ := Finset.single_le_sum (f := fun r => f r j a)
                    (fun _ _ => Nat.zero_le _) hrR
            · exact Nat.zero_le _
    calc ∑ a ∈ A, (S_of a).card
        ≤ ∑ a ∈ A, ∑ j ∈ H, ∑ r ∈ Finset.range R, f r j a := Finset.sum_le_sum hstep
      _ = ∑ j ∈ H, ∑ r ∈ Finset.range R, ∑ a ∈ A, f r j a := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ a ∈ A, f r j a := Finset.sum_comm
      _ ≤ ∑ r ∈ Finset.range R, ∑ j ∈ H, ∑ i ∈ Finset.univ.erase j, f r j i := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j hj => ?_
          have hsub : A ⊆ Finset.univ.erase j := fun a ha =>
            Finset.mem_erase.2 ⟨fun heq => (Finset.mem_sdiff.1 hj).2 (heq ▸ ha), Finset.mem_univ a⟩
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hsum_lt : ∑ a ∈ A, (S_of a).card < ∑ _a ∈ A, (t - A.card + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact lt_of_le_of_lt hsum_S hlt
  obtain ⟨a, ha, ha_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  exact ⟨a, ha, by dsimp only [S_of] at ha_lt; omega⟩

private lemma sync_isolated_sim [Fintype P] (π : SyncProtocol P In Out S M) (silent : M)
    (v₀ v_in : In) {R : ℕ} {A : Finset P} {a_star : P} (ha_star : a_star ∈ A) :
    let F₂ := syncIsolatedSet π silent A v₀ v_in R a_star
    let adv₂ := syncIsolatedAdv π silent A v₀ v_in R a_star
    let x₂ : P → In := fun i => if i = a_star then v₀ else v_in
    ∀ r ≤ R,
      π.state F₂ adv₂ x₂ r a_star = silentTrace π silent a_star v₀ r ∧
      ∀ i ∉ F₂, i ≠ a_star →
        π.state F₂ adv₂ x₂ r i = π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r i := by
  intro F₂ adv₂ x₂ r hrR
  classical
  have ha_star_not_F₂ : a_star ∉ F₂ := notMem_syncIsolatedSet_self π silent v₀ v_in R ha_star
  induction r with
  | zero =>
    exact ⟨by simp [SyncProtocol.state, silentTrace, x₂],
      fun i _ hi => by simp [SyncProtocol.state, x₂, hi]⟩
  | succ r ih =>
    obtain ⟨ih_a, ih_rest⟩ := ih (Nat.le_of_succ_le hrR)
    have hr_lt : r < R := hrR
    refine ⟨?_, fun i hiF hi_a => ?_⟩
    · simp only [SyncProtocol.state, silentTrace]
      rw [ih_a]
      refine congrArg _ (funext fun src => ?_)
      by_cases hsrc_a : src = a_star
      · subst hsrc_a; simp [ha_star_not_F₂, ih_a]
      · by_cases hsrc_F : src ∈ F₂
        · simp [hsrc_F, adv₂, syncIsolatedAdv, hr_lt, hsrc_a]
        · have hsrc_not_A : src ∉ A := fun h =>
            hsrc_F (mem_syncIsolatedSet_of_mem_A π silent v₀ v_in R h hsrc_a)
          have hsend_silent : π.send r src
              (π.state A (syncSilentAdv π silent v₀) (fun _ => v_in) r src) a_star = silent := by
            by_contra hne
            exact hsrc_F (Finset.mem_union_right _ (Finset.mem_filter.2
              ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hsrc_not_A⟩,
                r, Finset.mem_range.2 hr_lt, hne⟩))
          simp [hsrc_F, hsrc_a, ih_rest src hsrc_F hsrc_a, hsend_silent]
    · simp only [SyncProtocol.state]
      refine congrArg₂ _ (ih_rest i hiF hi_a) (funext fun src => ?_)
      by_cases hsrc_a : src = a_star
      · subst hsrc_a; simp [ha_star_not_F₂, ha_star, ih_a, syncSilentAdv]
      · by_cases hsrc_F : src ∈ F₂
        · by_cases hsrc_erase : src ∈ A.erase a_star
          · have hsrc_A : src ∈ A := (Finset.mem_erase.1 hsrc_erase).2
            simp only [hsrc_F, hsrc_A, ↓reduceIte, adv₂, syncIsolatedAdv, hr_lt, hi_a, hsrc_erase]
          · have hsrc_not_A : src ∉ A := fun h => hsrc_erase (Finset.mem_erase.2 ⟨hsrc_a, h⟩)
            simp only [hsrc_F, hsrc_not_A, ↓reduceIte, adv₂, syncIsolatedAdv, hr_lt, hi_a,
              hsrc_erase]
        · have hsrc_not_A : src ∉ A := fun h =>
            hsrc_F (mem_syncIsolatedSet_of_mem_A π silent v₀ v_in R h hsrc_a)
          simp [hsrc_F, hsrc_not_A, ih_rest src hsrc_F hsrc_a]

end SharedSyncIsolation

/-! ### Authenticated Broadcast Fixed-Round `Ω(t²)` Lower Bound -/

section AuthBroadcastLB

variable {P V S : Type*} [Fintype P] [DecidableEq P] {dealer : P}

omit [Fintype P] in
private def AuthProtocol.toSyncProtocol (π : AuthProtocol P V S dealer) :
    SyncProtocol P V V S (List (SignedChain P V)) where
  init i v := if i = dealer then π.initDealer v else π.initOther i
  send := π.send
  update := π.update
  output := π.output

omit [Fintype P] in
private lemma toSyncProtocol_state_eq (π : AuthProtocol P V S dealer)
    (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (input : V) :
    ∀ r i, π.toSyncProtocol.state F adv (fun _ => input) r i = π.state F adv input r i
  | 0, _ => rfl
  | r + 1, i => by
    simp only [SyncProtocol.state, AuthProtocol.state, AuthProtocol.selectMsg,
      toSyncProtocol_state_eq π F adv input r]
    rfl

private lemma honestAuthNonemptySends_eq_honestMessagesSent (π : AuthProtocol P V S dealer)
    (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (input : V) (R : ℕ) :
    honestAuthNonemptySends π F adv input R =
      honestMessagesSent π.toSyncProtocol [] F adv (fun _ => input) R := by
  unfold honestAuthNonemptySends honestMessagesSent
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [toSyncProtocol_state_eq]
  cases h : π.send r j (π.state F adv input r j) i <;> simp [AuthProtocol.toSyncProtocol, h]

private lemma state_erase_eq_silentTrace (π : AuthProtocol P V S dealer)
    {j : P} (hj : j ≠ dealer) (v₀ : V) :
    ∀ r, π.state (Finset.univ.erase j) (fun _ _ _ => []) v₀ r j =
      silentTrace π.toSyncProtocol [] j v₀ r
  | 0 => by simp [AuthProtocol.state, silentTrace, AuthProtocol.toSyncProtocol, hj]
  | r + 1 => by
    simp only [AuthProtocol.state, silentTrace]
    refine congrArg₂ _ (state_erase_eq_silentTrace π hj v₀ r) (funext fun src => ?_)
    by_cases hsrc : src = j
    · subst hsrc
      simp only [AuthProtocol.selectMsg, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
        ↓reduceIte, state_erase_eq_silentTrace π hj v₀ r]
      rfl
    · simp [AuthProtocol.selectMsg, hsrc]

omit [Fintype P] in
private lemma silentTrace_signers_eq [Finite P] (π : AuthProtocol P V S dealer)
    (hws : π.WellSigned) {j : P} (hj : j ≠ dealer) (v₀ : V) :
    ∀ (r : ℕ) (dst : P) (c : SignedChain P V),
      c ∈ π.send r j (silentTrace π.toSyncProtocol [] j v₀ r) dst → ∀ k ∈ c.signers, k = j := by
  let _ : Fintype P := Fintype.ofFinite P
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro dst c hc k hk
    by_contra hkj
    have hc' : c ∈ π.send r j (π.state (Finset.univ.erase j) (fun _ _ _ => []) v₀ r j) dst := by
      rwa [state_erase_eq_silentTrace π hj v₀ r]
    obtain ⟨r', hr', src, c₀, hc₀, -, hk₀⟩ :=
      hws (Finset.univ.erase j) (fun _ _ _ => []) v₀ r j dst c hc' k hk hkj
    by_cases hsrc : src = j
    · subst hsrc
      have hc₀' : c₀ ∈ π.send r' src (silentTrace π.toSyncProtocol [] src v₀ r') src := by
        simpa [AuthProtocol.receivedAt, AuthProtocol.selectMsg,
          state_erase_eq_silentTrace π hj v₀ r'] using hc₀
      exact hkj (ih r' hr' src c₀ hc₀' k hk₀)
    · simp [AuthProtocol.receivedAt, AuthProtocol.selectMsg, hsrc] at hc₀

omit [Fintype P] in
private lemma auth_receivedAt_provenance [Finite P] (π : AuthProtocol P V S dealer)
    (hws : π.WellSigned) {A : Finset P} (hAd : dealer ∉ A) (v₀ v_in : V) :
    let adv₁ := syncSilentAdv π.toSyncProtocol [] v₀
    ∀ (r : ℕ) (src dst : P) (c : SignedChain P V),
      c ∈ π.receivedAt A adv₁ v_in r src dst → ∀ k ∈ c.signers,
        ∃ r' ≤ r, ∃ dst' : P, ∃ c' ∈ π.receivedAt A adv₁ v_in r' k dst',
          c'.value = c.value ∧ k ∈ c'.signers := by
  intro adv₁ r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro src dst c hrec k hk
    unfold AuthProtocol.receivedAt AuthProtocol.selectMsg at hrec
    split_ifs at hrec with hsrc
    · have hkj := silentTrace_signers_eq π hws (fun heq => hAd (heq ▸ hsrc)) v₀ r dst c hrec k hk
      subst hkj
      exact ⟨r, le_rfl, dst, c,
        by simpa [AuthProtocol.receivedAt, AuthProtocol.selectMsg, hsrc] using hrec, rfl, hk⟩
    · rcases eq_or_ne k src with rfl | hksrc
      · exact ⟨r, le_rfl, dst, c,
          by simpa [AuthProtocol.receivedAt, AuthProtocol.selectMsg, hsrc] using hrec, rfl, hk⟩
      · obtain ⟨r₁, hr₁, src₁, c₀, hc₀, hval, hk₀⟩ := hws A adv₁ v_in r src dst c hrec k hk hksrc
        obtain ⟨r', hr', dst', c', hc', hval', hk'⟩ := ih r₁ hr₁ src₁ src c₀ hc₀ k hk₀
        exact ⟨r', hr'.trans hr₁.le, dst', c', hc', hval'.trans hval, hk'⟩

private lemma auth_isolated_sim (π : AuthProtocol P V S dealer) (v₀ v_in : V) {R : ℕ}
    {A : Finset P} (hAd : dealer ∉ A) {a_star : P} (ha_star : a_star ∈ A) :
    let F₂ := syncIsolatedSet π.toSyncProtocol [] A v₀ v_in R a_star
    let adv₂ := syncIsolatedAdv π.toSyncProtocol [] A v₀ v_in R a_star
    ∀ r ≤ R,
      π.state F₂ adv₂ v_in r a_star = silentTrace π.toSyncProtocol [] a_star v₀ r ∧
      ∀ i ∉ F₂, i ≠ a_star →
        π.state F₂ adv₂ v_in r i = π.state A (syncSilentAdv π.toSyncProtocol [] v₀) v_in r i := by
  intro F₂ adv₂ r hrR
  have hinit : ∀ i, π.toSyncProtocol.init i (if i = a_star then v₀ else v_in) =
      π.toSyncProtocol.init i v_in := fun i => by
    rcases eq_or_ne i dealer with rfl | hid
    · have hia : i ≠ a_star := fun h => hAd (h ▸ ha_star)
      simp [AuthProtocol.toSyncProtocol, hia]
    · simp [AuthProtocol.toSyncProtocol, hid]
  have hst := SyncProtocol.state_eq_of_init_eq π.toSyncProtocol π.toSyncProtocol
    (fun i => if i = a_star then v₀ else v_in) (fun _ => v_in) rfl rfl hinit F₂ adv₂ r
  obtain ⟨ha, hrest⟩ := sync_isolated_sim π.toSyncProtocol [] v₀ v_in ha_star r hrR
  have hst_a := congrFun hst a_star
  rw [toSyncProtocol_state_eq] at hst_a
  refine ⟨hst_a.symm.trans ha, fun i hiF hia => ?_⟩
  have hst_i := congrFun hst i
  rw [toSyncProtocol_state_eq] at hst_i
  exact hst_i.symm.trans ((hrest i hiF hia).trans (toSyncProtocol_state_eq π A _ v_in r i))

private lemma auth_isolated_unforgeable (π : AuthProtocol P V S dealer) (hws : π.WellSigned)
    (v₀ v_in : V) {R : ℕ} {A : Finset P} (hAd : dealer ∉ A) {a_star : P} (ha_star : a_star ∈ A) :
    π.Unforgeable (syncIsolatedSet π.toSyncProtocol [] A v₀ v_in R a_star) v_in
      (syncIsolatedAdv π.toSyncProtocol [] A v₀ v_in R a_star) := by
  intro r j hjF i c hc k hk hkF
  dsimp only [syncIsolatedAdv] at hc
  split_ifs at hc with hrR hia hjer
  · simp at hc
  · have hkj := silentTrace_signers_eq π hws
      (fun heq => hAd (heq ▸ (Finset.mem_erase.1 hjer).2)) v₀ r i c hc k hk
    exact absurd (hkj ▸ hjF) hkF
  · rw [toSyncProtocol_state_eq] at hc
    have hkj : k ≠ j := fun heq => hkF (heq ▸ hjF)
    obtain ⟨r₁, hr₁, src, c₀, hc₀, hval₀, hk₀⟩ :=
      hws A (syncSilentAdv π.toSyncProtocol [] v₀) v_in r j i c hc k hk hkj
    obtain ⟨r', hr', dst', c', hc', hval', hk'⟩ :=
      auth_receivedAt_provenance π hws hAd v₀ v_in r₁ src j c₀ hc₀ k hk₀
    have hsim := auth_isolated_sim π v₀ v_in hAd ha_star (R := R) r' (by omega)
    refine ⟨r', by omega, dst', c', ?_, hval'.trans hval₀, hk'⟩
    unfold AuthProtocol.receivedAt AuthProtocol.selectMsg at hc'
    by_cases hka : k = a_star
    · subst hka
      rw [hsim.1]
      simp only [ha_star, ↓reduceIte, syncSilentAdv] at hc'
      exact hc'
    · have hkA : k ∉ A := fun hkA' =>
        hkF (mem_syncIsolatedSet_of_mem_A π.toSyncProtocol [] v₀ v_in R hkA' hka)
      simpa only [hkA, ↓reduceIte, hsim.2 k hkF hka] using hc'
  · simp at hc

/-- **Fixed-Round Authenticated Broadcast `Ω(t²)` Message Lower Bound**: for any `[Nontrivial V]`
and `AuthProtocol P V S dealer` solving authenticated broadcast against `t` faults in a fixed
number of rounds `R` on `n ≥ t + 2` processes, there exist a faulty coalition `F` (`F.card ≤ t`),
an unforgeable omission/silent-trace adversary `adv`, and a dealer input `v` forcing honest
processes to perform at least `(t + 1) ^ 2 / 4` inter-process (`i ≠ j`) non-empty send events (and
therefore emit at least as many `SignedChain`s).

This is an intermediate fixed-round step motivated by [Dolev and Reischuk][DolevReischuk1985]; it
fixes the decision round `R` and proves the `(t + 1) ^ 2 / 4` honest message bound rather than the
paper's `Ω(n + t²)` authenticated message or `Ω(nt)` signature bounds under arbitrary
termination. -/
theorem dolevReischuk_authBroadcast_message_lb [Nontrivial V]
    (π : AuthProtocol P V S dealer) {t R : ℕ}
    (hsol : π.SolvesAuthenticatedBroadcast t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ π.Unforgeable F v adv ∧
        (t + 1) ^ 2 / 4 ≤ honestAuthNonemptySends π F adv v R ∧
        (t + 1) ^ 2 / 4 ≤ π.correctMessagesSent F adv v R := by
  obtain ⟨v₀, v₁, hv_ne⟩ := exists_pair_ne V
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨∅, fun _ _ _ => [], v₀, by simp, fun _ _ hj => by simp at hj, by simp, by simp⟩
  have hU_card : t + 1 ≤ (Finset.univ.erase dealer : Finset P).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ dealer), Finset.card_univ]; omega
  let testFn : P → Bool := open Classical in
    fun a => decide (silentDecision π.toSyncProtocol [] a v₀ R = v₀)
  obtain ⟨b_bad, A, hAU, hA_card, hA_prop⟩ :=
    exists_subset_majority_bool (Finset.univ.erase dealer) testFn hU_card
  have hAd : dealer ∉ A := fun h => (Finset.mem_erase.1 (hAU h)).1 rfl
  have hA_le : A.card ≤ t := by omega
  let v_in : V := if b_bad then v₁ else v₀
  have hunf₁ : π.Unforgeable A v_in (syncSilentAdv π.toSyncProtocol [] v₀) :=
    fun r j hj i c hc k hk hkA =>
      absurd ((silentTrace_signers_eq π hsol.wellSigned (fun heq => hAd (heq ▸ hj))
        v₀ r i c hc k hk) ▸ hj) hkA
  by_contra hlt
  push Not at hlt
  have hmsg_lt : honestMessagesSent π.toSyncProtocol [] A (syncSilentAdv π.toSyncProtocol [] v₀)
      (fun _ => v_in) R < A.card * (t - A.card + 1) := by
    have hlt1 : honestAuthNonemptySends π A (syncSilentAdv π.toSyncProtocol [] v₀) v_in R <
        (t + 1) ^ 2 / 4 := by
      by_contra hge
      have hge' : (t + 1) ^ 2 / 4 ≤ _ := not_lt.1 hge
      exact not_lt.2 (hge'.trans (honestAuthNonemptySends_le_correctMessagesSent π A _ v_in R))
        (hlt A (syncSilentAdv π.toSyncProtocol [] v₀) v_in hA_le hunf₁ hge')
    rw [← honestAuthNonemptySends_eq_honestMessagesSent]
    have hprod : (t + 1) ^ 2 / 4 = A.card * (t - A.card + 1) := by
      rw [← bound_eq_sq_div_four, hA_card]; congr 1; omega
    exact hprod ▸ hlt1
  obtain ⟨a_star, ha_star, hS_card⟩ :=
    exists_low_indegree_target π.toSyncProtocol [] A v₀ v_in hmsg_lt
  have hF₂_card := syncIsolatedSet_card_le π.toSyncProtocol [] ha_star hA_le hS_card
  have ha_not_F₂ := notMem_syncIsolatedSet_self π.toSyncProtocol [] v₀ v_in R ha_star
  have hsim := auth_isolated_sim π v₀ v_in hAd ha_star R le_rfl
  have hunf₂ := auth_isolated_unforgeable π hsol.wellSigned v₀ v_in hAd ha_star (R := R)
  obtain ⟨h, hha, hhF₂⟩ := exists_honest_outside_insert hF₂_card ht a_star
  have hhA : h ∉ A := fun hhA' =>
    hhF₂ (mem_syncIsolatedSet_of_mem_A π.toSyncProtocol [] v₀ v_in R hhA' hha)
  have h_eq : v_in = silentDecision π.toSyncProtocol [] a_star v₀ R := by
    have hval := hsol.validity A hA_le hAd (syncSilentAdv π.toSyncProtocol [] v₀) v_in hunf₁ h hhA
    have hagree := hsol.agreement (syncIsolatedSet π.toSyncProtocol [] A v₀ v_in R a_star) hF₂_card
      (syncIsolatedAdv π.toSyncProtocol [] A v₀ v_in R a_star) v_in hunf₂ h hhF₂ a_star ha_not_F₂
    unfold AuthProtocol.decision silentDecision AuthProtocol.toSyncProtocol at *
    rw [hsim.2 h hhF₂ hha, hval, hsim.1] at hagree
    exact hagree
  exact decide_value_contradiction hv_ne b_bad h_eq (hA_prop a_star ha_star)

end AuthBroadcastLB

/-! ### Byzantine Agreement Fixed-Round `Ω(t²)` Lower Bound -/

section ByzantineAgreementLB

variable {P V S M : Type*} [Fintype P] [DecidableEq P]

/-- **Fixed-Round Byzantine Agreement `Ω(t²)` Message Lower Bound**: for any `[Nontrivial V]`,
`SyncProtocol P V V S M` solving Byzantine agreement against up to `t` faults in a fixed number of
rounds `R` on `n ≥ t + 2` processes, and any designated `silent : M` message, there exist a faulty
coalition `F` (`F.card ≤ t`), an omission/silent-trace adversary `adv`, and an input profile `x`
forcing honest processes to emit at least `(t + 1) ^ 2 / 4` inter-process (`i ≠ j`) non-`silent`
point-to-point messages.

This is an intermediate fixed-round step motivated by [Dolev and Reischuk][DolevReischuk1985]; it
fixes the decision round `R` and proves the `(t + 1) ^ 2 / 4` honest message bound rather than the
paper's `Ω(nt)` unauthenticated message bound under arbitrary termination. -/
theorem dolevReischuk_byzantineAgreement_message_lb [Nontrivial V]
    (π : SyncProtocol P V V S M) (silent : M) {t R : ℕ}
    (hsol : π.SolvesByzantineAgreement t R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → M) (x : P → V),
      F.card ≤ t ∧ (t + 1) ^ 2 / 4 ≤ honestMessagesSent π silent F adv x R := by
  obtain ⟨v₀, v₁, hv_ne⟩ := exists_pair_ne V
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨∅, fun _ _ _ => silent, fun _ => v₀, by simp, by simp⟩
  have hU_card : t + 1 ≤ (Finset.univ : Finset P).card := by rw [Finset.card_univ]; omega
  let testFn : P → Bool := open Classical in fun a => decide (silentDecision π silent a v₀ R = v₀)
  obtain ⟨b_bad, A, _, hA_card, hA_prop⟩ :=
    exists_subset_majority_bool (Finset.univ : Finset P) testFn hU_card
  have hA_le : A.card ≤ t := by omega
  let v_in : V := if b_bad then v₁ else v₀
  by_contra hlt
  push Not at hlt
  have hmsg_lt : honestMessagesSent π silent A (syncSilentAdv π silent v₀) (fun _ => v_in) R <
      A.card * (t - A.card + 1) := by
    have hprod : (t + 1) ^ 2 / 4 = A.card * (t - A.card + 1) := by
      rw [← bound_eq_sq_div_four, hA_card]; congr 1; omega
    exact hprod ▸ hlt A (syncSilentAdv π silent v₀) (fun _ => v_in) hA_le
  obtain ⟨a_star, ha_star, hS_card⟩ := exists_low_indegree_target π silent A v₀ v_in hmsg_lt
  have hF₂_card := syncIsolatedSet_card_le π silent ha_star hA_le hS_card
  have ha_not_F₂ := notMem_syncIsolatedSet_self π silent v₀ v_in R ha_star
  have hsim := sync_isolated_sim π silent v₀ v_in ha_star R le_rfl
  obtain ⟨h, hha, hhF₂⟩ := exists_honest_outside_insert hF₂_card ht a_star
  have hhA : h ∉ A := fun hhA' => hhF₂ (mem_syncIsolatedSet_of_mem_A π silent v₀ v_in R hhA' hha)
  have h_eq : v_in = silentDecision π silent a_star v₀ R := by
    have hval := hsol.validity A hA_le (syncSilentAdv π silent v₀) (fun _ => v_in) v_in
      (fun _ _ => rfl) h hhA
    have hagree := hsol.agreement (syncIsolatedSet π silent A v₀ v_in R a_star) hF₂_card
      (syncIsolatedAdv π silent A v₀ v_in R a_star) (fun i => if i = a_star then v₀ else v_in)
      h hhF₂ a_star ha_not_F₂
    unfold SyncProtocol.decision silentDecision at *
    rw [hsim.2 h hhF₂ hha, hval, hsim.1] at hagree
    exact hagree
  exact decide_value_contradiction hv_ne b_bad h_eq (hA_prop a_star ha_star)

end ByzantineAgreementLB

/-! ### Simultaneous Tightness vs. Dolev–Strong -/

/-- **Fixed-Round `Ω(t²)` Lower Bound vs. Dolev–Strong `O(n²)` Upper Bound**: for `R ≥ t + 1`,
`n ≥ t + 2`, and any `[DecidableEq V] [Nontrivial V]`, `dolevStrong` simultaneously satisfies the
`(t + 1) ^ 2 / 4` lower bound and the `2 * (n - F.card) * (n - 1)` upper bound on the same
execution `(F, adv, v)`. -/
theorem dolevReischuk_vs_dolevStrong_tight {P V : Type*} [Fintype P] [LinearOrder P]
    [DecidableEq V] [Nontrivial V] (dealer : P) (v₀ : V) {t R : ℕ}
    (hR : t + 1 ≤ R) (ht : t + 2 ≤ Fintype.card P) :
    ∃ (F : Finset P) (adv : ℕ → P → P → List (SignedChain P V)) (v : V),
      F.card ≤ t ∧ (dolevStrong P V dealer v₀ t).Unforgeable F v adv ∧
        (t + 1) ^ 2 / 4 ≤ (dolevStrong P V dealer v₀ t).correctMessagesSent F adv v R ∧
        (dolevStrong P V dealer v₀ t).correctMessagesSent F adv v R ≤
          2 * (Fintype.card P - F.card) * (Fintype.card P - 1) := by
  have hsol := dolevStrong_solvesAuthenticatedBroadcast (P := P) (V := V) dealer v₀ t hR
  obtain ⟨F, adv, v, hF, hunf, _, hlb⟩ := dolevReischuk_authBroadcast_message_lb _ hsol ht
  exact ⟨F, adv, v, hF, hunf, hlb, dolevStrong_correctMessagesSent_le dealer v₀ t F adv v R⟩

end Cslib.Distributed.Byzantine
