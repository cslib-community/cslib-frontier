/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BMGoodViews

/-!
# Single-Phase Stopping-Time Adaptive Query Loop

This module defines the generic stop-on-predicate adaptive query loop `eveStopPhaseLoop` and its
reachability predicate `eveStopPhaseValid` for the multi-round random-oracle attack roadmap tracked
at https://github.com/cslib-community/cslib-frontier/issues/13735:

* **Stopping-Time Lower Bounds** (`eveStopPhaseLoop_stopping_and_le_of_ext`,
  `eveStopPhaseLoop_stopping_and_le`, `eveStopPhaseLoop_stopping_le`): if every extension of `E0`
  satisfying `stop E` has conditional probability of `Bad` at least `lam`, then
  `lam * Pr[stopped] ≤ Pr[Bad ∧ stopped]`.
* **Validity, Extension, and Halting** (`eveStopPhaseValid_extends`, `eveStopPhaseLoop_extends`,
  `eveStopPhaseLoop_eq_iff`, `eveStopPhaseLoop_halted`, `eveStopPhaseLoop_fst_eq_evePhaseLoop`):
  exact equivalence between deterministic `eveStopPhaseLoop` outputs and `(eveStopPhaseValid,
  roAgreesCache H E)`.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

namespace ROMKeyAgreement

open Cslib.Probability Finset
open scoped BigOperators ENNReal

variable {Query Digest Msg Key : Type}

/-! ### Stopping-Time Adaptive Phase Loop -/

/-- Run `pick` for at most `fuel` steps, stopping early if `stop E` holds. -/
@[expose] def eveStopPhaseLoop [DecidableEq Query]
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (H : Query → Digest) :
    ℕ → ROCache Query Digest → ROCache Query Digest × Bool
  | 0, E => (E, stop E)
  | fuel + 1, E =>
      if stop E then (E, true)
      else match pick E with
        | none => (E, false)
        | some q =>
            if E q = none then
              eveStopPhaseLoop stop pick H fuel (Function.update E q (some (H q)))
            else (E, false)

/-- Split a ternary conjunctive indicator `p ∧ q ∧ r` into nested `if`s. -/
private theorem ite_and3_eq_nested (p q r : Prop) [Decidable (p ∧ q ∧ r)]
    [Decidable (p ∧ q)] [Decidable r] (a : ℝ) :
    (if p ∧ q ∧ r then a else 0) = if p ∧ q then (if r then a else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

/-- Split a conjunctive prefix-fiber sum on `E0` by the answer `H q = d`. -/
theorem fullPrefix_fiber_split_query_and (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Fintype Msg]
    [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (E0 : ROCache Query Digest) (q : Query) (hq : E0 q = none)
    (Q : ROCache Query Digest → (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (w : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → ℝ) :
    open scoped Classical in
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
        Q (Function.update E0 q (some (H q))) x then w x else 0) =
    ∑ d : Digest, ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H (Function.update E0 q (some d)) ∧
        truncateTranscript hk T = T_k ∧ Q (Function.update E0 q (some d)) x
        then w x else 0 := by
  classical
  have h1 := fullPrefix_fiber_split_query P k hk T_k E0 q hq
    (fun E x => if Q E x then w x else 0)
  have hL : (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, _) := x
      open Classical in
      if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
        Q (Function.update E0 q (some (H q))) x then w x else 0) =
      ∑ x, if roAgreesCache x.1 E0 ∧ truncateTranscript hk x.2.1 = T_k then
        if Q (Function.update E0 q (some (x.1 q))) x then w x else 0 else 0 :=
    Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => by
      dsimp only
      exact ite_and3_eq_nested _ _ _ _
  rw [hL, h1]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
  dsimp only
  exact (ite_and3_eq_nested _ _ _ _).symm

private lemma eveStopPhaseLoop_snd_of_stop [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) :
    ∀ fuel E0, stop E0 = true → (eveStopPhaseLoop stop pick H fuel E0).2 = true
  | 0, E0, hs => by simp [eveStopPhaseLoop, hs]
  | _ + 1, E0, hs => by simp [eveStopPhaseLoop, hs]

private lemma eveStopPhaseLoop_stop_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (lam : ℝ) (fuel : ℕ) (E0 : ROCache Query Digest)
    (hstop : ∀ E, (∀ q d, E0 q = some d → E q = some d) → stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H, T, _, _) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
            (fullPrefixLaw P P.rounds le_rfl x).toReal else 0)
    (hs : stop E0 = true) :
    open scoped Classical in
    lam * (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (eveStopPhaseLoop stop pick H fuel E0).2 = true then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (Bad x ∧ (eveStopPhaseLoop stop pick H fuel E0).2 = true) then
          (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  refine (le_of_eq (congrArg (lam * ·) ?_)).trans
    ((hstop E0 (fun _ _ h => h) hs).trans_eq ?_)
  · unfold realPrefixCacheProb
    refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    simp only [eveStopPhaseLoop_snd_of_stop stop pick H fuel E0 hs, and_true]
  · refine Finset.sum_congr rfl fun ⟨H, T, vA, vB⟩ _ => ?_
    dsimp only
    simp only [eveStopPhaseLoop_snd_of_stop stop pick H fuel E0 hs, and_true]

/-- Extension-restricted single-phase stopping-time lemma: if every extension `E` of `E0`
satisfying `stop E` has conditional probability of `Bad` at least `lam`, then
`lam * Pr[stopped] ≤ Pr[Bad ∧ stopped]`. -/
theorem eveStopPhaseLoop_stopping_and_le_of_ext (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (fuel : ℕ) (E0 : ROCache Query Digest)
    (hstop : ∀ E, (∀ q d, E0 q = some d → E q = some d) → stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H, T, _, _) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
            (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    lam * (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (eveStopPhaseLoop stop pick H fuel E0).2 = true then (μ x).toReal else 0) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (Bad x ∧ (eveStopPhaseLoop stop pick H fuel E0).2 = true) then
          (μ x).toReal else 0 := by
  classical
  intro μ
  induction fuel generalizing E0 with
  | zero =>
    by_cases hs : stop E0 = true
    · exact eveStopPhaseLoop_stop_le P k hk T_k Bad stop pick lam 0 E0 hstop hs
    · simp [eveStopPhaseLoop, hs]
  | succ fuel ih =>
    by_cases hs : stop E0 = true
    · exact eveStopPhaseLoop_stop_le P k hk T_k Bad stop pick lam (fuel + 1) E0 hstop hs
    · simp only [eveStopPhaseLoop, Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
      cases pick E0 with
      | none => simp
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]
          have hL1 := fullPrefix_fiber_split_query_and P k hk T_k E0 q hq
            (fun E x => (eveStopPhaseLoop stop pick x.1 fuel E).2 = true) (fun x => (μ x).toReal)
          have hR1 := fullPrefix_fiber_split_query_and P k hk T_k E0 q hq
            (fun E x => Bad x ∧ (eveStopPhaseLoop stop pick x.1 fuel E).2 = true)
            (fun x => (μ x).toReal)
          rw [(Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
                dsimp only
                split_ifs <;> rfl).trans hL1,
            (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
                dsimp only
                split_ifs <;> rfl).trans hR1,
            Finset.mul_sum]
          refine Finset.sum_le_sum fun d _ => ?_
          have hstop1 : ∀ E, (∀ y d', Function.update E0 q (some d) y = some d' → E y = some d') →
              stop E = true → lam * realPrefixCacheProb P k hk E T_k ≤
                ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
                    PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
                  let (H, T, _, _) := x
                  open Classical in
                  if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
                    (μ x).toReal else 0 := fun E hE hsE => hstop E (fun y d' hy => by
            have hne : y ≠ q := fun heq => by rw [heq, hq] at hy; cases hy
            exact hE y d' (by simp [Function.update_of_ne hne, hy])) hsE
          exact (le_of_eq (congrArg (lam * ·) (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
              dsimp only
              split_ifs <;> rfl))).trans
            ((ih (Function.update E0 q (some d)) hstop1).trans
              (le_of_eq (Finset.sum_congr rfl fun ⟨_, _, _, _⟩ _ => by
                dsimp only
                split_ifs <;> rfl)))
        · simp [hq]

/-- Strengthened single-phase stopping-time lemma without the extension hypothesis. -/
theorem eveStopPhaseLoop_stopping_and_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (hstop : ∀ E, stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H, T, _, _) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
            (fullPrefixLaw P P.rounds le_rfl x).toReal else 0)
    (fuel : ℕ) (E0 : ROCache Query Digest) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    lam * (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (eveStopPhaseLoop stop pick H fuel E0).2 = true then (μ x).toReal else 0) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (Bad x ∧ (eveStopPhaseLoop stop pick H fuel E0).2 = true) then
          (μ x).toReal else 0 :=
  eveStopPhaseLoop_stopping_and_le_of_ext P k hk T_k Bad stop pick lam fuel E0 fun E _ => hstop E

/-- Single-phase stopping-time lemma: if every stopping cache `E` has conditional probability of
`Bad` at least `lam`, then `lam * Pr[stopped] ≤ Pr[Bad]`. -/
theorem eveStopPhaseLoop_stopping_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (k : ℕ) (hk : k ≤ P.rounds) (T_k : Fin k → Msg)
    (Bad : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → Prop)
    (stop : ROCache Query Digest → Bool)
    (pick : ROCache Query Digest → Option Query) (lam : ℝ)
    (hstop : ∀ E, stop E = true →
      lam * realPrefixCacheProb P k hk E T_k ≤
        ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
            PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
          let (H, T, _, _) := x
          open Classical in
          if roAgreesCache H E ∧ truncateTranscript hk T = T_k ∧ Bad x then
            (fullPrefixLaw P P.rounds le_rfl x).toReal else 0)
    (fuel : ℕ) (E0 : ROCache Query Digest) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    lam * (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧
          (eveStopPhaseLoop stop pick H fuel E0).2 = true then (μ x).toReal else 0) ≤
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, _, _) := x
        open Classical in
        if roAgreesCache H E0 ∧ truncateTranscript hk T = T_k ∧ Bad x then
          (μ x).toReal else 0 := by
  classical
  refine (eveStopPhaseLoop_stopping_and_le P k hk T_k Bad stop pick lam hstop fuel E0).trans ?_
  exact Finset.sum_le_sum fun ⟨_, _, _, _⟩ _ => by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.1, h1.2.2.1⟩ h2
    · exact ENNReal.toReal_nonneg
    · exact le_rfl

/-! ### Reachability, Extension, and Halting Properties -/

/-- Reachability predicate for `eveStopPhaseLoop` independent of the oracle `H`. -/
@[expose] def eveStopPhaseValid [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query) :
    ℕ → ROCache Query Digest → ROCache Query Digest → Bool → Prop
  | 0, E0, E, ab => E = E0 ∧ ab = stop E0
  | fuel + 1, E0, E, ab =>
      if stop E0 then E = E0 ∧ ab = true
      else match pick E0 with
        | none => E = E0 ∧ ab = false
        | some q =>
            if E0 q = none then
              ∃ d : Digest, E q = some d ∧
                eveStopPhaseValid stop pick fuel (Function.update E0 q (some d)) E ab
            else E = E0 ∧ ab = false

/-- Cache entries only grow along `eveStopPhaseValid`. -/
theorem eveStopPhaseValid_extends [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (fuel : ℕ) (E0 E : ROCache Query Digest) (ab : Bool)
    (h : eveStopPhaseValid stop pick fuel E0 E ab) :
    ∀ x d, E0 x = some d → E x = some d := by
  induction fuel generalizing E0 with
  | zero => intro x d hx; rw [h.1]; exact hx
  | succ fuel ih =>
    intro x d hx
    simp only [eveStopPhaseValid] at h
    split_ifs at h with hs
    · rw [h.1]; exact hx
    · cases hp : pick E0 with
      | none => simp only [hp] at h; rw [h.1]; exact hx
      | some q =>
        simp only [hp] at h
        split_ifs at h with hq
        · rcases h with ⟨d0, _, hrec⟩
          refine ih (Function.update E0 q (some d0)) hrec x d ?_
          have hne : x ≠ q := fun heq => by rw [heq, hq] at hx; cases hx
          simp [Function.update_of_ne hne, hx]
        · rw [h.1]; exact hx

/-- Cache entries only grow during `eveStopPhaseLoop`. -/
theorem eveStopPhaseLoop_extends [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest) :
    ∀ x d, E0 x = some d → (eveStopPhaseLoop stop pick H fuel E0).1 x = some d := by
  induction fuel generalizing E0 with
  | zero => intro x d hx; exact hx
  | succ fuel ih =>
    intro x d hx
    simp only [eveStopPhaseLoop]
    split_ifs with hs
    · exact hx
    · cases hp : pick E0 with
      | none => exact hx
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]
          refine ih (Function.update E0 q (some (H q))) x d ?_
          have hne : x ≠ q := fun h => by rw [h, hq] at hx; cases hx
          simp [Function.update_of_ne hne, hx]
        · simp only [hq, ↓reduceIte]; exact hx

/-- Exact characterization of `eveStopPhaseLoop`: output `(E, ab)` equals `eveStopPhaseLoop` iff
`(E, ab)` is valid and `H` agrees with `E`. -/
theorem eveStopPhaseLoop_eq_iff [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 E : ROCache Query Digest) (ab : Bool)
    (hE0 : roAgreesCache H E0) :
    eveStopPhaseLoop stop pick H fuel E0 = (E, ab) ↔
      eveStopPhaseValid stop pick fuel E0 E ab ∧ roAgreesCache H E := by
  induction fuel generalizing E0 with
  | zero =>
    simp only [eveStopPhaseLoop, eveStopPhaseValid, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, h1 ▸ hE0⟩,
      fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
  | succ fuel ih =>
    simp only [eveStopPhaseLoop, eveStopPhaseValid]
    by_cases hs : stop E0 = true
    · simp only [hs, ↓reduceIte, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, h1 ▸ hE0⟩,
        fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]
      cases hp : pick E0 with
      | none =>
        simp only [Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, h1 ▸ hE0⟩,
          fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]
          have hupd := roAgreesCache_update H E0 q hE0
          constructor
          · intro heq
            obtain ⟨hv, hAg⟩ := (ih _ hupd).mp heq
            have hEq : E q = some (H q) := by
              have h1 := eveStopPhaseLoop_extends stop pick H fuel
                (Function.update E0 q (some (H q))) q (H q) (by simp)
              rw [heq] at h1
              exact h1
            exact ⟨⟨H q, hEq, hv⟩, hAg⟩
          · rintro ⟨⟨d, hEq, hv⟩, hAg⟩
            have hd : H q = d := hAg q d hEq
            rw [hd]
            exact (ih _ (hd ▸ hupd)).mpr ⟨hv, hAg⟩
        · simp only [hq, ↓reduceIte, Prod.mk.injEq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.symm, h2.symm⟩, h1 ▸ hE0⟩,
            fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1.symm, h2.symm⟩⟩

/-- When `eveStopPhaseLoop` terminates with `ab = false` and sufficient fuel, `stop E = false` and
no uncached query is picked. -/
theorem eveStopPhaseLoop_halted [Fintype Query] [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest)
    (hfuel : Fintype.card Query - (roCacheDom E0).card ≤ fuel)
    (hnotAb : (eveStopPhaseLoop stop pick H fuel E0).2 = false) :
    let E := (eveStopPhaseLoop stop pick H fuel E0).1
    stop E = false ∧ ∀ q, pick E = some q → E q ≠ none := by
  induction fuel generalizing E0 with
  | zero =>
    simp only [eveStopPhaseLoop] at hnotAb ⊢
    refine ⟨hnotAb, fun q _ hq => ?_⟩
    have hcard : (roCacheDom E0).card < Fintype.card Query :=
      Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub => by
        have hmem := hsub (Finset.mem_univ q)
        simp [roCacheDom, hq] at hmem⟩
    omega
  | succ fuel ih =>
    simp only [eveStopPhaseLoop] at hnotAb ⊢
    by_cases hs : stop E0 = true
    · simp [hs] at hnotAb
    · have hsf : stop E0 = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hnotAb ⊢
      cases hp : pick E0 with
      | none => simp [hsf, hp]
      | some q =>
        simp only [hp] at hnotAb ⊢
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte] at hnotAb ⊢
          have hcard : (roCacheDom (Function.update E0 q (some (H q)))).card =
              (roCacheDom E0).card + 1 := by
            rw [roCacheDom_update_some, Finset.card_insert_of_notMem (by simp [roCacheDom, hq])]
          exact ih (Function.update E0 q (some (H q))) (by omega) hnotAb
        · simp [hsf, hp, hq]

/-- First projection of `eveStopPhaseLoop` equals `evePhaseLoop` with guarded picker. -/
theorem eveStopPhaseLoop_fst_eq_evePhaseLoop [DecidableEq Query]
    (stop : ROCache Query Digest → Bool) (pick : ROCache Query Digest → Option Query)
    (H : Query → Digest) (fuel : ℕ) (E0 : ROCache Query Digest) :
    (eveStopPhaseLoop stop pick H fuel E0).1 =
      evePhaseLoop (fun E => if stop E then none else pick E) H fuel E0 := by
  induction fuel generalizing E0 with
  | zero => rfl
  | succ fuel ih =>
    simp only [eveStopPhaseLoop, evePhaseLoop]
    by_cases hs : stop E0 = true
    · simp [hs]
    · have hsf : stop E0 = false := Bool.eq_false_iff.mpr hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      cases pick E0 with
      | none => rfl
      | some q =>
        by_cases hq : E0 q = none
        · simp only [hq, ↓reduceIte]
          exact ih _
        · simp [hq]

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
