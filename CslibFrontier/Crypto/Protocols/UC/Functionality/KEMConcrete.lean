/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.KEM
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security and Separations for Ideal UC KEM (`fkem`)

This module gives **original library characterizations** (no cited theorem) over
`Game.SuccWithin` and `Game.IndistinguishableWithin` for `fkem` and `fkemUniform`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/KEM.lean`), instantiated in the
**statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, `#6043`):

* **Agreement across all `C : Finset (Fin 2)` (`fkemAgree`, `kemAgreeGame`):** Passively
  monitors `fkem sampleKey` (keeping every reply identical when `broken = false`) and flags `bad`
  if sender `1`'s honest encapsulation or receiver `0`'s recorded decapsulation ever mismatches the
  recorded `(c, k)` table entry. `kemAgreeGame_eq_pure_false` reduces failure to `PMF.pure false`
  for every `sampleKey`, `A`, `C`, `Z`, `κ`, `z`, giving `0`-error `fkemAgree_succWithin` over
  arbitrary `{Resource : Type*}` and `Within`, while `kemAgreeAttack` makes `9` queries and wins
  with probability `1` against the unauthenticated variant `fkemAgree sampleKey true`.
* **Secrecy and guessing bounds at `C = ∅` (`kemHiddenFunctionality`):** Masks session keys from
  party outputs (`KEMOutput.mask`) while preserving public keys, ciphertext handles, and
  decapsulation presence. At `C = ∅`, `kemChallengeGame_eq` equates real vs. fresh challenge keys
  in `kemChallengeGame` (giving `0`-error `fkem_challenge_indistinguishableWithin` over arbitrary
  `{Resource : Type*}`, `Within`, `A`, `z`, even when the distinguisher queries `fkem` adaptively
  both before and after choosing the target ciphertext handle `c`), and
  `succProbability_kemGuessGame_le` / `fkem_guess_succWithin` / `fkemUniform_guess_succWithin`
  bound key guessing by any per-atom sampler bound `ε κ` (specifically `((2 : ℝ≥0) ^ keyLen κ)⁻¹`
  for `fkemUniform keyLen`).
* **Leakage and tightness separations (`kemLeakyBackdoor`):** When `.readPending1` reveals the most
  recently recorded table key (`kemLeakyBackdoor`), `kemLeakyGuessAttack` (`5` queries) recovers
  the session key with probability `1` (`succProbability_kemLeakyGuessAttack_eq_one`), and
  `kemLeakyChallengeAttack` (`4` + `1` queries) distinguishes real from fresh keys with advantage
  `1 - Pr[kReal = kFresh]` (`≥ 1 - ε κ`). Against honest `fkem`, `kemConstGuessAttack k₀` (`4`
  queries) achieves exact baseline probability `((sampleKey κ).eval k₀).toNNReal`, matching
  `fkemUniform_guess_succWithin` tightly.

## Main definitions

* `Cslib.Crypto.Protocols.UC.KEMAgreeState`,
  `Cslib.Crypto.Protocols.UC.KEMAgreeState.input`,
  `Cslib.Crypto.Protocols.UC.KEMAgreeState.backdoor`,
  `Cslib.Crypto.Protocols.UC.fkemAgree`,
  `Cslib.Crypto.Protocols.UC.kemAgreeGame`: monitored agreement wrapper and game.
* `Cslib.Crypto.Protocols.UC.KEMHiddenOutput`,
  `Cslib.Crypto.Protocols.UC.KEMOutput.mask`,
  `Cslib.Crypto.Protocols.UC.kemHiddenFunctionality`,
  `Cslib.Crypto.Protocols.UC.KEMChallengeEnv`,
  `Cslib.Crypto.Protocols.UC.kemChallengeGame`,
  `Cslib.Crypto.Protocols.UC.kemGuessGame`: masked-output KEM functionality, two-phase challenge
  environment, real-vs-fresh challenge game, and key-guessing game.
* `Cslib.Crypto.Protocols.UC.kemLeakyBackdoor`,
  `Cslib.Crypto.Protocols.UC.kemAgreeAttack`,
  `Cslib.Crypto.Protocols.UC.kemLeakyGuessAttack`,
  `Cslib.Crypto.Protocols.UC.kemLeakyChallengeAttack`,
  `Cslib.Crypto.Protocols.UC.kemConstGuessAttack`: leaky backdoor and sharp minimal-query
  separation attacks.

## Main results

* `Cslib.Crypto.Protocols.UC.kemAgreeGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fkemAgree_succWithin`: unconditional `0`-error agreement across all
  corruption sets `C : Finset (Fin 2)`.
* `Cslib.Crypto.Protocols.UC.kemAgreeAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_kemAgreeAttack_eq_one`: `9`-query probability-`1`
  agreement failure when `deliverDecap` bypasses `table`.
* `Cslib.Crypto.Protocols.UC.kemChallengeGame_eq`,
  `Cslib.Crypto.Protocols.UC.fkem_challenge_indistinguishableWithin`: unconditional `0`-error
  adaptive-handle key indistinguishability at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.succProbability_kemGuessGame_le`,
  `Cslib.Crypto.Protocols.UC.fkem_guess_succWithin`,
  `Cslib.Crypto.Protocols.UC.fkemUniform_guess_succWithin`: concrete key-guessing bounds at
  `C = ∅`.
* `Cslib.Crypto.Protocols.UC.kemLeakyGuessAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_kemLeakyGuessAttack_eq_one`,
  `Cslib.Crypto.Protocols.UC.kemLeakyChallengeAttack_choose_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.kemLeakyChallengeAttack_distinguish_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_kemLeakyChallengeAttack_eq`,
  `Cslib.Crypto.Protocols.UC.advantage_kemLeakyChallengeAttack_ge`,
  `Cslib.Crypto.Protocols.UC.kemConstGuessAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_kemConstGuessAttack_eq`: sharp leakage and tight
  baseline separations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2: KEM
  indistinguishability background; the concrete UC port characterizations in this file are
  original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Agreement monitoring across all corruption sets (`fkemAgree`, `kemAgreeGame`) -/

/-- Instrumented state of `fkemAgree`: embeds `KEMState` together with the honest-encapsulated
`(c, k)` log `encapped`, pending honest-read/decap flags, and agreement-violation flag `bad`. -/
structure KEMAgreeState : Type where
  /-- Underlying `fkem` state. -/
  kem : KEMState
  /-- Honest matching `(c, k)` pairs recorded in `table`. -/
  encapped : List (List Bool × List Bool) := []
  /-- Whether unread `ready1` came from an honest matching `deliverEncap`. -/
  honestReady1 : Bool := false
  /-- Recorded handle expected on receiver `0`'s next `poll` when honest-delivered. -/
  decapTarget : Option (List Bool) := none
  /-- Raised iff a delivered honest encap or recorded decap disagrees with `encapped`. -/
  bad : Bool := false
  deriving DecidableEq, Repr

/-- Pure party-port transition of `fkemAgree`: runs `KEMState.onInput` unchanged and checks
agreement against `encapped` on `poll`. -/
@[expose] def KEMAgreeState.input (i : Fin 2) (x : KEMInput) (s : KEMAgreeState) :
    Option KEMOutput × KEMAgreeState :=
  let (out, kem') := s.kem.onInput i x
  let honestReady1' := if i = 1 && x == .poll then false else s.honestReady1
  let decapTarget' := if i = 0 && x == .poll then none else s.decapTarget
  let bad1 :=
    if i = 1 && x == .poll && s.honestReady1 then
      match out with
      | some (.encapped c k) => decide (s.encapped.lookup c ≠ some k)
      | _ => true
    else false
  let bad0 :=
    if i = 0 && x == .poll then
      match s.decapTarget, out with
      | some c, some (.key (some k)) => decide (s.encapped.lookup c ≠ some k)
      | some _, _ => true
      | none, _ => false
    else false
  (out,
    { kem := kem'
      encapped := s.encapped
      honestReady1 := honestReady1'
      decapTarget := decapTarget'
      bad := s.bad || bad0 || bad1 })

/-- Backdoor transition of `fkemAgree sampleKey broken`: when `broken = false`, runs `fkem`'s
backdoor identically while maintaining `encapped`, `honestReady1`, and `decapTarget`; when
`broken = true`, `deliverDecap k?` ignores `decapTable` and uses fallback `k?`. -/
@[expose] def KEMAgreeState.backdoor (sampleKey : ℕ → ProbComp (List Bool)) (broken : Bool)
    (q : KEMBackQ) (s : KEMAgreeState) : ProbComp (KEMBackR × KEMAgreeState) :=
  match q with
  | .deliverEncap c kAdv => do
    let (r, kem') ← s.kem.onBackdoor sampleKey (.deliverEncap c kAdv)
    let isHonestFresh := match s.kem.pending1 with
      | some pk' =>
        !s.kem.receiverCorrupt && s.kem.pk == some pk' && (s.kem.table.lookup c).isNone
      | none => false
    let encapped' := if isHonestFresh then kem'.table else s.encapped
    let honestReady1' :=
      match s.kem.pending1 with
      | some _ => isHonestFresh
      | none => s.honestReady1
    pure (r, { s with kem := kem', encapped := encapped', honestReady1 := honestReady1' })
  | .deliverDecap k? =>
    match s.kem.pending0 with
    | some (.decap c) =>
      let recorded := !s.kem.receiverCorrupt && (s.encapped.lookup c).isSome
      let r0' := if !broken && recorded then KEMReady0.decapTable c else KEMReady0.key k?
      let kem' := { s.kem with pending0 := none, ready0 := some r0' }
      pure (.ack, { s with kem := kem', decapTarget := if recorded then some c else none })
    | _ => pure (.ack, s)
  | q => do
    let (r, kem') ← s.kem.onBackdoor sampleKey q
    pure (r, { s with kem := kem' })

/-- Passively monitored variant of `fkem sampleKey` tracking encapsulation/decapsulation
agreement (`broken = false`) or unauthenticated `deliverDecap` (`broken = true`). -/
@[expose] def fkemAgree (sampleKey : ℕ → ProbComp (List Bool)) (broken : Bool) :
    IdealFunctionality 2 KEMInput KEMOutput KEMBackQ KEMBackR where
  State := KEMAgreeState
  init κ C := pure { kem := { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) } }
  onInput i x s := pure (s.input i x)
  onBackdoor q s := s.backdoor sampleKey broken q

/-- Agreement experiment for `fkemAgree`: runs `Z` against `execMachine (fkemAgree ...)` and
returns the final `bad` flag. -/
@[expose] noncomputable def kemAgreeGame (sampleKey : ℕ → ProbComp (List Bool)) (broken : Bool)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 KEMInput KEMOutput AdvQ AdvR) (κ : ℕ) : Game :=
  let M := execMachine (fkemAgree sampleKey broken).toProtocol A κ C
  (M.init.eval).bind fun st₀ => (Machine.closeEval (M.runFrom (Z κ z) st₀)).map fun (_, (_, st)) =>
    st.bad

private structure KEMAgreeInv (s : KEMAgreeState) : Prop where
  bad_false : s.bad = false
  encapped_eq : s.encapped = s.kem.table
  pending0_ready0 : s.kem.pending0.isSome → s.kem.ready0.isNone
  pending1_ready1 : s.kem.pending1.isSome → s.kem.ready1.isNone
  honest1_spec : s.honestReady1 = true →
    ∃ c k, s.kem.ready1 = some (c, k) ∧ s.kem.table.lookup c = some k
  decap_spec : ∀ c, s.decapTarget = some c →
    s.kem.ready0 = some (.decapTable c) ∧ (s.kem.table.lookup c).isSome = true
  ready0_decap : ∀ c, s.kem.ready0 = some (.decapTable c) →
    (s.kem.table.lookup c).isSome = true

private theorem KEMAgreeInv.input_poll0 {s : KEMAgreeState} (h : KEMAgreeInv s) :
    KEMAgreeInv (s.input 0 .poll).2 := by
  obtain ⟨hbad, henc, hp0, hp1, hh1, hdt, hrd⟩ := h
  have no_dt : (∀ c, s.kem.ready0 ≠ some (.decapTable c)) → s.decapTarget = none := fun hne => by
    cases hdt' : s.decapTarget with
    | none => rfl
    | some c => exact absurd (hdt c hdt').1 (hne c)
  cases hr0 : s.kem.ready0 with
  | none =>
    have hdt0 := no_dt (fun _ hc => by rw [hr0] at hc; cases hc)
    have hstep : (s.input 0 .poll).2 = { s with decapTarget := none } := by
      simp [KEMAgreeState.input, KEMState.onInput, hr0, hdt0,
        show ((0 : Fin 2) = 1) ↔ False by decide]
    rw [hstep]; exact ⟨hbad, henc, hp0, hp1, hh1, (fun _ hc => nomatch hc), hrd⟩
  | some r0 =>
    cases r0 with
    | decapTable c =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hrd c hr0)
      have hstep : (s.input 0 .poll).2 = { s with
          kem := { s.kem with ready0 := none }, decapTarget := none, bad := s.bad } := by
        cases hdt' : s.decapTarget with
        | none =>
          simp [KEMAgreeState.input, KEMState.onInput, hr0, KEMReady0.resolve, hdt',
            show ((0 : Fin 2) = 1) ↔ False by decide]
        | some c' =>
          have hceq : c' = c := by
            have h1 := (hdt c' hdt').1; rw [hr0] at h1; cases h1; rfl
          subst hceq
          simp [KEMAgreeState.input, KEMState.onInput, hr0, KEMReady0.resolve, hdt', henc, hk,
            show ((0 : Fin 2) = 1) ↔ False by decide]
      rw [hstep]
      exact ⟨hbad, henc, (fun _ => rfl), hp1, hh1,
        (fun _ hc => nomatch hc), (fun _ hr => nomatch hr)⟩
    | publicKey _ | key _ =>
      have hdt0 := no_dt (fun _ hc => by rw [hr0] at hc; cases hc)
      have hstep : (s.input 0 .poll).2 =
          { s with kem := { s.kem with ready0 := none }, decapTarget := none } := by
        simp [KEMAgreeState.input, KEMState.onInput, hr0, hdt0,
          show ((0 : Fin 2) = 1) ↔ False by decide]
      rw [hstep]
      exact ⟨hbad, henc, (fun _ => rfl), hp1, hh1,
        (fun _ hc => nomatch hc), (fun _ hr => nomatch hr)⟩

private theorem KEMAgreeInv.input (i : Fin 2) (x : KEMInput) {s : KEMAgreeState}
    (h : KEMAgreeInv s) : KEMAgreeInv (s.input i x).2 := by
  by_cases hxp : x = .poll
  · subst hxp
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact h.input_poll0
    · obtain ⟨hbad, henc, hp0, hp1, hh1, hdt, hrd⟩ := h
      cases hr1e : s.kem.ready1 with
      | none =>
        have hh : s.honestReady1 = false := Bool.eq_false_iff.mpr fun hc => by
          obtain ⟨_, _, hc1, _⟩ := hh1 hc; rw [hr1e] at hc1; cases hc1
        have hstep : (s.input 1 .poll).2 = { s with honestReady1 := false } := by
          simp [KEMAgreeState.input, KEMState.onInput, hr1e, hh,
            show ((1 : Fin 2) = 0) ↔ False by decide]
        rw [hstep]
        exact ⟨hbad, henc, hp0, hp1, (fun hc => nomatch hc), hdt, hrd⟩
      | some p =>
        rcases p with ⟨c, k⟩
        have hstep : (s.input 1 .poll).2 =
            { s with kem := { s.kem with ready1 := none }, honestReady1 := false } := by
          by_cases h1 : s.honestReady1
          · obtain ⟨c', k', h1', h2'⟩ := hh1 h1; rw [hr1e] at h1'; cases h1'
            simp [KEMAgreeState.input, KEMState.onInput, hr1e, h1, henc, h2',
              show ((1 : Fin 2) = 0) ↔ False by decide]
          · simp [KEMAgreeState.input, KEMState.onInput, hr1e, h1,
              show ((1 : Fin 2) = 0) ↔ False by decide]
        rw [hstep]
        exact ⟨hbad, henc, hp0, (fun _ => rfl), (fun hc => nomatch hc), hdt, hrd⟩
  · have hstep : (s.input i x).2 = { s with kem := (s.kem.onInput i x).2 } := by
      simp [KEMAgreeState.input, beq_eq_false_iff_ne.mpr hxp]
    rw [hstep]
    cases x with
    | poll => exact absurd rfl hxp
    | keyGen | decap _ =>
      dsimp only [KEMState.onInput]
      split_ifs with hi hc
      · exact ⟨h.bad_false, h.encapped_eq, fun _ => (Bool.and_eq_true _ _ |>.mp hc).2,
          h.pending1_ready1, h.honest1_spec, h.decap_spec, h.ready0_decap⟩
      · exact h
      · exact h
    | encap _ =>
      dsimp only [KEMState.onInput]
      split_ifs with hi hc
      · exact h
      · refine ⟨h.bad_false, h.encapped_eq, h.pending0_ready0,
          fun _ => (Bool.and_eq_true _ _ |>.mp hc).2, fun hh => ?_, h.decap_spec, h.ready0_decap⟩
        obtain ⟨_, _, hr1, _⟩ := h.honest1_spec hh
        rw [Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp hc).2] at hr1
        cases hr1
      · exact h

private theorem KEMAgreeInv.backdoor_deliverEncap {sampleKey : ℕ → ProbComp (List Bool)}
    {c kAdv : List Bool} {s : KEMAgreeState} {res : KEMBackR × KEMAgreeState}
    (h : KEMAgreeInv s)
    (hr : res ∈ (s.backdoor sampleKey false (.deliverEncap c kAdv)).eval.support) :
    KEMAgreeInv res.2 := by
  obtain ⟨hbad, henc, hp0, hp1, hh1, hdt, hrd⟩ := h
  cases hpend : s.kem.pending1 with
  | none =>
    supp_cases hr [KEMAgreeState.backdoor, KEMState.onBackdoor, hpend]
    exact ⟨hbad, henc, hp0, hp1, hh1, hdt, hrd⟩
  | some pk' =>
    dsimp only [KEMAgreeState.backdoor, KEMState.onBackdoor] at hr
    rw [hpend] at hr; dsimp only at hr
    by_cases hH : !s.kem.receiverCorrupt && s.kem.pk == some pk'
    · by_cases hsome : (s.kem.table.lookup c).isSome
      · have hnone : (s.kem.table.lookup c).isNone = false := by
          cases htl : s.kem.table.lookup c <;> simp_all
        simp only [hH, hsome, hnone, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hr
        supp_cases hr
        exact ⟨hbad, henc, hp0, hp1, (fun hc => nomatch hc), hdt, hrd⟩
      · have hnone : (s.kem.table.lookup c).isNone = true := by
          cases htl : s.kem.table.lookup c <;> simp_all
        simp only [hH, hsome, hnone, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hr
        supp_cases hr with ⟨_, ⟨k, _, rfl⟩, rfl⟩
        refine ⟨hbad, rfl, hp0, (fun hn => by simp at hn), ?_, ?_, ?_⟩
        · intro _
          refine ⟨c, k, rfl, ?_⟩
          simp
        · intro c' hc'
          obtain ⟨hr0, hsome'⟩ := hdt c' hc'
          refine ⟨hr0, ?_⟩
          dsimp only
          rw [List.lookup_cons]
          cases c' == c <;> simp [hsome']
        · intro c' hr0
          dsimp only
          rw [List.lookup_cons]
          cases c' == c <;> simp [hrd c' hr0]
    · simp only [hH, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
      supp_cases hr
      exact ⟨hbad, henc, hp0, (fun hn => by simp at hn), (fun hc => nomatch hc), hdt, hrd⟩

private theorem KEMAgreeInv.backdoor {sampleKey : ℕ → ProbComp (List Bool)} (q : KEMBackQ)
    {s : KEMAgreeState} {res : KEMBackR × KEMAgreeState} (h : KEMAgreeInv s)
    (hr : res ∈ (s.backdoor sampleKey false q).eval.support) : KEMAgreeInv res.2 := by
  cases q with
  | deliverEncap c kAdv => exact h.backdoor_deliverEncap hr
  | readPending0 =>
    rcases hpend : s.kem.pending0 with _ | (_ | c)
    · supp_cases hr [KEMAgreeState.backdoor, KEMState.onBackdoor, hpend]
      exact h
    · supp_cases hr [KEMAgreeState.backdoor, KEMState.onBackdoor, hpend]
      exact h
    · supp_cases hr [KEMAgreeState.backdoor, KEMState.onBackdoor, hpend,
        apply_ite ProbComp.eval] <;> exact h
  | readPending1 =>
    supp_cases hr [KEMAgreeState.backdoor, KEMState.onBackdoor]
    exact h
  | deliverKeyGen pk =>
    dsimp only [KEMAgreeState.backdoor, KEMState.onBackdoor] at hr
    split_ifs at hr with hcond
    · supp_cases hr
      have hp0none : s.kem.ready0 = none :=
        Option.isNone_iff_eq_none.mp (h.pending0_ready0 (by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rw [hcond.2]
          rfl))
      have hdt0 : s.decapTarget = none := by
        cases hdt : s.decapTarget with
        | none => rfl
        | some c =>
          have := (h.decap_spec c hdt).1
          rw [hp0none] at this
          cases this
      exact ⟨h.bad_false, h.encapped_eq, (fun hn => by simp at hn), h.pending1_ready1,
        h.honest1_spec, (fun _ hc => by rw [hdt0] at hc; cases hc), (fun _ hr0 => nomatch hr0)⟩
    · supp_cases hr
      exact h
  | deliverDecap k? =>
    rcases hpend : s.kem.pending0 with _ | (_ | c)
    · supp_cases hr [KEMAgreeState.backdoor, hpend]
      exact h
    · supp_cases hr [KEMAgreeState.backdoor, hpend]
      exact h
    · supp_cases hr [KEMAgreeState.backdoor, hpend]
      by_cases hrec : !s.kem.receiverCorrupt && (s.encapped.lookup c).isSome
      · refine ⟨h.bad_false, h.encapped_eq, (fun hn => by simp at hn), h.pending1_ready1,
          h.honest1_spec, ?_, ?_⟩
        · intro c' hc'
          simp only [hrec, ↓reduceIte, Option.some.injEq] at hc'
          subst hc'
          exact ⟨by simp [hrec], h.encapped_eq ▸ (Bool.and_eq_true _ _ |>.mp hrec).2⟩
        · intro c' hr0
          dsimp only at hr0
          split_ifs at hr0 with hcond
          · cases hr0
            exact h.encapped_eq ▸
              (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hcond).2).2
          · cases hr0
      · exact ⟨h.bad_false, h.encapped_eq, (fun hn => by simp at hn), h.pending1_ready1,
          h.honest1_spec, (fun _ hc => by simp [hrec] at hc),
          (fun _ hr0 => by simp [hrec] at hr0)⟩

/-- **Zero-error encapsulation/decapsulation agreement for `fkem`.** For every sampler `sampleKey`,
adversary `A`, static corruption set `C : Finset (Fin 2)`, environment `Z`, security parameter `κ`,
and auxiliary input `z`, `kemAgreeGame sampleKey false` outputs `false` with probability `1`. -/
theorem kemAgreeGame_eq_pure_false (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Z : Environment 2 KEMInput KEMOutput AdvQ AdvR) (κ : ℕ) :
    kemAgreeGame sampleKey false A C z Z κ = PMF.pure false := by
  rw [← PMF.map_id (kemAgreeGame sampleKey false A C z Z κ), Probability.PMF.map_eq_pure_iff]
  intro res hres
  dsimp only [kemAgreeGame] at hres
  supp_cases hres with ⟨⟨sA₀, s₀⟩, hinit, ⟨_, _, st₁⟩, hrun, rfl⟩
  have hs₀ := (mem_support_execMachine_init hinit).2
  dsimp only [IdealFunctionality.toProtocol, fkemAgree] at hs₀
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs₀
  subst hs₀
  have hinv₀ : KEMAgreeInv
      { kem := { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) } } :=
    ⟨rfl, rfl, (fun h => by cases h), (fun h => by cases h), (fun h => nomatch h),
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  refine (execMachine_invariant_of_mem_support_runFrom
    (fkemAgree sampleKey false).toProtocol A κ C
    (fun a b => KEMAgreeInv a → KEMAgreeInv b) (fun _ h => h) (fun hab hbc h => hbc (hab h))
    (fun q₀ s r hr hs => ?_) (Z κ z) (sA₀, _) hrun hinv₀).bad_false
  rcases q₀ with ⟨i, x⟩ | q
  · dsimp only [IdealFunctionality.toProtocol, fkemAgree] at hr
    erw [Machine.closeEval_sample, StateT.run, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hr
    cases hr; exact hs.input i x
  · dsimp only [IdealFunctionality.toProtocol, fkemAgree] at hr
    erw [Machine.closeEval_sample, StateT.run] at hr
    exact hs.backdoor q hr

/-- **Concrete `0`-error agreement bound (`Game.SuccWithin`).** For every sampler `sampleKey`,
adversary `A`, static corruption set `C`, and resource predicate `Within`, `fkemAgree sampleKey
false` satisfies `Game.SuccWithin` with error `0`. -/
theorem fkemAgree_succWithin {Resource : Type*} (sampleKey : ℕ → ProbComp (List Bool))
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMOutput KEMBackQ KEMBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool)
    (Within : ℕ → Resource → Environment 2 KEMInput KEMOutput AdvQ AdvR → Prop) :
    Game.SuccWithin (kemAgreeGame sampleKey false A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by simp [kemAgreeGame_eq_pure_false, Game.succProbability]

/-! ### Sharpness for agreement (`kemAgreeAttack` against `broken = true`) -/

/-- `9`-query attack against `fkemAgree sampleKey true`: completes honest `keyGen`, encapsulates on
handle `[false]`, requests `decap [false]`, and forces `deliverDecap none` on the backdoor. -/
@[expose] def kemAgreeAttack :
    Environment 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMOutput KEMBackR) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 0 .poll
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (.deliverEncap [false] []))
    let _ ← queryParty 1 .poll
    let _ ← queryParty 0 (.decap [false])
    let _ ← queryAdv (.inr (.deliverDecap none))
    let _ ← queryParty 0 .poll
    pure true

/-- `kemAgreeAttack` makes at most `9` oracle queries. -/
theorem kemAgreeAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (kemAgreeAttack κ z).IsQueryBounded 9 := by
  unfold kemAgreeAttack
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem bind_execMachine_fkemAgree_init (sampleKey : ℕ → ProbComp (List Bool))
    (broken : Bool) (κ : ℕ) {α : Type}
    (f : (execMachine (fkemAgree sampleKey broken).toProtocol
      (dummyAdversary 2 _ _) κ ∅).State → PMF α) :
    (execMachine (fkemAgree sampleKey broken).toProtocol
        (dummyAdversary 2 _ _) κ ∅).init.eval.bind f =
      f (PUnit.unit, { kem := { secParam := κ, receiverCorrupt := false } }) := by
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fkemAgree, dummyAdversary, Machine.id]
  erw [ProbComp.eval_pure, PMF.pure_bind]; rfl

private theorem closeEval_execMachine_dummy_inl {In Out BackQ BackR : Type}
    (F : IdealFunctionality 2 In Out BackQ BackR) (κ : ℕ)
    (onIn : Fin 2 → In → F.State → Option Out × F.State)
    (h : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (i : Fin 2) (x : In) (s : F.State) {α : Type}
    (cont : Option Out → ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In BackQ)
      (RoutedNetR Out BackR)) α) :
    Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom
        (queryParty i x >>= cont) (PUnit.unit, s)) =
      Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom
        (cont (onIn i x s).1) (PUnit.unit, (onIn i x s).2)) := by
  let M := execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅
  change Machine.closeEval (M.runFrom (ProbOracleComp.query (.inl (i, x)) >>= cont)
    (PUnit.unit, s)) = _
  refine Machine.closeEval_runFrom_query_pure M (.inl (i, x)) (PUnit.unit, s)
    (onIn i x s).1 (PUnit.unit, (onIn i x s).2) cont ?_
  erw [closeEval_execMachine_ideal_inl_of_notMem F (dummyAdversary 2 _ _) κ
      (Finset.notMem_empty i), h, ProbComp.eval_pure, PMF.pure_map]
  rfl

private theorem closeEval_execMachine_dummy_inr_pure {In Out BackQ BackR : Type}
    (F : IdealFunctionality 2 In Out BackQ BackR) (κ : ℕ) (q : BackQ)
    (s : F.State) {v : BackR × F.State} (h : (F.onBackdoor q).run s = pure v) {α : Type}
    (cont : RoutedNetR Out BackR → ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In BackQ)
      (RoutedNetR Out BackR)) α) :
    Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom
        (queryAdv (.inr q) >>= cont) (PUnit.unit, s)) =
      Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom
        (cont (.inr v.1)) (PUnit.unit, v.2)) := by
  let M := execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅
  change Machine.closeEval (M.runFrom (ProbOracleComp.query (.inr (.inr q)) >>= cont)
    (PUnit.unit, s)) = _
  refine Machine.closeEval_runFrom_query_pure M (.inr (.inr q)) (PUnit.unit, s)
    (.inr v.1) (PUnit.unit, v.2) cont ?_
  erw [closeEval_execMachine_ideal_inr F (dummyAdversary 2 _ _) κ ∅ (.inr q) PUnit.unit s]
  change (ProbOracleComp.runWith (idealNetOracle F ∅)
    (ProbOracleComp.query (.inr q) >>= fun r => pure (r, PUnit.unit)) s).map _ = _
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inr, h,
    ProbComp.eval_pure]
  erw [PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

private theorem closeEval_execMachine_dummy_inr_bind {In Out BackQ BackR α γ : Type}
    (F : IdealFunctionality 2 In Out BackQ BackR) (κ : ℕ) (q : BackQ) (s : F.State)
    (m : ProbComp γ) (g : γ → BackR × F.State)
    (h : (F.onBackdoor q).run s = m >>= fun x => pure (g x))
    (cont : RoutedNetR Out BackR → ProbOracleComp (execSpec 2 In Out (RoutedNetQ 2 In BackQ)
      (RoutedNetR Out BackR)) α) :
    Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom
        (queryAdv (.inr q) >>= cont) (PUnit.unit, s)) =
      m.eval.bind fun x =>
        Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom
          (cont (.inr (g x).1)) (PUnit.unit, (g x).2)) := by
  let M := execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅
  change Machine.closeEval (M.runFrom (ProbOracleComp.query (.inr (.inr q)) >>= cont)
    (PUnit.unit, s)) = _
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
    closeEval_execMachine_ideal_inr]
  change (PMF.map _ (ProbOracleComp.runWith (idealNetOracle F ∅)
    (ProbOracleComp.query (.inr q) >>= fun r => pure (r, PUnit.unit)) s)).bind _ = _
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, idealNetOracle_inr, h,
    ProbComp.eval_bind, PMF.map_bind, PMF.bind_map, PMF.bind_bind]
  simp only [ProbComp.eval_pure, ProbOracleComp.runWith_pure, Function.comp_def, PMF.pure_bind,
    PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  erw [PMF.pure_map, PMF.pure_bind]; rfl

/-- Against `fkemAgree sampleKey true` (when `deliverDecap` bypasses `table`), `kemAgreeAttack`
triggers an agreement failure (`bad = true`) with probability `1` for every `sampleKey` and `κ`. -/
theorem succProbability_kemAgreeAttack_eq_one (sampleKey : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (kemAgreeGame sampleKey true (dummyAdversary 2 _ _) ∅ z kemAgreeAttack κ) = 1 := by
  let F := fkemAgree sampleKey true
  have hrun : kemAgreeGame sampleKey true (dummyAdversary 2 _ _) ∅ z kemAgreeAttack κ =
      PMF.pure true := by
    dsimp only [kemAgreeGame, kemAgreeAttack]
    rw [bind_execMachine_fkemAgree_init]
    have hdk : (F.onBackdoor (.deliverKeyGen [false])).run
        { kem := { secParam := κ, receiverCorrupt := false, pending0 := some .keyGen } } =
        pure (.ack, {
          kem := {
            secParam := κ, receiverCorrupt := false, pk := some [false],
            ready0 := some (.publicKey [false]) } }) := by
      simp [F, fkemAgree, KEMAgreeState.backdoor, KEMState.onBackdoor, StateT.run]
    have hde : (F.onBackdoor (.deliverEncap [false] [])).run
        { kem := { secParam := κ, receiverCorrupt := false, pk := some [false],
                   pending1 := some [false] } } =
        (sampleKey κ >>= fun k => pure (.ack, {
          kem := { secParam := κ, receiverCorrupt := false, pk := some [false],
                   ready1 := some ([false], k), table := [([false], k)] }
          encapped := [([false], k)], honestReady1 := true })) := by
      simp [F, fkemAgree, KEMAgreeState.backdoor, KEMState.onBackdoor, StateT.run]
    erw [closeEval_execMachine_dummy_inl F κ _ (fun _ _ _ => rfl) 0 .keyGen,
      closeEval_execMachine_dummy_inr_pure F κ _ _ hdk,
      closeEval_execMachine_dummy_inl F κ _ (fun _ _ _ => rfl) 0 .poll,
      closeEval_execMachine_dummy_inl F κ _ (fun _ _ _ => rfl) 1 (.encap [false]),
      closeEval_execMachine_dummy_inr_bind F κ (.deliverEncap [false] []) _ (sampleKey κ) _ hde,
      PMF.map_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
    have hp1 : KEMAgreeState.input 1 .poll {
          kem := { secParam := κ, receiverCorrupt := false, pk := some [false],
                   ready1 := some ([false], k), table := [([false], k)] }
          encapped := [([false], k)], honestReady1 := true } =
        (some (.encapped [false] k), {
          kem := { secParam := κ, receiverCorrupt := false, pk := some [false],
                   table := [([false], k)] }
          encapped := [([false], k)] }) := by
      simp [KEMAgreeState.input, KEMState.onInput]
    have hdd : (F.onBackdoor (.deliverDecap none)).run
        { kem := { secParam := κ, receiverCorrupt := false, pk := some [false],
                   pending0 := some (.decap [false]), table := [([false], k)] }
          encapped := [([false], k)] } =
        pure (.ack, {
          kem := { secParam := κ, receiverCorrupt := false, pk := some [false],
                   ready0 := some (.key none), table := [([false], k)] }
          encapped := [([false], k)], decapTarget := some [false] }) := by
      simp [F, fkemAgree, KEMAgreeState.backdoor, StateT.run]
    erw [closeEval_execMachine_dummy_inl F κ _ (fun _ _ _ => rfl) 1 .poll,
      show (KEMAgreeState.input 1 .poll _).2 = _ from congrArg Prod.snd hp1,
      closeEval_execMachine_dummy_inl F κ _ (fun _ _ _ => rfl) 0 (.decap [false]),
      closeEval_execMachine_dummy_inr_pure F κ _ _ hdd,
      closeEval_execMachine_dummy_inl F κ _ (fun _ _ _ => rfl) 0 .poll,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp [F, fkemAgree, KEMAgreeState.input, KEMState.onInput, KEMReady0.resolve]
  simp [hrun, Game.succProbability]

/-! ### Masked-output KEM functionality, challenge game, and guessing game (`C = ∅`) -/

/-- Masked party output of `kemHiddenFunctionality`: preserves public keys, ciphertext handles,
and decapsulation presence while hiding all session-key bits from party outputs. -/
inductive KEMHiddenOutput : Type
  | publicKey (pk : List Bool)
  | encapped (c : List Bool)
  | key (present : Bool)
  deriving DecidableEq, Repr

/-- Erase session-key contents from `KEMOutput`. -/
@[expose] def KEMOutput.mask : KEMOutput → KEMHiddenOutput
  | .publicKey pk => .publicKey pk
  | .encapped c _ => .encapped c
  | .key k? => .key k?.isSome

/-- `fkem sampleKey` with party outputs masked via `KEMOutput.mask` and pluggable backdoor
transition `onBack`. -/
@[expose] def kemHiddenFunctionality (sampleKey : ℕ → ProbComp (List Bool))
    (onBack : KEMBackQ → KEMState → ProbComp (KEMBackR × KEMState)) :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMState
  init := (fkem sampleKey).init
  onInput i x s := pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  onBackdoor q s := onBack q s

private theorem bind_execMachine_kemHidden_init (sampleKey : ℕ → ProbComp (List Bool))
    (onBack : KEMBackQ → KEMState → ProbComp (KEMBackR × KEMState)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (κ : ℕ) {α : Type}
    (f : (execMachine (kemHiddenFunctionality sampleKey onBack).toProtocol A κ ∅).State →
      PMF α) :
    (execMachine (kemHiddenFunctionality sampleKey onBack).toProtocol A κ ∅).init.eval.bind f =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        f (sA₀, ({ secParam := κ, receiverCorrupt := false } : KEMState)) := by
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, kemHiddenFunctionality, fkem, Machine.id]
  simp only [decide_false, Finset.notMem_empty]
  erw [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_bind, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sA₀ _ => ?_
  erw [ProbComp.eval_pure, PMF.pure_bind]

/-- Two-phase KEM distinguisher: `choose` drives `kemHiddenFunctionality` and picks a target
ciphertext handle `c`, and `distinguish` receives the challenge key option `kChal?` (real
`table.lookup c` vs. fresh draw) and continues interacting to output a bit. -/
structure KEMChallengeEnv (AdvQ AdvR : Type) : Type where
  /-- Phase 1: interact with `kemHiddenFunctionality` and output a target handle `c`. -/
  choose : ℕ → List Bool →
    ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool)
  /-- Phase 2: given `kChal? : Option (List Bool)`, output a distinguishing bit. -/
  distinguish : ℕ → List Bool → Option (List Bool) →
    ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) Bool

/-- Real-vs-fresh challenge game for `kemHiddenFunctionality sampleKey onBack` at `C = ∅`. When
`b = false`, `kChal?` is `s.table.lookup c`; when `b = true` and `c` is recorded in `s.table`,
`kChal?` is replaced by a fresh `sampleKey κ` draw. -/
@[expose] noncomputable def kemChallengeGame
    (sampleKey : ℕ → ProbComp (List Bool))
    (onBack : KEMBackQ → KEMState → ProbComp (KEMBackR × KEMState))
    (b : Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) : Game :=
  let F := kemHiddenFunctionality sampleKey onBack
  let M := execMachine F.toProtocol A κ ∅
  (M.init.eval).bind fun st₀ =>
    (Machine.closeEval (M.runFrom (D.choose κ z) st₀)).bind fun (c, (sA₁, s₁)) =>
      let kDist :=
        match s₁.table.lookup c with
        | none => PMF.pure none
        | some k => if b then (sampleKey κ).eval.map some else PMF.pure (some k)
      kDist.bind fun kChal? =>
        (Machine.closeEval (M.runFrom (D.distinguish κ z kChal?) (sA₁, s₁))).map Prod.fst

/-- Key-guessing game for `kemHiddenFunctionality sampleKey onBack` at `C = ∅`: the adversary-
environment `G` outputs `(c, guess)` and wins iff `s.table.lookup c = some guess`. -/
@[expose] noncomputable def kemGuessGame
    (sampleKey : ℕ → ProbComp (List Bool))
    (onBack : KEMBackQ → KEMState → ProbComp (KEMBackR × KEMState))
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) : Game :=
  let F := kemHiddenFunctionality sampleKey onBack
  let M := execMachine F.toProtocol A κ ∅
  (M.init.eval).bind fun st₀ =>
    (Machine.closeEval (M.runFrom (G κ z) st₀)).map fun ((c, guess), (_, s₁)) =>
      decide (s₁.table.lookup c = some guess)

/-! ### Shadow-state decoupling for `kemChallengeGame` and `kemGuessGame` -/

private structure KEMShadowState : Type where
  kem : KEMState
  ready1FromTable : Bool := false

private noncomputable def resampleTable (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ) :
    List (List Bool × List Bool) → PMF (List (List Bool × List Bool))
  | [] => PMF.pure []
  | (c, _) :: rest =>
    (resampleTable sampleKey κ rest).bind fun tbl =>
      (sampleKey κ).eval.map fun k => (c, k) :: tbl

private noncomputable def kemStateDist (sampleKey : ℕ → ProbComp (List Bool))
    (sh : KEMShadowState) : PMF KEMState :=
  (resampleTable sampleKey sh.kem.secParam sh.kem.table).map fun tbl =>
    let r1' :=
      if sh.ready1FromTable then
        sh.kem.ready1.map fun (c, _) => (c, (tbl.lookup c).getD [])
      else sh.kem.ready1
    { sh.kem with table := tbl, ready1 := r1' }

private theorem resampleTable_isSome {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {sTbl tbl : List (List Bool × List Bool)}
    (htbl : tbl ∈ (resampleTable sampleKey κ sTbl).support) (c : List Bool) :
    (tbl.lookup c).isSome = (sTbl.lookup c).isSome := by
  induction sTbl generalizing tbl with
  | nil =>
    supp_cases htbl [resampleTable]
    rfl
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    supp_cases htbl [resampleTable] with ⟨tbl', hrest, k, _, rfl⟩
    rw [List.lookup_cons, List.lookup_cons]
    cases c == c₀ with
    | true => rfl
    | false => exact ih hrest

private theorem resampleTable_lookup_mem_support {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {sTbl tbl : List (List Bool × List Bool)}
    (htbl : tbl ∈ (resampleTable sampleKey κ sTbl).support) (c k : List Bool)
    (hlk : tbl.lookup c = some k) : k ∈ (sampleKey κ).eval.support := by
  induction sTbl generalizing tbl with
  | nil => supp_cases htbl [resampleTable]; cases hlk
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    supp_cases htbl [resampleTable] with ⟨tbl', hrest, k', hk', rfl⟩
    rw [List.lookup_cons] at hlk
    cases hc : c == c₀ <;> simp only [hc, Option.some.injEq] at hlk
    · exact ih hrest hlk
    · cases hlk
      exact hk'

private theorem resampleTable_map_strip {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {sTbl tbl : List (List Bool × List Bool)}
    (htbl : tbl ∈ (resampleTable sampleKey κ sTbl).support) :
    (tbl.map fun x => (x.1, ([] : List Bool))) = sTbl.map fun x => (x.1, []) := by
  induction sTbl generalizing tbl with
  | nil =>
    supp_cases htbl [resampleTable]
    rfl
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    supp_cases htbl [resampleTable] with ⟨tbl', hrest, k, _, rfl⟩
    simp [ih hrest]

private theorem resampleTable_lookup_eq (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (sTbl : List (List Bool × List Bool)) (c : List Bool) :
    (resampleTable sampleKey κ sTbl).map (fun tbl => tbl.lookup c) =
      if (sTbl.lookup c).isSome then (sampleKey κ).eval.map some else PMF.pure none := by
  induction sTbl with
  | nil => simp [resampleTable]
  | cons hd rest ih =>
    rcases hd with ⟨c₀, k₀⟩
    rw [resampleTable, PMF.map_bind]
    by_cases hceq : c = c₀
    · subst hceq
      simp only [List.lookup_cons, beq_self_eq_true, ↓reduceIte, Option.isSome_some]
      have hcongr : (fun tbl : List (List Bool × List Bool) =>
          ((sampleKey κ).eval.map fun k => (c, k) :: tbl).map (fun t => t.lookup c)) =
          fun _ => (sampleKey κ).eval.map some := by
        funext tbl; rw [PMF.map_comp]; simp [Function.comp_def]
      rw [hcongr, PMF.bind_const]
    · have hne : (c == c₀) = false := beq_false_of_ne hceq
      have hcongr : (fun tbl : List (List Bool × List Bool) =>
          ((sampleKey κ).eval.map fun k => (c₀, k) :: tbl).map (fun t => t.lookup c)) =
          fun tbl => PMF.pure (tbl.lookup c) := by
        funext tbl; rw [PMF.map_comp]
        simp only [Function.comp_def, List.lookup_cons, hne]
        exact PMF.map_const _ _
      rw [hcongr]
      change (resampleTable sampleKey κ rest).map (fun tbl => tbl.lookup c) = _
      rw [ih, List.lookup_cons, hne]

private def stripKEM (s : KEMState) : KEMState :=
  { s with
    ready1 := s.ready1.map fun x => (x.1, ([] : List Bool))
    table := s.table.map fun x => (x.1, ([] : List Bool)) }

private theorem stripKEM_lookup_isSome (tbl : List (List Bool × List Bool)) (c : List Bool) :
    ((tbl.map fun x => (x.1, ([] : List Bool))).lookup c).isSome = (tbl.lookup c).isSome := by
  induction tbl with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨c₀, _⟩
    simp only [List.map_cons, List.lookup_cons]
    cases c == c₀ <;> simp [ih]

private def KEMState.stripBackdoor (q : KEMBackQ) (s : KEMState) : KEMBackR × KEMState :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some .keyGen => (.pending0 (some .keyGen), s)
    | some (.decap c) =>
      if !s.receiverCorrupt && (s.table.lookup c).isSome then (.pending0 (some .decapRecorded), s)
      else (.pending0 (some (.decap c)), s)
  | .readPending1 => (.pending1 s.pending1, s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else (.ack, s)
  | .deliverEncap c _ =>
    match s.pending1 with
    | none => (.ack, s)
    | some pk' =>
      if !s.receiverCorrupt && s.pk == some pk' then
        if (s.table.lookup c).isSome then (.ack, s)
        else
          (.ack, { s with pending1 := none, ready1 := some (c, []), table := (c, []) :: s.table })
      else (.ack, { s with pending1 := none, ready1 := some (c, []) })
  | .deliverDecap k? =>
    match s.pending0 with
    | some (.decap c) =>
      let r0' :=
        if !s.receiverCorrupt && (s.table.lookup c).isSome then KEMReady0.decapTable c
        else KEMReady0.key k?
      (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => (.ack, s)

private def kemStripFun :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMState
  init κ C := pure { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s := pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  onBackdoor q s := pure (s.stripBackdoor q)

private def KEMShadowState.stepBackdoor (q : KEMBackQ) (sh : KEMShadowState) :
    KEMBackR × KEMShadowState :=
  match q with
  | .deliverEncap c kAdv =>
    match sh.kem.pending1 with
    | none => (.ack, sh)
    | some pk' =>
      if !sh.kem.receiverCorrupt && sh.kem.pk == some pk' then
        if (sh.kem.table.lookup c).isSome then (.ack, sh)
        else
          (.ack,
            { kem := { sh.kem with pending1 := none, ready1 := some (c, []),
                                   table := (c, []) :: sh.kem.table }
              ready1FromTable := true })
      else
        (.ack,
          { kem := { sh.kem with pending1 := none, ready1 := some (c, kAdv) }
            ready1FromTable := false })
  | q =>
    let res := sh.kem.stripBackdoor q
    (res.1, { sh with kem := res.2 })

private def kemShadowFun :
    IdealFunctionality 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR where
  State := KEMShadowState
  init κ C := pure { kem := { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) } }
  onInput i x sh :=
    let (out, kem') := sh.kem.onInput i x
    pure (out.map KEMOutput.mask,
      { kem := kem'
        ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable })
  onBackdoor q sh := pure (sh.stepBackdoor q)

private structure KEMShadowInv (κ : ℕ) (sh : KEMShadowState) : Prop where
  secParam_eq : sh.kem.secParam = κ
  corrupt_eq : sh.kem.receiverCorrupt = false
  pending1_ready1 : sh.kem.pending1.isSome → sh.kem.ready1.isNone
  ready0_decap : ∀ c, sh.kem.ready0 = some (.decapTable c) → (sh.kem.table.lookup c).isSome = true

private theorem KEMShadowInv.input {κ : ℕ} {sh : KEMShadowState} (h : KEMShadowInv κ sh)
    (i : Fin 2) (x : KEMInput) :
    KEMShadowInv κ
      { kem := (sh.kem.onInput i x).2
        ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable } := by
  rcases h with ⟨hsec, hcorr, hp1, hrd⟩
  dsimp only [KEMState.onInput]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x
  · simp only [↓reduceIte]; split_ifs <;> exact ⟨hsec, hcorr, hp1, hrd⟩
  · simp only [↓reduceIte]; exact ⟨hsec, hcorr, hp1, hrd⟩
  · simp only [↓reduceIte]; split_ifs <;> exact ⟨hsec, hcorr, hp1, hrd⟩
  · simp only [↓reduceIte]
    cases hr0 : sh.kem.ready0 with
    | none => exact ⟨hsec, hcorr, hp1, hrd⟩
    | some _ => exact ⟨hsec, hcorr, hp1, (fun _ hc => nomatch hc)⟩
  · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
    exact ⟨hsec, hcorr, hp1, hrd⟩
  · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
    by_cases hc : sh.kem.pending1.isNone && sh.kem.ready1.isNone
    · simp only [hc, ↓reduceIte]
      exact ⟨hsec, hcorr, (fun _ => (Bool.and_eq_true _ _ |>.mp hc).2), hrd⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hsec, hcorr, hp1, hrd⟩
  · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
    exact ⟨hsec, hcorr, hp1, hrd⟩
  · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
    cases sh.kem.ready1 with
    | none => exact ⟨hsec, hcorr, hp1, hrd⟩
    | some _ => exact ⟨hsec, hcorr, (fun _ => rfl), hrd⟩

private theorem KEMShadowInv.backdoor {κ : ℕ} {sh : KEMShadowState} (h : KEMShadowInv κ sh)
    (q : KEMBackQ) : KEMShadowInv κ (sh.stepBackdoor q).2 := by
  rcases h with ⟨hsec, hcorr, hp1, hrd⟩
  cases q with
  | readPending0 =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    rcases sh.kem.pending0 with _ | (_ | c)
    · exact ⟨hsec, hcorr, hp1, hrd⟩
    · exact ⟨hsec, hcorr, hp1, hrd⟩
    · dsimp only; split_ifs <;> exact ⟨hsec, hcorr, hp1, hrd⟩
  | readPending1 => exact ⟨hsec, hcorr, hp1, hrd⟩
  | deliverKeyGen pk =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]; split_ifs
    · exact ⟨hsec, hcorr, hp1, (fun _ hr0 => nomatch hr0)⟩
    · exact ⟨hsec, hcorr, hp1, hrd⟩
  | deliverEncap c kAdv =>
    dsimp only [KEMShadowState.stepBackdoor]
    cases hp : sh.kem.pending1 with
    | none => exact ⟨hsec, hcorr, hp1, hrd⟩
    | some pk' =>
      dsimp only; split_ifs with hH hF
      · exact ⟨hsec, hcorr, hp1, hrd⟩
      · refine ⟨hsec, hcorr, (fun h => by simp at h), fun c' hr0 => ?_⟩
        rw [List.lookup_cons]; cases c' == c <;> simp [hrd c' hr0]
      · exact ⟨hsec, hcorr, (fun h => by simp at h), hrd⟩
  | deliverDecap k? =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    cases hp : sh.kem.pending0 with
    | none => exact ⟨hsec, hcorr, hp1, hrd⟩
    | some p0 =>
      cases p0 with
      | keyGen => exact ⟨hsec, hcorr, hp1, hrd⟩
      | decap c =>
        refine ⟨hsec, hcorr, hp1, fun c' hr0 => ?_⟩
        dsimp only at hr0; split_ifs at hr0 with hcond
        · cases hr0; exact (Bool.and_eq_true _ _ |>.mp hcond).2
        · cases hr0

private noncomputable def execNetOracle {In Out BackQ BackR S : Type}
    (onBack : BackQ → StateT S ProbComp BackR)
    (nq : Fin 2 × In ⊕ BackQ) (s : S) : PMF (RoutedNetR Out BackR × S) :=
  match nq with
  | .inl _ => PMF.pure ((Sum.inl none : RoutedNetR Out BackR), s)
  | .inr bq => ((onBack bq).run s).eval.map fun p : BackR × S => (Sum.inr p.1, p.2)

private noncomputable def mkExecOracle {In Out BackQ BackR AdvQ AdvR S : Type}
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR)
    (A : ExecAdversary 2 In Out BackQ BackR AdvQ AdvR) (κ : ℕ)
    (q : Fin 2 × In ⊕ AdvQ) (t : (A κ ∅).State × S) :
    PMF (execSpec 2 In Out AdvQ AdvR q × ((A κ ∅).State × S)) :=
  match q with
  | .inl (i, x) => ((onIn i x).run t.2).eval.map fun p => (p.1, (t.1, p.2))
  | .inr advQ =>
    (ProbOracleComp.runWith (execNetOracle onBack) (((A κ ∅).handle advQ).run t.1) t.2).map
      (fun ((r, sA'), sF') => (r, (sA', sF')))

private theorem closeEval_execMachine_mk_runFrom {In Out BackQ BackR AdvQ AdvR S α : Type}
    (init : ℕ → Finset (Fin 2) → ProbComp S)
    (onIn : Fin 2 → In → StateT S ProbComp (Option Out))
    (onBack : BackQ → StateT S ProbComp BackR)
    (A : ExecAdversary 2 In Out BackQ BackR AdvQ AdvR) (κ : ℕ)
    (prog : ProbOracleComp (execSpec 2 In Out AdvQ AdvR) α)
    (sA : (A κ ∅).State) (sF : S) :
    Machine.closeEval ((execMachine (IdealFunctionality.mk S init onIn onBack).toProtocol
      A κ ∅).runFrom prog (sA, sF)) =
      ProbOracleComp.runWith (mkExecOracle onIn onBack A κ) prog (sA, sF) := by
  erw [Machine.closeEval_runFrom]
  refine congrFun (congrFun (congrArg ProbOracleComp.runWith ?_) prog) (sA, sF)
  funext q t
  rcases q with ⟨i, x⟩ | advQ
  · exact closeEval_execMachine_ideal_inl_of_notMem ⟨S, init, onIn, onBack⟩ A κ
      (Finset.notMem_empty i) x t
  · erw [closeEval_execMachine_ideal_inr ⟨S, init, onIn, onBack⟩ A κ ∅ advQ t.1 t.2]
    dsimp only [mkExecOracle]
    refine congrArg (PMF.map _)
      (congrFun (congrFun (congrArg ProbOracleComp.runWith ?_) _) _)
    funext nq s
    rcases nq with ⟨i, x⟩ | bq
    · simp [execNetOracle, idealNetOracle_inl, Finset.notMem_empty]
    · simp [execNetOracle, idealNetOracle_inr]

private theorem KEMShadowInv.netOracle {κ : ℕ} {nq : Fin 2 × KEMInput ⊕ KEMBackQ}
    {sh' sh'' : KEMShadowState} {r : RoutedNetR KEMHiddenOutput KEMBackR}
    (hsh : KEMShadowInv κ sh')
    (hr : (r, sh'') ∈
      (execNetOracle (fun q (sh : KEMShadowState) => pure (sh.stepBackdoor q)) nq sh').support) :
    KEMShadowInv κ sh'' := by
  rcases nq with ⟨i, x⟩ | bq
  · simp only [execNetOracle, PMF.mem_support_pure_iff] at hr; cases hr; exact hsh
  · simp only [execNetOracle, StateT.run, ProbComp.eval_pure, PMF.pure_map,
      PMF.mem_support_pure_iff] at hr
    cases hr; exact hsh.backdoor bq

private theorem kemStateDist_bind_deliverEncap (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ}
    {sh : KEMShadowState} (hinv : KEMShadowInv κ sh) (c kAdv : List Bool) :
    (kemStateDist sampleKey sh).bind (fun sR => ((sR.onBackdoor sampleKey
      (.deliverEncap c kAdv)).eval).map (fun (r, sR') =>
        ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), sR'))) =
      let res := sh.stepBackdoor (.deliverEncap c kAdv)
      (kemStateDist sampleKey res.2).map fun sR' => (Sum.inr res.1, sR') := by
  dsimp only [kemStateDist, KEMShadowState.stepBackdoor]
  cases hp : sh.kem.pending1 with
  | none =>
    rw [PMF.bind_map, PMF.map_comp]; dsimp only [PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl _ => ?_
    simp only [Function.comp_def, KEMState.onBackdoor, hp, ProbComp.eval_pure, PMF.pure_bind]
  | some pk' =>
    have hr1 : sh.kem.ready1 = none :=
      Option.isNone_iff_eq_none.mp (hinv.pending1_ready1 (by simp [hp]))
    have hsec : sh.kem.secParam = κ := hinv.secParam_eq
    by_cases hH : !sh.kem.receiverCorrupt && sh.kem.pk == some pk'
    · by_cases hsome : (sh.kem.table.lookup c).isSome
      · simp only [hp, hH, ite_true, hsome, hsec]
        rw [PMF.bind_map, PMF.map_comp]; dsimp only [PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_
        simp only [Function.comp_def, KEMState.onBackdoor, hH, ite_true,
          resampleTable_isSome htbl c, hsome, ProbComp.eval_pure, PMF.pure_bind]
      · have hnone : (sh.kem.table.lookup c).isSome = false := Bool.eq_false_iff.mpr hsome
        simp only [hH, ite_true, hnone, Bool.false_eq_true, ite_false, resampleTable, hsec]
        rw [PMF.bind_map, PMF.map_comp, PMF.map_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_
        have htblNone : (tbl.lookup c).isSome = false :=
          (resampleTable_isSome htbl c).trans hnone
        dsimp only [Function.comp_def, PMF.map]
        simp only [KEMState.onBackdoor, hH, ite_true, htblNone, Bool.false_eq_true, ite_false,
          ProbComp.eval_bind, ProbComp.eval_pure]
        rw [PMF.bind_bind, PMF.bind_bind]
        simp only [PMF.pure_bind, List.lookup_cons, beq_self_eq_true, Option.getD_some,
          Option.map_some]
    · simp only [hH, Bool.false_eq_true, ite_false]
      rw [PMF.bind_map, PMF.map_comp]; dsimp only [PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl _ => ?_
      simp only [Function.comp_def, KEMState.onBackdoor, hH, Bool.false_eq_true, ite_false,
        ProbComp.eval_pure, PMF.pure_bind]

private theorem kemStateDist_bind_pure_backdoor (sampleKey : ℕ → ProbComp (List Bool))
    {sh sh' : KEMShadowState} {r : KEMBackR} (q : KEMBackQ)
    (hmeta : sh'.kem.secParam = sh.kem.secParam ∧ sh'.kem.table = sh.kem.table ∧
      sh'.ready1FromTable = sh.ready1FromTable ∧ sh'.kem.ready1 = sh.kem.ready1)
    (hpt : ∀ tbl ∈ (resampleTable sampleKey sh.kem.secParam sh.kem.table).support,
      let mk (k : KEMState) : KEMState :=
        { k with
          table := tbl
          ready1 := if sh.ready1FromTable then
            k.ready1.map fun (x : List Bool × List Bool) => (x.1, (tbl.lookup x.1).getD [])
          else k.ready1 }
      ((mk sh.kem).onBackdoor sampleKey q).eval.map (fun (p : KEMBackR × KEMState) =>
          ((Sum.inr p.1 : RoutedNetR KEMHiddenOutput KEMBackR), p.2)) =
        PMF.pure ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), mk sh'.kem)) :
    (kemStateDist sampleKey sh).bind (fun sR => ((sR.onBackdoor sampleKey q).eval).map
      (fun (r', sR') => ((Sum.inr r' : RoutedNetR KEMHiddenOutput KEMBackR), sR'))) =
      (kemStateDist sampleKey sh').map fun sR' => (Sum.inr r, sR') := by
  rcases hmeta with ⟨hsec, htbl, hrf, hr1⟩
  dsimp only [kemStateDist]
  rw [hsec, htbl, PMF.bind_map, PMF.map_comp]
  dsimp only [PMF.map] at hpt ⊢
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl hsupp => ?_
  simpa only [Function.comp_def, hsec, ← hrf, ← hr1] using hpt tbl hsupp

private theorem kemStateDist_bind_onBackdoor (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ}
    {sh : KEMShadowState} (hinv : KEMShadowInv κ sh) (q : KEMBackQ) :
    (kemStateDist sampleKey sh).bind (fun sR => ((sR.onBackdoor sampleKey q).eval).map
      (fun (r, sR') => ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), sR'))) =
      let res := sh.stepBackdoor q
      (kemStateDist sampleKey res.2).map fun sR' => (Sum.inr res.1, sR') := by
  cases q with
  | deliverEncap c kAdv => exact kemStateDist_bind_deliverEncap sampleKey hinv c kAdv
  | readPending0 =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    rcases hp : sh.kem.pending0 with _ | (_ | c)
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
        fun tbl _ => by simp [KEMState.onBackdoor, hp]
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
        fun tbl _ => by simp [KEMState.onBackdoor, hp]
    · dsimp only; split_ifs with hrec <;>
        refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
          fun tbl htbl => by simp [KEMState.onBackdoor, hp, resampleTable_isSome htbl c, hrec]
  | readPending1 =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩ fun tbl _ => ?_
    simp [KEMState.onBackdoor, ProbComp.eval_pure, PMF.pure_map]
  | deliverKeyGen pk =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    split_ifs with hcond <;>
      refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩ fun tbl _ => ?_ <;>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hcond <;>
      simp [KEMState.onBackdoor, hcond]
  | deliverDecap k? =>
    dsimp only [KEMShadowState.stepBackdoor, KEMState.stripBackdoor]
    rcases hp : sh.kem.pending0 with _ | (_ | c)
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
        fun tbl _ => by simp [KEMState.onBackdoor, hp]
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩
        fun tbl _ => by simp [KEMState.onBackdoor, hp]
    · refine kemStateDist_bind_pure_backdoor sampleKey _ ⟨rfl, rfl, rfl, rfl⟩ fun tbl htbl => ?_
      simp only [KEMState.onBackdoor, hp, ProbComp.eval_pure, PMF.pure_map]
      rw [resampleTable_isSome htbl c]

private theorem onInput_secParam_table (i : Fin 2) (x : KEMInput) (s : KEMState) :
    (s.onInput i x).2.secParam = s.secParam ∧ (s.onInput i x).2.table = s.table := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
    simp only [KEMState.onInput] <;> split_ifs <;>
    first | exact ⟨rfl, rfl⟩ | (cases s.ready0 <;> exact ⟨rfl, rfl⟩) |
      (cases s.ready1 <;> exact ⟨rfl, rfl⟩)

private theorem kemStateDist_bind_onInput (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ}
    {sh : KEMShadowState} (hinv : KEMShadowInv κ sh) (i : Fin 2) (x : KEMInput) :
    (kemStateDist sampleKey sh).bind (fun sR =>
      PMF.pure ((sR.onInput i x).1.map KEMOutput.mask, (sR.onInput i x).2)) =
      let sh' : KEMShadowState :=
        { kem := (sh.kem.onInput i x).2
          ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable }
      (kemStateDist sampleKey sh').map
        fun sR' => ((sh.kem.onInput i x).1.map KEMOutput.mask, sR') := by
  obtain ⟨hsec, htbl⟩ := onInput_secParam_table i x sh.kem
  dsimp only [kemStateDist]
  rw [hsec, htbl, PMF.bind_map, PMF.map_comp]; dsimp only [PMF.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun tbl htblS => ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;> dsimp only [KEMState.onInput]
  · simp; split_ifs <;> simp
  · simp
  · simp; split_ifs <;> simp
  · cases hr0 : sh.kem.ready0 with
    | none => simp [hr0]
    | some r0 =>
      cases r0 with
      | publicKey pk => simp [KEMReady0.resolve, KEMOutput.mask]
      | key k? => simp [KEMReady0.resolve, KEMOutput.mask]
      | decapTable c =>
        have h1 : (sh.kem.table.lookup c).isSome = true := hinv.ready0_decap c hr0
        have h2 : (tbl.lookup c).isSome = true := (resampleTable_isSome htblS c).trans h1
        simp [KEMReady0.resolve, KEMOutput.mask, h1, h2]
  · simp [show ((1 : Fin 2) = 0) ↔ False by decide]
  · cases hr1 : sh.kem.ready1 <;> cases hp1 : sh.kem.pending1 <;>
      by_cases hrf : sh.ready1FromTable <;>
      simp [hr1, hp1, hrf, show ((1 : Fin 2) = 0) ↔ False by decide]
  · simp [show ((1 : Fin 2) = 0) ↔ False by decide]
  · simp only [show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte]
    cases hr1 : sh.kem.ready1 <;> by_cases hrf : sh.ready1FromTable <;>
      simp [hr1, hrf, KEMOutput.mask]

private theorem kemStateDist_netOracle_sim (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ}
    {AdvR β : Type} (prog : ProbOracleComp (netSpec (Fin 2 × KEMInput ⊕ KEMBackQ)
      (RoutedNetR KEMHiddenOutput KEMBackR)) (AdvR × β))
    (sh : KEMShadowState) (hinv : KEMShadowInv κ sh) :
    (ProbOracleComp.runWith (execNetOracle (In := KEMInput) (Out := KEMHiddenOutput)
      (fun q sh => pure (sh.stepBackdoor q))) prog sh).bind
        (fun (a, sh') => (kemStateDist sampleKey sh').map fun sR' => (a, sR')) =
      (kemStateDist sampleKey sh).bind fun sR =>
        ProbOracleComp.runWith (execNetOracle (In := KEMInput) (Out := KEMHiddenOutput)
          (fun q s => s.onBackdoor sampleKey q)) prog sR := by
  refine ProbOracleComp.runWith_simulation_of_invariant _ _ (kemStateDist sampleKey)
    (KEMShadowInv κ) (fun _ _ hsh _ _ hr => hsh.netOracle hr) (fun nq s' hs' => ?_) prog sh hinv
  rcases nq with ⟨i, x⟩ | bq
  · dsimp only [execNetOracle]
    rw [PMF.pure_bind]
    rfl
  · dsimp only [execNetOracle, StateT.run]
    rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
    exact (kemStateDist_bind_onBackdoor sampleKey hs' bq).symm

private theorem runFrom_execMachine_kemStateDist (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ}
    {AdvQ AdvR α : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA : (A κ ∅).State) (sh : KEMShadowState) (hinv : KEMShadowInv κ sh) :
    (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom prog (sA, sh))).bind
        (fun (a, (sA', sh')) =>
          (kemStateDist sampleKey sh').map fun sR' => (a, (sA', sR'))) =
      (kemStateDist sampleKey sh).bind fun sR =>
        Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey
          (fun q s => s.onBackdoor sampleKey q)).toProtocol A κ ∅).runFrom prog (sA, sR)) := by
  dsimp only [kemShadowFun, kemHiddenFunctionality]
  let onInS : Fin 2 → KEMInput → StateT KEMShadowState ProbComp (Option KEMHiddenOutput) :=
    fun i x sh => pure ((sh.kem.onInput i x).1.map KEMOutput.mask,
      { kem := (sh.kem.onInput i x).2
        ready1FromTable := if i = 1 && x == .poll then false else sh.ready1FromTable })
  let onBkS : KEMBackQ → StateT KEMShadowState ProbComp KEMBackR :=
    fun q sh => pure (sh.stepBackdoor q)
  let onInR : Fin 2 → KEMInput → StateT KEMState ProbComp (Option KEMHiddenOutput) :=
    fun i x s => pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  let onBkR : KEMBackQ → StateT KEMState ProbComp KEMBackR := fun q s => s.onBackdoor sampleKey q
  have hsim := ProbOracleComp.runWith_simulation_of_invariant (mkExecOracle onInS onBkS A κ)
    (mkExecOracle onInR onBkR A κ) (fun (sA', sh') => (kemStateDist sampleKey sh').map (sA', ·))
    (fun (_, sh') => KEMShadowInv κ sh') (fun q ⟨sA', sh'⟩ hinv' _ ⟨_, sh''⟩ hstep => by
      rcases q with ⟨i, x⟩ | advQ
      · simp only [mkExecOracle, onInS, StateT.run, ProbComp.eval_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hstep
        cases hstep
        exact hinv'.input i x
      · simp only [mkExecOracle, PMF.mem_support_map_iff, Prod.exists] at hstep
        rcases hstep with ⟨_, _, _, hrun, heq⟩
        cases heq
        exact ProbOracleComp.runWith_invariant (execNetOracle onBkS) (KEMShadowInv κ)
          (fun _ _ hsh _ _ hr => hsh.netOracle hr) _ sh' hinv' _ _ hrun)
    (fun q ⟨sA', sh'⟩ hinv' => by
      rcases q with ⟨i, x⟩ | advQ
      · dsimp only [mkExecOracle, onInS, onInR, StateT.run]
        rw [PMF.bind_map, PMF.bind_map]
        dsimp only [mkExecOracle, StateT.run, Function.comp_def]
        simp only [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
        have h := (congrArg (PMF.map fun (r, s') => (r, (sA', s')))
          (kemStateDist_bind_onInput sampleKey hinv' i x)).symm
        rw [PMF.map_comp, PMF.map_bind] at h
        simpa only [Function.comp_def, PMF.map_comp, PMF.pure_map] using h
      · dsimp only [mkExecOracle]
        have hnet := kemStateDist_netOracle_sim sampleKey (((A κ ∅).handle advQ).run sA') sh' hinv'
        simpa only [mkExecOracle, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map (fun ((r, sA''), sR') => (r, (sA'', sR')))) hnet)
    prog (sA, sh) hinv
  have hRl : (fun sR : KEMState => Machine.closeEval ((execMachine (IdealFunctionality.mk
      KEMState (fkem sampleKey).init onInR onBkR).toProtocol A κ ∅).runFrom prog (sA, sR))) =
      fun sR => ProbOracleComp.runWith (mkExecOracle onInR onBkR A κ) prog (sA, sR) :=
    funext fun sR => closeEval_execMachine_mk_runFrom _ _ _ A κ prog sA sR
  erw [closeEval_execMachine_mk_runFrom, hRl]
  have hlhs : (ProbOracleComp.runWith (mkExecOracle onInS onBkS A κ) prog (sA, sh)).bind
        (fun (a, (sA', sh')) => (kemStateDist sampleKey sh').map fun sR' => (a, (sA', sR'))) =
      (ProbOracleComp.runWith (mkExecOracle onInS onBkS A κ) prog (sA, sh)).bind (fun (a, s') =>
        (match s' with | (sA', sh') => (kemStateDist sampleKey sh').map (sA', ·)).map (a, ·)) := by
    congr 1
    funext ⟨a, sA', sh'⟩
    dsimp only
    rw [PMF.map_comp]
    rfl
  dsimp only [onInS, onBkS] at hsim hlhs
  erw [hlhs, hsim, PMF.bind_map]
  rfl

private theorem kemState_inv_netOracle (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ}
    {nq : Fin 2 × KEMInput ⊕ KEMBackQ} {s s' : KEMState}
    {r : RoutedNetR KEMHiddenOutput KEMBackR} (hs : s.Inv sampleKey κ ∅)
    (hr : (r, s') ∈
      (execNetOracle (fun q (s : KEMState) => s.onBackdoor sampleKey q) nq s).support) :
    s'.Inv sampleKey κ ∅ := by
  rcases nq with ⟨i, x⟩ | bq
  · simp only [execNetOracle, PMF.mem_support_pure_iff] at hr
    cases hr
    exact hs
  · simp only [execNetOracle, StateT.run, PMF.mem_support_map_iff, Prod.exists] at hr
    rcases hr with ⟨r', _, hback, heq2⟩
    cases heq2
    exact hs.onBackdoor bq hback

private theorem stripKEM_onInput_comm (s : KEMState) (i : Fin 2) (x : KEMInput) :
    ((s.onInput i x).1.map KEMOutput.mask, stripKEM (s.onInput i x).2) =
      (((stripKEM s).onInput i x).1.map KEMOutput.mask, ((stripKEM s).onInput i x).2) := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> cases x <;>
    simp only [KEMState.onInput, stripKEM, show ((1 : Fin 2) = 0) ↔ False by decide, ↓reduceIte,
      Option.isNone_map]
  · split_ifs with hc <;> simp [hc]
  · split_ifs with hc <;> simp [hc]
  · cases hr0 : s.ready0 <;> simp only [hr0, Option.map_none, Prod.mk.injEq]
    next r0 => cases r0 <;> simp [KEMReady0.resolve, KEMOutput.mask, stripKEM_lookup_isSome]
  · split_ifs <;> simp
  · cases hr1 : s.ready1 <;> simp [hr1, KEMOutput.mask]

private theorem stripKEM_onBackdoor_comm (sampleKey : ℕ → ProbComp (List Bool)) {s : KEMState}
    (q : KEMBackQ) :
    (s.onBackdoor sampleKey q).eval.map (fun (r, s') => (r, stripKEM s')) =
      PMF.pure ((stripKEM s).stripBackdoor q) := by
  dsimp only [KEMState.onBackdoor, KEMState.stripBackdoor, stripKEM]
  cases q with
  | readPending0 =>
    rcases hp : s.pending0 with _ | (_ | c) <;> simp [hp]
    simp only [stripKEM_lookup_isSome]
    split_ifs <;> simp [hp]
  | readPending1 => simp
  | deliverKeyGen pk => split_ifs <;> simp
  | deliverDecap k? =>
    rcases hp : s.pending0 with _ | (_ | c) <;> simp [hp]
    simp only [stripKEM_lookup_isSome]
  | deliverEncap c kAdv =>
    rcases hp : s.pending1 with _ | pk' <;>
      simp only [hp, ProbComp.eval_pure, PMF.pure_map, stripKEM_lookup_isSome]
    have hmc (p : PMF (List Bool)) (a : KEMBackR × KEMState) :
        p.map (fun _ => a) = PMF.pure a := PMF.map_const p a
    split_ifs <;> simp [hp, ProbComp.eval_pure, PMF.map_comp, Function.comp_def, hmc]

private theorem closeEval_execMachine_real_map_fst_eq_strip
    (sampleKey : ℕ → ProbComp (List Bool)) {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA : (A κ ∅).State) (s : KEMState) (hrd : s.Inv sampleKey κ ∅) :
    (Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey
      (fun q s => s.onBackdoor sampleKey q)).toProtocol A κ ∅).runFrom prog (sA, s))).map
        Prod.fst =
      (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom prog
        (sA, stripKEM s))).map Prod.fst := by
  dsimp only [kemHiddenFunctionality, kemStripFun]
  let onIn : Fin 2 → KEMInput → StateT KEMState ProbComp (Option KEMHiddenOutput) :=
    fun i x s => pure ((s.onInput i x).1.map KEMOutput.mask, (s.onInput i x).2)
  let onBkR : KEMBackQ → StateT KEMState ProbComp KEMBackR := fun q s => s.onBackdoor sampleKey q
  let onBkS : KEMBackQ → StateT KEMState ProbComp KEMBackR := fun q s => pure (s.stripBackdoor q)
  erw [closeEval_execMachine_mk_runFrom, closeEval_execMachine_mk_runFrom]
  refine ProbOracleComp.runWith_map_fst_of_invariant
    (mkExecOracle onIn onBkR A κ) (mkExecOracle onIn onBkS A κ)
    (fun (sA', s') => (sA', stripKEM s')) (fun (_, s') => s'.Inv sampleKey κ ∅)
    (fun q ⟨sA', s'⟩ hinv' _ ⟨_, s''⟩ hstep => by
      rcases q with ⟨i, x⟩ | advQ
      · simp only [mkExecOracle, onIn, StateT.run, ProbComp.eval_pure, PMF.pure_map,
          PMF.mem_support_pure_iff] at hstep
        rcases hstep with ⟨⟩
        exact hinv'.onInput i x
      · simp only [mkExecOracle, PMF.mem_support_map_iff, Prod.exists] at hstep
        rcases hstep with ⟨_, _, _, hrun, ⟨⟩⟩
        exact ProbOracleComp.runWith_invariant _ _ (fun _ _ hs' _ _ hr =>
          kemState_inv_netOracle sampleKey hs' hr) _ s' hinv' _ _ hrun)
    (fun q ⟨sA', s'⟩ hinv' => by
      rcases q with ⟨i, x⟩ | advQ
      · simp only [mkExecOracle, onIn, StateT.run, ProbComp.eval_pure, PMF.pure_map]
        have hcomm := stripKEM_onInput_comm s' i x
        simp only [Prod.mk.injEq] at hcomm
        rw [hcomm.1, hcomm.2]
      · dsimp only [mkExecOracle]
        have hnet := ProbOracleComp.runWith_map_state_of_invariant (execNetOracle onBkR)
          (execNetOracle onBkS) stripKEM (fun s => s.Inv sampleKey κ ∅)
          (fun _ _ hs' _ _ hr => kemState_inv_netOracle sampleKey hs' hr)
          (fun nq s' _ => by
            rcases nq with ⟨i, x⟩ | bq
            · simp [execNetOracle, PMF.pure_map]
            · dsimp only [execNetOracle, onBkR, onBkS, StateT.run]
              simpa [PMF.map_comp, Function.comp_def, ProbComp.eval_pure, PMF.pure_map] using
                congrArg (PMF.map fun (r, s'') =>
                  ((Sum.inr r : RoutedNetR KEMHiddenOutput KEMBackR), s''))
                  (stripKEM_onBackdoor_comm sampleKey (s := s') bq))
          (((A κ ∅).handle advQ).run sA') s' hinv'
        simpa [PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map fun ((r, sA''), s'') => (r, (sA'', s''))) hnet)
    prog (sA, s) hrd

private theorem kemShadow_inv_of_runFrom {κ : ℕ} {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (prog : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) α)
    (sA₀ : (A κ ∅).State) {a : α} {sA₁ : (A κ ∅).State} {sh₁ : KEMShadowState}
    (hch : (a, (sA₁, sh₁)) ∈ (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
      prog (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).support) :
    KEMShadowInv κ sh₁ := by
  have hinv₀ : KEMShadowInv κ { kem := { secParam := κ, receiverCorrupt := false } } :=
    ⟨rfl, rfl, (fun h => nomatch h), (fun _ h => nomatch h)⟩
  refine execMachine_invariant_of_mem_support_runFrom kemShadowFun.toProtocol A κ ∅
    (fun a b => KEMShadowInv κ a → KEMShadowInv κ b) (fun _ h => h) (fun hab hbc h => hbc (hab h))
    (fun q₀ s' r hr hs' => ?_) prog (sA₀, _) hch hinv₀
  rcases q₀ with ⟨i, x⟩ | bq
  · dsimp only [IdealFunctionality.toProtocol, kemShadowFun] at hr
    erw [Machine.closeEval_sample, StateT.run, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hr
    cases hr; exact hs'.input i x
  · dsimp only [IdealFunctionality.toProtocol, kemShadowFun] at hr
    erw [Machine.closeEval_sample, StateT.run, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hr
    cases hr; exact hs'.backdoor bq

private theorem kemStateDist_inv {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {sh : KEMShadowState} (hinv : KEMShadowInv κ sh)
    {s : KEMState} (hs : s ∈ (kemStateDist sampleKey sh).support) :
    s.Inv sampleKey κ ∅ := by
  supp_cases hs [kemStateDist] with ⟨tbl, htbl, rfl⟩
  exact ⟨hinv.secParam_eq, hinv.corrupt_eq,
    (fun c k hlk => hinv.secParam_eq ▸ resampleTable_lookup_mem_support htbl c k hlk),
    (fun h => nomatch h),
    fun c hc => (resampleTable_isSome htbl c).trans (hinv.ready0_decap c hc)⟩

private theorem kemStateDist_stripKEM {sampleKey : ℕ → ProbComp (List Bool)}
    {sh : KEMShadowState} {s : KEMState} (hs : s ∈ (kemStateDist sampleKey sh).support) :
    stripKEM s = stripKEM sh.kem := by
  supp_cases hs [kemStateDist] with ⟨tbl, htbl, rfl⟩
  dsimp only [stripKEM]
  congr 1
  · split_ifs
    · cases sh.kem.ready1 <;> rfl
    · cases sh.kem.ready1 <;> rfl
  · exact resampleTable_map_strip htbl

private theorem kemChallengeGame_eq_shadow (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) (b : Bool) :
    kemChallengeGame sampleKey (fun q s => s.onBackdoor sampleKey q) b A z D κ =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
          (D.choose κ z) (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).bind
          fun (c, (sA₁, sh₁)) =>
            (if (sh₁.kem.table.lookup c).isSome then (sampleKey κ).eval.map some
             else PMF.pure none).bind fun kChal? =>
              (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom
                (D.distinguish κ z kChal?) (sA₁, stripKEM sh₁.kem))).map Prod.fst := by
  let sh₀ : KEMShadowState := { kem := { secParam := κ, receiverCorrupt := false } }
  have hinv₀ : KEMShadowInv κ sh₀ := ⟨rfl, rfl, (fun h => nomatch h), (fun _ h => nomatch h)⟩
  have hsh : kemStateDist sampleKey sh₀ = PMF.pure sh₀.kem := by
    simp [kemStateDist, resampleTable, sh₀]
  dsimp only [kemChallengeGame]
  erw [bind_execMachine_kemHidden_init]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sA₀ _ => ?_
  have hph1 := (runFrom_execMachine_kemStateDist sampleKey A (D.choose κ z) sA₀ sh₀ hinv₀).symm
  rw [hsh, PMF.pure_bind] at hph1
  erw [hph1, PMF.bind_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨c, sA₁, sh₁⟩ hch => ?_
  have hinv₁ := kemShadow_inv_of_runFrom A (D.choose κ z) sA₀ hch
  erw [PMF.bind_map]
  let stripRun : Option (List Bool) → PMF Bool := fun k? =>
    (Machine.closeEval ((execMachine kemStripFun.toProtocol A κ ∅).runFrom
      (D.distinguish κ z k?) (sA₁, stripKEM sh₁.kem))).map Prod.fst
  let kDist (s₁ : KEMState) : PMF (Option (List Bool)) :=
    match s₁.table.lookup c with
    | none => PMF.pure none
    | some k => if b then (sampleKey κ).eval.map some else PMF.pure (some k)
  trans (kemStateDist sampleKey sh₁).bind fun s₁ => (kDist s₁).bind stripRun
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun k? _ => ?_
    dsimp only [stripRun]
    rw [← kemStateDist_stripKEM hs₁]
    exact closeEval_execMachine_real_map_fst_eq_strip sampleKey A (D.distinguish κ z k?)
      sA₁ s₁ (kemStateDist_inv hinv₁ hs₁)
  · cases b
    · simp only [kDist, Bool.false_eq_true, ↓reduceIte, kemStateDist, PMF.bind_map]
      have hlk : ∀ (k? : Option (List Bool)),
          (match k? with | none => PMF.pure none | some k => PMF.pure (some k)).bind stripRun =
            stripRun k? := by rintro (_ | k) <;> exact PMF.pure_bind _ _
      simp only [hlk]
      change (resampleTable sampleKey sh₁.kem.secParam sh₁.kem.table).bind
        (stripRun ∘ fun tbl => tbl.lookup c) = _
      erw [← PMF.bind_map, hinv₁.secParam_eq, resampleTable_lookup_eq]
    · simp only [kDist, ↓reduceIte, kemStateDist, PMF.bind_map]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun tbl htbl => ?_).trans
        (PMF.bind_const _ _)
      have hsome := resampleTable_isSome htbl c
      cases hlt : tbl.lookup c <;> simp [hlt, ← hsome, stripRun]

/-- **Zero-error adaptive-handle secrecy for `fkem`.** At `C = ∅`, for every `sampleKey`,
adversary `A`, two-phase distinguisher `D : KEMChallengeEnv AdvQ AdvR`, `κ`, and `z`, the real
and fresh challenge games have identical distributions. -/
theorem kemChallengeGame_eq (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool) (D : KEMChallengeEnv AdvQ AdvR) (κ : ℕ) :
    kemChallengeGame sampleKey (fun q s => s.onBackdoor sampleKey q) false A z D κ =
      kemChallengeGame sampleKey (fun q s => s.onBackdoor sampleKey q) true A z D κ :=
  (kemChallengeGame_eq_shadow sampleKey A z D κ false).trans
    (kemChallengeGame_eq_shadow sampleKey A z D κ true).symm

/-- **Concrete `0`-error challenge indistinguishability (`Game.IndistinguishableWithin`).** At
`C = ∅`, for every `sampleKey`, adversary `A`, auxiliary input `z`, `{Resource : Type*}`, and
`Within`, real and fresh challenge executions of `kemHiddenFunctionality` are indistinguishable
with error `0`. -/
theorem fkem_challenge_indistinguishableWithin {Resource : Type*}
    (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR) (z : List Bool)
    (Within : ℕ → Resource → KEMChallengeEnv AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (kemChallengeGame sampleKey (fun q s => s.onBackdoor sampleKey q) false A z)
      (kemChallengeGame sampleKey (fun q s => s.onBackdoor sampleKey q) true A z)
      Within (fun _ _ => 0) :=
  fun κ _ D _ => by
    dsimp only
    rw [kemChallengeGame_eq sampleKey A z D κ, Game.advantage_self]

private theorem kemGuessGame_eq_shadow (sampleKey : ℕ → ProbComp (List Bool)) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR) (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) :
    kemGuessGame sampleKey (fun q s => s.onBackdoor sampleKey q) A z G κ =
      ((A κ ∅).init.eval).bind fun sA₀ =>
        (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
          (G κ z) (sA₀, { kem := { secParam := κ, receiverCorrupt := false } }))).bind
          fun ((c, guess), (_, sh₁)) =>
            if (sh₁.kem.table.lookup c).isSome then
              (sampleKey κ).eval.map fun k => decide (k = guess)
            else PMF.pure false := by
  let sh₀ : KEMShadowState := { kem := { secParam := κ, receiverCorrupt := false } }
  have hinv₀ : KEMShadowInv κ sh₀ := ⟨rfl, rfl, (fun h => nomatch h), (fun _ h => nomatch h)⟩
  have hsh : kemStateDist sampleKey sh₀ = PMF.pure sh₀.kem := by
    simp [kemStateDist, resampleTable, sh₀]
  dsimp only [kemGuessGame]
  erw [bind_execMachine_kemHidden_init]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun sA₀ _ => ?_
  have hph := (runFrom_execMachine_kemStateDist sampleKey A (G κ z) sA₀ sh₀ hinv₀).symm
  rw [hsh, PMF.pure_bind] at hph
  erw [hph, PMF.map_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _
    fun (p : (List Bool × List Bool) × ((A κ ∅).State × KEMShadowState)) hch => ?_
  rcases p with ⟨⟨c, guess⟩, sA₁, sh₁⟩
  have hinv₁ := kemShadow_inv_of_runFrom A (G κ z) sA₀ hch
  dsimp only [kemStateDist]; erw [PMF.map_comp, PMF.map_comp]
  change (resampleTable sampleKey sh₁.kem.secParam sh₁.kem.table).map
    (fun tbl => decide (tbl.lookup c = some guess)) = _
  rw [hinv₁.secParam_eq]
  have hres := resampleTable_lookup_eq sampleKey κ sh₁.kem.table c
  have hmap : (resampleTable sampleKey κ sh₁.kem.table).map
      (fun tbl => decide (tbl.lookup c = some guess)) =
      ((resampleTable sampleKey κ sh₁.kem.table).map
        (fun tbl => tbl.lookup c)).map (fun k? => decide (k? = some guess)) := by
    rw [PMF.map_comp]; rfl
  rw [hmap, hres]
  split_ifs <;> simp [PMF.map_comp, Function.comp_def]

/-- **Per-atom guessing bound for `kemGuessGame`.** If every key `k` has probability at most `ε κ`
under `(sampleKey κ).eval`, then for any `A`, `G`, and `z`, the guessing success probability at
`C = ∅` is at most `ε κ`. -/
theorem succProbability_kemGuessGame_le (sampleKey : ℕ → ProbComp (List Bool))
    (ε : ℕ → ℝ≥0) (hBound : ∀ κ k, (sampleKey κ).eval k ≤ (ε κ : ℝ≥0∞))
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (G : ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool))
    (κ : ℕ) :
    Game.succProbability
      (kemGuessGame sampleKey (fun q s => s.onBackdoor sampleKey q) A z G κ) ≤ ε κ := by
  have hle :
      (kemGuessGame sampleKey (fun q s => s.onBackdoor sampleKey q) A z G κ) true ≤
        (ε κ : ℝ≥0∞) := by
    rw [kemGuessGame_eq_shadow sampleKey A z G κ, ← PMF.bind_bind, PMF.bind_apply]
    let μ := ((A κ ∅).init.eval).bind fun sA₀ =>
      (Machine.closeEval ((execMachine kemShadowFun.toProtocol A κ ∅).runFrom
        (G κ z) (sA₀, { kem := { secParam := κ, receiverCorrupt := false } })))
    calc ∑' a, μ a * (match a with
          | ((c, guess), (_, sh₁)) =>
            if (sh₁.kem.table.lookup c).isSome then
              (sampleKey κ).eval.map fun k => decide (k = guess)
            else PMF.pure false) true
        ≤ ∑' p, μ p * (ε κ : ℝ≥0∞) := by
          refine tsum_le_tsum fun ⟨⟨c, guess⟩, sA₁, sh₁⟩ => ?_
          gcongr; dsimp only
          split_ifs
          · have : ((sampleKey κ).eval.map fun k => decide (k = guess)) true =
                (sampleKey κ).eval guess := by
              rw [PMF.map_apply, tsum_eq_single guess (fun k hk => by simp [hk])]
              simp
            simpa [this] using hBound κ guess
          · simp
      _ = (∑' p, μ p) * (ε κ : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = (ε κ : ℝ≥0∞) := by rw [μ.tsum_coe, one_mul]
  exact ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans hle)

/-- **Concrete key-guessing bound (`Game.SuccWithin`) for general `sampleKey`.** At `C = ∅`,
whenever every atom under `(sampleKey κ).eval` has probability at most `ε κ`, `kemGuessGame`
satisfies `Game.SuccWithin` with bound `fun κ _ => ε κ` over arbitrary `{Resource : Type*}` and
`Within`. -/
theorem fkem_guess_succWithin {Resource : Type*} (sampleKey : ℕ → ProbComp (List Bool))
    (ε : ℕ → ℝ≥0) (hBound : ∀ κ k, (sampleKey κ).eval k ≤ (ε κ : ℝ≥0∞))
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool →
        ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool)) →
      Prop) :
    Game.SuccWithin (kemGuessGame sampleKey (fun q s => s.onBackdoor sampleKey q) A z)
      Within (fun κ _ => ε κ) :=
  fun κ _ G _ => succProbability_kemGuessGame_le sampleKey ε hBound A z G κ

/-- **Concrete key-guessing bound for `fkemUniform keyLen`.** At `C = ∅`, any environment-
adversary guessing a `keyLen κ`-bit key under `kemGuessGame` succeeds with probability at most
`((2 : ℝ≥0) ^ keyLen κ)⁻¹`, over arbitrary `{Resource : Type*}`, `A`, `Within`, and `z`. -/
theorem fkemUniform_guess_succWithin {Resource : Type*} (keyLen : ℕ → ℕ)
    {AdvQ AdvR : Type} (A : ExecAdversary 2 KEMInput KEMHiddenOutput KEMBackQ KEMBackR AdvQ AdvR)
    (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool →
        ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput AdvQ AdvR) (List Bool × List Bool)) →
      Prop) :
    Game.SuccWithin
      (kemGuessGame (fun κ => BitString.uniformBits (keyLen κ))
        (fun q s => s.onBackdoor (fun κ => BitString.uniformBits (keyLen κ)) q) A z)
      Within (fun κ _ => ((2 : ℝ≥0) ^ keyLen κ)⁻¹) := by
  refine fkem_guess_succWithin _ (fun κ => ((2 : ℝ≥0) ^ keyLen κ)⁻¹) (fun κ k => ?_) A z Within
  rw [BitString.eval_uniformBits]
  refine (BitString.uniformList_apply_le (keyLen κ) k).trans_eq ?_
  rw [one_div, ENNReal.coe_inv (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat]

/-! ### Leaky backdoor and sharp minimal-query separations -/

/-- Broken backdoor handler for `fkem`: `.readPending1` leaks the most recently recorded honest
session key `s.table.head?.map Prod.snd` via `.pending1`. -/
@[expose] def kemLeakyBackdoor (sampleKey : ℕ → ProbComp (List Bool)) (q : KEMBackQ)
    (s : KEMState) : ProbComp (KEMBackR × KEMState) :=
  match q with
  | .readPending1 => pure (.pending1 (s.table.head?.map Prod.snd), s)
  | q => s.onBackdoor sampleKey q

private theorem closeEval_execMachine_hidden_prefix (sampleKey : ℕ → ProbComp (List Bool))
    (onBack : KEMBackQ → KEMState → ProbComp (KEMBackR × KEMState))
    (hon : ∀ q s, q ≠ .readPending1 → onBack q s = s.onBackdoor sampleKey q)
    (κ : ℕ) {α : Type}
    (cont : ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput
      (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR)) α) :
    Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey onBack).toProtocol
      (dummyAdversary 2 _ _) κ ∅).runFrom (do
        let _ ← queryParty 0 .keyGen
        let _ ← queryAdv (.inr (.deliverKeyGen [false]))
        let _ ← queryParty 1 (.encap [false])
        let _ ← queryAdv (.inr (.deliverEncap [false] []))
        cont) (PUnit.unit, { secParam := κ, receiverCorrupt := false })) =
      (sampleKey κ).eval.bind fun k =>
        Machine.closeEval ((execMachine (kemHiddenFunctionality sampleKey onBack).toProtocol
          (dummyAdversary 2 _ _) κ ∅).runFrom cont (PUnit.unit, {
            secParam := κ, receiverCorrupt := false, pk := some [false],
            ready0 := some (.publicKey [false]), ready1 := some ([false], k),
            table := [([false], k)] })) := by
  let F := kemHiddenFunctionality sampleKey onBack
  have hdk : (F.onBackdoor (.deliverKeyGen [false])).run
      { secParam := κ, receiverCorrupt := false, pending0 := some .keyGen } =
      pure (.ack, {
        secParam := κ, receiverCorrupt := false, pk := some [false],
        ready0 := some (.publicKey [false]) }) := by
    simp [F, kemHiddenFunctionality, hon (.deliverKeyGen [false]) _ (by decide),
      KEMState.onBackdoor, StateT.run]
  have hde : (F.onBackdoor (.deliverEncap [false] [])).run
      { secParam := κ, receiverCorrupt := false, pk := some [false],
        ready0 := some (.publicKey [false]), pending1 := some [false] } =
      (sampleKey κ >>= fun k => pure (.ack, {
        secParam := κ, receiverCorrupt := false, pk := some [false],
        ready0 := some (.publicKey [false]), ready1 := some ([false], k),
        table := [([false], k)] })) := by
    simp [F, kemHiddenFunctionality, hon (.deliverEncap [false] []) _ (by decide),
      KEMState.onBackdoor, StateT.run]
  erw [closeEval_execMachine_dummy_inl F κ _ (fun _ _ _ => rfl) 0 .keyGen,
    closeEval_execMachine_dummy_inr_pure F κ _ _ hdk,
    closeEval_execMachine_dummy_inl F κ _ (fun _ _ _ => rfl) 1 (.encap [false]),
    closeEval_execMachine_dummy_inr_bind F κ (.deliverEncap [false] []) _ (sampleKey κ) _ hde]

/-- `5`-query guessing attack against `kemLeakyBackdoor`: establishes `pk`, encapsulates on
handle `[false]`, reads the leaked key via `.readPending1`, and returns `([false], k)`. -/
@[expose] def kemLeakyGuessAttack :
    ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput
        (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR))
        (List Bool × List Bool) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (.deliverEncap [false] []))
    let r ← queryAdv (.inr .readPending1)
    let k := match r with
      | .inr (.pending1 (some k)) => k
      | _ => []
    pure ([false], k)

/-- `kemLeakyGuessAttack` makes at most `5` oracle queries. -/
theorem kemLeakyGuessAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (kemLeakyGuessAttack κ z).IsQueryBounded 5 := by
  unfold kemLeakyGuessAttack
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Against `kemLeakyBackdoor`, `kemLeakyGuessAttack` recovers the honest encapsulated key with
probability `1` for every `sampleKey` and `κ`. -/
theorem succProbability_kemLeakyGuessAttack_eq_one (sampleKey : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z : List Bool) :
    Game.succProbability (kemGuessGame sampleKey (kemLeakyBackdoor sampleKey)
      (dummyAdversary 2 _ _) z kemLeakyGuessAttack κ) = 1 := by
  let F := kemHiddenFunctionality sampleKey (kemLeakyBackdoor sampleKey)
  have hhon : ∀ q s, q ≠ .readPending1 →
      kemLeakyBackdoor sampleKey q s = s.onBackdoor sampleKey q := fun q s hq => by
    cases q <;> first | exact absurd rfl hq | rfl
  have hrun : kemGuessGame sampleKey (kemLeakyBackdoor sampleKey)
      (dummyAdversary 2 _ _) z kemLeakyGuessAttack κ = PMF.pure true := by
    dsimp only [kemGuessGame, kemLeakyGuessAttack]
    rw [bind_execMachine_kemHidden_init]
    dsimp only [dummyAdversary, Machine.id]
    erw [ProbComp.eval_pure, PMF.pure_bind,
      closeEval_execMachine_hidden_prefix sampleKey _ hhon κ, PMF.map_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans
      (PMF.bind_const _ _)
    have hrp : (F.onBackdoor .readPending1).run
        { secParam := κ, receiverCorrupt := false, pk := some [false],
          ready0 := some (.publicKey [false]), ready1 := some ([false], k),
          table := [([false], k)] } =
        pure (.pending1 (some k), {
          secParam := κ, receiverCorrupt := false, pk := some [false],
          ready0 := some (.publicKey [false]), ready1 := some ([false], k),
          table := [([false], k)] }) := rfl
    erw [closeEval_execMachine_dummy_inr_pure F κ .readPending1 _ hrp,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp
  simp [hrun, Game.succProbability]

/-- Two-phase (`4` + `1` query) challenge distinguisher against `kemLeakyBackdoor`: `choose`
encapsulates on handle `[false]`, and `distinguish` reads `.readPending1` and checks equality with
`kChal?`. -/
@[expose] def kemLeakyChallengeAttack :
    KEMChallengeEnv (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR) where
  choose _ _ := do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (.deliverEncap [false] []))
    pure [false]
  distinguish _ _ kChal? := do
    let r ← queryAdv (.inr .readPending1)
    match kChal?, r with
    | some k, .inr (.pending1 (some k')) => pure (decide (k = k'))
    | _, _ => pure false

/-- `kemLeakyChallengeAttack.choose` makes at most `4` oracle queries. -/
theorem kemLeakyChallengeAttack_choose_isQueryBounded (κ : ℕ) (z : List Bool) :
    (kemLeakyChallengeAttack.choose κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- `kemLeakyChallengeAttack.distinguish` makes at most `1` oracle query. -/
theorem kemLeakyChallengeAttack_distinguish_isQueryBounded (κ : ℕ) (z : List Bool)
    (kChal? : Option (List Bool)) :
    (kemLeakyChallengeAttack.distinguish κ z kChal?).IsQueryBounded 1 := by
  dsimp only [kemLeakyChallengeAttack]
  refine (ProbOracleComp.IsQueryBounded.query _).bind (m := 0) fun r => ?_
  cases kChal? <;> rcases r with _ | (_ | (_ | k)) <;> exact .pure _ 0

private theorem kemLeakyChallengeAttack_game_eval (sampleKey : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z : List Bool) (b : Bool) :
    kemChallengeGame sampleKey (kemLeakyBackdoor sampleKey) b
      (dummyAdversary 2 _ _) z kemLeakyChallengeAttack κ =
      if b then (sampleKey κ).eval.bind fun k => (sampleKey κ).eval.map fun k' => decide (k' = k)
      else PMF.pure true := by
  let F := kemHiddenFunctionality sampleKey (kemLeakyBackdoor sampleKey)
  have hhon : ∀ q s, q ≠ .readPending1 →
      kemLeakyBackdoor sampleKey q s = s.onBackdoor sampleKey q := fun q s hq => by
    cases q <;> first | exact absurd rfl hq | rfl
  have hdis : ∀ k k' : List Bool,
      (Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom
        (kemLeakyChallengeAttack.distinguish κ z (some k'))
        (PUnit.unit, {
          secParam := κ, receiverCorrupt := false, pk := some [false],
          ready0 := some (.publicKey [false]), ready1 := some ([false], k),
          table := [([false], k)] }))).map Prod.fst =
      PMF.pure (decide (k' = k)) := by
    intro k k'
    have hrp : (F.onBackdoor .readPending1).run
        { secParam := κ, receiverCorrupt := false, pk := some [false],
          ready0 := some (.publicKey [false]), ready1 := some ([false], k),
          table := [([false], k)] } =
        pure (.pending1 (some k), {
          secParam := κ, receiverCorrupt := false, pk := some [false],
          ready0 := some (.publicKey [false]), ready1 := some ([false], k),
          table := [([false], k)] }) := rfl
    dsimp only [kemLeakyChallengeAttack]
    change (Machine.closeEval ((execMachine F.toProtocol (dummyAdversary 2 _ _) κ ∅).runFrom
      (queryAdv (.inr .readPending1) >>= fun r => match some k', r with
        | some k_1, Sum.inr (KEMBackR.pending1 (some k'')) => pure (decide (k_1 = k''))
        | _, _ => pure false)
      (PUnit.unit, {
        secParam := κ, receiverCorrupt := false, pk := some [false],
        ready0 := some (.publicKey [false]), ready1 := some ([false], k),
        table := [([false], k)] }))).map Prod.fst = _
    erw [closeEval_execMachine_dummy_inr_pure F κ .readPending1 _ hrp,
      Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  dsimp only [F] at hdis
  dsimp only [kemChallengeGame, kemLeakyChallengeAttack]
  rw [bind_execMachine_kemHidden_init]
  dsimp only [dummyAdversary, Machine.id]
  erw [ProbComp.eval_pure, PMF.pure_bind,
    closeEval_execMachine_hidden_prefix sampleKey _ hhon κ (pure [false]), PMF.bind_bind]
  cases b
  · refine (Probability.PMF.bind_congr_on_support _ _ _ fun k _ => ?_).trans (PMF.bind_const _ _)
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
    simp only [List.lookup_cons, beq_self_eq_true, Bool.false_eq_true, ite_false, PMF.pure_bind]
    erw [hdis k k]; simp
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_bind]
    simp only [List.lookup_cons, beq_self_eq_true, ite_true, PMF.bind_map]
    change ((sampleKey κ).eval.bind fun k' => (Machine.closeEval ((execMachine F.toProtocol
      (dummyAdversary 2 _ _) κ ∅).runFrom (kemLeakyChallengeAttack.distinguish κ z (some k'))
      _)).map Prod.fst) = (sampleKey κ).eval.bind fun k' => PMF.pure (decide (k' = k))
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k' _ => ?_
    exact hdis k k'

/-- Against `kemLeakyBackdoor`, `kemLeakyChallengeAttack` distinguishes real from fresh challenge
keys with exact advantage `1 - Pr[kReal = kFresh]`. -/
theorem advantage_kemLeakyChallengeAttack_eq (sampleKey : ℕ → ProbComp (List Bool))
    (κ : ℕ) (z : List Bool) :
    Game.advantage
      (kemChallengeGame sampleKey (kemLeakyBackdoor sampleKey) false
        (dummyAdversary 2 _ _) z kemLeakyChallengeAttack κ)
      (kemChallengeGame sampleKey (kemLeakyBackdoor sampleKey) true
        (dummyAdversary 2 _ _) z kemLeakyChallengeAttack κ) =
      1 - (((sampleKey κ).eval.bind fun k =>
        (sampleKey κ).eval.map fun k' => decide (k' = k)) true).toNNReal := by
  rw [kemLeakyChallengeAttack_game_eval sampleKey κ z false,
    kemLeakyChallengeAttack_game_eval sampleKey κ z true]
  simp only [Bool.false_eq_true, ↓reduceIte, Game.advantage, Game.succProbability, PMF.pure_apply,
    ENNReal.toNNReal_one]
  rw [NNReal.nnDist_eq, tsub_eq_zero_iff_le.mpr (Game.succProbability_le_one _),
    max_eq_left zero_le]

/-- Lower bound on `kemLeakyChallengeAttack`'s distinguishing advantage: if every key under
`(sampleKey κ).eval` has probability at most `ε κ`, then `1 - ε κ ≤ advantage`. -/
theorem advantage_kemLeakyChallengeAttack_ge (sampleKey : ℕ → ProbComp (List Bool))
    (ε : ℕ → ℝ≥0) (hBound : ∀ κ k, (sampleKey κ).eval k ≤ (ε κ : ℝ≥0∞))
    (κ : ℕ) (z : List Bool) :
    1 - ε κ ≤ Game.advantage
      (kemChallengeGame sampleKey (kemLeakyBackdoor sampleKey) false
        (dummyAdversary 2 _ _) z kemLeakyChallengeAttack κ)
      (kemChallengeGame sampleKey (kemLeakyBackdoor sampleKey) true
        (dummyAdversary 2 _ _) z kemLeakyChallengeAttack κ) := by
  rw [advantage_kemLeakyChallengeAttack_eq sampleKey κ z]
  refine tsub_le_tsub_left (ENNReal.coe_le_coe.mp (ENNReal.coe_toNNReal_le_self.trans ?_)) 1
  rw [PMF.bind_apply]
  calc ∑' k, (sampleKey κ).eval k * ((sampleKey κ).eval.map fun k' => decide (k' = k)) true
      ≤ ∑' k, (sampleKey κ).eval k * (ε κ : ℝ≥0∞) := by
        refine tsum_le_tsum fun k => ?_
        gcongr
        have : ((sampleKey κ).eval.map fun k' => decide (k' = k)) true = (sampleKey κ).eval k := by
          rw [PMF.map_apply, tsum_eq_single k (fun x hx => by simp [hx])]
          simp
        simpa [this] using hBound κ k
    _ = (∑' k, (sampleKey κ).eval k) * (ε κ : ℝ≥0∞) := ENNReal.tsum_mul_right
    _ = (ε κ : ℝ≥0∞) := by rw [PMF.tsum_coe, one_mul]

/-- `4`-query constant-guess baseline attack against `fkem`: establishes `pk`, triggers an honest
encapsulation on handle `[false]`, and outputs guess `([false], k₀)`. -/
@[expose] def kemConstGuessAttack (k₀ : List Bool) :
    ℕ → List Bool →
      ProbOracleComp (execSpec 2 KEMInput KEMHiddenOutput
        (RoutedNetQ 2 KEMInput KEMBackQ) (RoutedNetR KEMHiddenOutput KEMBackR))
        (List Bool × List Bool) :=
  fun _ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (.inr (.deliverKeyGen [false]))
    let _ ← queryParty 1 (.encap [false])
    let _ ← queryAdv (.inr (.deliverEncap [false] []))
    pure ([false], k₀)

/-- `kemConstGuessAttack k₀` makes at most `4` oracle queries. -/
theorem kemConstGuessAttack_isQueryBounded (k₀ : List Bool) (κ : ℕ) (z : List Bool) :
    (kemConstGuessAttack k₀ κ z).IsQueryBounded 4 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0

/-- Exact baseline guessing probability against honest `fkem`: `kemConstGuessAttack k₀` succeeds
with probability `((sampleKey κ).eval k₀).toNNReal`. -/
theorem succProbability_kemConstGuessAttack_eq (sampleKey : ℕ → ProbComp (List Bool))
    (k₀ : List Bool) (κ : ℕ) (z : List Bool) :
    Game.succProbability (kemGuessGame sampleKey (fun q s => s.onBackdoor sampleKey q)
      (dummyAdversary 2 _ _) z (kemConstGuessAttack k₀) κ) =
      ((sampleKey κ).eval k₀).toNNReal := by
  have hrun : kemGuessGame sampleKey (fun q s => s.onBackdoor sampleKey q)
      (dummyAdversary 2 _ _) z (kemConstGuessAttack k₀) κ =
      (sampleKey κ).eval.map fun k => decide (k = k₀) := by
    dsimp only [kemGuessGame, kemConstGuessAttack]
    rw [bind_execMachine_kemHidden_init]
    dsimp only [dummyAdversary, Machine.id]
    erw [ProbComp.eval_pure, PMF.pure_bind,
      closeEval_execMachine_hidden_prefix sampleKey _ (fun _ _ _ => rfl) κ (pure ([false], k₀)),
      PMF.map_bind]
    change ((sampleKey κ).eval.bind _) = (sampleKey κ).eval.bind fun k => PMF.pure (decide (k = k₀))
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
    simp
  rw [hrun, Game.succProbability, PMF.map_apply, tsum_eq_single k₀ (fun k hk => by simp [hk])]
  simp

end Cslib.Crypto.Protocols.UC
