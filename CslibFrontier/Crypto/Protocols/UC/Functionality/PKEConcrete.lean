/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Emulation
public import CslibFrontier.Crypto.Protocols.UC.Functionality.PKE
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete UC Confidentiality and Integrity for Ideal Public-Key Encryption

This module establishes concrete, zero-error resource-indexed UC confidentiality and integrity
bounds for `fpke` (`CslibFrontier.Crypto.Protocols.UC.Functionality.PKE`), complementing
`fpke_isBounded` / `fpke_polyBounded` (`0` oracle calls per activation) and contrasting with
concrete query-bounded breaks against leaky and decrypt-trusting variants:

* **Challenge call budget (`fpkeChallenge_isBounded`, `fpkeChallenge_polyBounded`):** every
  activation of `(fpkeChallenge validMsg dummy b).toProtocol` makes zero oracle calls.
* **Concrete `0`-error confidentiality (`indistinguishableWithin_fpkeChallenge`):** when the
  decryptor `0` is honest (`0 ∉ C`), the two-world L/R challenge functionality
  `fpkeChallenge validMsg dummy b` checks key registration
  (`!s.decryptorCorrupt && s.pk == some pk'`), validity (`validMsg κ m₀ && validMsg κ m₁`), and
  matching leakage (`dummy κ m₀ == dummy κ m₁`) before enqueueing `(pk', m_b)`, and gives
  identically distributed UC views (`exec_fpkeChallenge_eq`, `0` concrete error across every
  adversary `A`, environment `Z`, and resource predicate `Within`).
* **Concrete `0`-error honest-table integrity (`succWithin_pkeForgeGame`):** against `fpke` when
  `0 ∉ C`, once party `0` submits `.decrypt c` for a recorded ciphertext
  (`(s.table.lookup c).isSome`), no backdoor `.deliverDecrypt m?` and no adversary/environment can
  cause `.poll` to output a plaintext other than `s.table.lookup c` (`Game.SuccWithin` with error
  `0`).
* **Concrete finite-query attacks and universal refutations:** `pkeLeakAttack` (`4` queries)
  distinguishes `fpkeLeakyChallenge` (where `readPending1` reveals raw plaintexts) with exact
  advantage `1`, and `pkeForgeAttack` (`7` queries) breaks honest-table integrity against a
  `deliverDecrypt`-trusting functionality with exact success probability `1`. Both refute
  `Game.IndistinguishableWithin` / `Game.SuccWithin` below `1` over arbitrary `{Resource}` and
  `{Within}` admitting the distinguisher.

## Scope and model conventions

These theorems govern ideal-functionality executions in the static-corruption, pull-port UC model
of `CslibFrontier.Crypto.Protocols.UC.Execution`. Computational PPT realization of `fpke` under
IND-CCA2 lives in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Realize`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PKEChallengeInput`, `Cslib.Crypto.Protocols.UC.fpkeChallenge`:
  two-world L/R challenge functionality for honest-decryptor UC PKE confidentiality.
* `Cslib.Crypto.Protocols.UC.fpkeLeakyChallenge`: broken PKE challenge variant whose backdoor
  `readPending1` reveals raw pending plaintexts.
* `Cslib.Crypto.Protocols.UC.pkeForgeGame`: instrumented UC PKE integrity game tracking recorded
  honest decryptor `.decrypt c` requests against `fpke` (and broken `deliverDecrypt`-trusting
  mode).
* `Cslib.Crypto.Protocols.UC.pkeLeakAttack`, `Cslib.Crypto.Protocols.UC.pkeForgeAttack`:
  finite-query concrete UC environments separating ideal `fpke` from broken variants.

## Main results

* `Cslib.Crypto.Protocols.UC.fpkeChallenge_isBounded`,
  `Cslib.Crypto.Protocols.UC.fpkeChallenge_polyBounded`: zero oracle call budget for
  `fpkeChallenge`.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_fpkeChallenge`,
  `Cslib.Crypto.Protocols.UC.indistinguishable_fpkeChallenge`: zero-error UC PKE confidentiality
  when `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.succWithin_pkeForgeGame`: zero-error honest-table decryption integrity
  against `fpke` when `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.not_pkeConfWithin_leaky`,
  `Cslib.Crypto.Protocols.UC.not_pkeForgeWithin_trusting`: universal `Game.IndistinguishableWithin`
  and `Game.SuccWithin` refutations for any `Within` admitting `pkeLeakAttack` / `pkeForgeAttack`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Concrete UC PKE confidentiality (`fpkeChallenge`) -/

/-- Party inputs for the concrete UC PKE confidentiality experiment (`0` generates keys and polls
public keys; `1` submits encryption pairs `(pk', m₀, m₁)` and polls ciphertexts). -/
inductive PKEChallengeInput : Type
  | keyGen
  | encryptPair (pk m₀ m₁ : List Bool)
  | poll
  deriving DecidableEq, Repr

/-- Pure state transition for party inputs to `fpkeChallenge`. -/
def pkeChallengeInput (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool)
    (i : Fin 2) (x : PKEChallengeInput) (s : PKEState) : Option PKEOutput × PKEState :=
  if i = 0 then
    match x with
    | .keyGen =>
      if s.pk.isNone && s.pending0.isNone then (none, { s with pending0 := some .keyGen })
      else (none, s)
    | .poll =>
      match s.ready0 with
      | some (.publicKey pk) => (some (.publicKey pk), s)
      | _ => (none, s)
    | .encryptPair _ _ _ => (none, s)
  else
    match x with
    | .encryptPair pk' m₀ m₁ =>
      if s.pending1.isNone && !s.decryptorCorrupt && (s.pk == some pk') &&
          validMsg s.secParam m₀ && validMsg s.secParam m₁ &&
          (dummy s.secParam m₀ == dummy s.secParam m₁) then
        (none, { s with pending1 := some (pk', if b then m₁ else m₀) })
      else (none, s)
    | .poll => (s.ready1, s)
    | .keyGen => (none, s)

/-- Two-world L/R challenge ideal PKE functionality parameterized by `validMsg`, leakage map
`dummy`, and challenge bit `b`. Encryptor `1` may submit `(pk', m₀, m₁)` whenever `0 ∉ C`,
`pk' = s.pk`, both messages are valid, and `dummy κ m₀ = dummy κ m₁`. -/
def fpkeChallenge (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool) :
    IdealFunctionality 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init κ C := pure { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s := pure (pkeChallengeInput validMsg dummy b i x s)
  onBackdoor q s := (fpke validMsg dummy).onBackdoor q s

/-- `fpkeChallenge` makes zero oracle calls per activation. -/
theorem fpkeChallenge_isBounded (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fpkeChallenge validMsg dummy b).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  change PKEState at s
  have hpure : ∀ {ι : Type} {spec : OracleSpec ι} {α : Type} (a : α),
      OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) (pure a)) 0 :=
    fun a => Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure a 0)
  rcases q with ⟨i, x⟩ | q
  · exact hpure _
  · cases q <;>
      dsimp only [IdealFunctionality.toProtocol, fpkeChallenge, fpke, StateT.run]
    · cases s.pending0 with
      | none => exact hpure _
      | some p =>
        cases p with
        | keyGen => exact hpure _
        | decrypt c => dsimp only; split_ifs <;> exact hpure _
    · cases s.pending1 with
      | none => exact hpure _
      | some pm => dsimp only; split_ifs <;> exact hpure _
    · split_ifs <;> exact hpure _
    · cases s.pending1 <;> exact hpure _
    · cases s.pending0 with
      | none => exact hpure _
      | some p => cases p <;> exact hpure _

/-- `fpkeChallenge` has polynomial call budget `0`. -/
theorem fpkeChallenge_polyBounded (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (b : Bool) :
    (fpkeChallenge validMsg dummy b).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fpkeChallenge_isBounded validMsg dummy b κ C

private def PKEChallengeRel (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (s₀ s₁ : PKEState) : Prop :=
  s₀.secParam = s₁.secParam ∧
    s₀.decryptorCorrupt = false ∧ s₁.decryptorCorrupt = false ∧
    s₀.pk = s₁.pk ∧
    s₀.pending0 = s₁.pending0 ∧
    (∀ c, s₀.pending0 ≠ some (.decrypt c)) ∧
    s₀.ready0 = s₁.ready0 ∧
    s₀.ready1 = s₁.ready1 ∧
    (∀ pk' m₀, s₀.pending1 = some (pk', m₀) →
      ∃ m₁, s₁.pending1 = some (pk', m₁) ∧ s₀.pk = some pk' ∧
        validMsg s₀.secParam m₀ = true ∧ validMsg s₀.secParam m₁ = true ∧
        dummy s₀.secParam m₀ = dummy s₀.secParam m₁) ∧
    (s₀.pending1 = none ↔ s₁.pending1 = none)

private theorem pkeChallengeRel_init (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C) (κ : ℕ) :
    PKEChallengeRel validMsg dummy
      { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) }
      { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) } := by
  have hf : decide ((0 : Fin 2) ∈ C) = false := decide_eq_false hC
  exact ⟨rfl, hf, hf, rfl, rfl, fun c => by simp, rfl, rfl, fun _ _ h => by simp at h, Iff.rfl⟩

private theorem pkeChallenge_input_party0_rel (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {s₀ s₁ : PKEState}
    (hrel : PKEChallengeRel validMsg dummy s₀ s₁) (x : PKEChallengeInput) :
    (pkeChallengeInput validMsg dummy false 0 x s₀).1 =
        (pkeChallengeInput validMsg dummy true 0 x s₁).1 ∧
      PKEChallengeRel validMsg dummy
        (pkeChallengeInput validMsg dummy false 0 x s₀).2
        (pkeChallengeInput validMsg dummy true 0 x s₁).2 := by
  rcases hrel with ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  cases x with
  | keyGen =>
    have hcond : (s₀.pk.isNone && s₀.pending0.isNone) =
        (s₁.pk.isNone && s₁.pending0.isNone) := by rw [hpk, hp0]
    dsimp only [pkeChallengeInput]
    simp only [↓reduceIte]
    cases hc : s₁.pk.isNone && s₁.pending0.isNone with
    | true =>
      have hc0 : (s₀.pk.isNone && s₀.pending0.isNone) = true := hcond.trans hc
      simp only [hc0, ↓reduceIte]
      refine ⟨trivial, hsec, hcor0, hcor1, hpk, rfl, fun _ h => by simp at h,
        hr0, hr1, ?_, hp1n⟩
      intro pk' m₀ hm₀
      obtain ⟨m₁, hm₁, hspk, hv0, hv1, hd⟩ := hp1 pk' m₀ hm₀
      exact ⟨m₁, hm₁, hpk ▸ hspk, hv0, hv1, hd⟩
    | false =>
      have hc0 : (s₀.pk.isNone && s₀.pending0.isNone) = false := hcond.trans hc
      simp only [hc0, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  | poll =>
    dsimp only [pkeChallengeInput]
    simp only [↓reduceIte]
    cases hr : s₀.ready0 with
    | none =>
      have hr' : s₁.ready0 = none := hr0 ▸ hr
      rw [hr']
      exact ⟨rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
    | some r =>
      have hr' : s₁.ready0 = some r := hr0 ▸ hr
      rw [hr']
      cases r <;> exact ⟨rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  | encryptPair _ _ _ =>
    dsimp only [pkeChallengeInput]
    simp only [↓reduceIte]
    exact ⟨trivial, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩

private theorem pkeChallenge_input_party1_rel (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {s₀ s₁ : PKEState}
    (hrel : PKEChallengeRel validMsg dummy s₀ s₁) (x : PKEChallengeInput) :
    (pkeChallengeInput validMsg dummy false 1 x s₀).1 =
        (pkeChallengeInput validMsg dummy true 1 x s₁).1 ∧
      PKEChallengeRel validMsg dummy
        (pkeChallengeInput validMsg dummy false 1 x s₀).2
        (pkeChallengeInput validMsg dummy true 1 x s₁).2 := by
  rcases hrel with ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  cases x with
  | encryptPair pk' m₀ m₁ =>
    have hnone : s₀.pending1.isNone = s₁.pending1.isNone := by
      cases h0 : s₀.pending1 <;> cases h1 : s₁.pending1
      · rfl
      · have hne := hp1n.mp h0
        rw [hne] at h1
        exact absurd h1 (by simp)
      · have hne := hp1n.mpr h1
        rw [hne] at h0
        exact absurd h0 (by simp)
      · rfl
    have hcond : (s₀.pending1.isNone && !s₀.decryptorCorrupt && (s₀.pk == some pk') &&
        validMsg s₀.secParam m₀ && validMsg s₀.secParam m₁ &&
        (dummy s₀.secParam m₀ == dummy s₀.secParam m₁)) =
        (s₁.pending1.isNone && !s₁.decryptorCorrupt && (s₁.pk == some pk') &&
          validMsg s₁.secParam m₀ && validMsg s₁.secParam m₁ &&
          (dummy s₁.secParam m₀ == dummy s₁.secParam m₁)) := by
      rw [hnone, hcor0, hcor1, hpk, hsec]
    dsimp only [pkeChallengeInput]
    simp only [h10, Bool.false_eq_true, ↓reduceIte]
    rw [hcond]
    split_ifs with hok
    · simp only [Bool.and_eq_true, Bool.not_false, hcor1, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨⟨_, hspk⟩, hv0⟩, hv1⟩, hdum⟩
      refine ⟨rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, ?_, ?_⟩
      · intro pk'' a ha
        have hpk_eq : pk'' = pk' := (Prod.mk.inj (Option.some.inj ha)).1.symm
        have ha_eq : a = m₀ := (Prod.mk.inj (Option.some.inj ha)).2.symm
        subst hpk_eq ha_eq
        refine ⟨m₁, rfl, ?_, ?_, ?_, ?_⟩
        · rw [hpk]; exact hspk
        · rw [hsec]; exact hv0
        · rw [hsec]; exact hv1
        · rw [hsec]; exact hdum
      · constructor <;> intro h <;> cases h
    · exact ⟨rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  | poll =>
    dsimp only [pkeChallengeInput]
    simp only [h10, ite_false]
    exact ⟨hr1, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  | keyGen =>
    dsimp only [pkeChallengeInput]
    simp only [h10, ite_false]
    exact ⟨trivial, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩

private theorem pkeChallenge_input_rel (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {s₀ s₁ : PKEState}
    (hrel : PKEChallengeRel validMsg dummy s₀ s₁) (i : Fin 2) (x : PKEChallengeInput) :
    (pkeChallengeInput validMsg dummy false i x s₀).1 =
        (pkeChallengeInput validMsg dummy true i x s₁).1 ∧
      PKEChallengeRel validMsg dummy
        (pkeChallengeInput validMsg dummy false i x s₀).2
        (pkeChallengeInput validMsg dummy true i x s₁).2 := by
  fin_cases i
  · exact pkeChallenge_input_party0_rel validMsg dummy hrel x
  · exact pkeChallenge_input_party1_rel validMsg dummy hrel x

private theorem pkeChallenge_backdoor_deliverKeyGen_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {s₀ s₁ : PKEState}
    (hrel : PKEChallengeRel validMsg dummy s₀ s₁) (pk' : List Bool) :
    ∃ r s₀' s₁', (fpke validMsg dummy).onBackdoor (.deliverKeyGen pk') s₀ = pure (r, s₀') ∧
      (fpke validMsg dummy).onBackdoor (.deliverKeyGen pk') s₁ = pure (r, s₁') ∧
      PKEChallengeRel validMsg dummy s₀' s₁' := by
  rcases hrel with ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  have hcond : (s₀.pk.isNone && (s₀.pending0 == some PKEPending0.keyGen)) =
      (s₁.pk.isNone && (s₁.pending0 == some PKEPending0.keyGen)) := by rw [hpk, hp0]
  cases hc : s₁.pk.isNone && (s₁.pending0 == some PKEPending0.keyGen) with
  | true =>
    have hc0 : (s₀.pk.isNone && (s₀.pending0 == some PKEPending0.keyGen)) = true := hcond.trans hc
    have hpk0_none : s₀.pk = none :=
      Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hc0).1
    dsimp only [fpke]
    simp only [hc, hc0, ↓reduceIte]
    refine ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, rfl, rfl, fun _ h => by simp at h, rfl, hr1,
      ?_, hp1n⟩
    intro pk'' m₀ hm₀
    obtain ⟨_, _, hspk, _, _, _⟩ := hp1 pk'' m₀ hm₀
    exact absurd (hpk0_none.symm.trans hspk) (by simp)
  | false =>
    have hc0 : (s₀.pk.isNone && (s₀.pending0 == some PKEPending0.keyGen)) = false := hcond.trans hc
    dsimp only [fpke]
    simp only [hc, hc0, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩

private theorem pkeChallenge_backdoor_readPending1_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {s₀ s₁ : PKEState}
    (hrel : PKEChallengeRel validMsg dummy s₀ s₁) :
    ∃ r s₀' s₁', (fpke validMsg dummy).onBackdoor .readPending1 s₀ = pure (r, s₀') ∧
      (fpke validMsg dummy).onBackdoor .readPending1 s₁ = pure (r, s₁') ∧
      PKEChallengeRel validMsg dummy s₀' s₁' := by
  rcases hrel with ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  cases h0 : s₀.pending1 with
  | none =>
    have h1 : s₁.pending1 = none := hp1n.mp h0
    dsimp only [fpke]
    simp only [h0, h1]
    exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  | some pm =>
    rcases pm with ⟨pk', m₀⟩
    obtain ⟨m₁, hm₁, hspk, _, _, hdum⟩ := hp1 pk' m₀ h0
    have hspk1 : s₁.pk = some pk' := hpk.symm.trans hspk
    have hdum1 : dummy s₁.secParam m₀ = dummy s₁.secParam m₁ := hsec ▸ hdum
    dsimp only [fpke]
    rw [h0, hm₁]
    simp only [hcor0, hcor1, hspk, hspk1, Bool.not_false, Bool.true_and, beq_self_eq_true,
      ↓reduceIte, hsec, ← hdum1]
    exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩

private theorem pkeChallenge_backdoor_deliverEncrypt_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {s₀ s₁ : PKEState}
    (hrel : PKEChallengeRel validMsg dummy s₀ s₁) (c : List Bool) :
    ∃ r s₀' s₁', (fpke validMsg dummy).onBackdoor (.deliverEncrypt c) s₀ = pure (r, s₀') ∧
      (fpke validMsg dummy).onBackdoor (.deliverEncrypt c) s₁ = pure (r, s₁') ∧
      PKEChallengeRel validMsg dummy s₀' s₁' := by
  rcases hrel with ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  cases h0 : s₀.pending1 with
  | none =>
    have h1 : s₁.pending1 = none := hp1n.mp h0
    dsimp only [fpke]
    simp only [h0, h1]
    exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  | some pm =>
    rcases pm with ⟨pk', m₀⟩
    obtain ⟨m₁, hm₁, _, _, _, _⟩ := hp1 pk' m₀ h0
    dsimp only [fpke]
    simp only [h0, hm₁]
    exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, rfl,
      fun _ _ h => by simp at h, Iff.rfl⟩

private theorem pkeChallenge_backdoor_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {s₀ s₁ : PKEState}
    (hrel : PKEChallengeRel validMsg dummy s₀ s₁) (q : PKEBackQ) :
    ∃ r s₀' s₁', (fpke validMsg dummy).onBackdoor q s₀ = pure (r, s₀') ∧
      (fpke validMsg dummy).onBackdoor q s₁ = pure (r, s₁') ∧
      PKEChallengeRel validMsg dummy s₀' s₁' := by
  rcases hrel with ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  cases q with
  | deliverKeyGen pk' =>
    exact pkeChallenge_backdoor_deliverKeyGen_step validMsg dummy
      ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩ pk'
  | readPending0 =>
    cases hp0_val : s₀.pending0 with
    | none =>
      have hp0_val1 : s₁.pending0 = none := hp0 ▸ hp0_val
      dsimp only [fpke]
      simp only [hp0_val, hp0_val1]
      exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
    | some p =>
      cases p with
      | keyGen =>
        have hp0_val1 : s₁.pending0 = some .keyGen := hp0 ▸ hp0_val
        dsimp only [fpke]
        simp only [hp0_val, hp0_val1]
        exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
      | decrypt c => exact absurd hp0_val (hnd c)
  | readPending1 =>
    exact pkeChallenge_backdoor_readPending1_step validMsg dummy
      ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
  | deliverEncrypt c =>
    exact pkeChallenge_backdoor_deliverEncrypt_step validMsg dummy
      ⟨hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩ c
  | deliverDecrypt m? =>
    cases hp0_val : s₀.pending0 with
    | none =>
      have h1 : s₁.pending0 = none := hp0 ▸ hp0_val
      dsimp only [fpke]
      simp only [hp0_val, h1]
      exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
    | some p =>
      cases p with
      | keyGen =>
        have h1 : s₁.pending0 = some .keyGen := hp0 ▸ hp0_val
        dsimp only [fpke]
        simp only [hp0_val, h1]
        exact ⟨_, _, _, rfl, rfl, hsec, hcor0, hcor1, hpk, hp0, hnd, hr0, hr1, hp1, hp1n⟩
      | decrypt c => exact absurd hp0_val (hnd c)

private theorem pkeChallenge_handle_step {κ : ℕ} {C : Finset (Fin 2)}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (q₀ : (Fin 2 × PKEChallengeInput) ⊕ RoutedNetQ 2 PKEChallengeInput PKEBackQ)
    {s₀ s₁ : PKEState} (hrel : PKEChallengeRel validMsg dummy s₀ s₁)
    {β : Type}
    (k₀ k₁ : protocolSpec 2 PKEChallengeInput PKEOutput
        (RoutedNetQ 2 PKEChallengeInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) q₀ × PKEState →
      ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r s₀' s₁', PKEChallengeRel validMsg dummy s₀' s₁' → k₀ (r, s₀') = k₁ (r, s₁')) :
    (((corruptRouter C ((fpkeChallenge validMsg dummy false).toProtocol κ C)).handle q₀).run s₀ >>=
        k₀) =
      (((corruptRouter C ((fpkeChallenge validMsg dummy true).toProtocol κ C)).handle q₀).run s₁ >>=
        k₁) := by
  rcases q₀ with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem _ _ hi]
      exact hk _ _ _ hrel
    · simp only [corruptRouter_handle_inl_of_notMem _ _ hi, IdealFunctionality.toProtocol,
        fpkeChallenge, StateT.run, ProbOracleComp.sample_pure]
      change pure (pkeChallengeInput validMsg dummy false i x s₀) >>= k₀ =
        pure (pkeChallengeInput validMsg dummy true i x s₁) >>= k₁
      obtain ⟨hr, hrel'⟩ := pkeChallenge_input_rel validMsg dummy hrel i x
      rw [← Prod.eta (pkeChallengeInput validMsg dummy false i x s₀),
        ← Prod.eta (pkeChallengeInput validMsg dummy true i x s₁)]
      simp only [pure_bind]
      rw [hr]
      exact hk _ _ _ hrel'
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem _ _ hi, IdealFunctionality.toProtocol,
        fpkeChallenge, StateT.run, ProbOracleComp.sample_pure]
      change
        (Prod.map Sum.inl _root_.id <$>
          pure (pkeChallengeInput validMsg dummy false i x s₀)) >>= k₀ =
        (Prod.map Sum.inl _root_.id <$>
          pure (pkeChallengeInput validMsg dummy true i x s₁)) >>= k₁
      obtain ⟨hr, hrel'⟩ := pkeChallenge_input_rel validMsg dummy hrel i x
      rw [← Prod.eta (pkeChallengeInput validMsg dummy false i x s₀),
        ← Prod.eta (pkeChallengeInput validMsg dummy true i x s₁)]
      simp only [map_pure, Prod.map_apply, _root_.id_eq, pure_bind]
      rw [hr]
      exact hk (.inl _) _ _ hrel'
    · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hi]
      exact hk (.inl none) s₀ s₁ hrel
  · simp only [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fpkeChallenge,
      StateT.run]
    dsimp only [Functor.map, StateT.map]
    obtain ⟨r, s₀', s₁', hbd0, hbd1, hrel'⟩ := pkeChallenge_backdoor_step validMsg dummy hrel bq
    erw [hbd0, hbd1, ProbOracleComp.sample_pure, pure_bind, pure_bind]
    exact hk (.inr r) s₀' s₁' hrel'

/-- When decryptor `0` is honest (`0 ∉ C`), any adversary `A` and environment `Z` give
identically distributed views against `fpkeChallenge validMsg dummy false` and `true`. -/
theorem exec_fpkeChallenge_eq (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEChallengeInput PKEOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fpkeChallenge validMsg dummy false).toProtocol A C Z κ z =
      exec (fpkeChallenge validMsg dummy true).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fpkeChallenge validMsg dummy false).toProtocol,
    exec_eq_exec_dummy (fpkeChallenge validMsg dummy true).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, fpkeChallenge,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  exact Machine.runFrom_intertwine
    (corruptRouter C ((fpkeChallenge validMsg dummy false).toProtocol κ C))
    (corruptRouter C ((fpkeChallenge validMsg dummy true).toProtocol κ C))
    (fun _ => True) (PKEChallengeRel validMsg dummy) (absorbAdversary C A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ (pkeChallengeRel_init validMsg dummy hC κ)
    _ _ (fun a _ _ _ => rfl) fun q _ _ k₀ k₁ _ hrel hk =>
      pkeChallenge_handle_step validMsg dummy q hrel k₀ k₁ hk

/-- Every UC execution on `fpkeChallenge` with honest decryptor (`0 ∉ C`) has advantage `0`. -/
theorem advantage_fpkeChallenge_eq_zero (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C)
    (Z : Environment 2 PKEChallengeInput PKEOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (fpkeChallenge validMsg dummy false).toProtocol
      (fpkeChallenge validMsg dummy true).toProtocol A A C Z κ z = 0 := by
  simp [advantage, exec_fpkeChallenge_eq validMsg dummy A hC Z κ z]

/-- **Concrete `0`-error UC PKE confidentiality:** against any resource predicate `Within` and
adversary `A`, `fpkeChallenge validMsg dummy false` and `true` at `0 ∉ C` are
`Game.IndistinguishableWithin` with concrete error `0`. -/
theorem indistinguishableWithin_fpkeChallenge {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C)
    (Within : ℕ → Resource → Environment 2 PKEChallengeInput PKEOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fpkeChallenge validMsg dummy false).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fpkeChallenge validMsg dummy true).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun _ _ Z _ => by simp [exec_fpkeChallenge_eq validMsg dummy A hC Z]

/-- Asymptotic UC PKE confidentiality corollary for `fpkeChallenge` when `0 ∉ C`. -/
theorem indistinguishable_fpkeChallenge
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C)
    (Admissible : Environment 2 PKEChallengeInput PKEOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.Indistinguishable
      (fun Z κ => (exec (fpkeChallenge validMsg dummy false).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fpkeChallenge validMsg dummy true).toProtocol A C Z κ z).eval)
      Admissible := by
  intro Z _ d
  have h0 : ∀ a,
      Game.advantage (exec (fpkeChallenge validMsg dummy false).toProtocol A C Z a z).eval
        (exec (fpkeChallenge validMsg dummy true).toProtocol A C Z a z).eval = 0 := fun a => by
    simpa [advantage] using advantage_fpkeChallenge_eq_zero validMsg dummy A hC Z a z
  simp [h0]

/-! ### Concrete UC PKE honest-table integrity (`pkeForgeGame`) -/

/-- Instrumented state for UC PKE honest-table integrity, recording whether an honest decryptor
`.decrypt c` query for a recorded ciphertext (`(table.lookup c).isSome`) ever delivered a
plaintext different from `table.lookup c`. -/
structure PKEForgeState : Type where
  /-- Underlying `fpke` functionality state. -/
  pke : PKEState
  /-- Ciphertext pending decryption at party `0` if recorded in `table`. -/
  recordedPending0 : Option (List Bool) := none
  /-- Ciphertext ready at party `0` if recorded in `table`. -/
  recordedReady0 : Option (List Bool) := none
  /-- Whether honest-table integrity has been violated (`false` initially). -/
  forged : Bool := false
  deriving DecidableEq, Repr

/-- Instrumented UC PKE protocol machine executing `fpke` (when `trustDecrypt = false`) or a
broken `deliverDecrypt`-trusting functionality (when `trustDecrypt = true`). -/
def pkeForgeMachine (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (trustDecrypt : Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (protocolSpec 2 PKEInput PKEOutput PKEBackQ PKEBackR) where
  State := PKEForgeState
  init := pure { pke := { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) } }
  handle q s :=
    match q with
    | .inl (i, x) =>
      ProbOracleComp.sample do
        let res ← (fpke validMsg dummy).onInput i x s.pke
        if i = 0 then
          match x with
          | .keyGen =>
            pure (res.1, {
              pke := res.2,
              recordedPending0 :=
                if s.pke.pk.isNone && s.pke.pending0.isNone then none else s.recordedPending0,
              recordedReady0 := s.recordedReady0,
              forged := s.forged })
          | .decrypt c =>
            pure (res.1, {
              pke := res.2,
              recordedPending0 :=
                if s.pke.pk.isSome && s.pke.pending0.isNone then
                  if !s.pke.decryptorCorrupt && (s.pke.table.lookup c).isSome then some c else none
                else s.recordedPending0,
              recordedReady0 := s.recordedReady0,
              forged := s.forged })
          | .poll =>
            pure (res.1, {
              pke := res.2,
              recordedPending0 := s.recordedPending0,
              recordedReady0 := s.recordedReady0,
              forged := s.forged ||
                match s.recordedReady0, res.1 with
                | some c, some (.plaintext m?) => decide (m? ≠ s.pke.table.lookup c)
                | some _, _ => true
                | _, _ => false })
          | _ =>
            pure (res.1, {
              pke := res.2,
              recordedPending0 := s.recordedPending0,
              recordedReady0 := s.recordedReady0,
              forged := s.forged })
        else
          pure (res.1, {
            pke := res.2,
            recordedPending0 := s.recordedPending0,
            recordedReady0 := s.recordedReady0,
            forged := s.forged })
    | .inr q =>
      ProbOracleComp.sample do
        if trustDecrypt then
          match q with
          | .deliverDecrypt m? =>
            match s.pke.pending0 with
            | some (.decrypt _) =>
              pure (.ack, {
                pke := { s.pke with pending0 := none, ready0 := some (.plaintext m?) },
                recordedPending0 := none,
                recordedReady0 := s.recordedPending0,
                forged := s.forged })
            | _ =>
              let res ← (fpke validMsg dummy).onBackdoor q s.pke
              pure (res.1, {
                pke := res.2,
                recordedPending0 := s.recordedPending0,
                recordedReady0 := s.recordedReady0,
                forged := s.forged })
          | _ =>
            let res ← (fpke validMsg dummy).onBackdoor q s.pke
            let (rp, rr) :=
              match q with
              | .deliverKeyGen _ =>
                if s.pke.pk.isNone && (s.pke.pending0 == some .keyGen) then (none, none)
                else (s.recordedPending0, s.recordedReady0)
              | _ => (s.recordedPending0, s.recordedReady0)
            pure (res.1, {
              pke := res.2, recordedPending0 := rp, recordedReady0 := rr, forged := s.forged })
        else
          let res ← (fpke validMsg dummy).onBackdoor q s.pke
          let (rp, rr) :=
            match q with
            | .deliverKeyGen _ =>
              if s.pke.pk.isNone && (s.pke.pending0 == some .keyGen) then (none, none)
              else (s.recordedPending0, s.recordedReady0)
            | .deliverDecrypt _ =>
              match s.pke.pending0 with
              | some (.decrypt _) => (none, s.recordedPending0)
              | _ => (s.recordedPending0, s.recordedReady0)
            | _ => (s.recordedPending0, s.recordedReady0)
          pure (res.1, {
            pke := res.2, recordedPending0 := rp, recordedReady0 := rr, forged := s.forged })

/-- Instrumented UC PKE integrity experiment returning whether an honest recorded `.decrypt c`
call output a plaintext different from `s.pke.table.lookup c`. -/
noncomputable def pkeForgeGame (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (trustDecrypt : Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool) (Z : Environment 2 PKEInput PKEOutput AdvQ AdvR)
    (κ : ℕ) : Game :=
  ProbComp.eval <| Machine.closeProgram do
    let s₀ ← ProbOracleComp.sample
      (execMachine (fun k C' => pkeForgeMachine validMsg dummy trustDecrypt k C') A κ C).init
    let (_, _, forgeState) ←
      (execMachine (fun k C' => pkeForgeMachine validMsg dummy trustDecrypt k C')
        A κ C).runFrom (Z κ z) s₀
    pure forgeState.forged

private theorem pkeForgeGame_eq_corruptRouter (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (trustDecrypt : Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    (C : Finset (Fin 2)) (z : List Bool) (Z : Environment 2 PKEInput PKEOutput AdvQ AdvR)
    (κ : ℕ) :
    pkeForgeGame validMsg dummy trustDecrypt A C z Z κ =
      (Machine.closeEval
        ((corruptRouter C (pkeForgeMachine validMsg dummy trustDecrypt κ C)).runFrom
          (absorbAdversary C A Z κ z)
          { pke := { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) } })).map
        fun res => res.2.forged := by
  let M : Machine OracleSpec.empty (execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKEBackQ)
      (RoutedNetR PKEOutput PKEBackR)) :=
    corruptRouter C (pkeForgeMachine validMsg dummy trustDecrypt κ C)
  let sM₀ : M.State :=
    { pke := { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) } }
  have hinit : M.init = pure sM₀ := rfl
  dsimp only [pkeForgeGame, execMachine, absorbAdversary, Machine.link]
  erw [Machine.comp_init, hinit, pure_bind, ProbOracleComp.sample_bind, Machine.runFrom_bind]
  simp only [Machine.runFrom_map, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind, Machine.closeEval_bind, PMF.map_bind]
  erw [PMF.bind_bind]
  rw [show (M.runFrom (ProbOracleComp.sample (liftAdversary (A κ C)).init) sM₀) =
    (fun sA => (sA, sM₀)) <$> ProbOracleComp.sample (liftAdversary (A κ C)).init from
      Machine.runFrom_sample _ _ _]
  rw [Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
  refine congrArg (PMF.bind (A κ C).init.eval) (funext fun sA => ?_)
  erw [ProbOracleComp.sample_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind]
  erw [Machine.runFrom_comp, Machine.closeProgram_map, ProbComp.eval_map, PMF.bind_map]
  simp only [Function.comp_def]
  erw [Machine.closeEval_map, PMF.map_comp]
  rfl

private abbrev PKEForgeInv (s : PKEForgeState) : Prop :=
  s.pke.decryptorCorrupt = false ∧ s.forged = false ∧
    (∀ c, s.recordedPending0 = some c →
      s.pke.pending0 = some (.decrypt c) ∧ (s.pke.table.lookup c).isSome) ∧
    (∀ c, s.recordedReady0 = some c →
      s.pke.ready0 = some (.decryptTable c) ∧ (s.pke.table.lookup c).isSome)

private theorem pkeForgeInv_party0_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (x : PKEInput) (s : PKEForgeState) (hs : PKEForgeInv s)
    {y : protocolSpec 2 PKEInput PKEOutput PKEBackQ PKEBackR (.inl (0, x)) × PKEForgeState}
    (hy : y ∈ (Machine.closeEval
      (((pkeForgeMachine validMsg dummy false κ C).handle (.inl (0, x))).run s)).support) :
    PKEForgeInv y.2 := by
  rcases hs with ⟨hcor, hforged, hrp, hrr⟩
  cases x with
  | keyGen =>
    dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [↓reduceIte] at hy
    split_ifs at hy <;> simp only [pure_bind, ProbOracleComp.sample_pure] at hy <;>
      erw [Machine.mem_support_closeEval_pure] at hy <;> subst hy
    · refine ⟨hcor, hforged, fun _ h => by simp at h, hrr⟩
    · exact ⟨hcor, hforged, hrp, hrr⟩
  | decrypt c =>
    dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [↓reduceIte, hcor, Bool.not_false, Bool.true_and] at hy
    split_ifs at hy with hcond hlu
    · simp only [pure_bind, ProbOracleComp.sample_pure] at hy
      erw [Machine.mem_support_closeEval_pure] at hy; subst hy
      refine ⟨rfl, hforged, ?_, hrr⟩
      intro c' hc'
      obtain rfl := Option.some.inj hc'
      exact ⟨rfl, hlu⟩
    · simp only [pure_bind, ProbOracleComp.sample_pure] at hy
      erw [Machine.mem_support_closeEval_pure] at hy; subst hy
      exact ⟨rfl, hforged, fun _ h => by simp at h, hrr⟩
    · simp only [pure_bind, ProbOracleComp.sample_pure] at hy
      erw [Machine.mem_support_closeEval_pure] at hy; subst hy
      exact ⟨hcor, hforged, hrp, hrr⟩
  | poll =>
    dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [↓reduceIte] at hy
    cases hr : s.recordedReady0 with
    | none =>
      cases hr0 : s.pke.ready0 with
      | none =>
        simp only [hr, hr0, Bool.or_false, pure_bind, ProbOracleComp.sample_pure] at hy
        erw [Machine.mem_support_closeEval_pure] at hy; subst hy
        exact ⟨hcor, hforged, hrp, fun _ h => by simp at h⟩
      | some r =>
        cases r <;>
          simp only [hr, hr0, Bool.or_false, pure_bind, ProbOracleComp.sample_pure] at hy <;>
          erw [Machine.mem_support_closeEval_pure] at hy <;> subst hy <;>
          exact ⟨hcor, hforged, hrp, fun _ h => by simp at h⟩
    | some c =>
      obtain ⟨hr0, hlu⟩ := hrr c hr
      simp only [hr, hr0, pure_bind, ProbOracleComp.sample_pure] at hy
      erw [Machine.mem_support_closeEval_pure] at hy; subst hy
      refine ⟨hcor, by simp [hforged], hrp, ?_⟩
      intro c' hc'
      obtain rfl := Option.some.inj hc'
      exact ⟨hr0, hlu⟩
  | encrypt _ _ =>
    dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [↓reduceIte, pure_bind, ProbOracleComp.sample_pure] at hy
    erw [Machine.mem_support_closeEval_pure] at hy; subst hy
    exact ⟨hcor, hforged, hrp, hrr⟩

private theorem pkeForgeInv_party1_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (x : PKEInput) (s : PKEForgeState) (hs : PKEForgeInv s)
    {y : protocolSpec 2 PKEInput PKEOutput PKEBackQ PKEBackR (.inl (1, x)) × PKEForgeState}
    (hy : y ∈ (Machine.closeEval
      (((pkeForgeMachine validMsg dummy false κ C).handle (.inl (1, x))).run s)).support) :
    PKEForgeInv y.2 := by
  rcases hs with ⟨hcor, hforged, hrp, hrr⟩
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  cases x
  · dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [h10, ↓reduceIte, pure_bind, ProbOracleComp.sample_pure] at hy
    erw [Machine.mem_support_closeEval_pure] at hy; subst hy
    exact ⟨hcor, hforged, hrp, hrr⟩
  · dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [h10, ↓reduceIte] at hy
    split_ifs at hy <;> simp only [pure_bind, ProbOracleComp.sample_pure] at hy <;>
      erw [Machine.mem_support_closeEval_pure] at hy <;> subst hy <;>
      exact ⟨hcor, hforged, hrp, hrr⟩
  · dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [h10, ↓reduceIte, pure_bind, ProbOracleComp.sample_pure] at hy
    erw [Machine.mem_support_closeEval_pure] at hy; subst hy
    exact ⟨hcor, hforged, hrp, hrr⟩
  · dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [h10, ↓reduceIte, pure_bind, ProbOracleComp.sample_pure] at hy
    erw [Machine.mem_support_closeEval_pure] at hy; subst hy
    exact ⟨hcor, hforged, hrp, hrr⟩

private theorem pkeForgeInv_deliverDecrypt_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (m? : Option (List Bool)) (s : PKEForgeState) (hs : PKEForgeInv s)
    {y : protocolSpec 2 PKEInput PKEOutput PKEBackQ PKEBackR (.inr (.deliverDecrypt m?)) ×
      PKEForgeState}
    (hy : y ∈ (Machine.closeEval (((pkeForgeMachine validMsg dummy false κ C).handle
      (.inr (.deliverDecrypt m?))).run s)).support) :
    PKEForgeInv y.2 := by
  rcases hs with ⟨hcor, hforged, hrp, hrr⟩
  dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
  simp only [Bool.false_eq_true, ↓reduceIte] at hy
  cases hp0 : s.pke.pending0 with
  | none =>
    simp only [hp0, pure_bind, ProbOracleComp.sample_pure] at hy
    erw [Machine.mem_support_closeEval_pure] at hy; subst hy
    exact ⟨hcor, hforged, hrp, hrr⟩
  | some p =>
    cases p with
    | keyGen =>
      simp only [hp0, pure_bind, ProbOracleComp.sample_pure] at hy
      erw [Machine.mem_support_closeEval_pure] at hy; subst hy
      exact ⟨hcor, hforged, hrp, hrr⟩
    | decrypt c =>
      cases hr : s.recordedPending0 with
      | none =>
        simp only [hp0, hr] at hy
        split_ifs at hy <;> simp only [pure_bind, ProbOracleComp.sample_pure] at hy <;>
          erw [Machine.mem_support_closeEval_pure] at hy <;> subst hy <;>
          exact ⟨hcor, hforged, fun _ h => by simp at h, fun _ h => by simp at h⟩
      | some c' =>
        obtain ⟨hp0eq, hlu⟩ := hrp c' hr
        have hc' : c' = c := PKEPending0.decrypt.inj (Option.some.inj (hp0eq ▸ hp0))
        subst hc'
        simp only [hp0, hr, hcor, Bool.not_false, Bool.true_and, hlu, ↓reduceIte, pure_bind,
          ProbOracleComp.sample_pure] at hy
        erw [Machine.mem_support_closeEval_pure] at hy; subst hy
        refine ⟨rfl, hforged, fun _ h => by simp at h, ?_⟩
        intro c'' hc''
        obtain rfl := Option.some.inj hc''
        exact ⟨rfl, hlu⟩

private theorem pkeForgeInv_deliverEncrypt_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (c : List Bool) (s : PKEForgeState) (hs : PKEForgeInv s)
    {y : protocolSpec 2 PKEInput PKEOutput PKEBackQ PKEBackR (.inr (.deliverEncrypt c)) ×
      PKEForgeState}
    (hy : y ∈ (Machine.closeEval
      (((pkeForgeMachine validMsg dummy false κ C).handle
        (.inr (.deliverEncrypt c))).run s)).support) :
    PKEForgeInv y.2 := by
  rcases hs with ⟨hcor, hforged, hrp, hrr⟩
  dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
  simp only [Bool.false_eq_true, ↓reduceIte] at hy
  cases hp1 : s.pke.pending1 with
  | none =>
    simp only [hp1, pure_bind, ProbOracleComp.sample_pure] at hy
    erw [Machine.mem_support_closeEval_pure] at hy; subst hy
    exact ⟨hcor, hforged, hrp, hrr⟩
  | some pm =>
    simp only [hp1] at hy
    split_ifs at hy <;> simp only [pure_bind, ProbOracleComp.sample_pure] at hy <;>
      erw [Machine.mem_support_closeEval_pure] at hy <;> subst hy
    · refine ⟨hcor, hforged, ?_, ?_⟩
      · intro c' hc'
        refine ⟨(hrp c' hc').1, ?_⟩
        rw [isSome_lookup_insertTableIfAbsent]
        simp [(hrp c' hc').2]
      · intro c' hc'
        refine ⟨(hrr c' hc').1, ?_⟩
        rw [isSome_lookup_insertTableIfAbsent]
        simp [(hrr c' hc').2]
    · exact ⟨hcor, hforged, hrp, hrr⟩

private theorem pkeForgeInv_backdoor_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ : ℕ} {C : Finset (Fin 2)}
    (q : PKEBackQ) (s : PKEForgeState) (hs : PKEForgeInv s)
    {y : protocolSpec 2 PKEInput PKEOutput PKEBackQ PKEBackR (.inr q) × PKEForgeState}
    (hy : y ∈ (Machine.closeEval
      (((pkeForgeMachine validMsg dummy false κ C).handle (.inr q)).run s)).support) :
    PKEForgeInv y.2 := by
  rcases hs with ⟨hcor, hforged, hrp, hrr⟩
  cases q with
  | deliverDecrypt m? =>
    exact pkeForgeInv_deliverDecrypt_step validMsg dummy m? s ⟨hcor, hforged, hrp, hrr⟩ hy
  | readPending0 =>
    dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    cases hp0 : s.pke.pending0 with
    | none =>
      simp only [hp0, pure_bind, ProbOracleComp.sample_pure] at hy
      erw [Machine.mem_support_closeEval_pure] at hy; subst hy
      exact ⟨hcor, hforged, hrp, hrr⟩
    | some p =>
      cases p <;> simp only [hp0] at hy
      · simp only [pure_bind, ProbOracleComp.sample_pure] at hy
        erw [Machine.mem_support_closeEval_pure] at hy; subst hy
        exact ⟨hcor, hforged, hrp, hrr⟩
      · split_ifs at hy <;> simp only [pure_bind, ProbOracleComp.sample_pure] at hy <;>
          erw [Machine.mem_support_closeEval_pure] at hy <;> subst hy <;>
          exact ⟨hcor, hforged, hrp, hrr⟩
  | readPending1 =>
    dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    cases hp1 : s.pke.pending1 with
    | none =>
      simp only [hp1, pure_bind, ProbOracleComp.sample_pure] at hy
      erw [Machine.mem_support_closeEval_pure] at hy; subst hy
      exact ⟨hcor, hforged, hrp, hrr⟩
    | some pm =>
      simp only [hp1] at hy
      split_ifs at hy <;> simp only [pure_bind, ProbOracleComp.sample_pure] at hy <;>
        erw [Machine.mem_support_closeEval_pure] at hy <;> subst hy <;>
        exact ⟨hcor, hforged, hrp, hrr⟩
  | deliverKeyGen pk' =>
    dsimp only [pkeForgeMachine, fpke, StateT.run] at hy
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    split_ifs at hy <;> simp only [pure_bind, ProbOracleComp.sample_pure] at hy <;>
      erw [Machine.mem_support_closeEval_pure] at hy <;> subst hy
    · exact ⟨hcor, hforged, fun _ h => by simp at h, fun _ h => by simp at h⟩
    · exact ⟨hcor, hforged, hrp, hrr⟩
  | deliverEncrypt c =>
    exact pkeForgeInv_deliverEncrypt_step validMsg dummy c s ⟨hcor, hforged, hrp, hrr⟩ hy

private theorem pkeForgeInv_step (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2))
    (q₀ : (Fin 2 × PKEInput) ⊕ PKEBackQ) (s : PKEForgeState)
    (hs : PKEForgeInv s)
    {y : protocolSpec 2 PKEInput PKEOutput PKEBackQ PKEBackR q₀ × PKEForgeState}
    (hy : y ∈ (Machine.closeEval
      (((pkeForgeMachine validMsg dummy false κ C).handle q₀).run s)).support) :
    PKEForgeInv y.2 := by
  rcases q₀ with ⟨i, x⟩ | q
  · fin_cases i
    · exact pkeForgeInv_party0_step validMsg dummy x s hs hy
    · exact pkeForgeInv_party1_step validMsg dummy x s hs hy
  · exact pkeForgeInv_backdoor_step validMsg dummy q s hs hy

/-- Against honest `fpke` at `0 ∉ C`, `pkeForgeGame` always evaluates to `PMF.pure false` for every
adversary `A`, every environment `Z`, every `κ`, and every auxiliary input `z`. -/
theorem pkeForgeGame_false_eq (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C)
    (z : List Bool) (Z : Environment 2 PKEInput PKEOutput AdvQ AdvR) (κ : ℕ) :
    pkeForgeGame validMsg dummy false A C z Z κ = PMF.pure false := by
  rw [pkeForgeGame_eq_corruptRouter, PMF.map_eq_pure_iff]
  intro res hres
  have hinv := corruptRouter_invariant_of_mem_support_runFrom C
    (pkeForgeMachine validMsg dummy false κ C)
    (fun s₁ s₂ => PKEForgeInv s₁ → PKEForgeInv s₂)
    (fun _ hs => hs)
    (fun hab hbc hs => hbc (hab hs))
    (fun q₀ s' y hy hs' => pkeForgeInv_step validMsg dummy κ C q₀ s' hs' hy)
    (absorbAdversary C A Z κ z)
    { pke := { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) } }
    hres
  have h0 : PKEForgeInv
      { pke := { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) } } := by
    refine ⟨decide_eq_false hC, rfl, ?_, ?_⟩
    · intro _ h; simp at h
    · intro _ h; simp at h
  exact (hinv h0).2.1

/-- **Concrete `0`-error UC PKE honest-table integrity:** against `fpke` at `0 ∉ C`, no environment
`Z` and adversary `A` can succeed in `pkeForgeGame` (`Game.SuccWithin` with error `0`). -/
theorem succWithin_pkeForgeGame {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKEBackQ PKEBackR AdvQ AdvR)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C)
    (Within : ℕ → Resource → Environment 2 PKEInput PKEOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.SuccWithin (pkeForgeGame validMsg dummy false A C z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by simp [pkeForgeGame_false_eq validMsg dummy A hC z Z κ, Game.succProbability]

/-! ### Concrete finite-query breaks and universal refutations -/

/-- Broken PKE challenge functionality identical to `fpkeChallenge` except that backdoor
`readPending1` reveals the raw pending encryption pair `(pk', m)` even when `0 ∉ C`. -/
def fpkeLeakyChallenge (validMsg : ℕ → List Bool → Bool) (b : Bool) :
    IdealFunctionality 2 PKEChallengeInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init := (fpkeChallenge validMsg (fun _ m => List.replicate m.length false) b).init
  onInput := (fpkeChallenge validMsg (fun _ m => List.replicate m.length false) b).onInput
  onBackdoor q s :=
    match q with
    | .readPending1 => pure (.pending1 s.pending1, s)
    | _ => (fpkeChallenge validMsg (fun _ m => List.replicate m.length false) b).onBackdoor q s

/-- `4`-query UC environment distinguishing `fpkeLeakyChallenge` in worlds `false` vs `true` by
generating a key, delivering `[]`, encrypting `(0^κ, 1^κ)`, and inspecting `readPending1`. -/
def pkeLeakAttack :
    Environment 2 PKEChallengeInput PKEOutput (RoutedNetQ 2 PKEChallengeInput PKEBackQ)
      (RoutedNetR PKEOutput PKEBackR) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (Sum.inr (PKEBackQ.deliverKeyGen []))
    let _ ← queryParty 1 (.encryptPair [] (List.replicate κ false) (List.replicate κ true))
    let res ← queryAdv (Sum.inr PKEBackQ.readPending1)
    pure (decide (res == Sum.inr (PKEBackR.pending1 (some ([], List.replicate κ false)))))

/-- `pkeLeakAttack` uses at most `4` oracle queries per execution. -/
theorem pkeLeakAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pkeLeakAttack κ z) 4 := by
  dsimp only [pkeLeakAttack, queryParty, queryAdv]
  change OracleComp.IsCostBounded (fun _ => 1) _ (1 + (1 + (1 + (1 + 0))))
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  exact OracleComp.IsCostBounded.pure _ 0

/-- For `1 ≤ κ`, `pkeLeakAttack` outputs `PMF.pure (!b)` against `fpkeLeakyChallenge`. -/
theorem exec_pkeLeakAttack_fpkeLeaky {κ : ℕ} (hκ : 1 ≤ κ) (b : Bool) (z : List Bool) :
    (exec (fpkeLeakyChallenge (fun k m => m.length == k) b).toProtocol
      (dummyAdversary 2 _ _) ∅ pkeLeakAttack κ z).eval =
      PMF.pure (!b) := by
  have hne : List.replicate κ true ≠ List.replicate κ false := by
    intro h
    have hmem : true ∈ List.replicate κ false := h ▸ List.mem_replicate.mpr ⟨by omega, rfl⟩
    exact Bool.false_ne_true.symm (List.mem_replicate.mp hmem).2
  rw [exec_dummyAdversary]
  dsimp only [Machine.run, Machine.link, absorbAdversary, IdealFunctionality.toProtocol,
    fpkeLeakyChallenge, fpkeChallenge, StateT.run]
  erw [ProbOracleComp.sample_pure, pure_bind]
  dsimp only [pkeLeakAttack, queryParty, queryAdv]
  erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _
    (Finset.notMem_empty 0)]
  dsimp only [IdealFunctionality.toProtocol, fpkeLeakyChallenge, fpkeChallenge,
    pkeChallengeInput, StateT.run]
  simp only [↓reduceIte, Option.isNone_none, Bool.and_self, ProbOracleComp.sample_pure]
  erw [pure_bind]
  erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [IdealFunctionality.toProtocol, fpkeLeakyChallenge, fpkeChallenge, fpke, StateT.run]
  simp only [Option.isNone_none, beq_self_eq_true, Bool.true_and, ↓reduceIte,
    ProbOracleComp.sample_pure]
  erw [map_pure]
  dsimp only [Machine.closeProgram]
  simp only [Option.isNone_none, Bool.true_and, beq_self_eq_true, List.length_replicate,
    OracleComp.interpret_pure, ProbComp.eval_pure]
  change PMF.pure (decide (Sum.inr (PKEBackR.pending1 (some ([],
    if b = true then List.replicate κ true else List.replicate κ false))) ==
    (Sum.inr (PKEBackR.pending1 (some ([], List.replicate κ false))) :
      RoutedNetR PKEOutput PKEBackR))) = PMF.pure !b
  cases b
  · refine congrArg PMF.pure ?_
    change decide ((Sum.inr (PKEBackR.pending1 (some ([], List.replicate κ false))) :
      RoutedNetR PKEOutput PKEBackR) ==
      Sum.inr (PKEBackR.pending1 (some ([], List.replicate κ false)))) = true
    simp only [beq_self_eq_true, decide_true]
  · refine congrArg PMF.pure ?_
    change decide ((Sum.inr (PKEBackR.pending1 (some ([], List.replicate κ true))) :
      RoutedNetR PKEOutput PKEBackR) ==
      Sum.inr (PKEBackR.pending1 (some ([], List.replicate κ false)))) = false
    simp only [decide_eq_false_iff_not, beq_iff_eq]
    intro h
    injection h with h1
    injection h1 with h2
    exact hne (congrArg Prod.snd (Option.some.inj h2))

/-- For `1 ≤ κ`, `pkeLeakAttack` separates `fpkeLeakyChallenge` worlds with exact advantage `1`. -/
theorem advantage_pkeLeakAttack_fpkeLeaky {κ : ℕ} (hκ : 1 ≤ κ) (z : List Bool) :
    advantage (fpkeLeakyChallenge (fun k m => m.length == k) false).toProtocol
      (fpkeLeakyChallenge (fun k m => m.length == k) true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ pkeLeakAttack κ z = 1 := by
  rw [advantage, Game.advantage, exec_pkeLeakAttack_fpkeLeaky hκ false z,
    exec_pkeLeakAttack_fpkeLeaky hκ true z]
  simp [Game.succProbability]

/-- Over any resource type `Resource` and predicate `Within` admitting `pkeLeakAttack` at some
`1 ≤ κ`, `fpkeLeakyChallenge` is not `Game.IndistinguishableWithin` below `1`. -/
theorem not_pkeConfWithin_leaky {Resource : Type*}
    {Within : ℕ → Resource →
      Environment 2 PKEChallengeInput PKEOutput (RoutedNetQ 2 PKEChallengeInput PKEBackQ)
        (RoutedNetR PKEOutput PKEBackR) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} (hκ : 1 ≤ κ) {r : Resource} (hz : Within κ r pkeLeakAttack)
    (hε : ε κ r < 1) (z : List Bool) :
    ¬ Game.IndistinguishableWithin
      (fun Z k => (exec (fpkeLeakyChallenge (fun n m => m.length == n) false).toProtocol
        (dummyAdversary 2 _ _) ∅ Z k z).eval)
      (fun Z k => (exec (fpkeLeakyChallenge (fun n m => m.length == n) true).toProtocol
        (dummyAdversary 2 _ _) ∅ Z k z).eval)
      Within ε := by
  intro hind
  have hle := hind κ r pkeLeakAttack hz
  have hadv : Game.advantage
      (exec (fpkeLeakyChallenge (fun n m => m.length == n) false).toProtocol
        (dummyAdversary 2 _ _) ∅ pkeLeakAttack κ z).eval
      (exec (fpkeLeakyChallenge (fun n m => m.length == n) true).toProtocol
        (dummyAdversary 2 _ _) ∅ pkeLeakAttack κ z).eval = 1 := by
    simpa [advantage] using advantage_pkeLeakAttack_fpkeLeaky hκ z
  rw [hadv] at hle
  exact absurd hle (not_le.mpr hε)

/-- `7`-query UC environment breaking honest-table integrity against the `deliverDecrypt`-trusting
variant (`trustDecrypt = true`) by forging a `none` decryption on a recorded ciphertext. -/
def pkeForgeAttack :
    Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKEBackQ)
      (RoutedNetR PKEOutput PKEBackR) :=
  fun κ _ => do
    let _ ← queryParty 0 .keyGen
    let _ ← queryAdv (Sum.inr (PKEBackQ.deliverKeyGen []))
    let _ ← queryParty 1 (.encrypt [] (List.replicate κ false))
    let _ ← queryAdv (Sum.inr (PKEBackQ.deliverEncrypt [true]))
    let _ ← queryParty 0 (.decrypt [true])
    let _ ← queryAdv (Sum.inr (PKEBackQ.deliverDecrypt none))
    let _ ← queryParty 0 .poll
    pure false

/-- `pkeForgeAttack` uses at most `7` oracle queries per execution. -/
theorem pkeForgeAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (pkeForgeAttack κ z) 7 := by
  dsimp only [pkeForgeAttack, queryParty, queryAdv]
  change OracleComp.IsCostBounded (fun _ => 1) _
    (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0)))))))
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  apply OracleComp.IsCostBounded.bind
  · exact OracleComp.IsCostBounded.query _
  intro _
  exact OracleComp.IsCostBounded.pure _ 0

private theorem pkeForgeAttack_trusting_eq (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ : ℕ}
    (hv : validMsg κ (List.replicate κ false) = true) (z : List Bool) :
    pkeForgeGame validMsg dummy true (dummyAdversary 2 _ _) ∅ z pkeForgeAttack κ =
      PMF.pure true := by
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  rw [pkeForgeGame_eq_corruptRouter, absorbAdversary_dummy]
  dsimp only [pkeForgeAttack, queryParty, queryAdv]
  erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inl_of_notMem _ _
    (Finset.notMem_empty 0)]
  dsimp only [pkeForgeMachine, fpke, StateT.run]
  simp only [↓reduceIte, Option.isNone_none, Bool.and_self, pure_bind, ProbOracleComp.sample_pure]
  change PMF.map _ (Machine.closeEval (pure _ >>= _)) = _
  erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr,
    StateT.run_map]
  dsimp only [pkeForgeMachine, fpke, StateT.run]
  simp only [↓reduceIte, Option.isNone_none, beq_self_eq_true, Bool.true_and, pure_bind,
    ProbOracleComp.sample_pure]
  change PMF.map _ (Machine.closeEval (pure _ >>= _)) = _
  erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 1)]
  dsimp only [pkeForgeMachine, fpke, StateT.run]
  simp only [h10, ↓reduceIte, Option.isNone_none, Bool.true_and, hv, pure_bind,
    ProbOracleComp.sample_pure]
  change PMF.map _ (Machine.closeEval (pure _ >>= _)) = _
  erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr,
    StateT.run_map]
  dsimp only [pkeForgeMachine, fpke, StateT.run]
  simp only [↓reduceIte, beq_self_eq_true, insertTableIfAbsent, List.lookup_nil, pure_bind,
    ProbOracleComp.sample_pure]
  change PMF.map _ (Machine.closeEval (pure _ >>= _)) = _
  erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0)]
  dsimp only [pkeForgeMachine, fpke, StateT.run]
  simp only [↓reduceIte, Option.isSome_some, Option.isNone_none, Bool.true_and, pure_bind,
    ProbOracleComp.sample_pure]
  change PMF.map _ (Machine.closeEval (pure _ >>= _)) = _
  erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr,
    StateT.run_map]
  dsimp only [pkeForgeMachine, fpke, StateT.run]
  simp only [↓reduceIte, ProbOracleComp.sample_pure]
  change PMF.map _ (Machine.closeEval (pure _ >>= _)) = _
  erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
    corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0)]
  dsimp only [pkeForgeMachine, fpke, StateT.run]
  simp only [↓reduceIte, pure_bind, ProbOracleComp.sample_pure]
  change PMF.map _ (Machine.closeEval (pure _ >>= _)) = _
  erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure]
  simp only [PMF.pure_map]
  rfl

/-- Against `deliverDecrypt`-trusting PKE (`trustDecrypt = true`), `pkeForgeAttack` succeeds in
`pkeForgeGame` with probability `1`. -/
theorem succProbability_pkeForgeAttack_trusting (validMsg : ℕ → List Bool → Bool)
    (dummy : ℕ → List Bool → List Bool) {κ : ℕ}
    (hv : validMsg κ (List.replicate κ false) = true) (z : List Bool) :
    Game.succProbability
      (pkeForgeGame validMsg dummy true (dummyAdversary 2 _ _) ∅ z pkeForgeAttack κ) = 1 := by
  simp [Game.succProbability, pkeForgeAttack_trusting_eq validMsg dummy hv z]

/-- Over any resource type `Resource` and predicate `Within` admitting `pkeForgeAttack`, the
`deliverDecrypt`-trusting PKE functionality is not `Game.SuccWithin` below `1`. -/
theorem not_pkeForgeWithin_trusting {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    {Within : ℕ → Resource →
      Environment 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKEBackQ)
        (RoutedNetR PKEOutput PKEBackR) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} (hv : validMsg κ (List.replicate κ false) = true)
    {r : Resource} (hz : Within κ r pkeForgeAttack) (hε : ε κ r < 1) (z : List Bool) :
    ¬ Game.SuccWithin (pkeForgeGame validMsg dummy true (dummyAdversary 2 _ _) ∅ z) Within ε := by
  intro hsucc
  have hle := hsucc κ r pkeForgeAttack hz
  rw [succProbability_pkeForgeAttack_trusting validMsg dummy hv z] at hle
  exact absurd hle (not_le.mpr hε)

end Cslib.Crypto.Protocols.UC
