/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Emulation
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete UC Confidentiality and Integrity for Ideal Symmetric AE

This module proves concrete, zero-error resource-indexed UC confidentiality and integrity bounds
for `fae` (`CslibFrontier.Crypto.Protocols.UC.Functionality.AuthenticatedEncryption`), together
with matching `2`-query concrete separations against broken (plaintext-leaking and accept-all)
variants:

* **Zero call budget (`fae_isBounded`, `fae_polyBounded`):** every activation of `(fae validMsg)`
  makes zero oracle calls.
* **Concrete `0`-error confidentiality (`indistinguishableWithin_faeChallenge`):** against honest
  parties (`C = ∅`), a two-world L/R challenge wrapper `faeChallenge validMsg b` that checks
  `validMsg κ m₀ && validMsg κ m₁ && m₀.length == m₁.length` on sender `0` and delivers only the
  length mask on receiver `1` produces identically distributed views for every adversary `A`, every
  environment `Z`, and any concrete resource predicate `Within`.
* **Concrete `0`-error integrity (`succWithin_aeForgeGame`):** against `fae validMsg` at `C = ∅`,
  no adversary `A` and environment `Z` can cause receiver `1` to output a plaintext not previously
  submitted by honest sender `0` (`Game.SuccWithin` with error `0`).
* **Concrete `2`-query attacks and universal refutations:** `aeConfAttack` breaks confidentiality
  of a plaintext-leaking AE functionality `faeLeakyChallenge` for `1 ≤ κ` with exact advantage
  `1`, and `aeForgeAttack` breaks integrity of an unauthenticated accept-all functionality with
  exact forgery probability `1`. Both refute `Game.IndistinguishableWithin` / `Game.SuccWithin`
  below `1` over arbitrary `{Resource}` and `{Within}` admitting the attack.

## Scope and model conventions

These bounds govern ideal-functionality executions in the static-corruption, pull-based typed UC
model of `CslibFrontier.Crypto.Protocols.UC.Execution`. Computational PPT realization of
`faeFixedLen` by `aeProtocol` is separate (`UCSymmetricAE`). No claim is made about
[Canetti2020]'s cumulative-import ITM model or call-to-time reductions (#6043).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AEChallengeInput`: L/R sender challenge inputs for UC AE.
* `Cslib.Crypto.Protocols.UC.faeChallenge`: L/R challenge ideal AE functionality (`b : Bool`).
* `Cslib.Crypto.Protocols.UC.faeLeakyChallenge`: broken L/R AE functionality leaking plaintext.
* `Cslib.Crypto.Protocols.UC.aeForgeGame`: instrumented UC AE forgery experiment tracking honest
  sender submissions.
* `Cslib.Crypto.Protocols.UC.aeConfAttack`, `Cslib.Crypto.Protocols.UC.aeForgeAttack`: `2`-query
  concrete UC environments separating the ideal functionality from leaking and accept-all variants.

## Main results

* `Cslib.Crypto.Protocols.UC.fae_isBounded`, `Cslib.Crypto.Protocols.UC.fae_polyBounded`:
  `(fae validMsg).toProtocol` has call budget `0`.
* `Cslib.Crypto.Protocols.UC.indistinguishableWithin_faeChallenge`: zero concrete distinguishing
  error for `faeChallenge` across all adversaries, environments, and resource predicates `Within`.
* `Cslib.Crypto.Protocols.UC.succWithin_aeForgeGame`: zero concrete forgery probability against
  honest `fae` across all adversaries, environments, and resource predicates `Within`.
* `Cslib.Crypto.Protocols.UC.not_aeConfWithin_faeLeaky`,
  `Cslib.Crypto.Protocols.UC.not_aeForgeWithin_acceptAll`: universal `Game.IndistinguishableWithin`
  and `Game.SuccWithin` refutations for any `Within` admitting `aeConfAttack` / `aeForgeAttack`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Call budgets for `fae` -/

/-- `fae` is purely deterministic and makes zero oracle calls per activation. -/
theorem fae_isBounded (validMsg : ℕ → List Bool → Bool) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fae validMsg).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  change AEState at s
  have hpure : ∀ {ι : Type} {spec : OracleSpec ι} {α : Type} (a : α),
      OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) (pure a)) 0 :=
    fun a => Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure a 0)
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> cases x <;>
      dsimp only [IdealFunctionality.toProtocol, fae, AEState.input, StateT.run]
    · split_ifs <;> exact hpure _
    · exact hpure _
    · exact hpure _
    · cases s.ready1 <;> exact hpure _
  · cases q <;> dsimp only [IdealFunctionality.toProtocol, fae, AEState.backdoor, StateT.run]
    · exact hpure _
    · cases s.pending0 <;> exact hpure _
    · exact hpure _

/-- `fae` has polynomial call budget `0`. -/
theorem fae_polyBounded (validMsg : ℕ → List Bool → Bool) :
    (fae validMsg).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fae_isBounded validMsg κ C

/-! ### Concrete UC AE confidentiality (`faeChallenge`) -/

/-- Party-port inputs for the concrete UC AE confidentiality experiment: sender `0` submits an
equal-length challenge plaintext pair `(m₀, m₁)` and receiver `1` polls for authenticated delivery
notifications. -/
inductive AEChallengeInput where
  /-- Sender `0` requests encryption of `m₀` (in world `false`) or `m₁` (in world `true`). -/
  | sendPair (m₀ m₁ : List Bool)
  /-- Receiver `1` polls for the length-masked delivery notification. -/
  | poll
  deriving DecidableEq, Repr

/-- Pure party-port transition of `faeChallenge validMsg b`. -/
def aeChallengeInput (validMsg : ℕ → List Bool → Bool) (b : Bool) (i : Fin 2)
    (x : AEChallengeInput) (s : AEState) : Option AEOutput × AEState :=
  if i = 0 then
    match x with
    | .sendPair m₀ m₁ =>
      if s.pending0.isNone && validMsg s.secParam m₀ && validMsg s.secParam m₁ &&
          m₀.length == m₁.length then
        (none, { s with pending0 := some (if b then m₁ else m₀) })
      else (none, s)
    | .poll => (none, s)
  else
    match x with
    | .poll =>
      match s.ready1 with
      | none => (none, s)
      | some r =>
        let out := (r.resolve s.table).map fun m => List.replicate m.length false
        (some (.received out), { s with ready1 := none })
    | .sendPair _ _ => (none, s)

/-- Ideal UC AE confidentiality wrapper parameterized by challenge bit `b : Bool`. When `b = false`
it encrypts `m₀` and when `b = true` it encrypts `m₁`, checking `validMsg κ m₀`, `validMsg κ m₁`,
and `m₀.length == m₁.length`. Receiver `1` receives the delivery existence and bit length
`List.replicate m.length false` matching `fae`'s length leakage. -/
def faeChallenge (validMsg : ℕ → List Bool → Bool) (b : Bool) :
    IdealFunctionality 2 AEChallengeInput AEOutput AEBackQ AEBackR where
  State := AEState
  init κ C := pure { secParam := κ, anyCorrupt := decide C.Nonempty }
  onInput i x s := pure (aeChallengeInput validMsg b i x s)
  onBackdoor q s := pure (AEState.backdoor validMsg q s)

/-- `faeChallenge` also makes zero oracle calls per activation. -/
theorem faeChallenge_isBounded (validMsg : ℕ → List Bool → Bool) (b : Bool) (κ : ℕ)
    (C : Finset (Fin 2)) : ((faeChallenge validMsg b).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  change AEState at s
  have hpure : ∀ {ι : Type} {spec : OracleSpec ι} {α : Type} (a : α),
      OracleComp.IsQueryBounded (ProbOracleComp.sample (spec := spec) (pure a)) 0 :=
    fun a => Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure a 0)
  rcases q with ⟨i, x⟩ | q
  · fin_cases i <;> cases x <;>
      dsimp only [IdealFunctionality.toProtocol, faeChallenge, aeChallengeInput, StateT.run]
    · split_ifs <;> exact hpure _
    · exact hpure _
    · exact hpure _
    · cases s.ready1 <;> exact hpure _
  · cases q <;> dsimp only [IdealFunctionality.toProtocol, faeChallenge, AEState.backdoor,
      StateT.run]
    · exact hpure _
    · cases s.pending0 <;> exact hpure _
    · exact hpure _

private abbrev AEChallengeRel (s₀ s₁ : AEState) : Prop :=
  s₀.secParam = s₁.secParam ∧ s₀.anyCorrupt = false ∧ s₁.anyCorrupt = false ∧
    s₀.pending0.map List.length = s₁.pending0.map List.length ∧ s₀.ready1 = s₁.ready1 ∧
    ∀ c, (s₀.table.lookup c).map List.length = (s₁.table.lookup c).map List.length

private theorem aeChallengeRel_init (κ : ℕ) :
    AEChallengeRel { secParam := κ, anyCorrupt := decide (∅ : Finset (Fin 2)).Nonempty }
      { secParam := κ, anyCorrupt := decide (∅ : Finset (Fin 2)).Nonempty } :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem map_length_insertTableIfAbsent {t₀ t₁ : List (List Bool × List Bool)}
    (ht : ∀ c, (t₀.lookup c).map List.length = (t₁.lookup c).map List.length)
    {c m₀ m₁ : List Bool} (hlen : m₀.length = m₁.length) (c' : List Bool) :
    ((insertTableIfAbsent t₀ c m₀).lookup c').map List.length =
      ((insertTableIfAbsent t₁ c m₁).lookup c').map List.length := by
  have hsome : (t₀.lookup c).isSome = (t₁.lookup c).isSome := by
    have h0 := ht c
    cases h₁ : t₀.lookup c <;> cases h₂ : t₁.lookup c <;> simp_all
  unfold insertTableIfAbsent
  rw [hsome]
  cases h : (t₁.lookup c).isSome
  · simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
    cases c' == c <;> simp [hlen, ht c']
  · simp [ht c']

private theorem aeChallenge_input_rel (validMsg : ℕ → List Bool → Bool) (i : Fin 2)
    (x : AEChallengeInput) {s₀ s₁ : AEState} (hrel : AEChallengeRel s₀ s₁) :
    (aeChallengeInput validMsg false i x s₀).1 = (aeChallengeInput validMsg true i x s₁).1 ∧
      AEChallengeRel (aeChallengeInput validMsg false i x s₀).2
        (aeChallengeInput validMsg true i x s₁).2 := by
  rcases hrel with ⟨hsec, hcor0, hcor1, hpend, hr1, htbl⟩
  by_cases hi : i = 0
  · subst hi
    cases x with
    | sendPair m₀ m₁ =>
      have hcond : (s₀.pending0.isNone && validMsg s₀.secParam m₀ && validMsg s₀.secParam m₁ &&
          (m₀.length == m₁.length)) =
          (s₁.pending0.isNone && validMsg s₁.secParam m₀ && validMsg s₁.secParam m₁ &&
            (m₀.length == m₁.length)) := by
        have hisNone : s₀.pending0.isNone = s₁.pending0.isNone := by
          cases hp0 : s₀.pending0 <;> cases hp1 : s₁.pending0 <;> simp_all
        rw [hsec, hisNone]
      simp only [aeChallengeInput, ↓reduceIte, Bool.false_eq_true]
      rw [hcond]
      split_ifs with h0
      · simp only [Bool.and_eq_true, beq_iff_eq] at h0
        exact ⟨rfl, hsec, hcor0, hcor1, by simp [h0.2], hr1, htbl⟩
      · exact ⟨rfl, hsec, hcor0, hcor1, hpend, hr1, htbl⟩
    | poll =>
      simp only [aeChallengeInput, ↓reduceIte]
      exact ⟨trivial, hsec, hcor0, hcor1, hpend, hr1, htbl⟩
  · cases x with
    | sendPair _ _ =>
      simp only [aeChallengeInput, hi, ↓reduceIte]
      exact ⟨trivial, hsec, hcor0, hcor1, hpend, hr1, htbl⟩
    | poll =>
      simp only [aeChallengeInput, hi, ↓reduceIte]
      rw [← hr1]
      cases hs : s₀.ready1 with
      | none => exact ⟨rfl, hsec, hcor0, hcor1, hpend, hr1, htbl⟩
      | some r =>
        have hres : (r.resolve s₀.table).map (fun m => List.replicate m.length false) =
            (r.resolve s₁.table).map (fun m => List.replicate m.length false) := by
          cases r with
          | tableRef c =>
            have hc := htbl c
            cases hl0 : s₀.table.lookup c <;> cases hl1 : s₁.table.lookup c
            · simp only [AEReady1.resolve, hl0, hl1]
            · simp [hl0, hl1] at hc
            · simp [hl0, hl1] at hc
            · simp only [hl0, hl1, Option.map_some, Option.some.injEq] at hc
              simp only [AEReady1.resolve, hl0, hl1, Option.map_some, hc]
          | plaintext m? => rfl
        exact ⟨congrArg (fun x => some (AEOutput.received x)) hres,
          hsec, hcor0, hcor1, hpend, rfl, htbl⟩

private theorem aeChallenge_backdoor_rel (validMsg : ℕ → List Bool → Bool) (q : AEBackQ)
    {s₀ s₁ : AEState} (hrel : AEChallengeRel s₀ s₁) :
    (AEState.backdoor validMsg q s₀).1 = (AEState.backdoor validMsg q s₁).1 ∧
      AEChallengeRel (AEState.backdoor validMsg q s₀).2 (AEState.backdoor validMsg q s₁).2 := by
  rcases hrel with ⟨hsec, hcor0, hcor1, hpend, hr1, htbl⟩
  cases q with
  | readPendingSend =>
    have hleak : (s₀.pending0.map fun m => AEBackPending.leakage m.length) =
        s₁.pending0.map fun m => AEBackPending.leakage m.length := by
      cases hp0 : s₀.pending0 <;> cases hp1 : s₁.pending0 <;> simp_all
    simp only [AEState.backdoor, hcor0, hcor1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨congrArg AEBackR.pendingSend hleak, ⟨hsec, hcor0, hcor1, hpend, hr1, htbl⟩⟩
  | deliverSend c =>
    cases hp0 : s₀.pending0 <;> cases hp1 : s₁.pending0
    · dsimp only [AEState.backdoor]
      rw [hp0, hp1]
      exact ⟨rfl, hsec, hcor0, hcor1, hpend, hr1, htbl⟩
    · simp [hp0, hp1] at hpend
    · simp [hp0, hp1] at hpend
    · rename_i m₀ m₁
      have hlen : m₀.length = m₁.length := by simpa [hp0, hp1] using hpend
      dsimp only [AEState.backdoor]
      rw [hp0, hp1, hcor0, hcor1]
      exact ⟨rfl, hsec, rfl, rfl, rfl, hr1, map_length_insertTableIfAbsent htbl hlen⟩
  | deliverRecv c m? =>
    dsimp only [AEState.backdoor]
    rw [hcor0, hcor1]
    exact ⟨rfl, hsec, rfl, rfl, hpend, rfl, htbl⟩

private theorem aeChallenge_handle_step (validMsg : ℕ → List Bool → Bool)
    {κ : ℕ} (q : (Fin 2 × AEChallengeInput) ⊕ RoutedNetQ 2 AEChallengeInput AEBackQ)
    {s₀ s₁ : AEState} (hrel : AEChallengeRel s₀ s₁)
    {β : Type}
    (k₀ : protocolSpec 2 AEChallengeInput AEOutput (RoutedNetQ 2 AEChallengeInput AEBackQ)
        (RoutedNetR AEOutput AEBackR) q × AEState → ProbOracleComp OracleSpec.empty β)
    (k₁ : protocolSpec 2 AEChallengeInput AEOutput (RoutedNetQ 2 AEChallengeInput AEBackQ)
        (RoutedNetR AEOutput AEBackR) q × AEState → ProbOracleComp OracleSpec.empty β)
    (hk : ∀ r s₀' s₁', AEChallengeRel s₀' s₁' → k₀ (r, s₀') = k₁ (r, s₁')) :
    (((corruptRouter ∅ ((faeChallenge validMsg false).toProtocol κ ∅)).handle q).run s₀ >>=
        k₀) =
      (((corruptRouter ∅ ((faeChallenge validMsg true).toProtocol κ ∅)).handle q).run s₁ >>=
        k₁) := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩
  · simp only [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty i),
      IdealFunctionality.toProtocol, faeChallenge, StateT.run, ProbOracleComp.sample_pure]
    change pure (aeChallengeInput validMsg false i x s₀) >>= k₀ =
      pure (aeChallengeInput validMsg true i x s₁) >>= k₁
    obtain ⟨hr, hrel'⟩ := aeChallenge_input_rel validMsg i x hrel
    rw [← Prod.eta (aeChallengeInput validMsg false i x s₀),
      ← Prod.eta (aeChallengeInput validMsg true i x s₁)]
    simp only [pure_bind]
    rw [hr]
    exact hk _ _ _ hrel'
  · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
    change pure (Sum.inl none, s₀) >>= k₀ = pure (Sum.inl none, s₁) >>= k₁
    simp only [pure_bind]
    exact hk (.inl none) s₀ s₁ hrel
  · simp only [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, faeChallenge,
      StateT.run, ProbOracleComp.sample_pure]
    change (Prod.map Sum.inr _root_.id <$> pure (AEState.backdoor validMsg bq s₀)) >>= k₀ =
      (Prod.map Sum.inr _root_.id <$> pure (AEState.backdoor validMsg bq s₁)) >>= k₁
    obtain ⟨hr, hrel'⟩ := aeChallenge_backdoor_rel validMsg bq hrel
    rw [← Prod.eta (AEState.backdoor validMsg bq s₀),
      ← Prod.eta (AEState.backdoor validMsg bq s₁)]
    simp only [map_pure, Prod.map_apply, _root_.id_eq, pure_bind]
    rw [hr]
    exact hk (.inr _) _ _ hrel'

/-- At `C = ∅`, any adversary `A` and environment `Z` have identically distributed outputs against
`faeChallenge validMsg false` and `faeChallenge validMsg true`. -/
theorem exec_faeChallenge_eq (validMsg : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEChallengeInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (Z : Environment 2 AEChallengeInput AEOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (faeChallenge validMsg false).toProtocol A ∅ Z κ z =
      exec (faeChallenge validMsg true).toProtocol A ∅ Z κ z := by
  rw [exec_eq_exec_dummy (faeChallenge validMsg false).toProtocol,
    exec_eq_exec_dummy (faeChallenge validMsg true).toProtocol,
    exec_dummyAdversary, exec_dummyAdversary]
  simp only [Machine.run, Machine.link, IdealFunctionality.toProtocol, faeChallenge,
    corruptRouter, ProbOracleComp.sample_pure, pure_bind]
  refine congrArg Machine.closeProgram ?_
  rw [← bind_pure_comp Prod.fst, ← bind_pure_comp Prod.fst]
  exact Machine.runFrom_intertwine
    (corruptRouter ∅ ((faeChallenge validMsg false).toProtocol κ ∅))
    (corruptRouter ∅ ((faeChallenge validMsg true).toProtocol κ ∅))
    (fun _ => True) AEChallengeRel (absorbAdversary ∅ A Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (p := Sum.elim (fun _ => True) (fun _ => True))
      (fun q => by cases q <;> trivial) _)
    _ _ (aeChallengeRel_init κ)
    _ _ (fun a _ _ _ => rfl) fun q _ _ k₀ k₁ _ hrel hk =>
      aeChallenge_handle_step validMsg q hrel k₀ k₁ hk

/-- Every UC execution on `faeChallenge` at `C = ∅` has distinguishing advantage `0`. -/
theorem advantage_faeChallenge_eq_zero (validMsg : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEChallengeInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (Z : Environment 2 AEChallengeInput AEOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (faeChallenge validMsg false).toProtocol (faeChallenge validMsg true).toProtocol
      A A ∅ Z κ z = 0 := by
  simp [advantage, exec_faeChallenge_eq]

/-- **Concrete `0`-error UC AE confidentiality:** against any resource predicate `Within` and any
adversary `A`, `faeChallenge validMsg false` and `faeChallenge validMsg true` at `C = ∅` are
`Game.IndistinguishableWithin` with concrete error `0`. -/
theorem indistinguishableWithin_faeChallenge {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEChallengeInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (Within : ℕ → Resource → Environment 2 AEChallengeInput AEOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (faeChallenge validMsg false).toProtocol A ∅ Z κ z).eval)
      (fun Z κ => (exec (faeChallenge validMsg true).toProtocol A ∅ Z κ z).eval)
      Within (fun _ _ => 0) :=
  fun _ _ Z _ => by simp [exec_faeChallenge_eq]

/-- Asymptotic UC AE confidentiality over any admissible environment class. -/
theorem indistinguishable_faeChallenge (validMsg : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEChallengeInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (z : List Bool) (Admissible : Environment 2 AEChallengeInput AEOutput AdvQ AdvR → Prop) :
    Game.Indistinguishable
      (fun Z κ => (exec (faeChallenge validMsg false).toProtocol A ∅ Z κ z).eval)
      (fun Z κ => (exec (faeChallenge validMsg true).toProtocol A ∅ Z κ z).eval)
      Admissible :=
  (indistinguishableWithin_faeChallenge validMsg A (fun _ (_ : ℕ) _ => True) z).indistinguishable
    (fun _ => True) (fun _ _ => ⟨fun _ => 0, trivial, fun _ => trivial⟩)
    fun _ _ => negligible_zero

/-! ### Concrete UC AE integrity (`aeForgeGame`) -/

/-- Instrumented ideal AE state tracking honest sender submissions and whether receiver `1` ever
output a plaintext not previously submitted by sender `0`. -/
structure AEForgeState where
  /-- Underlying `AEState`. -/
  ae : AEState
  /-- Plaintexts accepted on honest sender `0` so far. -/
  sent : List (List Bool) := []
  /-- Whether receiver `1` ever output an unauthenticated plaintext `m ∉ sent`. -/
  forged : Bool := false
  deriving DecidableEq, Repr

/-- Instrumented AE machine mirroring `fae validMsg` on all party and backdoor ports, with flag
`acceptAll` enabling a broken unauthenticated `deliverRecv` mode (`AEReady1.plaintext m?`). -/
def aeForgeMachine (validMsg : ℕ → List Bool → Bool) (acceptAll : Bool) (κ : ℕ)
    (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (protocolSpec 2 AEInput AEOutput AEBackQ AEBackR) where
  State := AEForgeState
  init := pure { ae := { secParam := κ, anyCorrupt := decide C.Nonempty } }
  handle
    | .inl (i, x) => fun s =>
      let res := AEState.input validMsg i x s.ae
      let sent' :=
        if i = 0 then match x with
          | .send m =>
            if s.ae.pending0.isNone && validMsg s.ae.secParam m then m :: s.sent else s.sent
          | .poll => s.sent
        else s.sent
      let forged' :=
        if i = 1 then match res.1 with
          | some (.received (some m)) => s.forged || !(sent'.contains m)
          | _ => s.forged
        else s.forged
      pure (res.1, { ae := res.2, sent := sent', forged := forged' })
    | .inr q => fun s =>
      let res :=
        if acceptAll then
          match q with
          | .deliverRecv _ m? =>
            (.ack, { s.ae with ready1 := some (.plaintext m?) })
          | _ => AEState.backdoor validMsg q s.ae
        else AEState.backdoor validMsg q s.ae
      pure (res.1, { s with ae := res.2 })

/-- Concrete UC AE integrity experiment: runs `(A, Z)` against `aeForgeMachine validMsg acceptAll`
at `C = ∅` and outputs whether receiver `1` accepted an unauthenticated plaintext. -/
noncomputable def aeForgeGame (validMsg : ℕ → List Bool → Bool) (acceptAll : Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (z : List Bool) (Z : Environment 2 AEInput AEOutput AdvQ AdvR) (κ : ℕ) : Game :=
  ProbComp.eval <| Machine.closeProgram do
    let s₀ ← ProbOracleComp.sample
      (execMachine (fun k C => aeForgeMachine validMsg acceptAll k C) A κ ∅).init
    let (_, _, forgeState) ←
      (execMachine (fun k C => aeForgeMachine validMsg acceptAll k C) A κ ∅).runFrom
        (Z κ z) s₀
    pure forgeState.forged

private theorem aeForgeGame_eq_corruptRouter (validMsg : ℕ → List Bool → Bool) (acceptAll : Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (z : List Bool) (Z : Environment 2 AEInput AEOutput AdvQ AdvR) (κ : ℕ) :
    aeForgeGame validMsg acceptAll A z Z κ =
      (Machine.closeEval
        ((corruptRouter ∅ (aeForgeMachine validMsg acceptAll κ ∅)).runFrom
          (absorbAdversary ∅ A Z κ z)
          { ae := { secParam := κ, anyCorrupt := false } })).map
        fun res => res.2.forged := by
  let M : Machine OracleSpec.empty (execSpec 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ)
      (RoutedNetR AEOutput AEBackR)) :=
    corruptRouter ∅ (aeForgeMachine validMsg acceptAll κ ∅)
  let sM₀ : M.State := { ae := { secParam := κ, anyCorrupt := false } }
  have hinit : M.init = pure sM₀ := rfl
  dsimp only [aeForgeGame, execMachine, absorbAdversary, Machine.link]
  erw [Machine.comp_init, hinit, pure_bind, ProbOracleComp.sample_bind, Machine.runFrom_bind]
  simp only [Machine.runFrom_map, Machine.closeProgram_bind, Machine.closeProgram_sample,
    ProbComp.eval_bind, Machine.closeEval_bind, PMF.map_bind]
  erw [PMF.bind_bind]
  rw [show (M.runFrom (ProbOracleComp.sample (liftAdversary (A κ ∅)).init)
      sM₀) =
    (fun sA => (sA, sM₀)) <$>
      ProbOracleComp.sample (liftAdversary (A κ ∅)).init from Machine.runFrom_sample _ _ _]
  rw [Machine.closeEval_map, Machine.closeEval_sample, PMF.bind_map]
  refine congrArg (PMF.bind (A κ ∅).init.eval) (funext fun sA => ?_)
  erw [ProbOracleComp.sample_pure, Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind]
  erw [Machine.runFrom_comp, Machine.closeProgram_map, ProbComp.eval_map, PMF.bind_map]
  simp only [Function.comp_def]
  erw [Machine.closeEval_map, PMF.map_comp]
  rfl

private abbrev AEForgeInv (s : AEForgeState) : Prop :=
  s.ae.anyCorrupt = false ∧ s.forged = false ∧
    (∀ m, s.ae.pending0 = some m → m ∈ s.sent) ∧
    (∀ m?, s.ae.ready1 ≠ some (.plaintext m?)) ∧
    ∀ c m, s.ae.table.lookup c = some m → m ∈ s.sent

private theorem aeForgeInv_mem_insertTableIfAbsent {tbl : List (List Bool × List Bool)}
    {sent : List (List Bool)}
    (htbl : ∀ c m, tbl.lookup c = some m → m ∈ sent)
    {c₀ m₀ : List Bool} (hm₀ : m₀ ∈ sent) (c m : List Bool)
    (hl : (insertTableIfAbsent tbl c₀ m₀).lookup c = some m) : m ∈ sent := by
  unfold insertTableIfAbsent at hl
  split_ifs at hl
  · exact htbl c m hl
  · simp only [List.lookup_cons] at hl
    cases hcc : (c == c₀) with
    | true =>
      rw [hcc] at hl
      injection hl with hmeq
      exact hmeq ▸ hm₀
    | false =>
      rw [hcc] at hl
      exact htbl c m hl

private theorem aeForgeInv_input_step (validMsg : ℕ → List Bool → Bool) (κ : ℕ)
    (i : Fin 2) (x : AEInput) (s : AEForgeState) (hs : AEForgeInv s)
    {y : protocolSpec 2 AEInput AEOutput AEBackQ AEBackR (.inl (i, x)) × AEForgeState}
    (hy : y ∈ (Machine.closeEval
      (((aeForgeMachine validMsg false κ ∅).handle (.inl (i, x))).run s)).support) :
    AEForgeInv y.2 := by
  rcases hs with ⟨hcor, hforged, hpend, hr1, htbl⟩
  change y ∈ (Machine.closeEval (pure _)).support at hy
  rw [Machine.mem_support_closeEval_pure] at hy
  subst hy
  rcases i with ⟨_ | _ | n, hi⟩
  · have hi0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
    rw [hi0]
    have h01 : ((0 : Fin 2) = 1) = False := by decide
    cases x with
    | send m =>
      simp only [AEState.input, ite_true, h01, ite_false]
      split_ifs with hok
      · refine ⟨hcor, hforged, ?_, hr1, fun c m' hm' => List.mem_cons_of_mem _ (htbl c m' hm')⟩
        intro m' hm'
        dsimp only at hm'
        injection hm' with hmeq
        subst hmeq
        exact List.mem_cons_self
      · exact ⟨hcor, hforged, hpend, hr1, htbl⟩
    | poll =>
      simp only [AEState.input, ite_true, h01, ite_false]
      exact ⟨hcor, hforged, hpend, hr1, htbl⟩
  · have hi1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
    rw [hi1]
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    cases x with
    | send _ =>
      simp only [AEState.input, h10, ite_true, ite_false]
      exact ⟨hcor, hforged, hpend, hr1, htbl⟩
    | poll =>
      simp only [AEState.input, h10, ite_true, ite_false]
      cases hr : s.ae.ready1 with
      | none => exact ⟨hcor, hforged, hpend, hr1, htbl⟩
      | some r =>
        cases r with
        | plaintext m? => exact absurd hr (hr1 m?)
        | tableRef c =>
          simp only [AEReady1.resolve]
          cases hlu : s.ae.table.lookup c with
          | none => exact ⟨hcor, hforged, hpend, by simp, htbl⟩
          | some m =>
            have hmem : m ∈ s.sent := htbl c m hlu
            exact ⟨hcor, by simp [hforged, hmem], hpend, by simp, htbl⟩
  · omega

private theorem aeForgeInv_backdoor_step (validMsg : ℕ → List Bool → Bool) (κ : ℕ)
    (q : AEBackQ) (s : AEForgeState) (hs : AEForgeInv s)
    {y : protocolSpec 2 AEInput AEOutput AEBackQ AEBackR (.inr q) × AEForgeState}
    (hy : y ∈ (Machine.closeEval
      (((aeForgeMachine validMsg false κ ∅).handle (.inr q)).run s)).support) :
    AEForgeInv y.2 := by
  rcases hs with ⟨hcor, hforged, hpend, hr1, htbl⟩
  change y ∈ (Machine.closeEval (pure _)).support at hy
  rw [Machine.mem_support_closeEval_pure] at hy
  subst hy
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases q with
  | readPendingSend => exact ⟨hcor, hforged, hpend, hr1, htbl⟩
  | deliverSend c =>
    cases hp : s.ae.pending0 with
    | none =>
      simp only [AEState.backdoor, hp]
      exact ⟨hcor, hforged, hpend, hr1, htbl⟩
    | some m =>
      simp only [AEState.backdoor, hp, hcor, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, hforged, by simp, hr1, ?_⟩
      intro c' m' hm'
      exact aeForgeInv_mem_insertTableIfAbsent htbl (hpend m hp) c' m' hm'
  | deliverRecv c m? =>
    refine ⟨hcor, hforged, hpend, ?_, htbl⟩
    intro m?' h
    simp [AEState.backdoor, hcor] at h

private theorem aeForgeInv_step (validMsg : ℕ → List Bool → Bool) (κ : ℕ)
    (q₀ : (Fin 2 × AEInput) ⊕ AEBackQ) (s : AEForgeState)
    (hs : AEForgeInv s) {y : protocolSpec 2 AEInput AEOutput AEBackQ AEBackR q₀ × AEForgeState}
    (hy : y ∈ (Machine.closeEval
      (((aeForgeMachine validMsg false κ ∅).handle q₀).run s)).support) :
    AEForgeInv y.2 := by
  rcases q₀ with ⟨i, x⟩ | q
  · exact aeForgeInv_input_step validMsg κ i x s hs hy
  · exact aeForgeInv_backdoor_step validMsg κ q s hs hy

/-- Against honest `fae` at `C = ∅`, `aeForgeGame` always evaluates to `PMF.pure false` for every
adversary `A`, every environment `Z`, every `κ`, and every auxiliary input `z`. -/
theorem aeForgeGame_false_eq (validMsg : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (z : List Bool) (Z : Environment 2 AEInput AEOutput AdvQ AdvR) (κ : ℕ) :
    aeForgeGame validMsg false A z Z κ = PMF.pure false := by
  rw [aeForgeGame_eq_corruptRouter, PMF.map_eq_pure_iff]
  intro res hres
  have hinv := corruptRouter_invariant_of_mem_support_runFrom ∅
    (aeForgeMachine validMsg false κ ∅)
    (fun s₁ s₂ => AEForgeInv s₁ → AEForgeInv s₂)
    (fun _ hs => hs)
    (fun hab hbc hs => hbc (hab hs))
    (fun q₀ s' y hy hs' => aeForgeInv_step validMsg κ q₀ s' hs' hy)
    (absorbAdversary ∅ A Z κ z)
    { ae := { secParam := κ, anyCorrupt := false } }
    hres
    ⟨rfl, rfl, by simp, by simp, by simp⟩
  exact hinv.2.1

/-- **Concrete `0`-error UC AE integrity:** against honest `fae` at `C = ∅`, no environment `Z`
and adversary `A` can succeed in `aeForgeGame` (`Game.SuccWithin` with error `0`). -/
theorem succWithin_aeForgeGame {Resource : Type*}
    (validMsg : ℕ → List Bool → Bool)
    {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AEInput AEOutput AEBackQ AEBackR AdvQ AdvR)
    (Within : ℕ → Resource → Environment 2 AEInput AEOutput AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.SuccWithin (aeForgeGame validMsg false A z) Within (fun _ _ => 0) :=
  fun κ _ Z _ => by simp [aeForgeGame_false_eq, Game.succProbability]

/-! ### Concrete 2-query breaks and universal refutations -/

/-- Broken L/R AE functionality identical to `faeChallenge` except that `readPendingSend` leaks
the raw pending plaintext `.plaintext m` even when `anyCorrupt = false`. -/
def faeLeakyChallenge (validMsg : ℕ → List Bool → Bool) (b : Bool) :
    IdealFunctionality 2 AEChallengeInput AEOutput AEBackQ AEBackR where
  State := (faeChallenge validMsg b).State
  init := (faeChallenge validMsg b).init
  onInput := (faeChallenge validMsg b).onInput
  onBackdoor q s :=
    match q with
    | .readPendingSend => pure (.pendingSend (s.pending0.map .plaintext), s)
    | _ => (faeChallenge validMsg b).onBackdoor q s

/-- `2`-query UC environment distinguishing `faeLeakyChallenge` in worlds `false` vs `true` by
submitting `(0^κ, 1^κ)` to sender `0` and inspecting `readPendingSend`. -/
def aeConfAttack :
    Environment 2 AEChallengeInput AEOutput (RoutedNetQ 2 AEChallengeInput AEBackQ)
      (RoutedNetR AEOutput AEBackR) :=
  fun κ _ => do
    let _ ← queryParty 0
      (AEChallengeInput.sendPair (List.replicate κ false) (List.replicate κ true))
    let r ← queryAdv (.inr .readPendingSend)
    pure <| decide (r = .inr (.pendingSend (some (.plaintext (List.replicate κ false)))))

/-- `aeConfAttack` makes at most `2` oracle queries for every `κ` and `z`. -/
theorem aeConfAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (aeConfAttack κ z).IsQueryBounded 2 := by
  unfold aeConfAttack
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (1 + (1 + 0))
  refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_
  refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_
  exact .pure _ 0

private theorem exec_aeConfAttack_faeLeaky (b : Bool) {κ : ℕ} (hκ : 1 ≤ κ) (z : List Bool) :
    exec (faeLeakyChallenge (fun κ m => m.length == κ) b).toProtocol
      (dummyAdversary 2 _ _) ∅ aeConfAttack κ z =
      pure (decide (b = false)) := by
  have hne : List.replicate κ true ≠ List.replicate κ false := by
    intro h
    have h0 := congrArg (·[0]?) h
    have hlt : 0 < κ := hκ
    simp [hlt] at h0
  let s₀ : AEState := { secParam := κ, anyCorrupt := false }
  let M := corruptRouter ∅ ((faeLeakyChallenge (fun κ m => m.length == κ) b).toProtocol κ ∅)
  have hinit : M.init = pure s₀ := rfl
  rw [exec_dummyAdversary]
  change Machine.closeProgram (M.link (aeConfAttack κ z)) = _
  dsimp only [Machine.link]
  erw [hinit, ProbOracleComp.sample_pure, pure_bind]
  dsimp only [aeConfAttack]
  erw [Machine.runFrom_bind, Machine.runFrom_query]
  dsimp only [M]
  rw [corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 0)]
  dsimp only [faeLeakyChallenge, faeChallenge, aeChallengeInput, IdealFunctionality.toProtocol,
    StateT.run]
  rw [ProbOracleComp.sample_pure]
  change Machine.closeProgram (Prod.fst <$> (pure _ >>= _)) = _
  erw [pure_bind]
  simp only [s₀, Option.isNone_none, List.length_replicate, beq_self_eq_true, Bool.true_and,
    ↓reduceIte]
  erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [IdealFunctionality.toProtocol, faeLeakyChallenge, StateT.run]
  rw [ProbOracleComp.sample_pure]
  change Machine.closeProgram (Prod.fst <$> ((Prod.map Sum.inr _root_.id <$> pure _) >>= _)) = _
  erw [map_pure]
  erw [Machine.closeProgram_pure]
  cases b
  · refine congrArg pure ?_
    change decide (Sum.inr (AEBackR.pendingSend (some (AEBackPending.plaintext
      (List.replicate κ false)))) =
      Sum.inr (AEBackR.pendingSend (some (AEBackPending.plaintext (List.replicate κ false))))) =
      true
    simp only [decide_eq_true_eq]
  · refine congrArg pure ?_
    change decide (Sum.inr (AEBackR.pendingSend (some (AEBackPending.plaintext
      (List.replicate κ true)))) =
      Sum.inr (AEBackR.pendingSend (some (AEBackPending.plaintext (List.replicate κ false))))) =
      false
    rw [decide_eq_false_iff_not]
    intro h
    injection h with h1
    injection h1 with h2
    exact hne (AEBackPending.plaintext.inj (Option.some.inj h2))

/-- For `1 ≤ κ`, `aeConfAttack` distinguishes the `false` and `true` worlds of
`faeLeakyChallenge (fun κ m => m.length == κ)` with exact advantage `1`. -/
theorem advantage_aeConfAttack_faeLeaky (κ : ℕ) (hκ : 1 ≤ κ) (z : List Bool) :
    advantage (faeLeakyChallenge (fun κ m => m.length == κ) false).toProtocol
      (faeLeakyChallenge (fun κ m => m.length == κ) true).toProtocol
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) ∅ aeConfAttack κ z = 1 := by
  dsimp only [advantage]
  have hf := exec_aeConfAttack_faeLeaky false hκ z
  have ht := exec_aeConfAttack_faeLeaky true hκ z
  rw [hf, ht]
  rw [show decide (false = false) = true by decide,
    show decide (true = false) = false by decide]
  simp only [ProbComp.eval_pure, Game.advantage_pure_false, Game.succProbability, PMF.pure_apply,
    ↓reduceIte, ENNReal.toNNReal_one]

/-- **Universal concrete confidentiality refutation:** no `{Within}` admitting `aeConfAttack`
can hold with concrete error `< 1` at `1 ≤ κ` against `faeLeakyChallenge`. -/
theorem not_aeConfWithin_faeLeaky {Resource : Type*}
    {Within : ℕ → Resource →
      Environment 2 AEChallengeInput AEOutput (RoutedNetQ 2 AEChallengeInput AEBackQ)
        (RoutedNetR AEOutput AEBackR) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (hκ : 1 ≤ κ) (z : List Bool)
    (hZ : Within κ r aeConfAttack) (hε : ε κ r < 1) :
    ¬ Game.IndistinguishableWithin
      (fun Z k => (exec (faeLeakyChallenge (fun n m => m.length == n) false).toProtocol
        (dummyAdversary 2 _ _) ∅ Z k z).eval)
      (fun Z k => (exec (faeLeakyChallenge (fun n m => m.length == n) true).toProtocol
        (dummyAdversary 2 _ _) ∅ Z k z).eval)
      Within ε := by
  intro hsec
  have hadv := hsec κ r aeConfAttack hZ
  have h1 := advantage_aeConfAttack_faeLeaky κ hκ z
  dsimp only [advantage] at h1
  rw [← h1] at hε
  exact not_lt_of_ge hadv hε

/-- `2`-query UC environment forging an unauthenticated plaintext against `acceptAll = true` by
injecting `deliverRecv [] (some [true])` and polling receiver `1`. -/
def aeForgeAttack :
    Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ) (RoutedNetR AEOutput AEBackR) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (.deliverRecv [] (some [true])))
    let _ ← queryParty 1 .poll
    pure true

/-- `aeForgeAttack` makes at most `2` oracle queries for every `κ` and `z`. -/
theorem aeForgeAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (aeForgeAttack κ z).IsQueryBounded 2 := by
  unfold aeForgeAttack
  change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1)) _ (1 + (1 + 0))
  refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_
  refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_
  exact .pure _ 0

/-- Against unauthenticated `acceptAll = true`, `aeForgeAttack` attains forgery probability `1`. -/
theorem succProbability_aeForgeAttack_acceptAll (validMsg : ℕ → List Bool → Bool)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (aeForgeGame validMsg true (dummyAdversary 2 _ _) z aeForgeAttack κ) = 1 := by
  have heq :
      aeForgeGame validMsg true (dummyAdversary 2 _ _) z aeForgeAttack κ = PMF.pure true := by
    rw [aeForgeGame_eq_corruptRouter, absorbAdversary_dummy]
    dsimp only [aeForgeAttack]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
    dsimp only [aeForgeMachine, StateT.run]
    change PMF.map _ (Machine.closeEval ((Prod.map Sum.inr _root_.id <$> pure _) >>= _)) = _
    erw [map_pure, pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty 1)]
    dsimp only [aeForgeMachine, AEState.input, AEReady1.resolve, StateT.run, Prod.map, id]
    change PMF.map _ (Machine.closeEval (pure _ >>= _)) = _
    erw [pure_bind, Machine.runFrom_pure, Machine.closeEval_pure]
    simp only [one_ne_zero, ↓reduceIte, List.contains_nil, Bool.not_false, Bool.false_or,
      PMF.pure_map]
  simp [heq, Game.succProbability]

/-- **Universal concrete integrity refutation:** no `{Within}` admitting `aeForgeAttack` can bound
`aeForgeGame validMsg true` strictly below `1`. -/
theorem not_aeForgeWithin_acceptAll {Resource : Type*} (validMsg : ℕ → List Bool → Bool)
    {Within : ℕ → Resource →
      Environment 2 AEInput AEOutput (RoutedNetQ 2 AEInput AEBackQ)
        (RoutedNetR AEOutput AEBackR) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hZ : Within κ r aeForgeAttack) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (aeForgeGame validMsg true (dummyAdversary 2 _ _) z) Within ε := by
  intro hsec
  have hs := hsec κ r aeForgeAttack hZ
  rw [succProbability_aeForgeAttack_acceptAll validMsg κ z] at hs
  exact not_lt_of_ge hs hε

end Cslib.Crypto.Protocols.UC
