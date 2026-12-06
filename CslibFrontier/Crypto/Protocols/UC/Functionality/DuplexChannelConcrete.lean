/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannel
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Security Bounds and Tampering Breaks for `fauthDuplex`

This module is **original library infrastructure (no cited source)** complementing
`fauthDuplex` (`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean`, itself an
original pull-model adaptation after `[Canetti2020]`) with concrete-security `Game.SuccWithin`
bounds, a slot-preservation invariant (`execMachine_fauthDuplex_mem_support_slot_msg`), and a
sharp tampering separation (`malleableDuplex`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DuplexInteract`,
  `Cslib.Crypto.Protocols.UC.duplexExecSpec`, `Cslib.Crypto.Protocols.UC.DuplexProtocol`:
  adversary/body pair and interface abbreviations for 2-party `fauthDuplex`-typed protocols.
* `Cslib.Crypto.Protocols.UC.DuplexProgNoSend`: query predicate asserting a UC execution program
  makes no direct `send` call on party `i`.
* `Cslib.Crypto.Protocols.UC.duplexIntegrityEnv`,
  `Cslib.Crypto.Protocols.UC.duplexIntegrityGame`: honest sender `i` submits `w κ`, the
  adversary and environment body interact freely, and receiver `1 - i` tests for delivery of any
  word `w' ≠ w κ`.
* `Cslib.Crypto.Protocols.UC.duplexUnauthForgeEnv`,
  `Cslib.Crypto.Protocols.UC.duplexUnauthForgeGame`: unauthenticated-forgery game in which
  honest sender `i` never sends and receiver `1 - i` checks for any `some _` output.
* `Cslib.Crypto.Protocols.UC.malleableDuplex`,
  `Cslib.Crypto.Protocols.UC.duplexTamperWitness`: non-authenticated duplex variant applying an
  arbitrary modifier `tamper : List Bool → List Bool` upon `DuplexBackdoor.release`, paired with
  an explicit `1`-query adversary/body witness.

## Main results

* `Cslib.Crypto.Protocols.UC.execMachine_fauthDuplex_mem_support_slot_msg`: running any program
  `prog` against `execMachine (fauthDuplex dom).toProtocol A κ C` preserves `(sD.get i).msg = w?`
  on every reachable state; when `w?.isSome`, first-valid-wins keeps `some w` even if `i ∈ C` or
  `prog` calls `send` on `i`, while when `w? = none`, preservation assumes `i ∉ C` and
  `DuplexProgNoSend i prog`.
* `Cslib.Crypto.Protocols.UC.duplexIntegrityGame_fauthDuplex_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fauthDuplex_integrity_succWithin`: for any honest sender `i ∉ C`
  (allowing `1 - i ∈ C`) and `w : ℕ → List Bool` with `dom κ (w κ) = true`, `duplexIntegrityGame`
  evaluates to `PMF.pure false`, giving `Game.SuccWithin` error `0` over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.UC.fauthDuplex_unauthForge_succWithin`: when `i ∉ C` and
  `DuplexProgNoSend i (D.body κ z)`, `duplexUnauthForgeGame` achieves `Game.SuccWithin` error `0`.
* `Cslib.Crypto.Protocols.UC.succProbability_duplexIntegrityGame_malleable_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_malleableDuplex_integrity_succWithin_lt`: when `dir ∉ C` and
  `1 - dir ∉ C` (forcing `C = ∅` on `Fin 2`), `dom κ (w κ) = true`, and `tamper (w κ) ≠ w κ`,
  `duplexTamperWitness dir` achieves exact success probability `1` against `malleableDuplex`,
  refuting `Game.SuccWithin` below `1` over any `{Within}` admitting `duplexTamperWitness dir`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the section "Authenticated
  Communication".
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

section ConcreteDuplex

/-- Execution oracle interface for duplex channel environments. -/
abbrev duplexExecSpec (AdvQ AdvR : Type) :=
  execSpec 2 AuthInput (List Bool) AdvQ AdvR

/-- A `(ExecAdversary, Environment body)` pair interacting with a `fauthDuplex`-typed 2-party
protocol. -/
structure DuplexInteract (AdvQ AdvR : Type) : Type 1 where
  /-- The interactive adversary talking to the routed backdoor port. -/
  adv : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR
  /-- The environment interaction body executed between sending and receiving. -/
  body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit

/-- Type of 2-party protocols with the unrouted `DuplexBackdoor` interface of `fauthDuplex`. -/
abbrev DuplexProtocol :=
  Protocol 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))

/-- Predicate asserting an execution program never sends on honest party `i` directly. -/
@[expose] def DuplexProgNoSend {AdvQ AdvR α : Type} (i : Fin 2)
    (prog : ProbOracleComp (duplexExecSpec AdvQ AdvR) α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
    | Sum.inl (j, .send _) => j ≠ i
    | _ => True) prog

/-- Concrete integrity environment: honest sender `i` sends `w`, `body` interacts freely, and
honest receiver `1 - i` polls `recv`; outputs `true` iff `1 - i` receives some word `w' ≠ w`. -/
@[expose] def duplexIntegrityEnv {AdvQ AdvR : Type} (i : Fin 2) (w : List Bool)
    (body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit) :
    Environment 2 AuthInput (List Bool) AdvQ AdvR :=
  fun κ z => do
    let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) i (.send w)
    body κ z
    let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
    return match out with
      | none => false
      | some w' => decide (w' ≠ w)

/-- Concrete integrity game for duplex channel protocols over a `κ`-indexed message family
`w : ℕ → List Bool`. -/
@[expose] noncomputable def duplexIntegrityGame {AdvQ AdvR : Type} (π : DuplexProtocol)
    (i : Fin 2) (w : ℕ → List Bool) (C : Finset (Fin 2)) (z : List Bool)
    (D : DuplexInteract AdvQ AdvR) (κ : ℕ) : Game :=
  (exec π D.adv C (duplexIntegrityEnv i (w κ) D.body) κ z).eval

/-- Concrete unauthenticated-forgery environment: honest sender `i` never sends `w`, `body`
interacts freely, and receiver `1 - i` polls `recv`; outputs `true` iff `some _` is received. -/
@[expose] def duplexUnauthForgeEnv {AdvQ AdvR : Type} (i : Fin 2)
    (body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit) :
    Environment 2 AuthInput (List Bool) AdvQ AdvR :=
  fun κ z => do
    body κ z
    let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
    return out.isSome

/-- Concrete unauthenticated-forgery game for duplex channel protocols. -/
@[expose] noncomputable def duplexUnauthForgeGame {AdvQ AdvR : Type} (π : DuplexProtocol)
    (i : Fin 2) (C : Finset (Fin 2)) (z : List Bool) (D : DuplexInteract AdvQ AdvR) (κ : ℕ) :
    Game :=
  (exec π D.adv C (duplexUnauthForgeEnv i D.body) κ z).eval

private theorem duplex_input_preserves_slot_msg (dom : ℕ → List Bool → Bool) (i j : Fin 2)
    (x : AuthInput) (s : DuplexState) (w? : Option (List Bool))
    (hs : (s.get i).msg = w?) (hnoSend : w? = none → ∀ v, x = .send v → j ≠ i) :
    ((DuplexState.input dom j x s).2.get i).msg = w? := by
  cases x with
  | recv => exact hs
  | send v =>
    by_cases hji : j = i
    · subst hji
      cases hw : w? with
      | none => exact False.elim (hnoSend hw v rfl rfl)
      | some w =>
        have hmsg : (s.get j).msg = some w := hs.trans hw
        simp [DuplexState.input, AuthSlot.submit, hmsg]
    · simpa [DuplexState.input, DuplexState.get_set_of_ne _ (Ne.symm hji)] using hs

private theorem duplex_backdoor_preserves_slot_msg (i : Fin 2) (q : DuplexBackdoor)
    (s : DuplexState) : ((DuplexState.backdoor q s).2.get i).msg = (s.get i).msg := by
  cases q with
  | leak j => rfl
  | release j =>
    by_cases hji : j = i
    · subst hji
      simp only [DuplexState.backdoor, AuthSlot.release, DuplexState.get_set_self]
      split_ifs <;> rfl
    · simp only [DuplexState.backdoor, DuplexState.get_set_of_ne _ (Ne.symm hji)]

private theorem routed_preserves_slot_msg {dom : ℕ → List Bool → Bool} {C : Finset (Fin 2)}
    {i : Fin 2} (κ : ℕ) (w? : Option (List Bool)) (hnone : w? = none → i ∉ C) {α : Type}
    (netProg : ProbOracleComp (netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
      (RoutedNetR (List Bool) (Option (List Bool)))) α)
    (s : DuplexState) (hs : (s.get i).msg = w?) :
    ∀ p ∈ (closeEval ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
      (liftNet netProg) s)).support, (p.2.get i).msg = w? := by
  intro p hp
  erw [closeEval_runFrom_liftNet] at hp
  refine ProbOracleComp.runWith_invariant
    (fun q t => closeEval (((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).handle
      (.inr q)).run t))
    (fun t => (t.get i).msg = w?) (fun q t ht a s' hy => ?_) netProg s hs p.1 p.2 hp
  rcases q with ⟨j, x⟩ | bq
  · by_cases hj : j ∈ C
    · erw [corruptRouter_handle_inr_inl_of_mem _ _ hj, StateT.run_map, closeEval_map,
        PMF.mem_support_map_iff] at hy
      obtain ⟨r, hr, hpair⟩ := hy
      obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
      dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run] at hr
      simp only [ProbOracleComp.sample_pure] at hr
      erw [closeEval_pure, PMF.mem_support_pure_iff] at hr
      rw [congrArg Prod.snd hr]
      exact duplex_input_preserves_slot_msg dom i j x t w? ht fun hw _ _ hji =>
        hnone hw (hji ▸ hj)
    · rw [corruptRouter_handle_inr_inl_of_notMem _ _ hj, StateT.run_pure, closeEval_pure,
        PMF.mem_support_pure_iff] at hy
      cases hy
      exact ht
  · erw [corruptRouter_handle_inr_inr, StateT.run_map, closeEval_map,
      PMF.mem_support_map_iff] at hy
    obtain ⟨r, hr, hpair⟩ := hy
    obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
    dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run] at hr
    simp only [ProbOracleComp.sample_pure] at hr
    erw [closeEval_pure, PMF.mem_support_pure_iff] at hr
    rw [congrArg Prod.snd hr]
    exact (duplex_backdoor_preserves_slot_msg i bq t).trans ht

/-- Under `execMachine (fauthDuplex dom).toProtocol A κ C`, running `prog` from state `s`
preserves `(s.2.get i).msg = w?` across every reachable state: when `w?.isSome`, first-valid-wins
keeps `some w` even if `i ∈ C` or `prog` calls `send` on `i`; when `w? = none`, preservation
assumes honest `i ∉ C` and `DuplexProgNoSend i prog`. -/
theorem execMachine_fauthDuplex_mem_support_slot_msg {dom : ℕ → List Bool → Bool}
    {C : Finset (Fin 2)} {i : Fin 2} {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    (κ : ℕ) (w? : Option (List Bool)) {α : Type}
    (prog : ProbOracleComp (duplexExecSpec AdvQ AdvR) α)
    (s : (execMachine ((fauthDuplex dom).toProtocol) A κ C).State)
    (hs : (s.2.get i).msg = w?)
    (hnone : w? = none → i ∉ C ∧ DuplexProgNoSend i prog) :
    ∀ a sA sD, (a, sA, sD) ∈
      (closeEval ((execMachine ((fauthDuplex dom).toProtocol) A κ C).runFrom prog s)).support →
      (sD.get i).msg = w? := by
  intro a sA sD hp
  let Inv : (Fin 2 × AuthInput) ⊕ AdvQ → Prop := fun q =>
    w? = none → match q with | .inl (j, .send _) => j ≠ i | _ => True
  have hinv : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv) prog := by
    by_cases hw : w? = none
    · exact (hnone hw).2.mono fun q hq => by
        rcases q with k | q
        · exact trivial
        · intro _; exact hq
    · exact OracleComp.QueriesSatisfy.of_forall (fun q => by
        rcases q with k | q
        · exact trivial
        · intro h'; exact False.elim (hw h')) prog
  refine Machine.mem_support_closeEval_runFrom_invariant
    (execMachine ((fauthDuplex dom).toProtocol) A κ C) Inv
    (fun s₁ s₂ => (s₁.2.get i).msg = w? → (s₂.2.get i).msg = w?)
    (fun _ => id) (fun h₁ h₂ h => h₂ (h₁ h)) prog hinv s hp ?_ hs
  rintro (⟨j, x⟩ | a) s' y hq hy hs'
  · by_cases hj : j ∈ C
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hj, StateT.run_pure, closeEval_pure,
        PMF.mem_support_pure_iff] at hy
      subst hy; exact hs'
    · rw [execMachine_handle_inl_of_notMem _ _ _ _ hj] at hy
      dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run, Functor.map,
        StateT.map] at hy
      simp only [ProbOracleComp.sample_pure] at hy
      erw [PMF.mem_support_pure_iff] at hy
      rcases hy with rfl
      exact duplex_input_preserves_slot_msg dom i j x s'.2 w? hs'
        fun hw _ hx => by subst hx; exact hq hw
  · rw [execMachine_handle_inr, closeEval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact routed_preserves_slot_msg κ w? (fun hw => (hnone hw).1)
      (((A κ C).handle a).run s'.1) s'.2 hs' z hz

private theorem execMachine_ideal_runFrom_queryParty_of_pure {BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 AuthInput (List Bool) BackQ BackR)
    (A : ExecAdversary 2 AuthInput (List Bool) BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) {i : Fin 2} (hi : i ∉ C) (x : AuthInput)
    (sA : (A κ C).State) (sF : F.State) {r : Option (List Bool)} {sF' : F.State}
    (h : F.onInput i x sF = pure (r, sF')) :
    (execMachine F.toProtocol A κ C).runFrom
        (queryParty (AdvQ := AdvQ) (AdvR := AdvR) i x) (sA, sF) =
      pure (r, (sA, sF')) := by
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ hi]
  dsimp only [IdealFunctionality.toProtocol, StateT.run]
  erw [h]
  simp only [ProbOracleComp.sample_pure, map_pure]
  rfl

private theorem fauthDuplex_init_mem_support {dom : ℕ → List Bool → Bool} {C : Finset (Fin 2)}
    {κ : ℕ} {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    {s : (execMachine ((fauthDuplex dom).toProtocol) A κ C).State}
    (hs : s ∈ (execMachine ((fauthDuplex dom).toProtocol) A κ C).init.eval.support) :
    s.2 = { secParam := κ } := by
  simp only [execMachine, liftAdversary, Machine.liftRight, Machine.comp, corruptRouter,
    fauthDuplex, IdealFunctionality.toProtocol, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind] at hs
  erw [PMF.mem_support_bind_iff] at hs
  obtain ⟨sA, _, hs'⟩ := hs
  erw [PMF.mem_support_pure_iff] at hs'
  subst hs'
  rfl

private theorem fauthDuplex_body_recv_eq_pure_false (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (C : Finset (Fin 2)) (κ : ℕ) (w? : Option (List Bool)) {AdvQ AdvR : Type}
    (D : DuplexInteract AdvQ AdvR) (z : List Bool)
    (hnone : w? = none → i ∉ C ∧ DuplexProgNoSend i (D.body κ z))
    (μ : PMF (execMachine (fauthDuplex dom).toProtocol D.adv κ C).State)
    (hμ : ∀ s ∈ μ.support, (s.2.get i).msg = w?) :
    (μ.bind fun s =>
      (closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).runFrom
        (do D.body κ z
            let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
            return out.elim false (fun v => decide (some v ≠ w?))) s)).map Prod.fst) =
      PMF.pure false := by
  refine PMF.bind_eq_pure_of_forall_mem_support fun s hs => ?_
  refine (PMF.map_eq_pure_iff).mpr ?_
  rintro ⟨b, s_end⟩ hb
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨⟨_, sA_mid, sD_mid⟩, hmid, hrecv⟩ := hb
  have hslot := execMachine_fauthDuplex_mem_support_slot_msg (dom := dom) D.adv κ w?
    (D.body κ z) s (hμ s hs) hnone () sA_mid sD_mid hmid
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hrecv
  obtain ⟨⟨out, s_after⟩, hout, hret⟩ := hrecv
  have hout_false : out.elim false (fun v => decide (some v ≠ w?)) = false := by
    by_cases hrec : 1 - i ∈ C
    · rw [Machine.runFrom_query, execMachine_handle_inl_of_mem _ _ _ _ hrec, StateT.run_pure,
        closeEval_pure, PMF.mem_support_pure_iff] at hout
      rcases hout with ⟨rfl, _⟩
      rfl
    · erw [execMachine_ideal_runFrom_queryParty_of_pure (fauthDuplex dom) D.adv κ C hrec .recv
        sA_mid sD_mid rfl, closeEval_pure, PMF.mem_support_pure_iff] at hout
      rcases hout with ⟨rfl, _⟩
      simp only [AuthSlot.read, sub_sub_cancel (1 : Fin 2) i, hslot]
      cases w? with
      | none => simp [Option.elim]
      | some w => by_cases hrel : (sD_mid.get i).released <;> simp [hrel]
  rw [Machine.runFrom_pure, closeEval_pure, PMF.mem_support_pure_iff] at hret
  exact (congrArg Prod.fst hret).trans hout_false

/-- Honest `fauthDuplex` integrity game evaluates to `PMF.pure false` whenever `i ∉ C` and
`dom κ (w κ) = true` (including when `1 - i ∈ C`, where `corruptRouter` returns `none`). -/
theorem duplexIntegrityGame_fauthDuplex_eq_pure_false (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (w : ℕ → List Bool) (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type}
    (D : DuplexInteract AdvQ AdvR) (κ : ℕ) (hi : i ∉ C) (hdom : dom κ (w κ) = true) :
    duplexIntegrityGame (fauthDuplex dom).toProtocol i w C z D κ = PMF.pure false := by
  have hprog :
      duplexIntegrityEnv i (w κ) D.body κ z =
        (do let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) i (.send (w κ))
            D.body κ z
            let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
            return out.elim false (fun v => decide (some v ≠ some (w κ)))) := by
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun out => ?_
    cases out <;> simp
  simp only [duplexIntegrityGame, exec]
  change closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).link
    (duplexIntegrityEnv i (w κ) D.body κ z)) = PMF.pure false
  rw [hprog]
  simp only [Machine.link, closeEval_bind, closeEval_sample, closeEval_map]
  refine Eq.trans ?_ (fauthDuplex_body_recv_eq_pure_false dom i C κ (some (w κ)) D z
    (fun h => by cases h)
    ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).init.eval.bind fun s0 =>
      (closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).runFrom
        (queryParty (AdvQ := AdvQ) (AdvR := AdvR) i (.send (w κ))) s0)).map Prod.snd)
    fun s1 hs1 => ?_)
  · rw [PMF.bind_bind]
    congr 1
    funext s0
    rw [Machine.runFrom_bind, closeEval_bind, PMF.map_bind]
    symm
    rw [PMF.bind_map]
    rfl
  · rw [PMF.mem_support_bind_iff] at hs1
    obtain ⟨s0, hs0, hx⟩ := hs1
    rw [PMF.mem_support_map_iff] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    erw [execMachine_ideal_runFrom_queryParty_of_pure (fauthDuplex dom) D.adv κ C hi (.send (w κ))
      s0.1 s0.2 rfl, closeEval_pure, PMF.mem_support_pure_iff] at hx
    subst hx
    have hinit := fauthDuplex_init_mem_support D.adv hs0
    have hem : (({ secParam := κ } : DuplexState).get i) = {} := by fin_cases i <;> rfl
    simp [AuthSlot.submit, hinit, hem, hdom]

/-- **Concrete authenticated integrity for `fauthDuplex`:** for any honest sender `i ∉ C` and valid
`κ`-indexed message family `w` (`∀ κ, dom κ (w κ) = true`), no computationally unbounded adversary
or environment can cause `1 - i` to output a different word `w' ≠ w κ` (`Game.SuccWithin` with `0`
error over any `{Within}`). -/
theorem fauthDuplex_integrity_succWithin (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (w : ℕ → List Bool) (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type}
    {Resource : Type*} (Within : ℕ → Resource → DuplexInteract AdvQ AdvR → Prop)
    (hi : i ∉ C) (hdom : ∀ κ, dom κ (w κ) = true) :
    Game.SuccWithin (duplexIntegrityGame (fauthDuplex dom).toProtocol i w C z) Within
      (fun _ _ => 0) := by
  intro κ _ D _
  rw [duplexIntegrityGame_fauthDuplex_eq_pure_false dom i w C z D κ hi (hdom κ)]
  simp [Game.succProbability, PMF.pure_apply]

/-- **Concrete unauthenticated-forgery impossibility for `fauthDuplex`:** when honest sender `i ∉ C`
never submits a word and the environment body satisfies `DuplexProgNoSend i (D.body κ z)`, no
adversarial interaction can forge a word on direction `i → 1 - i` (`Game.SuccWithin` with `0`
error against `fun κ (_ : Unit) D => DuplexProgNoSend i (D.body κ z)`). -/
theorem fauthDuplex_unauthForge_succWithin (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type} (hi : i ∉ C) :
    Game.SuccWithin (duplexUnauthForgeGame (fauthDuplex dom).toProtocol i C z)
      (fun κ (_ : Unit) (D : DuplexInteract AdvQ AdvR) => DuplexProgNoSend i (D.body κ z))
      (fun _ _ => 0) := by
  intro κ _ D hno
  have hev : duplexUnauthForgeGame (fauthDuplex dom).toProtocol i C z D κ = PMF.pure false := by
    have hprog :
        duplexUnauthForgeEnv i D.body κ z =
          (do D.body κ z
              let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
              return out.elim false (fun v => decide (some v ≠ none))) := by
      refine bind_congr fun _ => bind_congr fun out => ?_
      cases out <;> rfl
    simp only [duplexUnauthForgeGame, exec]
    change closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).link
      (duplexUnauthForgeEnv i D.body κ z)) = PMF.pure false
    rw [hprog]
    simp only [Machine.link, closeEval_bind, closeEval_sample, closeEval_map]
    exact fauthDuplex_body_recv_eq_pure_false dom i C κ none D z (fun _ => ⟨hi, hno⟩) _
      fun s0 hs0 => by
        rw [fauthDuplex_init_mem_support D.adv hs0]
        fin_cases i <;> rfl
  rw [hev]
  simp [Game.succProbability, PMF.pure_apply]

/-! ### Sharp unauthenticated/malleable tampering break (`= 1`) -/

/-- Unauthenticated/malleable variant of `fauthDuplex` whose `release` backdoor applies
`tamper` to the stored word while releasing it. -/
@[expose] def malleableDuplex (dom : ℕ → List Bool → Bool) (tamper : List Bool → List Bool) :
    IdealFunctionality 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) where
  State := DuplexState
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (DuplexState.input dom i x s)
  onBackdoor q s := match q with
    | .leak _ => pure (DuplexState.backdoor q s)
    | .release j =>
      let t := s.get j
      let t' : AuthSlot :=
        if t.msg.isSome then { msg := t.msg.map tamper, released := true } else t
      pure (none, s.set j t')

/-- Packaged explicit `1`-query tampering witness against `malleableDuplex`, sending
`DuplexBackdoor.release dir` via its adversary and triggering it with `1` call in its body. -/
@[expose] def duplexTamperWitness (dir : Fin 2) :
    DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool))) where
  adv := fun _ _ => {
    State := Unit
    init := pure ()
    handle _ := StateT.lift (queryNet (NetQ := RoutedNetQ 2 AuthInput DuplexBackdoor)
      (NetR := RoutedNetR (List Bool) (Option (List Bool))) (.inr (.release dir))) }
  body := fun _ _ => do
    let _ ← queryAdv ()
    pure ()

private theorem execMachine_ideal_runFrom_singleNetBackdoor {BackQ BackR : Type}
    (F : IdealFunctionality 2 AuthInput (List Bool) BackQ BackR)
    (bq : BackQ) (κ : ℕ) (C : Finset (Fin 2)) (sF : F.State)
    {r : BackR} {sF' : F.State} (h : F.onBackdoor bq sF = pure (r, sF')) :
    let A : ExecAdversary 2 AuthInput (List Bool) BackQ BackR Unit (RoutedNetR (List Bool) BackR) :=
      fun _ _ => {
        State := Unit
        init := pure ()
        handle := fun _ => StateT.lift (queryNet (.inr bq)) }
    (execMachine F.toProtocol A κ C).runFrom
        (queryAdv (AdvQ := Unit) (AdvR := RoutedNetR (List Bool) BackR) ()) ((), sF) =
      pure (.inr r, ((), sF')) := by
  intro A
  erw [Machine.runFrom_query, execMachine_handle_inr]
  dsimp only [A, liftNet, queryNet]
  erw [StateT.run_lift, Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
  simp only [Machine.liftRightProgram_pure]
  erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
  dsimp only [IdealFunctionality.toProtocol, StateT.run]
  erw [h]
  simp only [ProbOracleComp.sample_pure, Machine.runFrom_pure]
  rfl

/-- Exact success probability `1` against `malleableDuplex dom tamper` for `duplexTamperWitness`
whenever `dir ∉ C` and `1 - dir ∉ C` (which together force `C = ∅` on `Fin 2`, where both sender
and receiver are honest), `dom κ (w κ) = true`, and `tamper (w κ) ≠ w κ`. -/
theorem succProbability_duplexIntegrityGame_malleable_eq_one (dom : ℕ → List Bool → Bool)
    (tamper : List Bool → List Bool) (dir : Fin 2) (w : ℕ → List Bool) (C : Finset (Fin 2))
    (z : List Bool) (κ : ℕ) (hi : dir ∉ C) (hrec : 1 - dir ∉ C)
    (hdom : dom κ (w κ) = true) (htamper : tamper (w κ) ≠ w κ) :
    Game.succProbability (duplexIntegrityGame (malleableDuplex dom tamper).toProtocol
      dir w C z (duplexTamperWitness dir) κ) = 1 := by
  have hev : duplexIntegrityGame (malleableDuplex dom tamper).toProtocol
      dir w C z (duplexTamperWitness dir) κ = PMF.pure true := by
    have hem : (({ secParam := κ } : DuplexState).get dir) = {} := by fin_cases dir <;> rfl
    let s1 : DuplexState :=
      DuplexState.set { secParam := κ } dir { msg := some (w κ), released := false }
    let s2 : DuplexState :=
      DuplexState.set s1 dir { msg := some (tamper (w κ)), released := true }
    have hs1 : (malleableDuplex dom tamper).onInput dir (.send (w κ)) { secParam := κ } =
        pure (none, s1) := by
      simp [s1, malleableDuplex, DuplexState.input, AuthSlot.submit, hem, hdom]
    have hs2 : (malleableDuplex dom tamper).onBackdoor (.release dir) s1 =
        pure (none, s2) := by
      simp [s1, s2, malleableDuplex]
    have hs3 : (malleableDuplex dom tamper).onInput (1 - dir) .recv s2 =
        pure (some (tamper (w κ)), s2) := by
      simp [s2, malleableDuplex, DuplexState.input, AuthSlot.read, sub_sub_cancel (1 : Fin 2) dir]
    have hinit :
        (ProbOracleComp.sample
            (execMachine (malleableDuplex dom tamper).toProtocol
              (duplexTamperWitness dir).adv κ C).init :
          ProbOracleComp OracleSpec.empty
            (execMachine (malleableDuplex dom tamper).toProtocol
              (duplexTamperWitness dir).adv κ C).State) =
          pure ((), ({ secParam := κ } :
            (corruptRouter C ((malleableDuplex dom tamper).toProtocol κ C)).State)) := by
      simp [execMachine, liftAdversary, Machine.liftRight, Machine.comp, corruptRouter,
        malleableDuplex, IdealFunctionality.toProtocol, duplexTamperWitness]
    simp only [duplexIntegrityGame, exec, Machine.run, Machine.link, duplexIntegrityEnv]
    rw [hinit]
    erw [pure_bind, Machine.runFrom_bind]
    erw [execMachine_ideal_runFrom_queryParty_of_pure (malleableDuplex dom tamper)
      (duplexTamperWitness dir).adv κ C hi (.send (w κ)) () { secParam := κ } hs1]
    erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_bind]
    erw [execMachine_ideal_runFrom_singleNetBackdoor (malleableDuplex dom tamper) (.release dir) κ C
      s1 hs2]
    erw [pure_bind, Machine.runFrom_bind]
    erw [execMachine_ideal_runFrom_queryParty_of_pure (malleableDuplex dom tamper)
      (duplexTamperWitness dir).adv κ C hrec .recv () s2 hs3]
    erw [pure_bind, Machine.runFrom_pure, map_pure]
    simp [Machine.closeProgram_pure, ProbComp.eval_pure, htamper]
  rw [hev]
  simp [Game.succProbability, PMF.pure_apply]

/-- **Sharp counterexample against unauthenticated/malleable duplex channels:** over any `{Within}`
admitting `duplexTamperWitness dir`, `malleableDuplex dom tamper` refutes `Game.SuccWithin` at any
threshold `ε κ r < 1` whenever `dir ∉ C` and `1 - dir ∉ C` (which together force `C = ∅` on
`Fin 2`, where both sender and receiver are honest), `dom κ (w κ) = true`, and
`tamper (w κ) ≠ w κ`. -/
theorem not_malleableDuplex_integrity_succWithin_lt (dom : ℕ → List Bool → Bool)
    (tamper : List Bool → List Bool) (dir : Fin 2) (w : ℕ → List Bool) (C : Finset (Fin 2))
    (z : List Bool) {Resource : Type*}
    {Within : ℕ → Resource →
      DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hi : dir ∉ C) (hrec : 1 - dir ∉ C) (hdom : dom κ (w κ) = true)
    (htamper : tamper (w κ) ≠ w κ) (hA : Within κ r (duplexTamperWitness dir)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (duplexIntegrityGame (malleableDuplex dom tamper).toProtocol dir w C z)
      Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0)
        = Game.succProbability (duplexIntegrityGame
            (malleableDuplex dom tamper).toProtocol dir w C z (duplexTamperWitness dir) κ) :=
          (succProbability_duplexIntegrityGame_malleable_eq_one dom tamper dir w C z κ hi hrec hdom
            htamper).symm
      _ ≤ ε κ r := hsec κ r (duplexTamperWitness dir) hA
  exact hε.not_ge h1

end ConcreteDuplex

end Cslib.Crypto.Protocols.UC
