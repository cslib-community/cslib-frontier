/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannel
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete Security Bounds and Tampering Breaks for `fauthDuplex`

This module is **original library infrastructure (no cited source)** complementing
`fauthDuplex` (`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean`, itself an
original pull-model adaptation after `[Canetti2020]`) with concrete-security `Game.SuccWithin` and
`Game.IndistinguishableWithin` bounds, a `C = {1 - i}` slot-preservation invariant, and a sharp
tampering counterexample:

* **Authenticated integrity (`duplexIntegrityGame`, `duplexIntegrityGame_fauthDuplex_eq_pure_false`,
  `fauthDuplex_integrity_succWithin`):** for any `κ`-indexed message family `w : ℕ → List Bool`
  admitted by `dom` (`dom κ (w κ) = true`) and any honest sender `i ∉ C`, `duplexIntegrityGame`
  evaluates to `PMF.pure false` (`Game.SuccWithin` with error `0` over arbitrary `{Within}`).
  Unlike the `1 - i ∉ C` case (which tests non-tampered delivery), when `1 - i ∈ C`
  `corruptRouter` sets party `(1 - i)`'s `recv` output to `none`.
* **Corrupted-peer slot preservation (`execMachine_fauthDuplex_mem_support_slot_msg`):** under
  `i ∉ C` alone (allowing `1 - i ∈ C`), no adversary interaction (including corrupted-peer `send`
  or `recv` calls routed through `corruptRouter`) or permitted environment program can alter
  `(s.get i).msg` (preserving `some (w κ)` after an honest `send`, or `none` under
  `DuplexProgNoSend i`).
* **Unauthenticated forgery impossibility (`duplexUnauthForgeGame`,
  `fauthDuplex_unauthForge_succWithin`):** when honest sender `i ∉ C` never submits a word and the
  environment body satisfies `DuplexBodyNoSend i z κ D.body`, `duplexUnauthForgeGame` achieves
  `Game.SuccWithin` error `0` against `fun κ (_ : Unit) D => DuplexBodyNoSend i z κ D.body`.
* **Directional slot independence (`singleDirDuplex`, `WithinDuplexDir`,
  `fauthDuplex_dirIndep_indistinguishableWithin`):** for any interaction `(A, Z)` satisfying
  `WithinDuplexDir dir z C κ A Z` (queries restricted to direction `dir → 1 - dir`),
  `exec (fauthDuplex dom).toProtocol A C Z κ z` and
  `exec (singleDirDuplex dom dir).toProtocol A C Z κ z` are `0`-indistinguishable
  (`Game.IndistinguishableWithin`).
* **Sharp tampering break (`malleableDuplex`, `duplexTamperWitness`,
  `succProbability_duplexIntegrityGame_malleable_eq_one`,
  `not_malleableDuplex_integrity_succWithin_lt`):** replacing `AuthSlot.release` with an arbitrary
  modifier `tamper` satisfying `tamper (w κ) ≠ w κ` (e.g., `Cslib.Crypto.flipHeadBit`) lets
  `duplexTamperWitness dir` achieve exact success probability `1`, refuting `Game.SuccWithin`
  below `1` over any `{Within}` admitting `duplexTamperWitness dir`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

section ConcreteDuplex

/-- A `(ExecAdversary, Environment body)` pair interacting with a `fauthDuplex`-typed 2-party
protocol. -/
structure DuplexInteract (AdvQ AdvR : Type) : Type 1 where
  /-- The interactive adversary talking to the routed backdoor port. -/
  adv : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR
  /-- The environment interaction body executed between sending and receiving. -/
  body : ℕ → List Bool → ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR) Unit

/-- Execution oracle interface for duplex channel environments. -/
abbrev duplexExecSpec (AdvQ AdvR : Type) :=
  execSpec 2 AuthInput (List Bool) AdvQ AdvR

/-- Type of 2-party protocols with the unrouted `DuplexBackdoor` interface of `fauthDuplex`. -/
abbrev DuplexProtocol :=
  Protocol 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))

/-- Predicate asserting an execution program never sends on honest party `i` directly. -/
@[expose] def DuplexProgNoSend {AdvQ AdvR α : Type} (i : Fin 2)
    (prog : ProbOracleComp (duplexExecSpec AdvQ AdvR) α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
    | Sum.inl (j, .send _) => j ≠ i
    | _ => True) prog

/-- Predicate asserting an environment body never sends on honest party `i` directly. -/
@[expose] def DuplexBodyNoSend {AdvQ AdvR : Type} (i : Fin 2) (z : List Bool) (κ : ℕ)
    (body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit) : Prop :=
  DuplexProgNoSend i (body κ z)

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

private theorem queriesSatisfy_liftNet {n : ℕ} {In Out BackQ BackR α : Type}
    (netProg : ProbOracleComp (netSpec (RoutedNetQ n In BackQ) (RoutedNetR Out BackR)) α) :
    OracleComp.QueriesSatisfy
      (spec := probOracleSpec (protocolSpec n In Out (RoutedNetQ n In BackQ)
        (RoutedNetR Out BackR)))
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True)))
      (liftNet netProg) := by
  induction netProg using OracleComp.induction with
  | pure a => exact .pure a
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, liftNet, Machine.liftRightProgram,
      OracleComp.interpret_bind, OracleComp.interpret_query]
    rcases q with k | q
    · exact .bind (.query trivial) ih
    · exact .bind (.query trivial) ih

private theorem routed_preserves_slot_msg {dom : ℕ → List Bool → Bool} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (κ : ℕ) (w? : Option (List Bool)) {α : Type}
    (netProg : ProbOracleComp (netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
      (RoutedNetR (List Bool) (Option (List Bool)))) α)
    (s : DuplexState) (hs : (s.get i).msg = w?) :
    ∀ p ∈ (closeEval ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
      (liftNet netProg) s)).support, (p.2.get i).msg = w? := by
  intro p hp
  have hinv := Machine.mem_support_closeEval_runFrom_invariant
    (corruptRouter C ((fauthDuplex dom).toProtocol κ C))
    (Sum.elim (fun _ => False) (fun _ => True))
    (fun s₁ s₂ => (s₁.get i).msg = (s₂.get i).msg)
    (fun _ => rfl) (fun h₁ h₂ => h₁.trans h₂)
    (liftNet netProg) (queriesSatisfy_liftNet netProg) s hp ?_
  · exact hinv.symm.trans hs
  · rintro (⟨j, x⟩ | ⟨j, x⟩ | bq) s' y hq hy
    · exact False.elim hq
    · by_cases hj : j ∈ C
      · dsimp only [corruptRouter, routeNet, fauthDuplex, IdealFunctionality.toProtocol,
          StateT.run, Functor.map, StateT.map] at hy
        simp only [hj, ↓reduceIte, ProbOracleComp.sample_pure] at hy
        erw [PMF.mem_support_pure_iff] at hy
        rcases hy with rfl
        dsimp only
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        cases x
        · erw [DuplexState.get_set_of_ne _ hne]
        · rfl
      · dsimp only [corruptRouter, routeNet, StateT.run] at hy
        simp only [hj, ↓reduceIte] at hy
        erw [PMF.mem_support_pure_iff] at hy
        rcases hy with rfl
        rfl
    · dsimp only [corruptRouter, routeNet, fauthDuplex, IdealFunctionality.toProtocol,
        StateT.run, Functor.map, StateT.map] at hy
      simp only [ProbOracleComp.sample_pure] at hy
      erw [PMF.mem_support_pure_iff] at hy
      rcases hy with rfl
      dsimp only
      cases bq with
      | leak j => rfl
      | release j =>
        by_cases hji : j = i
        · subst hji
          simp only [DuplexState.backdoor, AuthSlot.release]
          erw [DuplexState.get_set_self]
          split_ifs <;> rfl
        · simp only [DuplexState.backdoor]
          erw [DuplexState.get_set_of_ne _ (Ne.symm hji)]

private theorem duplex_input_preserves_slot_msg (dom : ℕ → List Bool → Bool) (i j : Fin 2)
    (x : AuthInput) (s : DuplexState) (w? : Option (List Bool)) (allowSend : Bool)
    (hs : (s.get i).msg = w?) (hw : allowSend = true → w?.isSome)
    (hnoSend : allowSend = false → ∀ v, x = .send v → j ≠ i) :
    (((DuplexState.input dom j x s).2).get i).msg = w? := by
  cases x with
  | recv => exact hs
  | send v =>
    by_cases hji : j = i
    · subst hji
      cases hal : allowSend with
      | false => exact False.elim (hnoSend hal v rfl rfl)
      | true =>
        obtain ⟨w, hmw⟩ := Option.isSome_iff_exists.mp (hw hal)
        have hmsg : (s.get j).msg = some w := hs.trans hmw
        simpa [DuplexState.input, AuthSlot.submit, hmsg] using hs
    · simpa [DuplexState.input, DuplexState.get_set_of_ne _ (Ne.symm hji)] using hs

/-- Under `i ∉ C` alone (allowing a corrupted peer `1 - i ∈ C`), running `prog` against
`execMachine (fauthDuplex dom).toProtocol A κ C` preserves `(s.2.get i).msg = w?` whenever either
`w?.isSome` (first-valid-wins keeps `some w`) or `prog` satisfies `DuplexProgNoSend i` (when
`allowSend = false`). -/
theorem execMachine_fauthDuplex_mem_support_slot_msg {dom : ℕ → List Bool → Bool}
    {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    (κ : ℕ) (w? : Option (List Bool)) (allowSend : Bool) {α : Type}
    (prog : ProbOracleComp (duplexExecSpec AdvQ AdvR) α)
    (hnoSend : allowSend = false → DuplexProgNoSend i prog)
    (s : (execMachine ((fauthDuplex dom).toProtocol) A κ C).State)
    (hs : (s.2.get i).msg = w?) (hw : allowSend = true → w?.isSome) :
    ∀ a sA sD, (a, sA, sD) ∈
      (closeEval ((execMachine ((fauthDuplex dom).toProtocol) A κ C).runFrom prog s)).support →
      (sD.get i).msg = w? := by
  intro a sA sD hp
  let Inv : (Fin 2 × AuthInput) ⊕ AdvQ → Prop := fun q =>
    allowSend = false → match q with | .inl (j, .send _) => j ≠ i | _ => True
  have hinv : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv) prog := by
    by_cases hal : allowSend = false
    · exact (hnoSend hal).mono fun q hq => by
        rcases q with k | q
        · exact trivial
        · intro _; exact hq
    · exact OracleComp.QueriesSatisfy.of_forall (fun q => by
        rcases q with k | q
        · exact trivial
        · intro h'; exact False.elim (hal h')) prog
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
      exact duplex_input_preserves_slot_msg dom i j x s'.2 w? allowSend hs' hw
        fun hal v hx => by subst hx; exact hq hal
  · rw [execMachine_handle_inr, closeEval_map, PMF.mem_support_map_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact routed_preserves_slot_msg hi κ w? (((A κ C).handle a).run s'.1) s'.2 hs' z hz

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
    (C : Finset (Fin 2)) (κ : ℕ) (w? : Option (List Bool)) (allowSend : Bool) {AdvQ AdvR : Type}
    (D : DuplexInteract AdvQ AdvR) (z : List Bool) (hi : i ∉ C)
    (hw : allowSend = true → w?.isSome)
    (hnoSend : allowSend = false → DuplexBodyNoSend i z κ D.body)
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
  have hslot := execMachine_fauthDuplex_mem_support_slot_msg (dom := dom) hi D.adv κ w? allowSend
    (D.body κ z) hnoSend s (hμ s hs) hw () sA_mid sD_mid hmid
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hrecv
  obtain ⟨⟨out, s_after⟩, hout, hret⟩ := hrecv
  rw [Machine.runFrom_query] at hout
  have hout_false : out.elim false (fun v => decide (some v ≠ w?)) = false := by
    by_cases hrec : 1 - i ∈ C
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hrec, StateT.run_pure, closeEval_pure] at hout
      simp only [PMF.mem_support_pure_iff] at hout
      rcases hout with ⟨rfl, _⟩
      rfl
    · rw [execMachine_handle_inl_of_notMem _ _ _ _ hrec] at hout
      dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run, Functor.map,
        StateT.map] at hout
      simp only [ProbOracleComp.sample_pure] at hout
      erw [PMF.mem_support_pure_iff] at hout
      rcases hout with ⟨rfl, _⟩
      simp only [DuplexState.input, AuthSlot.read, sub_sub_cancel (1 : Fin 2) i, hslot]
      cases w? with
      | none => simp [Option.elim]
      | some w => by_cases hrel : (sD_mid.get i).released <;> simp [hrel]
  rw [Machine.runFrom_pure, closeEval_pure] at hret
  simp only [PMF.mem_support_pure_iff] at hret
  have hbeq := congrArg Prod.fst hret
  exact hbeq.trans hout_false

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
    simp only [duplexIntegrityEnv]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun out => ?_
    cases out <;> simp
  simp only [duplexIntegrityGame, exec]
  change closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).link
    (duplexIntegrityEnv i (w κ) D.body κ z)) = PMF.pure false
  rw [hprog]
  simp only [Machine.link, closeEval_bind, closeEval_sample, closeEval_map]
  have hsplit : ∀ s0 : (execMachine (fauthDuplex dom).toProtocol D.adv κ C).State,
      (closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).runFrom
        (do let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) i (.send (w κ))
            D.body κ z
            let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
            return out.elim false (fun v => decide (some v ≠ some (w κ)))) s0)).map Prod.fst =
        ((closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).runFrom
          (queryParty (AdvQ := AdvQ) (AdvR := AdvR) i (.send (w κ))) s0)).map Prod.snd).bind
          fun s1 => (closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).runFrom
            (do D.body κ z
                let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
                return out.elim false (fun v => decide (some v ≠ some (w κ)))) s1)).map
            Prod.fst := fun s0 => by
    rw [Machine.runFrom_bind, closeEval_bind, PMF.map_bind]
    symm
    rw [PMF.bind_map]
    rfl
  simp_rw [hsplit]
  rw [← PMF.bind_bind]
  refine fauthDuplex_body_recv_eq_pure_false dom i C κ (some (w κ)) true D z hi
    (fun _ => rfl) (fun h => by cases h) _ fun s1 hs1 => ?_
  rw [PMF.mem_support_bind_iff] at hs1
  obtain ⟨s0, hs0, hx⟩ := hs1
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ hi] at hx
  dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run] at hx
  simp only [ProbOracleComp.sample_pure, map_pure, closeEval_pure] at hx
  erw [PMF.mem_support_pure_iff] at hx
  subst hx
  have hinit := fauthDuplex_init_mem_support D.adv hs0
  have hem : (({ secParam := κ } : DuplexState).get i) = {} := by fin_cases i <;> rfl
  simp [DuplexState.input, AuthSlot.submit, hinit, hem, hdom]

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
never submits a word and the environment body satisfies `DuplexBodyNoSend i z κ D.body`, no
adversarial interaction can forge a word on direction `i → 1 - i` (`Game.SuccWithin` with `0`
error against `fun κ (_ : Unit) D => DuplexBodyNoSend i z κ D.body`). -/
theorem fauthDuplex_unauthForge_succWithin (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type} (hi : i ∉ C) :
    Game.SuccWithin (duplexUnauthForgeGame (fauthDuplex dom).toProtocol i C z)
      (fun κ (_ : Unit) (D : DuplexInteract AdvQ AdvR) => DuplexBodyNoSend i z κ D.body)
      (fun _ _ => 0) := by
  intro κ _ D hno
  have hev : duplexUnauthForgeGame (fauthDuplex dom).toProtocol i C z D κ = PMF.pure false := by
    have hprog :
        duplexUnauthForgeEnv i D.body κ z =
          (do D.body κ z
              let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
              return out.elim false (fun v => decide (some v ≠ none))) := by
      simp only [duplexUnauthForgeEnv]
      refine bind_congr fun _ => bind_congr fun out => ?_
      cases out <;> rfl
    simp only [duplexUnauthForgeGame, exec]
    change closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).link
      (duplexUnauthForgeEnv i D.body κ z)) = PMF.pure false
    rw [hprog]
    simp only [Machine.link, closeEval_bind, closeEval_sample, closeEval_map]
    exact fauthDuplex_body_recv_eq_pure_false dom i C κ none false D z hi
      (fun h => absurd h Bool.false_ne_true) (fun _ => hno) _ fun s0 hs0 => by
        rw [fauthDuplex_init_mem_support D.adv hs0]
        fin_cases i <;> rfl
  rw [hev]
  simp [Game.succProbability, PMF.pure_apply]

/-! ### Directional slot independence (`Fin 2`) -/

/-- Single-direction restriction of `fauthDuplex`: handles only direction `dir → 1 - dir`
(`send` on `dir`, `recv` on `1 - dir`, and `leak dir` / `release dir`), making all operations on
the reverse slot `1 - dir` pure no-ops. -/
@[expose] def singleDirDuplex (dom : ℕ → List Bool → Bool) (dir : Fin 2) :
    IdealFunctionality 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) where
  State := DuplexState
  init κ _ := pure { secParam := κ }
  onInput i x s := match x with
    | .send w =>
      if i = dir then pure (DuplexState.input dom i (.send w) s) else pure (none, s)
    | .recv =>
      if i = 1 - dir then pure (DuplexState.input dom i .recv s) else pure (none, s)
  onBackdoor q s := match q with
    | .leak j => if j = dir then pure (DuplexState.backdoor (.leak j) s) else pure (none, s)
    | .release j => if j = dir then pure (DuplexState.backdoor (.release j) s) else pure (none, s)

/-- Concrete directional-independence predicate: at security parameter `κ`, environment `Z κ z` and
adversary `A κ C` only issue party and backdoor queries pertaining to direction `dir → 1 - dir`. -/
@[expose] def WithinDuplexDir {AdvQ AdvR : Type} (dir : Fin 2) (z : List Bool)
    (C : Finset (Fin 2)) (κ : ℕ)
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    (Z : Environment 2 AuthInput (List Bool) AdvQ AdvR) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
    | Sum.inl (j, .send _) => j = dir
    | Sum.inl (j, .recv) => j = 1 - dir
    | Sum.inr _ => True) (Z κ z) ∧
  ∀ a sA, OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
    | Sum.inl (j, .send _) => j = dir
    | Sum.inl (j, .recv) => j = 1 - dir
    | Sum.inr (.leak j) => j = dir
    | Sum.inr (.release j) => j = dir) (((A κ C).handle a).run sA)

private theorem routed_dir_eq_singleDir (dom : ℕ → List Bool → Bool) (dir : Fin 2)
    (C : Finset (Fin 2)) (κ : ℕ) {α : Type}
    (netProg : ProbOracleComp
      (netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
        (RoutedNetR (List Bool) (Option (List Bool))))
      α)
    (hdir : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
      | Sum.inl (j, .send _) => j = dir
      | Sum.inl (j, .recv) => j = 1 - dir
      | Sum.inr (.leak j) => j = dir
      | Sum.inr (.release j) => j = dir) netProg)
    (s : DuplexState) :
    (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom (liftNet netProg) s =
      (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).runFrom
        (liftNet netProg) s := by
  let M₁ := corruptRouter C ((fauthDuplex dom).toProtocol κ C)
  let M₂ := corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)
  let h : (q : RoutedNetQ 2 AuthInput DuplexBackdoor) →
      ProbOracleComp (protocolSpec 2 AuthInput (List Bool)
        (RoutedNetQ 2 AuthInput DuplexBackdoor) (RoutedNetR (List Bool) (Option (List Bool))))
        (RoutedNetR (List Bool) (Option (List Bool))) :=
    fun q => ProbOracleComp.query (spec := protocolSpec 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput DuplexBackdoor) (RoutedNetR (List Bool) (Option (List Bool))))
      (Sum.inr q)
  have hrew := Machine.runFrom_interpret_intertwine M₁ M₂ h h
    (fun q => match q with
      | .inl (j, .send _) => j = dir | .inl (j, .recv) => j = 1 - dir
      | .inr (.leak j) => j = dir | .inr (.release j) => j = dir)
    (fun (s₁ : M₁.State) (s₂ : M₂.State) => (s₁ : DuplexState) = s₂)
    netProg hdir s s rfl pure pure (fun a s₁ s₂ hs => hs ▸ rfl) ?_
  · dsimp only [M₁, M₂] at hrew
    exact (bind_pure _).symm.trans (hrew.trans (bind_pure _))
  · intro q s₁ s₂ k₁ k₂ hq hs hcont
    dsimp only [M₁, M₂, h] at hs ⊢
    rw [hs]
    erw [Machine.runFrom_query, Machine.runFrom_query]
    rcases q with ⟨j, x⟩ | bq
    · by_cases hj : j ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem _ _ hj,
          corruptRouter_handle_inr_inl_of_mem _ _ hj]
        dsimp only [fauthDuplex, singleDirDuplex, IdealFunctionality.toProtocol, StateT.run,
          Functor.map, StateT.map]
        cases x with
        | send v =>
          have hjd : j = dir := hq
          simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind]
          exact hcont _ _ _ rfl
        | recv =>
          have hjd : j = 1 - dir := hq
          simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind]
          exact hcont _ _ _ rfl
      · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hj, StateT.run_pure, pure_bind]
        exact hcont _ _ _ rfl
    · rw [corruptRouter_handle_inr_inr, corruptRouter_handle_inr_inr]
      dsimp only [fauthDuplex, singleDirDuplex, IdealFunctionality.toProtocol, StateT.run,
        Functor.map, StateT.map]
      cases bq with
      | leak j =>
        have hjd : j = dir := hq
        simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind]
        exact hcont _ _ _ rfl
      | release j =>
        have hjd : j = dir := hq
        simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind]
        exact hcont _ _ _ rfl

private theorem execMachine_dir_eq_singleDir (dom : ℕ → List Bool → Bool) (dir : Fin 2)
    (C : Finset (Fin 2)) (κ : ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    (hadv : ∀ a sA, OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
      | Sum.inl (j, .send _) => j = dir
      | Sum.inl (j, .recv) => j = 1 - dir
      | Sum.inr (.leak j) => j = dir
      | Sum.inr (.release j) => j = dir) (((A κ C).handle a).run sA))
    {α : Type} (prog : ProbOracleComp (duplexExecSpec AdvQ AdvR) α)
    (hp : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
      | Sum.inl (j, .send _) => j = dir
      | Sum.inl (j, .recv) => j = 1 - dir
      | Sum.inr _ => True) prog)
    (s : (execMachine (fauthDuplex dom).toProtocol A κ C).State) :
    (execMachine (fauthDuplex dom).toProtocol A κ C).runFrom prog s =
      (execMachine (singleDirDuplex dom dir).toProtocol A κ C).runFrom prog s := by
  have hrew := Machine.runFrom_intertwine
    (execMachine (fauthDuplex dom).toProtocol A κ C)
    (execMachine (singleDirDuplex dom dir).toProtocol A κ C)
    (fun q => match q with
      | .inl (j, .send _) => j = dir | .inl (j, .recv) => j = 1 - dir | .inr _ => True)
    (fun s₁ s₂ => s₁.1 = s₂.1 ∧ (s₁.2 : DuplexState) = s₂.2)
    prog hp s s ⟨rfl, rfl⟩ pure pure
    (fun a s₁ s₂ ⟨h1, h2⟩ => congrArg pure (Prod.ext rfl (Prod.ext h1 h2))) ?_
  · exact (bind_pure _).symm.trans (hrew.trans (bind_pure _))
  · intro q s₁ s₂ k₁ k₂ hq ⟨hsA, hsP⟩ hcont
    rcases q with ⟨j, x⟩ | a
    · by_cases hj : j ∈ C
      · simp only [execMachine_handle_inl_of_mem _ _ _ _ hj, StateT.run_pure, pure_bind]
        exact hcont _ _ _ ⟨hsA, hsP⟩
      · rw [execMachine_handle_inl_of_notMem (fauthDuplex dom).toProtocol A κ C hj,
          execMachine_handle_inl_of_notMem (singleDirDuplex dom dir).toProtocol A κ C hj]
        dsimp only [fauthDuplex, singleDirDuplex, IdealFunctionality.toProtocol, StateT.run]
        cases x with
        | send v =>
          have hjd : j = dir := hq
          simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure, map_pure]
          exact hcont _ _ _
            ⟨hsA, by change (DuplexState.input _ _ _ (s₁.2 : DuplexState)).2 = _; rw [hsP]⟩
        | recv =>
          have hjd : j = 1 - dir := hq
          simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure, map_pure]
          have hread : (DuplexState.input dom (1 - dir) .recv s₁.2).1 =
              (DuplexState.input dom (1 - dir) .recv s₂.2).1 :=
            congrArg (fun s => (DuplexState.input dom (1 - dir) .recv s).1) hsP
          rw [hsA, hread]
          exact hcont _ _ _ ⟨rfl, hsP⟩
    · rw [execMachine_handle_inr (fauthDuplex dom).toProtocol A κ C a s₁,
        execMachine_handle_inr (singleDirDuplex dom dir).toProtocol A κ C a s₂]
      erw [hsA, hsP, routed_dir_eq_singleDir dom dir C κ (((A κ C).handle a).run s₂.1)
        (hadv a s₂.1) s₂.2]
      exact bind_congr fun x => by
        rcases x with ⟨r, sA', sP'⟩
        exact hcont r (sA', sP') (sA', sP') ⟨rfl, rfl⟩

/-- Under `WithinDuplexDir dir z C κ A Z`, executing `fauthDuplex dom` produces the exact same
probabilistic computation as executing `singleDirDuplex dom dir`. -/
theorem exec_fauthDuplex_eq_singleDirDuplex (dom : ℕ → List Bool → Bool) (dir : Fin 2)
    (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type} (κ : ℕ)
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    (Z : Environment 2 AuthInput (List Bool) AdvQ AdvR)
    (hdir : WithinDuplexDir dir z C κ A Z) :
    exec (fauthDuplex dom).toProtocol A C Z κ z =
      exec (singleDirDuplex dom dir).toProtocol A C Z κ z := by
  simp only [exec, Machine.run, Machine.link]
  have hinit : (execMachine (fauthDuplex dom).toProtocol A κ C).init =
      (execMachine (singleDirDuplex dom dir).toProtocol A κ C).init := rfl
  rw [hinit]
  congr 1
  refine bind_congr fun s => congrArg _ (execMachine_dir_eq_singleDir dom dir C κ A hdir.2
    (Z κ z) hdir.1 s)

/-- **Concrete directional slot independence (`Game.IndistinguishableWithin`):** for any
interaction `(A, Z)` whose queries satisfy `WithinDuplexDir dir z C κ A Z`, `fauthDuplex dom` is
`0`-indistinguishable from `singleDirDuplex dom dir`. -/
theorem fauthDuplex_dirIndep_indistinguishableWithin (dom : ℕ → List Bool → Bool) (dir : Fin 2)
    (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type} :
    Game.IndistinguishableWithin
      (fun (D : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
          AdvQ AdvR × Environment 2 AuthInput (List Bool) AdvQ AdvR) κ =>
        (exec (fauthDuplex dom).toProtocol D.1 C D.2 κ z).eval)
      (fun D κ => (exec (singleDirDuplex dom dir).toProtocol D.1 C D.2 κ z).eval)
      (fun κ (_ : Unit) D => WithinDuplexDir dir z C κ D.1 D.2)
      (fun _ _ => 0) := by
  intro κ _ D hdir
  dsimp only
  rw [exec_fauthDuplex_eq_singleDirDuplex dom dir C z κ D.1 D.2 hdir]
  simp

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

/-- Exact success probability `1` against `malleableDuplex dom tamper` for `duplexTamperWitness`
whenever `dir ∉ C`, `1 - dir ∉ C`, `dom κ (w κ) = true`, and `tamper (w κ) ≠ w κ`. -/
theorem succProbability_duplexIntegrityGame_malleable_eq_one (dom : ℕ → List Bool → Bool)
    (tamper : List Bool → List Bool) (dir : Fin 2) (w : ℕ → List Bool) (C : Finset (Fin 2))
    (z : List Bool) (κ : ℕ) (hi : dir ∉ C) (hrec : 1 - dir ∉ C)
    (hdom : dom κ (w κ) = true) (htamper : tamper (w κ) ≠ w κ) :
    Game.succProbability (duplexIntegrityGame (malleableDuplex dom tamper).toProtocol
      dir w C z (duplexTamperWitness dir) κ) = 1 := by
  have hev : duplexIntegrityGame (malleableDuplex dom tamper).toProtocol
      dir w C z (duplexTamperWitness dir) κ = PMF.pure true := by
    have hem : (({ secParam := κ } : DuplexState).get dir) = {} := by fin_cases dir <;> rfl
    have hs1 : (DuplexState.input dom dir (.send (w κ)) { secParam := κ }).2 =
        DuplexState.set { secParam := κ } dir { msg := some (w κ), released := false } := by
      simp [DuplexState.input, AuthSlot.submit, hem, hdom]
    simp only [duplexIntegrityGame, exec, Machine.run, Machine.link, duplexIntegrityEnv]
    have hsamp :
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
    rw [hsamp]
    erw [pure_bind, Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ hi]
    dsimp only [malleableDuplex, IdealFunctionality.toProtocol, StateT.run]
    simp only [ProbOracleComp.sample_pure, bind_map_left, pure_bind, hs1]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inr]
    dsimp only [duplexTamperWitness, liftNet, queryAdv, queryNet]
    erw [StateT.run_lift, Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
    simp only [Machine.liftRightProgram_pure]
    erw [Machine.runFrom_bind, Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
    dsimp only [malleableDuplex, IdealFunctionality.toProtocol, StateT.run]
    simp only [ProbOracleComp.sample_pure, DuplexState.get_set_self, Option.isSome_some,
      ↓reduceIte, Option.map_some]
    erw [map_pure, pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ hrec]
    dsimp only [malleableDuplex, IdealFunctionality.toProtocol, StateT.run]
    simp only [ProbOracleComp.sample_pure, pure_bind, DuplexState.input,
      AuthSlot.read, sub_sub_cancel (1 : Fin 2) dir, DuplexState.get_set_self, ↓reduceIte,
      Machine.runFrom_pure, map_pure, Machine.closeProgram_pure, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true htamper)
  rw [hev]
  simp [Game.succProbability, PMF.pure_apply]

/-- **Sharp counterexample against unauthenticated/malleable duplex channels:** over any `{Within}`
admitting `duplexTamperWitness dir`, `malleableDuplex dom tamper` refutes `Game.SuccWithin` at any
threshold `ε κ r < 1` whenever `dom κ (w κ) = true` and `tamper (w κ) ≠ w κ`. -/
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
