/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Emulation
public import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannel

/-!
# Concrete Security Bounds and Tampering Breaks for `fauthDuplex`

This module equips the two-direction authenticated channel `fauthDuplex`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean`) with concrete-security
`Game.SuccWithin` and `Game.IndistinguishableWithin` bounds together with a sharp tampering
counterexample:

* **Authenticated integrity (`duplexIntegrityGame`, `fauthDuplex_integrity_succWithin`):**
  Once an honest sender `i ∉ C` submits a valid word `w` (`dom κ w = true`), no interaction by any
  computationally unbounded UC adversary and environment can alter slot `i`, so polling `1 - i ∉ C`
  succeeds in observing a forged word `w' ≠ w` with probability `0` (`Game.SuccWithin` with error
  `0` for arbitrary `Within`).
* **Unauthenticated forgery impossibility (`duplexUnauthForgeGame`,
  `fauthDuplex_unauthForge_succWithin`):**
  When honest sender `i ∉ C` submits no message and the environment never sends on `i`, no
  adversarial backdoor or corrupted-peer action can synthesize a message on direction `i → 1 - i`
  (error `0` for arbitrary `Within`).
* **Directional slot independence (`singleDirDuplex`,
  `fauthDuplex_dirIndep_indistinguishableWithin`):**
  For any interaction whose queries only access direction `i → 1 - i`, `fauthDuplex` is
  `0`-indistinguishable (`Game.IndistinguishableWithin`) from `singleDirDuplex`, which drops all
  operations on the opposite direction `1 - i`.
* **Sharp tampering break (`malleableDuplex`, `not_malleableDuplex_integrity_succWithin_lt`):**
  Replacing `AuthSlot.release` on `fauthDuplex` with a bit-flipping `malleableDuplex` allows an
  explicit `1`-query backdoor adversary `duplexTamperAdv` and `1`-call body `duplexTamperBody` to
  force delivery of a modified word `w' ≠ w` with exact success probability `1`, refuting
  `Game.SuccWithin` below `1` over arbitrary `{Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped ENNReal NNReal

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

/-- Concrete integrity environment: honest sender `i` sends `w`, `body` interacts freely, and
honest receiver `1 - i` polls `recv`; outputs `true` iff `1 - i` receives some word `w' ≠ w`. -/
@[expose] def duplexIntegrityEnv {AdvQ AdvR : Type} (i : Fin 2) (w : List Bool)
    (body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit) :
    Environment 2 AuthInput (List Bool) AdvQ AdvR :=
  fun κ z => do
    let _ ← ProbOracleComp.query (spec := duplexExecSpec AdvQ AdvR) (Sum.inl (i, .send w))
    body κ z
    let out ← ProbOracleComp.query (spec := duplexExecSpec AdvQ AdvR) (Sum.inl (1 - i, .recv))
    return match out with
      | none => false
      | some w' => decide (w' ≠ w)

/-- Concrete integrity game for duplex channel protocols. -/
@[expose] noncomputable def duplexIntegrityGame {AdvQ AdvR : Type} (π : DuplexProtocol)
    (i : Fin 2) (w : List Bool) (C : Finset (Fin 2)) (z : List Bool) (D : DuplexInteract AdvQ AdvR)
    (κ : ℕ) : Game :=
  (exec π D.adv C (duplexIntegrityEnv i w D.body) κ z).eval

/-- Concrete unauthenticated-forgery environment: honest sender `i` never sends `w`, `body`
interacts freely, and receiver `1 - i` polls `recv`; outputs `true` iff `some _` is received. -/
@[expose] def duplexUnauthForgeEnv {AdvQ AdvR : Type} (i : Fin 2)
    (body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit) :
    Environment 2 AuthInput (List Bool) AdvQ AdvR :=
  fun κ z => do
    body κ z
    let out ← ProbOracleComp.query (spec := duplexExecSpec AdvQ AdvR) (Sum.inl (1 - i, .recv))
    return out.isSome

/-- Concrete unauthenticated-forgery game for duplex channel protocols. -/
@[expose] noncomputable def duplexUnauthForgeGame {AdvQ AdvR : Type} (π : DuplexProtocol)
    (i : Fin 2) (C : Finset (Fin 2)) (z : List Bool) (D : DuplexInteract AdvQ AdvR) (κ : ℕ) :
    Game :=
  (exec π D.adv C (duplexUnauthForgeEnv i D.body) κ z).eval

private theorem pmf_eq_pure_of_support {α : Type*} {p : PMF α} {a : α}
    (h : ∀ x ∈ p.support, x = a) : p = PMF.pure a := by
  ext x
  by_cases hx : x = a
  · subst hx
    have hsum : (∑' y, p y) = 1 := p.tsum_coe
    rw [tsum_eq_single x fun y hy => by
      by_contra hne
      exact hy (h y (by rw [PMF.mem_support_iff]; exact hne))] at hsum
    simp [hsum]
  · simp only [PMF.pure_apply, hx, ↓reduceIte]
    by_contra hne
    exact hx (h x (by rw [PMF.mem_support_iff]; exact hne))

private theorem mem_support_pure_eq {α : Type*} {a b : α} (h : b ∈ (PMF.pure a).support) :
    b = a := by
  rw [PMF.mem_support_iff] at h
  by_contra hne
  exact h (PMF.pure_apply_of_ne a b hne)

private theorem routed_preserves_slot_msg {dom : ℕ → List Bool → Bool} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (κ : ℕ) (w? : Option (List Bool)) {α : Type}
    (netProg : ProbOracleComp (netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
      (RoutedNetR (List Bool) (Option (List Bool)))) α)
    (s : DuplexState) (hs : (s.get i).msg = w?) :
    ∀ p ∈ (closeEval ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
      (liftNet netProg) s)).support, (p.2.get i).msg = w? := by
  induction netProg using OracleComp.induction generalizing s with
  | pure a =>
    intro p hp
    rw [liftNet] at hp
    erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, closeEval_pure] at hp
    rcases mem_support_pure_eq hp with rfl
    exact hs
  | query_bind q _ ih =>
    intro p hp
    simp only [PFunctor.FreeM.bind_eq_bind] at hp ⊢
    rw [liftNet] at hp
    erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, closeEval_bind,
      PMF.mem_support_bind_iff] at hp
    obtain ⟨y, hy, hp'⟩ := hp
    rcases q with k | (⟨j, x⟩ | q)
    · change y ∈ (closeEval ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
          (Machine.liftRightProgram (partySpec 2 AuthInput (List Bool))
            (ProbOracleComp.sample (ProbComp.unifFin k))) s)).support at hy
      rw [Machine.liftRightProgram_sample] at hy
      erw [Machine.runFrom_sample, closeEval_map, closeEval_sample, PMF.mem_support_map_iff] at hy
      obtain ⟨r, _, rfl⟩ := hy
      exact ih r s hs p hp'
    · change y ∈ (closeEval ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 AuthInput (List Bool))
          (queryNet (Sum.inl (j, x)))) s)).support at hy
      erw [closeEval_ideal_queryNet_inl] at hy
      by_cases hj : j ∈ C
      · dsimp only [fauthDuplex, StateT.run] at hy
        simp only [hj, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map] at hy
        rcases mem_support_pure_eq hy with rfl
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        have hkeep : (((DuplexState.input dom j x s).2).get i).msg = w? := by
          cases x with
          | send v => simpa [DuplexState.input, DuplexState.get_set_of_ne _ hne] using hs
          | recv => simpa [DuplexState.input] using hs
        exact ih _ _ hkeep p hp'
      · simp only [hj, ↓reduceIte] at hy
        rcases mem_support_pure_eq hy with rfl
        exact ih _ s hs p hp'
    · change y ∈ (closeEval ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 AuthInput (List Bool))
          (queryNet (Sum.inr q))) s)).support at hy
      erw [closeEval_ideal_queryNet_inr] at hy
      dsimp only [fauthDuplex, StateT.run] at hy
      simp only [ProbComp.eval_pure, PMF.pure_map] at hy
      rcases mem_support_pure_eq hy with rfl
      have hkeep : (((DuplexState.backdoor q s).2).get i).msg = w? := by
        cases q with
        | leak j => exact hs
        | release j =>
          by_cases hji : j = i
          · subst hji
            simp only [DuplexState.backdoor, AuthSlot.release]
            split_ifs <;> simp [hs]
          · simpa [DuplexState.backdoor, DuplexState.get_set_of_ne _ (Ne.symm hji)] using hs
      exact ih _ _ hkeep p hp'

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

private theorem execMachine_preserves_slot_msg {dom : ℕ → List Bool → Bool} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    (κ : ℕ) (w? : Option (List Bool)) (allowSend : Bool) {α : Type}
    (prog : ProbOracleComp (duplexExecSpec AdvQ AdvR) α)
    (hnoSend : allowSend = false → OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (fun q => match q with
        | Sum.inl (j, .send _) => j ≠ i
        | _ => True)) prog)
    (s : (execMachine ((fauthDuplex dom).toProtocol) A κ C).State)
    (hs : (s.2.get i).msg = w?) (hw : allowSend = true → w?.isSome) :
    ∀ p ∈ (closeEval ((execMachine ((fauthDuplex dom).toProtocol) A κ C).runFrom prog s)).support,
      (p.2.2.get i).msg = w? := by
  induction prog using OracleComp.induction generalizing s with
  | pure a =>
    intro p hp
    erw [Machine.runFrom_pure, closeEval_pure] at hp
    rcases mem_support_pure_eq hp with rfl
    exact hs
  | query_bind q cont ih =>
    intro p hp
    simp only [PFunctor.FreeM.bind_eq_bind] at hp ⊢
    erw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hp
    obtain ⟨y, hy, hp'⟩ := hp
    have hq_tail : ∀ r, allowSend = false →
        OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
          | Sum.inl (j, .send _) => j ≠ i
          | _ => True) (cont r) := fun r hal =>
      (OracleComp.QueriesSatisfy.liftBind_iff.mp (hnoSend hal)).2 r
    rcases q with k | (⟨j, x⟩ | a)
    · change y ∈ (closeEval ((execMachine ((fauthDuplex dom).toProtocol) A κ C).runFrom
          (ProbOracleComp.sample (ProbComp.unifFin k)) s)).support at hy
      erw [Machine.runFrom_sample, closeEval_map, closeEval_sample, PMF.mem_support_map_iff] at hy
      obtain ⟨r, _, rfl⟩ := hy
      exact ih r (hq_tail r) s hs p hp'
    · erw [Machine.runFrom_query] at hy
      by_cases hj : j ∈ C
      · simp only [execMachine_handle_inl_of_mem _ _ _ _ hj, StateT.run_pure, closeEval_pure]
          at hy
        rcases mem_support_pure_eq hy with rfl
        exact ih _ (hq_tail _) s hs p hp'
      · erw [execMachine_handle_inl_of_notMem _ _ _ _ hj] at hy
        dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run] at hy
        simp only [ProbOracleComp.sample_pure, closeEval_map, closeEval_pure,
          PMF.pure_map] at hy
        rcases mem_support_pure_eq hy with rfl
        have hkeep := duplex_input_preserves_slot_msg dom i j x s.2 w? allowSend hs hw
          fun hal v hx => by
            have hq := (OracleComp.QueriesSatisfy.liftBind_iff.mp (hnoSend hal)).1
            subst hx
            exact hq
        exact ih _ (hq_tail _) (s.1, (DuplexState.input dom j x s.2).2) hkeep p hp'
    · erw [Machine.runFrom_query, execMachine_handle_inr, closeEval_map,
        PMF.mem_support_map_iff] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      have hz' := routed_preserves_slot_msg hi κ w? (((A κ C).handle a).run s.1) s.2 hs z hz
      exact ih z.1.1 (hq_tail _) (z.1.2, z.2) hz' p hp'

/-- Honest `fauthDuplex` integrity game evaluates to `PMF.pure false` whenever `i ∉ C`, `1 - i ∉ C`,
and `dom κ w = true`. -/
theorem duplexIntegrityGame_fauthDuplex_eq_zero (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (w : List Bool) (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type}
    (D : DuplexInteract AdvQ AdvR) (κ : ℕ) (hi : i ∉ C) (hrec : 1 - i ∉ C)
    (hdom : dom κ w = true) :
    duplexIntegrityGame (fauthDuplex dom).toProtocol i w C z D κ = PMF.pure false := by
  have hfalse : ∀ b ∈ (duplexIntegrityGame (fauthDuplex dom).toProtocol i w C z D κ).support,
      b = false := by
    intro b hb
    simp only [duplexIntegrityGame, exec, Machine.run, Machine.link, duplexIntegrityEnv] at hb
    change b ∈ (closeEval _).support at hb
    erw [closeEval_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨s0, hs0, hb1⟩ := hb
    erw [closeEval_map, PMF.mem_support_map_iff] at hb1
    obtain ⟨⟨b', s_end⟩, hb1', rfl⟩ := hb1
    erw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hb1'
    obtain ⟨s1, hs1, hb2⟩ := hb1'
    erw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hb2
    obtain ⟨out, hout, hb'⟩ := hb2
    erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ hi] at hs1
    dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run] at hs1
    simp only [ProbOracleComp.sample_pure, closeEval_map, closeEval_pure, PMF.pure_map] at hs1
    rcases mem_support_pure_eq hs1 with rfl
    have hinit_empty : s0.2 = { secParam := κ } := by
      dsimp only [execMachine] at hs0
      erw [Machine.sample_comp_init] at hs0
      simp only [corruptRouter, fauthDuplex, IdealFunctionality.toProtocol,
        ProbOracleComp.sample_pure, pure_bind] at hs0
      erw [closeEval_bind, PMF.mem_support_bind_iff] at hs0
      obtain ⟨_, _, h0⟩ := hs0
      erw [closeEval_pure] at h0
      exact congrArg Prod.snd (mem_support_pure_eq h0)
    have hslot_w : (((DuplexState.input dom i (.send w) s0.2).2).get i).msg = some w := by
      have hem : (({ secParam := κ } : DuplexState).get i) = {} := by fin_cases i <;> rfl
      simp [DuplexState.input, AuthSlot.submit, hinit_empty, hem, hdom]
    have hbody := execMachine_preserves_slot_msg (dom := dom) hi D.adv κ (some w) true
      (D.body κ z) (fun h => by cases h) _ hslot_w (fun _ => rfl) out hout
    erw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hb'
    obtain ⟨r2, hr2, hb''⟩ := hb'
    erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ hrec] at hr2
    dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run] at hr2
    simp only [ProbOracleComp.sample_pure, closeEval_map, closeEval_pure, PMF.pure_map] at hr2
    rcases mem_support_pure_eq hr2 with rfl
    have hread : ((DuplexState.input dom (1 - i) .recv out.2.2).1) =
        if (out.2.2.get i).released then some w else none := by
      have hsub : (1 : Fin 2) - (1 - i) = i := by fin_cases i <;> decide
      simp only [DuplexState.input, AuthSlot.read, hsub, hbody]
    rw [hread] at hb''
    erw [Machine.runFrom_pure, closeEval_pure] at hb''
    have hb'_eq := congrArg Prod.fst (mem_support_pure_eq hb'')
    dsimp only at hb'_eq
    rw [hb'_eq]
    split_ifs <;> simp
  exact pmf_eq_pure_of_support hfalse

/-- **Concrete authenticated integrity for `fauthDuplex`:** for any honest sender `i ∉ C`, honest
receiver `1 - i ∉ C`, and valid word `w` (`dom κ w = true`), no computationally unbounded adversary
or environment can cause `1 - i` to output a different word `w' ≠ w` (`Game.SuccWithin` with `0`
error over any `Within`). -/
theorem fauthDuplex_integrity_succWithin (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (w : List Bool) (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR Resource : Type}
    (Within : ℕ → Resource → DuplexInteract AdvQ AdvR → Prop)
    (hi : i ∉ C) (hrec : 1 - i ∉ C) (hdom : ∀ κ, dom κ w = true) :
    Game.SuccWithin (duplexIntegrityGame (fauthDuplex dom).toProtocol i w C z) Within
      (fun _ _ => 0) := by
  intro κ _ D _
  rw [duplexIntegrityGame_fauthDuplex_eq_zero dom i w C z D κ hi hrec (hdom κ)]
  simp [Game.succProbability, PMF.pure_apply]

/-- Predicate asserting an environment body never sends on honest party `i` directly. -/
@[expose] def DuplexBodyNoSend {AdvQ AdvR : Type} (i : Fin 2) (z : List Bool) (κ : ℕ)
    (body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
    | Sum.inl (j, .send _) => j ≠ i
    | _ => True) (body κ z)

/-- **Concrete unauthenticated-forgery impossibility for `fauthDuplex`:** when honest sender `i ∉ C`
never submits a word and the environment body satisfies `DuplexBodyNoSend i`, no adversarial
interaction can forge any word for receiver `1 - i ∉ C` (`Game.SuccWithin` with `0` error). -/
theorem fauthDuplex_unauthForge_succWithin (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type}
    (hi : i ∉ C) (hrec : 1 - i ∉ C) :
    Game.SuccWithin (duplexUnauthForgeGame (fauthDuplex dom).toProtocol i C z)
      (fun κ (_ : Unit) (D : DuplexInteract AdvQ AdvR) => DuplexBodyNoSend i z κ D.body)
      (fun _ _ => 0) := by
  intro κ _ D hno
  have hfalse : ∀ b ∈ (duplexUnauthForgeGame (fauthDuplex dom).toProtocol i C z D κ).support,
      b = false := by
    intro b hb
    simp only [duplexUnauthForgeGame, exec, Machine.run, Machine.link, duplexUnauthForgeEnv] at hb
    change b ∈ (closeEval _).support at hb
    erw [closeEval_bind, PMF.mem_support_bind_iff] at hb
    obtain ⟨s0, hs0, hb1⟩ := hb
    erw [closeEval_map, PMF.mem_support_map_iff] at hb1
    obtain ⟨⟨b', s_end⟩, hb1', rfl⟩ := hb1
    erw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hb1'
    obtain ⟨out, hout, hb'⟩ := hb1'
    have hinit_empty : (s0.2.get i).msg = none := by
      dsimp only [execMachine] at hs0
      erw [Machine.sample_comp_init] at hs0
      simp only [corruptRouter, fauthDuplex, IdealFunctionality.toProtocol,
        ProbOracleComp.sample_pure, pure_bind] at hs0
      erw [closeEval_bind, PMF.mem_support_bind_iff] at hs0
      obtain ⟨_, _, h0⟩ := hs0
      erw [closeEval_pure] at h0
      rw [congrArg Prod.snd (mem_support_pure_eq h0)]
      fin_cases i <;> rfl
    have hbody := execMachine_preserves_slot_msg (dom := dom) hi D.adv κ none false
      (D.body κ z) (fun _ => hno) s0 hinit_empty (fun h => absurd h Bool.false_ne_true) out hout
    erw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hb'
    obtain ⟨r2, hr2, hb''⟩ := hb'
    erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ hrec] at hr2
    dsimp only [fauthDuplex, IdealFunctionality.toProtocol, StateT.run] at hr2
    simp only [ProbOracleComp.sample_pure, closeEval_map, closeEval_pure, PMF.pure_map] at hr2
    rcases mem_support_pure_eq hr2 with rfl
    have hsub : (1 : Fin 2) - (1 - i) = i := by fin_cases i <;> decide
    have hread : ((DuplexState.input dom (1 - i) .recv out.2.2).1) = none := by
      simp [DuplexState.input, AuthSlot.read, hsub, hbody]
    rw [hread] at hb''
    erw [Machine.runFrom_pure, closeEval_pure] at hb''
    have hb'_eq := congrArg Prod.fst (mem_support_pure_eq hb'')
    exact hb'_eq
  rw [pmf_eq_pure_of_support hfalse]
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

/-- Concrete directional-independence predicate: at security parameter `κ`, adversary `D.adv` and
body `D.body` only issue party and backdoor queries pertaining to direction `dir → 1 - dir`. -/
@[expose] def WithinDuplexDir {AdvQ AdvR : Type} (dir : Fin 2) (z : List Bool)
    (C : Finset (Fin 2)) (κ : ℕ) (_ : Unit) (D : DuplexInteract AdvQ AdvR) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
    | Sum.inl (j, .send _) => j = dir
    | Sum.inl (j, .recv) => j = 1 - dir
    | Sum.inr _ => True) (D.body κ z) ∧
  ∀ a sA, OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
    | Sum.inl (j, .send _) => j = dir
    | Sum.inl (j, .recv) => j = 1 - dir
    | Sum.inr (.leak j) => j = dir
    | Sum.inr (.release j) => j = dir) (((D.adv κ C).handle a).run sA)

private theorem routed_dir_step_backdoor (dom : ℕ → List Bool → Bool) (dir : Fin 2)
    (C : Finset (Fin 2)) (κ : ℕ) {α : Type} (bq : DuplexBackdoor)
    (cont : RoutedNetR (List Bool) (Option (List Bool)) →
      ProbOracleComp (netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
        (RoutedNetR (List Bool) (Option (List Bool)))) α)
    (hbq : match bq with
      | .leak j => j = dir
      | .release j => j = dir)
    (s₁ : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State)
    (s₂ : (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State)
    (hs : (s₁ : DuplexState) = s₂)
    (ih : ∀ r s₁' s₂', (s₁' : DuplexState) = s₂' →
      Prod.map _root_.id
          (fun s : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
            (s : DuplexState)) <$>
        ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom (liftNet (cont r)) s₁') =
      Prod.map _root_.id
          (fun s : (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
            (s : DuplexState)) <$>
        ((corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).runFrom
          (liftNet (cont r)) s₂')) :
    ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 AuthInput (List Bool))
          (ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
            (RoutedNetR (List Bool) (Option (List Bool)))) (Sum.inr bq))) s₁ >>= fun x =>
      Prod.map _root_.id
          (fun s : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
            (s : DuplexState)) <$>
        ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
          (liftNet (cont x.1)) x.2)) =
    ((corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).runFrom
        (Machine.liftRightProgram (partySpec 2 AuthInput (List Bool))
          (ProbOracleComp.query (spec := netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
            (RoutedNetR (List Bool) (Option (List Bool)))) (Sum.inr bq))) s₂ >>= fun x =>
      Prod.map _root_.id
          (fun s : (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
            (s : DuplexState)) <$>
        ((corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).runFrom
          (liftNet (cont x.1)) x.2)) := by
  erw [Machine.liftRightProgram_query, Machine.runFrom_query, Machine.runFrom_query]
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map, StateT.run_map]
  dsimp only [fauthDuplex, singleDirDuplex, IdealFunctionality.toProtocol, StateT.run]
  cases bq with
  | leak j =>
    have hjd : j = dir := hbq
    simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure]
    erw [map_pure, map_pure, pure_bind, pure_bind]
    rw [hs]
    exact ih _ _ _ rfl
  | release j =>
    have hjd : j = dir := hbq
    simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure]
    erw [map_pure, pure_bind]
    exact ih _ (DuplexState.backdoor (.release dir) s₁).2
      (DuplexState.backdoor (.release dir) s₂).2
      (congrArg (fun s => (DuplexState.backdoor (.release dir) s).2) hs)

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
    (s₁ : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State)
    (s₂ : (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State)
    (hs : (s₁ : DuplexState) = s₂) :
    Prod.map _root_.id
        (fun s : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
          (s : DuplexState)) <$>
      ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom (liftNet netProg) s₁) =
    Prod.map _root_.id
        (fun s : (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
          (s : DuplexState)) <$>
      ((corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).runFrom
        (liftNet netProg) s₂) := by
  induction netProg using OracleComp.induction generalizing s₁ s₂ with
  | pure a =>
    dsimp only [liftNet]
    rw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.runFrom_pure,
      map_pure, map_pure]
    exact congrArg pure (Prod.ext rfl hs)
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hdir
    dsimp only [liftNet]
    rw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.runFrom_bind,
      map_bind, map_bind]
    rcases q with k | (⟨j, x⟩ | bq)
    · have hsamp :
          Machine.liftRightProgram (partySpec 2 AuthInput (List Bool))
            (OracleComp.query (spec := probOracleSpec
              (netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
                (RoutedNetR (List Bool) (Option (List Bool))))) (Sum.inl k)) =
            ProbOracleComp.sample (ProbComp.unifFin k) := rfl
      rw [hsamp, Machine.runFrom_sample, Machine.runFrom_sample, bind_map_left, bind_map_left]
      exact bind_congr fun r => ih r (hq.2 r) s₁ s₂ hs
    · erw [Machine.liftRightProgram_query, Machine.runFrom_query, Machine.runFrom_query]
      by_cases hj : j ∈ C
      · rw [corruptRouter_handle_inr_inl_of_mem _ _ hj,
          corruptRouter_handle_inr_inl_of_mem _ _ hj]
        erw [StateT.run_map, StateT.run_map]
        dsimp only [fauthDuplex, singleDirDuplex, IdealFunctionality.toProtocol, StateT.run]
        cases x with
        | send v =>
          have hjd : j = dir := hq.1
          simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure]
          erw [map_pure, pure_bind]
          exact ih _ (hq.2 _)
            (DuplexState.input dom dir (.send v) s₁).2
            (DuplexState.input dom dir (.send v) s₂).2
            (by change (DuplexState.input dom dir (.send v) s₁).2 =
              (DuplexState.input dom dir (.send v) s₂).2; rw [hs])
        | recv =>
          have hjd : j = 1 - dir := hq.1
          simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure]
          erw [map_pure, map_pure, pure_bind, pure_bind]
          rw [hs]
          exact ih _ (hq.2 _) _ _ rfl
      · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hj, StateT.run_pure, pure_bind]
        exact ih _ (hq.2 _) s₁ s₂ hs
    · exact routed_dir_step_backdoor dom dir C κ bq cont
        (by
          cases bq with
          | leak j => exact hq.1
          | release j => exact hq.1) s₁ s₂ hs
        (fun r s₁' s₂' hs' => ih r (hq.2 r) s₁' s₂' hs')

private theorem fst_map_prodMap {ι : Type} {E : ι → Type} {α β γ : Type} (f : β → γ)
    (p : ProbOracleComp E (α × β)) :
    Prod.fst <$> (Prod.map _root_.id f <$> p) = Prod.fst <$> p := by
  induction p using OracleComp.induction with
  | pure a => simp [map_pure]
  | query_bind q cont ih => simp only [PFunctor.FreeM.bind_eq_bind, map_bind, ih]

private theorem execMachine_dir_step_adv (dom : ℕ → List Bool → Bool) (dir : Fin 2)
    (C : Finset (Fin 2)) (κ : ℕ) {AdvQ AdvR α : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    (a : AdvQ) (cont : AdvR → ProbOracleComp (duplexExecSpec AdvQ AdvR) α)
    (sA' : (liftAdversary (A κ C)).State)
    (sP₁ : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State)
    (sP₂ : (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State)
    (hstep :
      Prod.map _root_.id (fun s : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
          (s : DuplexState)) <$>
        (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
          (liftNet (((A κ C).handle a).run sA')) sP₁ =
      Prod.map _root_.id (fun s :
          (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
          (s : DuplexState)) <$>
        (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).runFrom
          (liftNet (((A κ C).handle a).run sA')) sP₂)
    (ih : ∀ r sA₁' sP₁' sP₂', (sP₁' : DuplexState) = sP₂' →
      Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
          (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
          (st.1, (st.2 : DuplexState))) <$>
        (execMachine (fauthDuplex dom).toProtocol A κ C).runFrom (cont r) (sA₁', sP₁') =
      Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
          (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
          (st.1, (st.2 : DuplexState))) <$>
        (execMachine (singleDirDuplex dom dir).toProtocol A κ C).runFrom (cont r) (sA₁', sP₂')) :
    ((execMachine (fauthDuplex dom).toProtocol A κ C).runFrom
        (ProbOracleComp.query (Sum.inr a)) (sA', sP₁) >>= fun p =>
      Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
          (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
          (st.1, (st.2 : DuplexState))) <$>
        (execMachine (fauthDuplex dom).toProtocol A κ C).runFrom (cont p.1) p.2) =
    ((execMachine (singleDirDuplex dom dir).toProtocol A κ C).runFrom
        (ProbOracleComp.query (Sum.inr a)) (sA', sP₂) >>= fun p =>
      Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
          (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
          (st.1, (st.2 : DuplexState))) <$>
        (execMachine (singleDirDuplex dom dir).toProtocol A κ C).runFrom (cont p.1) p.2) := by
  erw [Machine.runFrom_query, Machine.runFrom_query, execMachine_handle_inr,
    execMachine_handle_inr]
  simp only [bind_map_left]
  have hL :
      ((corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
          (liftNet (((A κ C).handle a).run sA')) sP₁ >>= fun p =>
        Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
            (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
            (st.1, (st.2 : DuplexState))) <$>
          (execMachine (fauthDuplex dom).toProtocol A κ C).runFrom
            (cont p.1.1) (p.1.2, p.2)) =
      ((Prod.map _root_.id (fun s :
            (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State => (s : DuplexState)) <$>
          (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).runFrom
            (liftNet (((A κ C).handle a).run sA')) sP₁) >>= fun p =>
        Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
            (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
            (st.1, (st.2 : DuplexState))) <$>
          (execMachine (fauthDuplex dom).toProtocol A κ C).runFrom
            (cont p.1.1) (p.1.2, (p.2 :
              (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State))) := by
    simp only [bind_map_left]
    rfl
  have hR :
      ((corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).runFrom
          (liftNet (((A κ C).handle a).run sA')) sP₂ >>= fun p =>
        Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
            (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
            (st.1, (st.2 : DuplexState))) <$>
          (execMachine (singleDirDuplex dom dir).toProtocol A κ C).runFrom
            (cont p.1.1) (p.1.2, p.2)) =
      ((Prod.map _root_.id (fun s :
            (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
            (s : DuplexState)) <$>
          (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).runFrom
            (liftNet (((A κ C).handle a).run sA')) sP₂) >>= fun p =>
        Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
            (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
            (st.1, (st.2 : DuplexState))) <$>
          (execMachine (singleDirDuplex dom dir).toProtocol A κ C).runFrom
            (cont p.1.1) (p.1.2, (p.2 :
              (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State))) := by
    simp only [bind_map_left]
    rfl
  rw [hL, hR, hstep]
  exact bind_congr fun p => ih p.1.1 p.1.2 _ _ rfl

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
    (sA' : (liftAdversary (A κ C)).State)
    (sP₁ : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State)
    (sP₂ : (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State)
    (hsP : (sP₁ : DuplexState) = sP₂) :
    Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
        (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State =>
        (st.1, (st.2 : DuplexState))) <$>
      (execMachine (fauthDuplex dom).toProtocol A κ C).runFrom prog (sA', sP₁) =
    Prod.map _root_.id (fun st : (liftAdversary (A κ C)).State ×
        (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State =>
        (st.1, (st.2 : DuplexState))) <$>
      (execMachine (singleDirDuplex dom dir).toProtocol A κ C).runFrom prog (sA', sP₂) := by
  induction prog using OracleComp.induction generalizing sA' sP₁ sP₂ with
  | pure a =>
    erw [Machine.runFrom_pure, Machine.runFrom_pure, map_pure, map_pure]
    exact congrArg pure (Prod.ext rfl (Prod.ext rfl hsP))
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind]
    have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    erw [Machine.runFrom_bind, Machine.runFrom_bind, map_bind, map_bind]
    rcases q with k | (⟨j, x⟩ | a)
    · change ((execMachine (fauthDuplex dom).toProtocol A κ C).runFrom
          (ProbOracleComp.sample (ProbComp.unifFin k)) (sA', sP₁) >>= _) =
        ((execMachine (singleDirDuplex dom dir).toProtocol A κ C).runFrom
          (ProbOracleComp.sample (ProbComp.unifFin k)) (sA', sP₂) >>= _)
      erw [Machine.runFrom_sample, Machine.runFrom_sample, bind_map_left, bind_map_left]
      exact bind_congr fun r => ih r (hq.2 r) sA' sP₁ sP₂ hsP
    · erw [Machine.runFrom_query, Machine.runFrom_query]
      by_cases hj : j ∈ C
      · erw [execMachine_handle_inl_of_mem _ _ _ _ hj, execMachine_handle_inl_of_mem _ _ _ _ hj,
          StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
        exact ih _ (hq.2 _) sA' sP₁ sP₂ hsP
      · erw [execMachine_handle_inl_of_notMem _ _ _ _ hj,
          execMachine_handle_inl_of_notMem _ _ _ _ hj]
        dsimp only [fauthDuplex, singleDirDuplex, IdealFunctionality.toProtocol, StateT.run]
        cases x with
        | send v =>
          have hjd : j = dir := hq.1
          simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure, bind_map_left, pure_bind]
          exact ih _ (hq.2 _) sA'
            (DuplexState.input dom dir (.send v) sP₁).2
            (DuplexState.input dom dir (.send v) sP₂).2
            (by change (DuplexState.input dom dir (.send v) sP₁).2 =
              (DuplexState.input dom dir (.send v) sP₂).2; rw [hsP])
        | recv =>
          have hjd : j = 1 - dir := hq.1
          simp only [hjd, ↓reduceIte, ProbOracleComp.sample_pure, bind_map_left, pure_bind]
          rw [hsP]
          exact ih _ (hq.2 _) sA' _ _ rfl
    · exact execMachine_dir_step_adv dom dir C κ A a cont sA' sP₁ sP₂
        (routed_dir_eq_singleDir dom dir C κ (((A κ C).handle a).run sA')
          (hadv a sA') sP₁ sP₂ hsP)
        (fun r sA₁' sP₁' sP₂' hs' => ih r (hq.2 r) sA₁' sP₁' sP₂' hs')

private theorem execMachine_run_sample_eq {In Out BackQ BackR AdvQ AdvR β : Type}
    (P : Protocol 2 In Out BackQ BackR) (C : Finset (Fin 2)) (κ : ℕ)
    (A : ExecAdversary 2 In Out BackQ BackR AdvQ AdvR)
    (Z : ProbOracleComp (execSpec 2 In Out AdvQ AdvR) β)
    (st : (corruptRouter C (P κ C)).State)
    (hst : (corruptRouter C (P κ C)).init = pure st) :
    (ProbOracleComp.sample (execMachine P A κ C).init >>=
      fun s => Prod.fst <$> (execMachine P A κ C).runFrom Z s) =
      ProbOracleComp.sample (liftAdversary (A κ C)).init >>= fun sA =>
        Prod.fst <$> (execMachine P A κ C).runFrom Z (sA, st) := by
  dsimp only [execMachine]
  erw [Machine.sample_comp_init, hst]
  change (ProbOracleComp.sample (pure st) >>=
    fun sP => (ProbOracleComp.sample (liftAdversary (A κ C)).init >>=
      fun sA => pure (sA, sP))) >>=
    (fun s : (liftAdversary (A κ C)).State × (corruptRouter C (P κ C)).State =>
      Prod.fst <$> (execMachine P A κ C).runFrom Z s) = _
  rw [ProbOracleComp.sample_pure, pure_bind]
  erw [bind_assoc]
  exact bind_congr fun _ => pure_bind _ _

/-- **Concrete directional slot independence (`Game.IndistinguishableWithin`):** restricted to
queries on direction `dir → 1 - dir`, `fauthDuplex dom` is `0`-indistinguishable from
`singleDirDuplex dom dir`. -/
theorem fauthDuplex_dirIndep_indistinguishableWithin (dom : ℕ → List Bool → Bool) (dir : Fin 2)
    (w : List Bool) (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type} :
    Game.IndistinguishableWithin
      (duplexIntegrityGame (fauthDuplex dom).toProtocol dir w C z)
      (duplexIntegrityGame (singleDirDuplex dom dir).toProtocol dir w C z)
      (fun κ (_ : Unit) (D : DuplexInteract AdvQ AdvR) => WithinDuplexDir dir z C κ () D)
      (fun _ _ => 0) := by
  intro κ _ D ⟨hbody, hadv⟩
  have hprog :
      ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).run
          (duplexIntegrityEnv dir w D.body κ z)) =
        ((execMachine (singleDirDuplex dom dir).toProtocol D.adv κ C).run
          (duplexIntegrityEnv dir w D.body κ z)) := by
    have hsat : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
          | Sum.inl (j, .send _) => j = dir
          | Sum.inl (j, .recv) => j = 1 - dir
          | Sum.inr _ => True) (duplexIntegrityEnv dir w D.body κ z) := by
      simp only [duplexIntegrityEnv]
      refine .bind (.query rfl) fun _ => .bind hbody fun _ => .bind (.query rfl) fun _ => .pure _
    let st₁ : (corruptRouter C ((fauthDuplex dom).toProtocol κ C)).State := { secParam := κ }
    let st₂ : (corruptRouter C ((singleDirDuplex dom dir).toProtocol κ C)).State :=
      { secParam := κ }
    have hinit : ∀ sA : (liftAdversary (D.adv κ C)).State,
        Prod.fst <$> (execMachine (fauthDuplex dom).toProtocol D.adv κ C).runFrom
            (duplexIntegrityEnv dir w D.body κ z) (sA, st₁) =
          Prod.fst <$> (execMachine (singleDirDuplex dom dir).toProtocol D.adv κ C).runFrom
            (duplexIntegrityEnv dir w D.body κ z) (sA, st₂) := by
      intro sA
      have hr := congrArg (Prod.fst <$> ·) (execMachine_dir_eq_singleDir dom dir C κ D.adv hadv
        (duplexIntegrityEnv dir w D.body κ z) hsat sA st₁ st₂ rfl)
      erw [fst_map_prodMap, fst_map_prodMap] at hr
      exact hr
    simp only [Machine.run, Machine.link]
    rw [execMachine_run_sample_eq (fauthDuplex dom).toProtocol C κ D.adv _ st₁ rfl,
      execMachine_run_sample_eq (singleDirDuplex dom dir).toProtocol C κ D.adv _ st₂ rfl]
    exact congrArg Machine.closeProgram (congrArg (fun x =>
      ProbOracleComp.sample (liftAdversary (D.adv κ C)).init >>= x) (funext hinit))
  simp only [duplexIntegrityGame, exec]
  rw [hprog]
  simp

/-! ### Sharp unauthenticated/malleable tampering break (`= 1`) -/

/-- Pure tampering function that flips the first bit (or appends `[true]` to `[]`), guaranteeing
`tamperFlip w ≠ w` for every word `w`. -/
@[expose] def tamperFlip : List Bool → List Bool
  | [] => [true]
  | b :: bs => (!b) :: bs

/-- `tamperFlip` always modifies its input word. -/
theorem tamperFlip_ne (w : List Bool) : tamperFlip w ≠ w := by
  cases w with
  | nil => decide
  | cons b bs =>
    intro h
    have : (!b) = b := (List.cons.inj h).1
    cases b <;> simp at this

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

/-- Explicit `1`-query adversary sending `DuplexBackdoor.release dir` via the routed backdoor port.
-/
@[expose] def duplexTamperAdv (dir : Fin 2) : ExecAdversary 2 AuthInput (List Bool)
    DuplexBackdoor (Option (List Bool))
    Unit (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle _ := do
      let r ← StateT.lift (ProbOracleComp.query
        (spec := netSpec (RoutedNetQ 2 AuthInput DuplexBackdoor)
          (RoutedNetR (List Bool) (Option (List Bool))))
        (Sum.inr (.release dir)))
      return r }

/-- Explicit `1`-call environment body triggering `duplexTamperAdv dir`. -/
@[expose] def duplexTamperBody : ℕ → List Bool →
    ProbOracleComp (duplexExecSpec Unit (RoutedNetR (List Bool) (Option (List Bool)))) Unit :=
  fun _ _ => do
    let _ ← ProbOracleComp.query (spec := duplexExecSpec Unit
      (RoutedNetR (List Bool) (Option (List Bool)))) (Sum.inr ())
    pure ()

/-- Packaged explicit `1`-query tampering witness against `malleableDuplex`. -/
@[expose] def duplexTamperWitness (dir : Fin 2) :
    DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool))) where
  adv := duplexTamperAdv dir
  body := duplexTamperBody

/-- Exact success probability `1` against `malleableDuplex dom tamperFlip` for
`duplexTamperWitness`. -/
theorem succProbability_duplexIntegrityGame_malleable_eq_one (dom : ℕ → List Bool → Bool)
    (dir : Fin 2) (w : List Bool) (C : Finset (Fin 2)) (z : List Bool) (κ : ℕ)
    (hi : dir ∉ C) (hrec : 1 - dir ∉ C) (hdom : dom κ w = true) :
    Game.succProbability (duplexIntegrityGame (malleableDuplex dom tamperFlip).toProtocol
      dir w C z (duplexTamperWitness dir) κ) = 1 := by
  have hev : duplexIntegrityGame (malleableDuplex dom tamperFlip).toProtocol
      dir w C z (duplexTamperWitness dir) κ = PMF.pure true := by
    have hsub : (1 : Fin 2) - (1 - dir) = dir := by fin_cases dir <;> decide
    have hem : (({ secParam := κ } : DuplexState).get dir) = {} := by fin_cases dir <;> rfl
    have hs1 : (DuplexState.input dom dir (.send w) { secParam := κ }).2 =
        DuplexState.set { secParam := κ } dir { msg := some w, released := false } := by
      simp [DuplexState.input, AuthSlot.submit, hem, hdom]
    simp only [duplexIntegrityGame, exec, Machine.run, Machine.link,
      duplexIntegrityEnv, duplexTamperWitness, duplexTamperBody]
    have hsamp :
        (ProbOracleComp.sample
            (execMachine (malleableDuplex dom tamperFlip).toProtocol
              (duplexTamperAdv dir) κ C).init :
          ProbOracleComp OracleSpec.empty
            (execMachine (malleableDuplex dom tamperFlip).toProtocol
              (duplexTamperAdv dir) κ C).State) =
          pure ((), ({ secParam := κ } :
            (corruptRouter C ((malleableDuplex dom tamperFlip).toProtocol κ C)).State)) := by
      simp [execMachine, liftAdversary, Machine.liftRight, Machine.comp, corruptRouter,
        malleableDuplex, IdealFunctionality.toProtocol, duplexTamperAdv]
    rw [hsamp]
    erw [pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query, execMachine_handle_inl_of_notMem _ _ _ _ hi]
    dsimp only [malleableDuplex, IdealFunctionality.toProtocol, StateT.run]
    simp only [ProbOracleComp.sample_pure, bind_map_left, pure_bind, hs1]
    erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inr]
    dsimp only [duplexTamperAdv, StateT.run, liftNet]
    erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_query, Machine.runFrom_bind,
      Machine.runFrom_query, corruptRouter_handle_inr_inr, StateT.run_map]
    dsimp only [malleableDuplex, IdealFunctionality.toProtocol, StateT.run]
    simp only [ProbOracleComp.sample_pure,
      DuplexState.get_set_self, Option.isSome_some, ↓reduceIte, Option.map_some]
    erw [map_pure, pure_bind]
    erw [Machine.runFrom_bind, Machine.runFrom_query,
      execMachine_handle_inl_of_notMem _ _ _ _ hrec]
    dsimp only [malleableDuplex, IdealFunctionality.toProtocol, StateT.run]
    simp only [ProbOracleComp.sample_pure, bind_map_left, pure_bind, DuplexState.input,
      AuthSlot.read, hsub, DuplexState.get_set_self, ↓reduceIte]
    erw [Machine.runFrom_pure, map_pure]
    simp only [Machine.closeProgram_pure, ProbComp.eval_pure]
    exact congrArg PMF.pure (decide_eq_true (tamperFlip_ne w))
  rw [hev]
  simp [Game.succProbability, PMF.pure_apply]

/-- **Sharp counterexample against unauthenticated/malleable duplex channels:** over any `{Within}`
admitting `duplexTamperWitness dir`, `malleableDuplex dom tamperFlip` refutes `Game.SuccWithin` at
any threshold `ε κ r < 1`. -/
theorem not_malleableDuplex_integrity_succWithin_lt (dom : ℕ → List Bool → Bool) (dir : Fin 2)
    (w : List Bool) (C : Finset (Fin 2)) (z : List Bool) {Resource : Type*}
    {Within : ℕ → Resource →
      DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hi : dir ∉ C) (hrec : 1 - dir ∉ C) (hdom : dom κ w = true)
    (hA : Within κ r (duplexTamperWitness dir)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (duplexIntegrityGame (malleableDuplex dom tamperFlip).toProtocol dir w C z)
      Within ε := by
  intro hsec
  have h1 : (1 : ℝ≥0) ≤ ε κ r := by
    calc (1 : ℝ≥0)
        = Game.succProbability (duplexIntegrityGame
            (malleableDuplex dom tamperFlip).toProtocol dir w C z (duplexTamperWitness dir) κ) :=
          (succProbability_duplexIntegrityGame_malleable_eq_one dom dir w C z κ hi hrec hdom).symm
      _ ≤ ε κ r := hsec κ r (duplexTamperWitness dir) hA
  exact hε.not_ge h1

end ConcreteDuplex

end Cslib.Crypto.Protocols.UC
