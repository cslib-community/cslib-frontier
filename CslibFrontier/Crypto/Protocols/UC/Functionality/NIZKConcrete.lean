/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK

/-!
# Concrete Security for the UC Prover-Anonymous NIZK (`fnizk`)

This module derives concrete security theorems over `Game.IndistinguishableWithin` and
`Game.SuccWithin` for the ideal concurrent prover-anonymous NIZK functionality `fnizk` from
`CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean`, instantiated in the static-corruption
UC execution model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.nizkPermuteEnv`: lifts a party permutation
  `σ : Equiv.Perm (Fin (n + 1))` to a UC NIZK environment.
* `Cslib.Crypto.Protocols.UC.NIZKSoundnessAdv` and
  `Cslib.Crypto.Protocols.UC.nizkSoundnessProgram`: two-stage adaptive UC soundness experiment
  around an honest verifier `i₀ ∉ C`.
* `Cslib.Crypto.Protocols.UC.naiveAcceptNIZK` and
  `Cslib.Crypto.Protocols.UC.nizkSoundnessCheatAdv`: accept-all verifier baseline and a
  single-backdoor-query cheat adversary breaking soundness with probability `1`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fnizk_nizkPermuteEnv_eq` and
  `Cslib.Crypto.Protocols.UC.fnizk_nizkPermuteEnv_indistinguishableWithin`: permuting honest
  party identities while fixing `C` yields exact zero distinguishing advantage in
  `Game.IndistinguishableWithin` over arbitrary `Within`.
* `Cslib.Crypto.Protocols.UC.fnizk_soundness_succWithin`: unconditional zero-error
  (`Game.SuccWithin ... Within (fun _ _ => 0)`) UC extractability/soundness against arbitrary
  adversaries and environments over arbitrary `Within`, proved via `NIZKState.Inv` and
  `NIZKState.Inv.extractable_of_verdict_true`.
* `Cslib.Crypto.Protocols.UC.succProbability_naiveAcceptNIZK_eq_one` and
  `Cslib.Crypto.Protocols.UC.not_naiveAcceptNIZK_soundness_succWithin`: explicit `1`-query
  soundness break against `naiveAcceptNIZK`, refuting `Game.SuccWithin` for any bound `< 1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* [J. Groth, R. Ostrovsky, A. Sahai, *Perfect Non-interactive Zero Knowledge for NP*][GrothOS2012]:
  multi-instance ideal NIZK background.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Party-permutation indistinguishability for `fnizk` -/

/-- Relabel NIZK party-port queries by `σ` while preserving all adversary queries. -/
def nizkPermuteQuery {n : ℕ} {AdvQ AdvR : Type} (σ : Equiv.Perm (Fin (n + 1))) :
    (q : (Fin (n + 1) × NIZKInput) ⊕ AdvQ) →
      ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR)
        (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR q)
  | .inl (i, x) => queryParty (σ i) x
  | .inr q => queryAdv q

/-- Lift a party permutation `σ` to an environment interacting with `fnizk`. -/
def nizkPermuteEnv {n : ℕ} {AdvQ AdvR : Type} (σ : Equiv.Perm (Fin (n + 1)))
    (Z : Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR) :
    Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR :=
  fun κ z =>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
        (nizkPermuteQuery σ))
      (Z κ z)

/-- Party-port relabeling preserves polynomial call budgets of NIZK environments. -/
theorem nizkPermuteEnv_polyBounded {n : ℕ} {AdvQ AdvR : Type}
    (σ : Equiv.Perm (Fin (n + 1)))
    {Z : Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR} {p : Polynomial ℕ}
    (hZ : Z.PolyBounded p) : (nizkPermuteEnv σ Z).PolyBounded p := fun κ z => by
  refine OracleComp.IsCostBounded.interpret (fun q => ?_) (hZ κ z)
  rcases q with k | ⟨⟨i, x⟩ | a⟩
  · exact OracleComp.IsCostBounded.query (spec := probOracleSpec _) (Sum.inl k)
  · exact OracleComp.IsCostBounded.query (spec := probOracleSpec _) (Sum.inr (Sum.inl (σ i, x)))
  · exact OracleComp.IsCostBounded.query (spec := probOracleSpec _) (Sum.inr (Sum.inr a))

private theorem corruptRouter_fnizk_inr_mapClients {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i) (q : RoutedNetQ (n + 1) NIZKInput NIZKBackQ) (s : NIZKState n) :
    ((corruptRouter C ((fnizk n R stmtBound witBound proofBound).toProtocol κ C)).handle
        (.inr q)).run (s.mapClients σ) =
      Prod.map _root_.id (NIZKState.mapClients σ) <$>
        ((corruptRouter C ((fnizk n R stmtBound witBound proofBound).toProtocol κ C)).handle
          (.inr q)).run s := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · have hstep := fnizkOnInput_client_mapClients R stmtBound witBound proofBound σ i x s
      rw [hC i hi] at hstep
      dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fnizk]
      simp only [hi, ↓reduceIte, StateT.run_map]
      dsimp only [StateT.run]
      simp only [ProbOracleComp.sample_pure, hstep, map_pure]
      rfl
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi]
      erw [StateT.run_pure, map_pure]
      rfl
  · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fnizk]
    simp only [StateT.run_map]
    dsimp only [StateT.run]
    simp only [ProbOracleComp.sample_pure, fnizkOnBackdoor_mapClients, map_pure]
    rfl

private theorem execMachine_fnizk_handle_inr_mapClients {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i) (q : AdvQ) (sA : (A κ C).State) (sP : NIZKState n) :
    ((execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).handle
        (.inr q)).run ((sA, sP.mapClients σ) :
          (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State) =
      Prod.map _root_.id
          (fun st : (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol
              A κ C).State =>
            (st.1, st.2.mapClients σ)) <$>
        ((execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).handle
          (.inr q)).run (sA, sP) := by
  let P := (fnizk n R stmtBound witBound proofBound).toProtocol κ C
  let netProg := (((A κ C).handle q).run sA)
  let M₂ : Machine OracleSpec.empty (netSpec (RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
      (RoutedNetR NIZKOutput NIZKBackR)) :=
    { State := (corruptRouter C P).State
      init := (corruptRouter C P).init
      handle := fun u => (corruptRouter C P).handle (.inr u) }
  have h1 := runFrom_liftNet_map_state (corruptRouter C P) M₂ (NIZKState.mapClients σ)
    (corruptRouter_fnizk_inr_mapClients R stmtBound witBound proofBound κ C σ hC) netProg sP
  have h2 := runFrom_liftNet_map_state (corruptRouter C P) M₂ _root_.id
    (fun u s => by erw [id_map]; rfl) netProg sP
  dsimp only [_root_.id] at h2
  erw [execMachine_handle_inr, execMachine_handle_inr, h1, h2, id_map,
    Functor.map_map, Functor.map_map]
  rfl

private theorem execMachine_fnizk_query_inl_permute {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i) (i : Fin (n + 1)) (x : NIZKInput) (sA : (A κ C).State)
    (sP : NIZKState n)
    (k₁ k₂ : Option NIZKOutput ×
        (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State →
      ProbOracleComp OracleSpec.empty Bool)
    (hcont : ∀ r (st' : (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol
        A κ C).State),
      k₁ (r, (st'.1, st'.2.mapClients σ)) = k₂ (r, st')) :
    (((execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).handle
        (.inl (σ i, x))).run ((sA, sP.mapClients σ) :
          (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State) >>= k₁) =
      (((execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).handle
          (.inl (i, x))).run ((sA, sP) :
            (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State) >>=
        k₂) := by
  by_cases hi : i ∈ C
  · have hsi : σ i ∈ C := by rw [hC i hi]; exact hi
    erw [execMachine_handle_inl_of_mem
        (fnizk n R stmtBound witBound proofBound).toProtocol A κ C hi,
      execMachine_handle_inl_of_mem
        (fnizk n R stmtBound witBound proofBound).toProtocol A κ C hsi]
    erw [StateT.run_pure, StateT.run_pure, pure_bind, pure_bind]
    exact hcont none ((sA, sP) :
      (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State)
  · have hsi : σ i ∉ C := fun hm => hi (σ.injective (hC (σ i) hm) ▸ hm)
    erw [execMachine_handle_inl_of_notMem (fnizk n R stmtBound witBound proofBound).toProtocol
        A κ C hi,
      execMachine_handle_inl_of_notMem (fnizk n R stmtBound witBound proofBound).toProtocol
        A κ C hsi]
    dsimp only [IdealFunctionality.toProtocol, fnizk, StateT.run]
    simp only [ProbOracleComp.sample_pure,
      fnizkOnInput_client_mapClients R stmtBound witBound proofBound σ i x sP]
    erw [map_pure, map_pure, pure_bind, pure_bind]
    have hcont' := hcont
      ((fnizkOnInput R stmtBound witBound proofBound i x sP).1)
      ((sA, (fnizkOnInput R stmtBound witBound proofBound i x sP).2) :
        (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State)
    exact hcont'

private theorem execMachine_fnizk_runFrom_permute {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i)
    (prog : ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR) Bool)
    (sA : (A κ C).State) (sP : NIZKState n) :
    (Prod.fst <$> (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).runFrom
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
            (nizkPermuteQuery σ)) prog)
        ((sA, sP.mapClients σ) :
          (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State)) =
      (Prod.fst <$> (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).runFrom
        prog ((sA, sP) :
          (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State)) := by
  let M := execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C
  let Rel : M.State → M.State → Prop := fun st₁ st₂ => st₁.1 = st₂.1 ∧ st₁.2 = st₂.2.mapClients σ
  rw [map_eq_pure_bind, map_eq_pure_bind]
  have hid :
      OracleComp.interpret
        (OracleComp.sumHandler (fun k => OracleComp.query (spec := probOracleSpec _) (.inl k))
          ProbOracleComp.query) prog = prog := by
    conv_rhs => rw [← OracleComp.interpret_query_eq_self prog]
    congr 1
    exact funext fun q => by cases q <;> rfl
  conv_rhs => rw [← hid]
  exact Machine.runFrom_interpret_intertwine M M (nizkPermuteQuery σ) ProbOracleComp.query
      (fun _ => True) Rel prog
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) prog)
      ((sA, sP.mapClients σ) : M.State) ((sA, sP) : M.State) ⟨rfl, rfl⟩
      (pure ∘ Prod.fst) (pure ∘ Prod.fst) (fun _ _ _ _ => rfl) fun q st₁ st₂ k₁ k₂ _ hRel hcont =>
      by
        have hst₁ : st₁ = ((st₂.1, st₂.2.mapClients σ) : M.State) :=
          Prod.ext hRel.1 hRel.2
        rw [hst₁]
        rcases q with ⟨i, x⟩ | q
        · dsimp only [M, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
            IdealFunctionality.toProtocol, fnizk] at st₂
          rcases st₂ with ⟨sA₂, sP₂⟩
          dsimp only
          erw [Machine.runFrom_query, Machine.runFrom_query]
          exact execMachine_fnizk_query_inl_permute R stmtBound witBound proofBound A κ C σ hC
            i x sA₂ sP₂ k₁ k₂ fun r st' => hcont r (st'.1, st'.2.mapClients σ) st' ⟨rfl, rfl⟩
        · erw [Machine.runFrom_query, Machine.runFrom_query]
          rcases st₂ with ⟨sA₂, sP₂⟩
          dsimp only
          erw [execMachine_fnizk_handle_inr_mapClients R stmtBound witBound proofBound A κ C σ hC,
            bind_map_left]
          exact bind_congr fun ⟨r, st'⟩ =>
            hcont r ((st'.1, st'.2.mapClients σ) : M.State) st' ⟨rfl, rfl⟩

/-- Executing `fnizk` against any adversary `A`, corruption set `C`, and environment `Z` gives
the exact same distribution after permuting honest parties with any `σ` fixing `C`. -/
theorem exec_fnizk_nizkPermuteEnv_eq {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fnizk n R stmtBound witBound proofBound).toProtocol A C (nizkPermuteEnv σ Z) κ z =
      exec (fnizk n R stmtBound witBound proofBound).toProtocol A C Z κ z := by
  dsimp only [exec, Machine.run, Machine.link, nizkPermuteEnv]
  rw [Machine.closeProgram_bind, Machine.closeProgram_sample, Machine.closeProgram_bind,
    Machine.closeProgram_sample]
  have hinit :
      (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).init =
        (fun sA : (A κ C).State =>
          ((sA, ({ secParam := κ } : NIZKState n)) :
            (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State)) <$>
          (A κ C).init := by
    dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fnizk]
    rw [pure_bind, map_eq_pure_bind]
  rw [hinit]
  erw [bind_map_left, bind_map_left]
  exact bind_congr fun sA => congrArg Machine.closeProgram
    (execMachine_fnizk_runFrom_permute R stmtBound witBound proofBound A κ C σ hC
      (Z κ z) sA { secParam := κ })

/-- Concrete zero-error party-permutation indistinguishability for `fnizk` over arbitrary
resource predicates `Within` in `Game.IndistinguishableWithin`. -/
theorem fnizk_nizkPermuteEnv_indistinguishableWithin {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR Resource : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i) (z : List Bool)
    (Within : ℕ → Resource → Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ =>
        (exec (fnizk n R stmtBound witBound proofBound).toProtocol A C (nizkPermuteEnv σ Z)
          κ z).eval)
      (fun Z κ =>
        (exec (fnizk n R stmtBound witBound proofBound).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  dsimp only
  rw [exec_fnizk_nizkPermuteEnv_eq R stmtBound witBound proofBound A C σ hC Z κ z,
    Game.advantage_self]

/-! ### Unconditional concrete extractability / soundness in `Game.SuccWithin` -/

/-- Two-phase adaptive UC NIZK soundness adversary: first chooses a challenge `(stmt, proof)`
after interacting with the functionality, then interacts with the backdoor after honest verifier
`i₀` registers verify handle `h`. -/
structure NIZKSoundnessAdv (n : ℕ) (AdvQ AdvR : Type) : Type where
  /-- Phase 1: choose `(stmt, proof)` after arbitrary UC queries. -/
  submit : ℕ → List Bool →
    ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR) (List Bool × List Bool)
  /-- Phase 2: settle or manipulate the protocol state once verify handle `h` is registered. -/
  settle : ℕ → List Bool → ℕ →
    ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR) Unit

/-- UC soundness experiment around honest verifier `i₀`: the adversary chooses `(stmt, pf)`, `i₀`
submits `.verify stmt pf`, the adversary settles `h`, `i₀` polls `.pollVerify h`, and the
experiment outputs `true` iff `i₀` accepts `(stmt, pf)` despite `stmt` having no witness of length
at most `witBound κ`. -/
noncomputable def nizkSoundnessProgram {n : ℕ} {AdvQ AdvR : Type}
    (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (i₀ : Fin (n + 1)) (κ : ℕ) (z : List Bool) (adv : NIZKSoundnessAdv n AdvQ AdvR) :
    ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR) Bool := do
  let (stmt, pf) ← adv.submit κ z
  let out ← queryParty i₀ (.verify stmt pf)
  match out with
  | some (.verifyHandle h) =>
    adv.settle κ z h
    let ver ← queryParty i₀ (.pollVerify h)
    match ver with
    | some (.verified true) =>
      letI := Classical.propDecidable
      return decide (¬ ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true)
    | _ => return false
  | _ => return false

/-- Evaluated UC soundness game for an arbitrary NIZK ideal functionality `F`. -/
noncomputable def nizkSoundnessGame {n : ℕ} {BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality (n + 1) NIZKInput NIZKOutput BackQ BackR)
    (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput BackQ BackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (i₀ : Fin (n + 1)) (z : List Bool)
    (adv : NIZKSoundnessAdv n AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine F.toProtocol A κ C).run (nizkSoundnessProgram R witBound i₀ κ z adv)).eval

private def SoundTraceInv {n : ℕ} (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (κ : ℕ) (i₀ : Fin (n + 1)) (h : ℕ) (stmt : List Bool) (s : NIZKState n) : Prop :=
  s.Inv R witBound ∧ s.secParam = κ ∧
    ∃ e, s.verifyEntries[h]? = some e ∧ e.owner = i₀ ∧
      match e.phase with
      | .pending stmt' _ => stmt' = stmt
      | .settled false => True
      | .settled true => ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true

private theorem fnizkOnInput_secParam {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (j : Fin (n + 1)) (x : NIZKInput)
    (s : NIZKState n) :
    (fnizkOnInput R stmtBound witBound proofBound j x s).2.secParam = s.secParam := by
  cases x with
  | prove _ _ => dsimp only [fnizkOnInput]; split_ifs <;> rfl
  | pollProof h =>
    dsimp only [fnizkOnInput]
    cases s.proveEntries[h]? with
    | none => rfl
    | some e => dsimp only; split_ifs with hown <;> [cases e.phase <;> rfl; rfl]
  | verify _ _ => dsimp only [fnizkOnInput]; split_ifs <;> rfl
  | pollVerify h =>
    dsimp only [fnizkOnInput]
    cases s.verifyEntries[h]? with
    | none => rfl
    | some e => dsimp only; split_ifs with hown <;> [cases e.phase <;> rfl; rfl]

private theorem fnizkOnBackdoor_secParam {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (q : NIZKBackQ) (s : NIZKState n) :
    (fnizkOnBackdoor R witBound proofBound q s).2.secParam = s.secParam := by
  cases q with
  | poll => rfl
  | deliverProof h _ =>
    dsimp only [fnizkOnBackdoor]
    cases s.proveEntries[h]? with
    | none => rfl
    | some e =>
      dsimp only
      cases e.phase with
      | delivered _ => rfl
      | pending _ => dsimp only; split_ifs <;> rfl
  | deliverVerify h _ =>
    dsimp only [fnizkOnBackdoor]
    cases s.verifyEntries[h]? with
    | none => rfl
    | some e =>
      dsimp only
      cases e.phase <;> rfl

private theorem soundTraceInv_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (κ : ℕ) (i₀ : Fin (n + 1)) (h : ℕ)
    (stmt : List Bool) (s : NIZKState n) (hs : SoundTraceInv R witBound κ i₀ h stmt s)
    (j : Fin (n + 1)) (x : NIZKInput) :
    SoundTraceInv R witBound κ i₀ h stmt
      (fnizkOnInput R stmtBound witBound proofBound j x s).2 := by
  rcases hs with ⟨hInv, hsec, e, he, hown, hph⟩
  refine ⟨hInv.onInput j x,
    (fnizkOnInput_secParam R stmtBound witBound proofBound j x s).trans hsec, e, ?_, hown, hph⟩
  cases x with
  | prove _ _ => dsimp only [fnizkOnInput]; split_ifs <;> exact he
  | pollProof h' =>
    dsimp only [fnizkOnInput]
    cases s.proveEntries[h']? with
    | none => exact he
    | some ep => dsimp only; split_ifs <;> [cases ep.phase <;> exact he; exact he]
  | verify _ _ =>
    dsimp only [fnizkOnInput]
    split_ifs
    · dsimp only
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he]
    · exact he
  | pollVerify h' =>
    dsimp only [fnizkOnInput]
    cases s.verifyEntries[h']? with
    | none => exact he
    | some ev => dsimp only; split_ifs <;> [cases ev.phase <;> exact he; exact he]

private theorem soundTraceInv_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (κ : ℕ) (i₀ : Fin (n + 1)) (h : ℕ) (stmt : List Bool)
    (s : NIZKState n) (hs : SoundTraceInv R witBound κ i₀ h stmt s) (q : NIZKBackQ) :
    SoundTraceInv R witBound κ i₀ h stmt (fnizkOnBackdoor R witBound proofBound q s).2 := by
  rcases hs with ⟨hInv, hsec, e, he, hown, hph⟩
  refine ⟨hInv.onBackdoor q, (fnizkOnBackdoor_secParam R witBound proofBound q s).trans hsec, ?_⟩
  cases q with
  | poll => exact ⟨e, he, hown, hph⟩
  | deliverProof h' pf =>
    dsimp only [fnizkOnBackdoor]
    cases s.proveEntries[h']? with
    | none => exact ⟨e, he, hown, hph⟩
    | some ep =>
      dsimp only
      cases ep.phase with
      | delivered _ => exact ⟨e, he, hown, hph⟩
      | pending _ => dsimp only; split_ifs <;> exact ⟨e, he, hown, hph⟩
  | deliverVerify h' wit? =>
    dsimp only [fnizkOnBackdoor]
    by_cases hEq : h' = h
    · subst hEq
      rw [he]
      dsimp only
      cases hph' : e.phase with
      | settled ok => exact ⟨e, he, hown, hph⟩
      | pending stmt' pf' =>
        dsimp only
        rw [hph'] at hph
        refine ⟨{ e with phase := .settled (s.verdict R witBound stmt' pf' wit?).1 }, ?_, hown, ?_⟩
        · simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1]
        · cases hv : (s.verdict R witBound stmt' pf' wit?).1
          · trivial
          · rw [← hph, ← hsec]
            exact hInv.extractable_of_verdict_true hv
    · cases hs' : s.verifyEntries[h']? with
      | none => exact ⟨e, he, hown, hph⟩
      | some e' =>
        dsimp only
        cases e'.phase with
        | settled _ => exact ⟨e, he, hown, hph⟩
        | pending _ _ =>
          dsimp only
          refine ⟨e, ?_, hown, hph⟩
          rw [List.getElem?_set_ne hEq, he]

private theorem mem_support_execMachine_fnizk_preserves {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (Q : NIZKState n → Prop)
    (hIn : ∀ j x s, Q s → Q (fnizkOnInput R stmtBound witBound proofBound j x s).2)
    (hBack : ∀ q s, Q s → Q (fnizkOnBackdoor R witBound proofBound q s).2)
    (prog : ProbOracleComp (execSpec (n + 1) NIZKInput NIZKOutput AdvQ AdvR) α)
    {st₀ : (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State}
    (hs : Q st₀.2)
    {x : α × (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State}
    (hx : x ∈ (Machine.closeEval
      ((execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).runFrom prog
        st₀)).support) :
    Q x.2.2 := by
  let F := fnizk n R stmtBound witBound proofBound
  let P := F.toProtocol κ C
  let M := execMachine F.toProtocol A κ C
  let Rel : M.State → M.State → Prop := fun st₁ st₂ => Q st₁.2 → Q st₂.2
  refine Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True) Rel
    (fun _ h => h) (fun h12 h23 h => h23 (h12 h)) prog
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    st₀ hx (fun q st₁ y _ hy => ?_) hs
  rcases q with ⟨i, inp⟩ | bq
  · by_cases hi : i ∈ C
    · erw [execMachine_handle_inl_of_mem F.toProtocol A κ C hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      subst hy; exact fun h => h
    · erw [execMachine_handle_inl_of_notMem F.toProtocol A κ C hi] at hy
      rw [Machine.mem_support_closeEval_map] at hy
      rcases hy with ⟨r, hr, rfl⟩
      dsimp only [F, IdealFunctionality.toProtocol, fnizk, StateT.run,
        ProbOracleComp.sample_pure] at hr
      rw [Machine.closeEval_pure] at hr
      erw [PMF.mem_support_pure_iff] at hr
      cases hr
      exact fun h => hIn i inp st₁.2 h
  · erw [execMachine_handle_inr, Machine.mem_support_closeEval_map] at hy
    rcases hy with ⟨⟨⟨r, sA''⟩, sP''⟩, hr, rfl⟩
    let RelP : NIZKState n → NIZKState n → Prop := fun a b => Q a → Q b
    exact corruptRouter_invariant_of_mem_support_runFrom C P RelP (fun _ h => h)
      (fun h12 h23 h => h23 (h12 h))
      (fun q₀ s₀ r₀ hr₀ => by
        rcases q₀ with ⟨j, x₀⟩ | q₀
        · dsimp only [P, F, IdealFunctionality.toProtocol, fnizk, StateT.run,
            ProbOracleComp.sample_pure] at hr₀
          rw [Machine.closeEval_pure] at hr₀
          erw [PMF.mem_support_pure_iff] at hr₀
          cases hr₀; exact fun h => hIn j x₀ s₀ h
        · dsimp only [P, F, IdealFunctionality.toProtocol, fnizk, StateT.run,
            ProbOracleComp.sample_pure] at hr₀
          rw [Machine.closeEval_pure] at hr₀
          erw [PMF.mem_support_pure_iff] at hr₀
          cases hr₀; exact fun h => hBack q₀ s₀ h)
      (liftNet (((A κ C).handle bq).run st₁.1)) st₁.2 hr

private theorem fnizk_soundTraceInv_poll_false {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ C)
    (h : ℕ) (stmt : List Bool)
    (st₃ : (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State)
    (hSound₃ : SoundTraceInv R witBound κ i₀ h stmt st₃.2)
    {b' : Bool}
    {stFin : (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State}
    (hpoll : (b', stFin) ∈ (Machine.closeEval
      ((execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).runFrom
        (do
          let ver ← queryParty i₀ (.pollVerify h)
          match ver with
          | some (.verified true) =>
            letI := Classical.propDecidable
            pure (decide (¬ ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true))
          | _ => pure false)
        st₃)).support) :
    b' = false := by
  let F := fnizk n R stmtBound witBound proofBound
  dsimp only [queryParty] at hpoll
  erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hpoll
  rcases hpoll with ⟨⟨ver, st₄⟩, hpollEq, hfin⟩
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem F.toProtocol A κ C hi₀] at hpollEq
  dsimp only [F, IdealFunctionality.toProtocol, fnizk, StateT.run] at hpollEq
  simp only [ProbOracleComp.sample_pure] at hpollEq
  erw [map_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hpollEq
  rcases hSound₃ with ⟨_, _, e, he, hown, hph⟩
  simp only [fnizkOnInput, he, hown, beq_self_eq_true, ↓reduceIte] at hpollEq
  cases hpe : e.phase with
  | pending _ _ =>
    simp only [hpe] at hpollEq
    erw [hpollEq] at hfin
    dsimp only at hfin
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
    exact (Prod.mk.inj hfin).1
  | settled ok =>
    simp only [hpe] at hpollEq hph
    erw [hpollEq] at hfin
    dsimp only at hfin
    cases ok
    · simp only at hfin
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
      exact (Prod.mk.inj hfin).1
    · simp only at hfin
      erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hfin
      rcases hph with ⟨w, hw, hR⟩
      have hdec : ¬ ¬ ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true :=
        not_not.mpr ⟨w, hw, hR⟩
      exact (Prod.mk.inj hfin).1.trans (@decide_eq_false _ (Classical.propDecidable _) hdec)

private theorem execMachine_fnizk_init_inv {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (κ : ℕ)
    {st₀ : (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State}
    (hst₀ : st₀ ∈ ((execMachine (fnizk n R stmtBound witBound proofBound).toProtocol
      A κ C).init).eval.support) :
    st₀.2.Inv R witBound ∧ st₀.2.secParam = κ := by
  rcases st₀ with ⟨sA₀, sP₀⟩
  dsimp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fnizk] at hst₀
  erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hst₀
  rcases hst₀ with ⟨s₁, hs₁, hrest⟩
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs₁
  subst hs₁
  erw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hrest
  rcases hrest with ⟨s₂, _, heq⟩
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at heq
  cases heq
  exact ⟨NIZKState.inv_init R witBound κ, rfl⟩

/-- Every supported output of `nizkSoundnessProgram` against `fnizk` and an honest verifier
`i₀ ∉ C` is `false`. -/
theorem fnizk_soundnessProgram_support_false {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ C) (z : List Bool)
    (adv : NIZKSoundnessAdv n AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (nizkSoundnessGame (fnizk n R stmtBound witBound proofBound) R witBound A C i₀ z
      adv κ).support) :
    b = false := by
  let F := fnizk n R stmtBound witBound proofBound
  let M := execMachine F.toProtocol A κ C
  have hrun :
      b ∈ (Machine.closeEval (M.link (nizkSoundnessProgram R witBound i₀ κ z adv))).support :=
    hb
  erw [Machine.link, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hrun
  rcases hrun with ⟨st₀, hst₀, hmap⟩
  rw [Machine.closeEval_map, PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨⟨b', stFin⟩, hprog, rfl⟩
  erw [Machine.closeEval_sample] at hst₀
  have hInv₀ := execMachine_fnizk_init_inv R stmtBound witBound proofBound A C κ hst₀
  simp only [nizkSoundnessProgram, Machine.runFrom_bind, Machine.closeEval_bind,
    PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨⟨stmt, pf⟩, st₁⟩, hsub, hrest⟩
  have hInv₁ := mem_support_execMachine_fnizk_preserves R stmtBound witBound proofBound A κ C
    (fun s => s.Inv R witBound ∧ s.secParam = κ)
    (fun j x s ⟨hI, hs⟩ => ⟨hI.onInput j x, (fnizkOnInput_secParam _ _ _ _ j x s).trans hs⟩)
    (fun q s ⟨hI, hs⟩ => ⟨hI.onBackdoor q, (fnizkOnBackdoor_secParam _ _ _ q s).trans hs⟩)
    (adv.submit κ z) hInv₀ hsub
  dsimp only at hInv₁
  dsimp only [queryParty] at hrest
  rcases hrest with ⟨⟨out, st₂⟩, hver, hafter⟩
  erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem F.toProtocol A κ C hi₀] at hver
  dsimp only [F, IdealFunctionality.toProtocol, fnizk, StateT.run] at hver
  simp only [ProbOracleComp.sample_pure] at hver
  erw [map_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hver
  cases hver
  dsimp only [fnizkOnInput] at hafter
  split_ifs at hafter with hlen
  · dsimp only at hafter
    have hInv₂ :
        ({ st₁.2 with
          verifyEntries :=
            st₁.2.verifyEntries ++ [{ owner := i₀, phase := .pending stmt pf }] } :
            NIZKState n).Inv R witBound := by
      have hi := hInv₁.1.onInput (stmtBound := stmtBound) (proofBound := proofBound)
        i₀ (.verify stmt pf)
      dsimp only [fnizkOnInput] at hi
      simp only [hlen, ↓reduceIte] at hi
      exact hi
    have hSound₂ : SoundTraceInv R witBound κ i₀ st₁.2.verifyEntries.length stmt
        { st₁.2 with
          verifyEntries :=
            st₁.2.verifyEntries ++ [{ owner := i₀, phase := .pending stmt pf }] } := by
      refine ⟨hInv₂, hInv₁.2, { owner := i₀, phase := .pending stmt pf }, ?_, rfl, rfl⟩
      rw [List.getElem?_concat_length]
    erw [Machine.runFrom_bind, Machine.closeEval_bind, PMF.mem_support_bind_iff] at hafter
    rcases hafter with ⟨⟨⟨_, _⟩, st₃⟩, hsettle, hpoll⟩
    have hSound₃ := mem_support_execMachine_fnizk_preserves R stmtBound witBound proofBound A κ C
      (SoundTraceInv R witBound κ i₀ st₁.2.verifyEntries.length stmt)
      (fun j x s hs => soundTraceInv_onInput R stmtBound witBound proofBound κ i₀ _ stmt s hs j x)
      (fun q s hs => soundTraceInv_onBackdoor R witBound proofBound κ i₀ _ stmt s hs q)
      (adv.settle κ z st₁.2.verifyEntries.length) hSound₂ hsettle
    exact fnizk_soundTraceInv_poll_false R stmtBound witBound proofBound A κ C hi₀
      st₁.2.verifyEntries.length stmt st₃ hSound₃ hpoll
  · erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hafter
    exact (Prod.mk.inj hafter).1

/-- Unconditional zero soundness error for `fnizk` in `Game.SuccWithin` over arbitrary
adversaries `A`, environments `(submit, settle)`, corruption sets `C` avoiding honest verifier
`i₀`, and arbitrary resource predicates `Within`. -/
theorem fnizk_soundness_succWithin {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR Resource : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ C) (z : List Bool)
    (Within : ℕ → Resource → NIZKSoundnessAdv n AdvQ AdvR → Prop) :
    Game.SuccWithin
      (nizkSoundnessGame (fnizk n R stmtBound witBound proofBound) R witBound A C i₀ z)
      Within (fun _ _ => 0) := by
  intro κ _ adv _
  have hzero :
      (nizkSoundnessGame (fnizk n R stmtBound witBound proofBound) R witBound A C i₀ z adv κ)
        true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true (fnizk_soundnessProgram_support_false R stmtBound witBound proofBound A C
        hi₀ z adv κ hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

/-! ### Explicit separation: accept-all verifier soundness break -/

/-- Baseline NIZK backdoor transition that unconditionally settles any pending verification handle
to `true` on `deliverVerify`, ignoring witness validity. -/
def naiveAcceptOnBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (q : NIZKBackQ) (s : NIZKState n) :
    NIZKBackR × NIZKState n :=
  match q with
  | .deliverVerify h _ =>
    match s.verifyEntries[h]? with
    | some e =>
      match e.phase with
      | .pending _ _ =>
        (.ack, { s with verifyEntries := s.verifyEntries.set h { e with phase := .settled true } })
      | .settled _ => (.ack, s)
    | none => (.ack, s)
  | q => fnizkOnBackdoor R witBound proofBound q s

/-- Unsound NIZK baseline functionality identical to `fnizk` except `deliverVerify` settles
unconditionally with `true`. -/
def naiveAcceptNIZK (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR where
  State := NIZKState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fnizkOnInput R stmtBound witBound proofBound i x s)
  onBackdoor q s := pure (naiveAcceptOnBackdoor R witBound proofBound q s)

/-- Single-query soundness break adversary against `naiveAcceptNIZK`: submits the empty
statement-proof pair `([], [])` (`0` queries) and calls `deliverVerify h none` once (`1` query). -/
def nizkSoundnessCheatAdv (n : ℕ) :
    NIZKSoundnessAdv n (RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
      (RoutedNetR NIZKOutput NIZKBackR) where
  submit _ _ := pure ([], [])
  settle _ _ h := do
    let _ ← queryAdv (.inr (.deliverVerify h none))
    pure ()

/-- `nizkSoundnessCheatAdv` makes `0` queries in `submit` and `1` query in `settle`. -/
theorem nizkSoundnessCheatAdv_queryBounded (n : ℕ) (κ : ℕ) (z : List Bool) (h : ℕ) :
    ((nizkSoundnessCheatAdv n).submit κ z).IsQueryBounded 0 ∧
      ((nizkSoundnessCheatAdv n).settle κ z h).IsQueryBounded 1 :=
  ⟨OracleComp.IsCostBounded.pure _ 0,
    (OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure () 0⟩

private theorem naiveAcceptNIZK_cheat_poll_true {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (C : Finset (Fin (n + 1))) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ C) (κ : ℕ)
    (hunsat : ∀ w, w.length ≤ witBound κ → R κ [] w = false) (h : ℕ)
    (s₃ : (corruptRouter C
      ((naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol κ C)).State)
    (hs₃ : (s₃.verifyEntries[h]?).map NIZKVerifyEntry.owner = some i₀ ∧
      (s₃.verifyEntries[h]?).map NIZKVerifyEntry.phase = some (.settled true)) :
    Machine.closeProgram (Prod.fst <$>
      (corruptRouter C
        ((naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol κ C)).runFrom
          (do
            let ver ← queryParty i₀ (.pollVerify h)
            match ver with
            | some (.verified true) =>
              letI := Classical.propDecidable
              pure (decide (¬ ∃ w, w.length ≤ witBound κ ∧ R κ [] w = true))
            | _ => pure false) s₃) =
      pure true := by
  dsimp only [queryParty]
  rw [Machine.runFrom_bind, map_bind, Machine.closeProgram_bind]
  erw [Machine.runFrom_query]
  rw [corruptRouter_handle_inl_of_notMem C _ hi₀]
  simp only [IdealFunctionality.toProtocol, naiveAcceptNIZK, StateT.run,
    ProbOracleComp.sample_pure]
  erw [Machine.closeProgram_pure, pure_bind]
  rcases hs₃ with ⟨hown, hph⟩
  cases hget : s₃.verifyEntries[h]? with
  | none => simp [hget] at hown
  | some e =>
    simp only [hget, Option.map_some, Option.some.injEq] at hown hph
    have hnot : ¬ ∃ w, w.length ≤ witBound κ ∧ R κ [] w = true := by
      rintro ⟨w, hw, hR⟩
      rw [hunsat w hw] at hR
      cases hR
    let := Classical.propDecidable
    dsimp only [fnizkOnInput]
    rw [hget]
    simp only [hown, beq_self_eq_true, ↓reduceIte, hph, hnot, not_false_eq_true, decide_true]
    erw [Machine.runFrom_pure, map_pure, Machine.closeProgram_pure]

private theorem naiveAcceptNIZK_cheat_settle_true {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (C : Finset (Fin (n + 1))) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ C) (z : List Bool) (κ : ℕ)
    (hunsat : ∀ w, w.length ≤ witBound κ → R κ [] w = false) (h : ℕ)
    (s₂ : (corruptRouter C
      ((naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol κ C)).State)
    (hs₂ : s₂.verifyEntries[h]? = some { owner := i₀, phase := .pending [] [] }) :
    Machine.closeProgram (Prod.fst <$>
      (corruptRouter C
        ((naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol κ C)).runFrom
          (do
            (nizkSoundnessCheatAdv n).settle κ z h
            let ver ← queryParty i₀ (.pollVerify h)
            match ver with
            | some (.verified true) =>
              letI := Classical.propDecidable
              pure (decide (¬ ∃ w, w.length ≤ witBound κ ∧ R κ [] w = true))
            | _ => pure false) s₂) =
      pure true := by
  dsimp only [nizkSoundnessCheatAdv, queryAdv]
  erw [Machine.runFrom_bind, Machine.runFrom_bind, Machine.runFrom_query]
  rw [corruptRouter_handle_inr_inr]
  simp only [IdealFunctionality.toProtocol, naiveAcceptNIZK, StateT.run,
    ProbOracleComp.sample_pure, Machine.runFrom_pure]
  refine naiveAcceptNIZK_cheat_poll_true R stmtBound witBound proofBound C hi₀ κ hunsat h _ ?_
  dsimp only [naiveAcceptOnBackdoor]
  rw [hs₂]
  have hlen : h < s₂.verifyEntries.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hs₂
    cases hs₂
  simp [List.getElem?_set_self hlen]

/-- On any unsatisfiable empty statement (`∀ w, w.length ≤ witBound κ → R κ [] w = false`),
`nizkSoundnessCheatAdv` wins `nizkSoundnessGame` against `naiveAcceptNIZK` with exact probability
`1`. -/
theorem succProbability_naiveAcceptNIZK_eq_one {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    (C : Finset (Fin (n + 1))) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ C) (z : List Bool) (κ : ℕ)
    (hunsat : ∀ w, w.length ≤ witBound κ → R κ [] w = false) :
    Game.succProbability
      (nizkSoundnessGame (naiveAcceptNIZK n R stmtBound witBound proofBound) R witBound
        (dummyAdversary (n + 1) (RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
          (RoutedNetR NIZKOutput NIZKBackR))
        C i₀ z (nizkSoundnessCheatAdv n) κ) = 1 := by
  have hprog :
      (execMachine (naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol
          (dummyAdversary (n + 1) _ _) κ C).run
          (nizkSoundnessProgram R witBound i₀ κ z (nizkSoundnessCheatAdv n)) =
        pure true := by
    rw [show (execMachine (naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol
          (dummyAdversary (n + 1) _ _) κ C).run
          (nizkSoundnessProgram R witBound i₀ κ z (nizkSoundnessCheatAdv n)) =
        (corruptRouter C
          ((naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol κ C)).run
          (nizkSoundnessProgram R witBound i₀ κ z (nizkSoundnessCheatAdv n)) from
      exec_dummyAdversary (naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol C
        (fun _ _ => nizkSoundnessProgram R witBound i₀ κ z (nizkSoundnessCheatAdv n)) κ []]
    have hrun (s : (corruptRouter C
        ((naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol κ C)).State) :
        Machine.closeProgram (Prod.fst <$>
          (corruptRouter C
            ((naiveAcceptNIZK n R stmtBound witBound proofBound).toProtocol κ C)).runFrom
              (nizkSoundnessProgram R witBound i₀ κ z (nizkSoundnessCheatAdv n)) s) =
          pure true := by
      dsimp only [nizkSoundnessProgram, nizkSoundnessCheatAdv, queryParty]
      erw [Machine.runFrom_bind, Machine.runFrom_pure, pure_bind, Machine.runFrom_bind,
        Machine.runFrom_query]
      rw [corruptRouter_handle_inl_of_notMem C _ hi₀]
      simp only [IdealFunctionality.toProtocol, naiveAcceptNIZK, StateT.run,
        ProbOracleComp.sample_pure]
      refine naiveAcceptNIZK_cheat_settle_true R stmtBound witBound proofBound C hi₀ z κ hunsat
        s.verifyEntries.length _ ?_
      simp [fnizkOnInput]
    rw [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample]
    simp_rw [hrun]
    dsimp only [corruptRouter, IdealFunctionality.toProtocol, naiveAcceptNIZK]
    rw [pure_bind]
  change Game.succProbability (ProbComp.eval _) = 1
  rw [hprog, ProbComp.eval_pure]
  simp [Game.succProbability]

/-- No bound strictly below `1` can hold in `Game.SuccWithin` for `naiveAcceptNIZK` over any
resource predicate `Within` admitting `nizkSoundnessCheatAdv`. -/
theorem not_naiveAcceptNIZK_soundness_succWithin {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {Resource : Type*} (C : Finset (Fin (n + 1))) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ C)
    (z : List Bool)
    (Within : ℕ → Resource →
      NIZKSoundnessAdv n (RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
        (RoutedNetR NIZKOutput NIZKBackR) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (κ : ℕ) (r : Resource)
    (hunsat : ∀ w, w.length ≤ witBound κ → R κ [] w = false)
    (hW : Within κ r (nizkSoundnessCheatAdv n)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin
      (nizkSoundnessGame (naiveAcceptNIZK n R stmtBound witBound proofBound) R witBound
        (dummyAdversary (n + 1) (RoutedNetQ (n + 1) NIZKInput NIZKBackQ)
          (RoutedNetR NIZKOutput NIZKBackR))
        C i₀ z)
      Within ε := by
  intro hs
  have hle := hs κ r (nizkSoundnessCheatAdv n) hW
  rw [succProbability_naiveAcceptNIZK_eq_one R stmtBound witBound proofBound C hi₀ z κ hunsat]
    at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.UC
