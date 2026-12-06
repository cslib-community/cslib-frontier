/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK

/-!
# Concrete Security for the UC Prover-Anonymous NIZK (`fnizk`)

This module gives **original library characterizations** (no cited theorem) over
`Game.IndistinguishableWithin` and `Game.SuccWithin` for the ideal concurrent prover-anonymous
NIZK functionality `fnizk` (`CslibFrontier/Crypto/Protocols/UC/Functionality/NIZK.lean`),
instantiated in the **statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; `Protocol.PolyBounded`,
`Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle and private-coin calls only,
with unbounded local computation and no running-time guarantees, `#6043`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.NIZKSoundnessAdv`,
  `Cslib.Crypto.Protocols.UC.nizkSoundnessProgram`,
  `Cslib.Crypto.Protocols.UC.nizkSoundnessGame`: two-stage adaptive UC ideal-soundness
  experiment querying verifier party `i₀`.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fnizk_permuteEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fnizk_permuteEnv_indistinguishableWithin`: permuting party identities
  via `UC.permuteEnv` while fixing `C` yields exact equality of executions and zero distinguishing
  advantage in `Game.IndistinguishableWithin` over arbitrary `{Resource : Type*}` and `Within`.
* `Cslib.Crypto.Protocols.UC.fnizk_soundnessProgram_support_false`,
  `Cslib.Crypto.Protocols.UC.fnizk_soundness_succWithin`: unconditional zero-error
  (`Game.SuccWithin ... Within (fun _ _ => 0)`) UC ideal soundness (witness existence under
  `NIZKState.Inv` via `NIZKState.Inv.extractable_of_verdict_true`, without an executable
  extractor) against arbitrary adversaries `A`, corruption sets `C`, verifier parties `i₀`, and
  `{Resource : Type*}`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
* J. Groth, R. Ostrovsky, and A. Sahai, *Perfect Non-interactive Zero Knowledge for NP*
  (EUROCRYPT 2006 / J. ACM 59(3), 2012): multi-instance ideal $\mathcal{F}_{\mathrm{NIZK}}$
  background; the concrete UC port characterizations in this file are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Party-permutation indistinguishability for `fnizk` -/

/-- Executing `fnizk` against any adversary `A`, corruption set `C`, and environment `Z` gives
the exact same distribution after permuting party identities with any `σ` fixing `C`. -/
theorem exec_fnizk_permuteEnv_eq {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    exec (fnizk n R stmtBound witBound proofBound).toProtocol A C (permuteEnv σ Z) κ z =
      exec (fnizk n R stmtBound witBound proofBound).toProtocol A C Z κ z := by
  refine exec_ideal_permuteEnv_eq (fnizk n R stmtBound witBound proofBound) A C σ hC
    (NIZKState.mapClients σ) (fun κ' => by simp [fnizk, NIZKState.mapClients])
    (fun i x s => ?_) (fun q s => ?_) Z κ z
  · dsimp only [fnizk, StateT.run]
    rw [fnizkOnInput_client_mapClients R stmtBound witBound proofBound σ i x s, map_pure]
  · dsimp only [fnizk, StateT.run]
    rw [fnizkOnBackdoor_mapClients R witBound proofBound σ q s, map_pure]

/-- Concrete zero-error party-permutation indistinguishability for `fnizk` over arbitrary
resource predicates `Within` in `Game.IndistinguishableWithin`. -/
theorem fnizk_permuteEnv_indistinguishableWithin {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (hC : ∀ i ∈ C, σ i = i) (z : List Bool)
    (Within : ℕ → Resource → Environment (n + 1) NIZKInput NIZKOutput AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ =>
        (exec (fnizk n R stmtBound witBound proofBound).toProtocol A C
          (permuteEnv σ Z) κ z).eval)
      (fun Z κ =>
        (exec (fnizk n R stmtBound witBound proofBound).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  dsimp only
  rw [exec_fnizk_permuteEnv_eq R stmtBound witBound proofBound A C σ hC Z κ z,
    Game.advantage_self]

/-! ### Unconditional concrete ideal soundness in `Game.SuccWithin` -/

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
@[expose] noncomputable def nizkSoundnessProgram {n : ℕ} {AdvQ AdvR : Type}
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
@[expose] noncomputable def nizkSoundnessGame {n : ℕ} {BackQ BackR AdvQ AdvR : Type}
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
  rcases x with ⟨a, st₁⟩
  refine execMachine_invariant_of_mem_support_runFrom F.toProtocol A κ C (fun a b => Q a → Q b)
    (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) (fun q₀ s₀ r₀ hr₀ => ?_) prog st₀ hx hs
  rcases q₀ with ⟨j, x₀⟩ | q₀
  · dsimp only [F, IdealFunctionality.toProtocol, fnizk, StateT.run,
      ProbOracleComp.sample_pure] at hr₀
    rw [Machine.closeEval_pure] at hr₀
    erw [PMF.mem_support_pure_iff] at hr₀
    cases hr₀
    exact fun h => hIn j x₀ s₀ h
  · dsimp only [F, IdealFunctionality.toProtocol, fnizk, StateT.run,
      ProbOracleComp.sample_pure] at hr₀
    rw [Machine.closeEval_pure] at hr₀
    erw [PMF.mem_support_pure_iff] at hr₀
    cases hr₀
    exact fun h => hBack q₀ s₀ h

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
  have hP := (mem_support_execMachine_init hst₀).2
  dsimp only [IdealFunctionality.toProtocol, fnizk] at hP
  erw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hP
  rw [hP]
  exact ⟨NIZKState.inv_init R witBound κ, rfl⟩

private theorem fnizk_soundnessProgram_verify_false {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∉ C) (z : List Bool)
    (adv : NIZKSoundnessAdv n AdvQ AdvR) (κ : ℕ) (stmt pf : List Bool)
    (st₁ : (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State)
    (hInv₁ : st₁.2.Inv R witBound ∧ st₁.2.secParam = κ) {b' : Bool}
    {stFin : (execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).State}
    (hafter : (b', stFin) ∈ (Machine.closeEval
      ((execMachine (fnizk n R stmtBound witBound proofBound).toProtocol A κ C).runFrom
        (match (fnizkOnInput R stmtBound witBound proofBound i₀ (.verify stmt pf) st₁.2).1 with
        | some (.verifyHandle h) => do
          let _ ← adv.settle κ z h
          let ver ← queryParty i₀ (.pollVerify h)
          match ver with
          | some (.verified true) =>
            letI := Classical.propDecidable
            pure (decide (¬ ∃ w, w.length ≤ witBound κ ∧ R κ stmt w = true))
          | _ => pure false
        | _ => pure false)
        (st₁.1, (fnizkOnInput R stmtBound witBound proofBound i₀
          (.verify stmt pf) st₁.2).2))).support) :
    b' = false := by
  dsimp only [fnizkOnInput] at hafter
  split_ifs at hafter with hlen
  · dsimp only at hafter
    have hi := hInv₁.1.onInput (stmtBound := stmtBound) (proofBound := proofBound)
      i₀ (.verify stmt pf)
    dsimp only [fnizkOnInput] at hi
    simp only [hlen, ↓reduceIte] at hi
    have hSound₂ : SoundTraceInv R witBound κ i₀ st₁.2.verifyEntries.length stmt
        { st₁.2 with
          verifyEntries := st₁.2.verifyEntries ++ [{ owner := i₀, phase := .pending stmt pf }] } :=
      ⟨hi, hInv₁.2, { owner := i₀, phase := .pending stmt pf },
        List.getElem?_concat_length, rfl, rfl⟩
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

/-- Every supported output of `nizkSoundnessProgram` against `fnizk` and any verifier `i₀`
is `false`. -/
theorem fnizk_soundnessProgram_support_false {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (i₀ : Fin (n + 1)) (z : List Bool)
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
  by_cases hi₀ : i₀ ∈ C
  · erw [Machine.runFrom_query, execMachine_handle_inl_of_mem F.toProtocol A κ C hi₀,
      StateT.run_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hver
    cases hver
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hafter
    exact (Prod.mk.inj hafter).1
  · erw [Machine.runFrom_query, execMachine_handle_inl_of_notMem F.toProtocol A κ C hi₀] at hver
    dsimp only [F, IdealFunctionality.toProtocol, fnizk, StateT.run] at hver
    simp only [ProbOracleComp.sample_pure] at hver
    erw [map_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hver
    cases hver
    exact fnizk_soundnessProgram_verify_false R stmtBound witBound proofBound A C hi₀ z adv κ
      stmt pf st₁ hInv₁ hafter

/-- Unconditional zero ideal soundness error for `fnizk` in `Game.SuccWithin` over arbitrary
adversaries `A`, environments `(submit, settle)`, corruption sets `C`, verifier parties `i₀`, and
arbitrary resource predicates `Within`. -/
theorem fnizk_soundness_succWithin {n : ℕ}
    (R : ℕ → List Bool → List Bool → Bool) (stmtBound witBound proofBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (i₀ : Fin (n + 1)) (z : List Bool)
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
        i₀ z adv κ hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

end Cslib.Crypto.Protocols.UC
