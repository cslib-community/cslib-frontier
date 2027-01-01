/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.Defs
import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.CouplingCore
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Universal `2 / (n + 1)` Ideal-World Bound on `corruptServerEnv` (`1 notin C0`)

Proves Link 3 of the plain-model UC impossibility proof for `fapake`: for every simulator `S0`
at any static corruption set `C0` with `1 notin C0` (including `C0 = {0}` and `C0 = empty`),
every corrupted-client simulator `S1`, every interactive schedule `sched`, and every injective
password dictionary `pwd : Fin (n + 1) -> List Bool`, the ideal success probability of
`corruptServerEnv S1 sched uid sid pwd` against `(fapake sampleKey keyDom, S0)` is at most
`2 / (n + 1)` -- unconditionally, independent of `S0`'s call budget, `sampleKey`, and `keyDom`.

All definitions and results are original library infrastructure (no external theorem claimed).

## Main results

* `Cslib.Crypto.Protocols.UC.APAKE.succProbability_ideal_corruptServerEnv_le`: universal
  `2 / (n + 1)` ideal upper bound on `corruptServerEnv` for any `S0` and `1 notin C0`.
-/

namespace Cslib.Crypto.Protocols.UC.APAKE

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open scoped ENNReal NNReal

private def clientState (Key : Type) (C₀ : Finset (Fin 2)) (uid : APAKEUserId)
    (sid : PAKESessionId) (κ : ℕ) (pw : List Bool) (st : PAKEStatus)
    (out : Option (APAKEOutput Key)) : APAKEState Key :=
  { secParam := κ
    serverCorrupt := decide ((0 : Fin 2) ∈ C₀)
    clientCorrupt := false
    files := []
    pendingRegs := []
    sessions := [({ party := 1, sid := sid },
      { uid := uid, password := some pw, status := st, outcome := out })] }

private def clientSpyInit (Key : Type) (C₀ : Finset (Fin 2)) (uid : APAKEUserId)
    (sid : PAKESessionId) (κ : ℕ) : FapakeSpyState Key :=
  { apake := clientState Key C₀ uid sid κ [] .fresh none, firstGuess := none }

private def compCSpy {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (C₀ : Finset (Fin 2)) (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) :=
  (S₀ κ C₀).comp (fapakeSpyMachine 1 sid (clientSpyInit Key C₀ uid sid κ))

private def ClientSpyRel {Key : Type} (C₀ : Finset (Fin 2)) (uid : APAKEUserId)
    (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (sF : APAKEState Key) (sCSpy : FapakeSpyState Key) : Prop :=
  ∃ st out, st ≠ .compromised ∧
    (st = .fresh → sCSpy.firstGuess = none) ∧
    sF = clientState Key C₀ uid sid κ pw st out ∧
    sCSpy.apake = clientState Key C₀ uid sid κ [] st out

private theorem setRecord_clientState_eq {Key : Type} (C₀ : Finset (Fin 2)) (uid : APAKEUserId)
    (sid : PAKESessionId) (κ : ℕ) (pw : List Bool) (st st' : PAKEStatus)
    (out out' : Option (APAKEOutput Key)) :
    (clientState Key C₀ uid sid κ pw st out).setRecord 1 sid
        { uid := uid, password := some pw, status := st', outcome := out' } =
      clientState Key C₀ uid sid κ pw st' out' := by
  simp [clientState, APAKEState.setRecord, ForMathlib.List.upsertAssoc]

private theorem apply_false_le_iff_true_le (p q : PMF Bool) :
    p false ≤ q false ↔ q true ≤ p true := by
  rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    PMF.toReal_false_eq_one_sub, PMF.toReal_false_eq_one_sub]
  constructor <;> intro h <;> linarith

private theorem apply_false_eq_zero_iff_true_eq_one (p : PMF Bool) :
    p false = 0 ↔ p true = 1 := by
  have h := PMF.apply_true_add_apply_false p
  constructor
  · intro hf; simpa [hf] using h
  · intro ht
    have htr := PMF.toReal_false_eq_one_sub p
    rw [ht, ENNReal.toReal_one, sub_self] at htr
    exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right (PMF.apply_ne_top _ _)

private theorem clientSpyStepSpec (Key : Type) {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool) :
    SpyStepSpec (Key := Key) C₀ 1 sid pw (ClientSpyRel C₀ uid sid κ pw) (fun _ => False) where
  isCorrupt := by
    rintro _ _ ⟨_, _, _, _, rfl, _⟩ i hi
    fin_cases i
    · simpa [APAKEState.isCorrupt, clientState] using hi
    · exact absurd hi hC₀
  pendingNil := by
    rintro _ _ ⟨_, _, _, _, rfl, hcs⟩
    exact ⟨rfl, congrArg APAKEState.pendingRegs hcs⟩
  filesCompat := by
    rintro _ _ ⟨_, _, _, _, rfl, hcs⟩
    exact ⟨by rw [hcs]; rfl, fun _ => by rw [hcs]; rfl, fun _ => Or.inr rfl,
      fun _ _ hf => by simp [clientState, APAKEState.getFile] at hf, fun _ => Or.inl rfl⟩
  sessionsEq := by
    rintro _ _ ⟨st, out, hnc, hsg, rfl, hcs⟩
    exact ⟨_, _, rfl, congrArg APAKEState.sessions hcs, rfl, rfl, rfl, hnc,
      by simp [APAKEState.sessionPassword], hsg,
      fun _ => Or.inr ⟨.interrupted, out, PAKEStatus.noConfusion,
        fun h => absurd h PAKEStatus.noConfusion, setRecord_clientState_eq ..,
        by simp [hcs, setRecord_clientState_eq]⟩,
      Or.inr ⟨st, some .abort, hnc, hsg, setRecord_clientState_eq ..,
        by simp [hcs, setRecord_clientState_eq]⟩⟩

private def stripPartyHandler {Key NetQ0 NetR0 NetQ1 NetR1 : Type} :
    (q : (Fin 2 × APAKEInput) ⊕ PlainAPAKERoutedQ NetQ0 NetQ1) →
    ProbOracleComp (netSpec (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1))
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1) q)
  | .inl _ => pure none
  | .inr aq => ProbOracleComp.query aq

private def stripPartyToNet {Key NetQ0 NetR0 NetQ1 NetR1 α : Type}
    (prog : ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) α) :
    ProbOracleComp
      (netSpec (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) α :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun m => OracleComp.query (spec := probOracleSpec _) (.inl m)) stripPartyHandler)
    prog

private theorem clientSpy_body_le {Key NetQ0 NetR0 NetQ1 NetR1 α : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    (uid : APAKEUserId) (sid : PAKESessionId) (κ : ℕ) (pw : List Bool)
    (prog : ProbOracleComp
      (execSpec 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) α)
    (hnoP : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (Sum.elim (fun _ => False) (fun _ => True))) prog)
    (sS₀ : (S₀ κ C₀).State) (sF : APAKEState Key) (sCSpy : FapakeSpyState Key)
    (hRel : ClientSpyRel C₀ uid sid κ pw sF sCSpy) (outOf : α → Option (List Bool)) :
    (Machine.closeProgram
        ((execMachine (fapake sampleKey keyDom).toProtocol S₀ κ C₀).runFrom prog
          (fapakeESt sampleKey keyDom S₀ κ C₀ sS₀ sF)) >>=
      fun x => pure (decide (outOf x.1 = some pw))).eval true ≤
    (Machine.closeProgram
        ((compCSpy S₀ C₀ uid sid κ).runFrom (stripPartyToNet prog) (sS₀, sCSpy)) >>=
      fun x => pure (decide (outOf x.1 = some pw ∨ x.2.2.firstGuess = some pw))).eval true := by
  have hflip := Machine.closeEval_runFrom_interpret_le_intertwine (compCSpy S₀ C₀ uid sid κ)
    (execMachine (fapake sampleKey keyDom).toProtocol S₀ κ C₀) stripPartyHandler
    ProbOracleComp.query (Sum.elim (fun _ => False) (fun _ => True))
    (fun st₂ st₁ => st₂.1 = st₁.1 ∧ ClientSpyRel C₀ uid sid κ pw st₁.2 st₂.2)
    (fun st₂ => st₂.2.firstGuess = some pw) prog hnoP (sS₀, sCSpy)
    (fapakeESt sampleKey keyDom S₀ κ C₀ sS₀ sF) ⟨rfl, hRel⟩
    (fun x => pure (decide (outOf x.1 = some pw ∨ x.2.2.firstGuess = some pw)))
    (fun x => pure (decide (outOf x.1 = some pw))) false
    (fun a st₂ _ _ => by
      by_cases h1 : outOf a = some pw <;> by_cases h2 : st₂.2.firstGuess = some pw <;>
        simp [Machine.closeEval, h1, h2])
    (fun _ _ hG => by simp [Machine.closeEval, hG])
    (fun q => match q with
      | .inl _ => fun _ _ hq _ _ => hq.elim
      | .inr aq => fun st₂ _ _ hG hz => compSpy_handle_mem_support_preserves_firstGuess S₀ C₀ 1 sid
          (clientSpyInit Key C₀ uid sid κ) κ pw aq st₂ hG (Machine.runFrom_query _ aq st₂ ▸ hz))
    (fun q => match q with
      | .inl _ => fun _ _ _ _ hq _ _ _ => hq.elim
      | .inr aq => fun ⟨sA, sC⟩ ⟨_, sF'⟩ k₂ k₁ _ ⟨hsA, hR⟩ hcont htrap => by
        subst hsA
        erw [Machine.runFrom_query (compCSpy ..) aq _,
          Machine.runFrom_query (execMachine ..) (.inr aq) _]
        rw [Machine.closeEval, Machine.closeEval, Machine.closeProgram_bind,
          Machine.closeProgram_bind, apply_false_le_iff_true_le]
        exact fapakeSpy_exec_handle_le sampleKey keyDom S₀ C₀ 1 sid _ κ pw _ (fun _ => False)
          (clientSpyStepSpec Key hC₀ uid sid κ pw) (fun _ => False.elim) (fun _ _ => False.elim)
          aq sA sF' sC hR (fun x => Machine.closeProgram (k₁ x))
          (fun x => Machine.closeProgram (k₂ x)) (fun _ _ _ => False.elim)
          (fun r a c hG => (apply_false_eq_zero_iff_true_eq_one _).mp (htrap r (a, c) hG))
          (fun r a f c h => (apply_false_le_iff_true_le _ _).mp (hcont r (a, c) (a, f) ⟨rfl, h⟩)))
  rw [show OracleComp.sumHandler (fun m => OracleComp.query (spec := probOracleSpec _) (.inl m))
      ProbOracleComp.query = OracleComp.query from funext (Sum.rec (fun _ => rfl) (fun _ => rfl)),
    OracleComp.interpret_query_eq_self] at hflip
  exact (apply_false_le_iff_true_le _ _).mp
    (by simpa [Machine.closeEval, stripPartyToNet] using hflip)

private noncomputable def clientSpyFailDist {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) (C₀ : Finset (Fin 2)) (κ : ℕ) :
    PMF (Option (List Bool) × Option (List Bool)) :=
  ((S₀ κ C₀).init >>= fun sS₀ =>
    (fun x => (x.1, x.2.2.firstGuess)) <$>
      Machine.closeProgram ((compCSpy S₀ C₀ uid sid κ).runFrom
        (stripPartyToNet (corruptServerBody S₁ sched uid sid κ))
        (sS₀, clientSpyInit Key C₀ uid sid κ))).eval

private theorem eval_ideal_corruptServerFixed_le {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId)
    {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀) (κ : ℕ) (z : List Bool) (pw : List Bool) :
    (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
      (corruptServerEnvFixed S₁ sched uid sid pw) κ z).eval true ≤
      (clientSpyFailDist S₁ S₀ sched uid sid C₀ κ).map Prod.fst (some pw) +
      (clientSpyFailDist S₁ S₀ sched uid sid C₀ κ).map Prod.snd (some pw) := by
  have hnoP := queriesSatisfy_noParty_of_isCostBounded
    (isCostBounded_corruptServerBody_steps (cP := 1) (cA := 0) S₁ uid sid
      (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => Nat.mul_zero _) (sched κ)))
  let sF0 : APAKEState Key :=
    { secParam := κ, serverCorrupt := decide ((0 : Fin 2) ∈ C₀), clientCorrupt := false }
  refine (?_ : _ ≤ ((clientSpyFailDist S₁ S₀ sched uid sid C₀ κ).map
      fun p => decide (p.1 = some pw ∨ p.2 = some pw)) true).trans ?_
  · rw [exec, Machine.run, Machine.link, show (execMachine (fapake sampleKey keyDom).toProtocol
        S₀ κ C₀).init = ((S₀ κ C₀).init >>= fun sS₀ =>
      pure (fapakeESt sampleKey keyDom S₀ κ C₀ sS₀ sF0)) by
      simp [execMachine, liftAdversary, Machine.liftRight, fapake, IdealFunctionality.toProtocol,
        corruptRouter, Machine.comp, fapakeESt, sF0, hC₀]]
    uc_norm [corruptServerEnvFixed, close_execMachine_fapake_inl sampleKey keyDom S₀ κ hC₀,
      show (fapakeOnInput 1 (.clientSession sid uid pw) sF0).2 =
        clientState Key C₀ uid sid κ pw .fresh none by
        simp [sF0, fapakeOnInput, APAKEState.isCorrupt, APAKEState.getRecord, APAKEState.setRecord,
          clientState, ForMathlib.List.upsertAssoc],
      clientSpyFailDist, PMF.map_comp]
    exact PMF.bind_apply_mono_on_support _ _ fun sS₀ _ => by
      simpa only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def, _root_.id]
        using clientSpy_body_le sampleKey keyDom S₀ hC₀ uid sid κ pw _ hnoP sS₀
          (clientState Key C₀ uid sid κ pw .fresh none) (clientSpyInit Key C₀ uid sid κ)
          ⟨.fresh, none, PAKEStatus.noConfusion, fun _ => rfl, rfl, rfl⟩ _root_.id
  · simp only [PMF.map_apply, ← tsum_add]
    exact tsum_le_tsum fun p => by
      by_cases hp1 : p.1 = some pw <;> by_cases hp2 : p.2 = some pw <;> simp [hp1, hp2, eq_comm]

/-- **Universal ideal-world single-online-guess bound (`<= 2 / (n + 1)`):** for every simulator
`S0` at `C0` (`1 notin C0`, e.g. `C0 = {0}` or `C0 = empty`), every simulator `S1`, every schedule
`sched`, and every injective dictionary `pwd : Fin (n + 1) -> List Bool`, the ideal success
probability of `corruptServerEnv S1 sched uid sid pwd` against `(fapake sampleKey keyDom, S0)` is
at most `2 / (n + 1)` (independent of `S0`'s call budget, `sampleKey`, and `keyDom`). -/
public theorem succProbability_ideal_corruptServerEnv_le {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd) {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
        (corruptServerEnv S₁ sched uid sid pwd) κ z).eval ≤
      (2 : ℝ≥0) / (n + 1 : ℝ≥0) := by
  rw [← ENNReal.coe_le_coe, Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  dsimp only [exec, corruptServerEnv]
  rw [Machine.eval_run_sample_bind, PMF.bind_apply, tsum_fintype]
  simp only [ProbComp.eval_unifFin, PMF.uniformOfFintype_apply, Fintype.card_fin, ← Finset.mul_sum]
  have hsum_le : ∀ μ : PMF (Option (List Bool)), (∑ i : Fin (n + 1), μ (some (pwd i))) ≤ 1 := by
    classical
    exact fun μ =>
      (Finset.sum_image fun _ _ _ _ h => hpwd (Option.some_injective _ h)).symm.trans_le
        ((sum_le_tsum _).trans_eq (PMF.tsum_coe μ))
  refine (mul_le_mul_right ((Finset.sum_le_sum fun i _ => eval_ideal_corruptServerFixed_le
      sampleKey keyDom S₁ S₀ sched uid sid hC₀ κ z (pwd i)).trans (show _ ≤ (2 : ℝ≥0∞) by
    rw [Finset.sum_add_distrib]
    exact (add_le_add (hsum_le _) (hsum_le _)).trans_eq (by norm_num))) _).trans_eq ?_
  rw [ENNReal.coe_div (by positivity : (n + 1 : ℝ≥0) ≠ 0), mul_comm, div_eq_mul_inv]
  simp

end Cslib.Crypto.Protocols.UC.APAKE
