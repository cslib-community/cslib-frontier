/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.Defs
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support

/-!
# UC Symmetric Authenticated Encryption: Endpoints and Corrupted-Case Equality

This module re-exports the ideal and real endpoint machines (`fae`, `faeFixedLen`, `aeProtocol`),
their standalone strict-PPT certificates (`fae_isPPT`, `aeProtocol_isPPT`), and the designated
simulator (`aeSimOf`, `aeSim`, `keyLenBound`), and establishes exact output-distribution equality
(`eval_exec_aeProtocol_of_nonempty`, advantage `0`) for every nonempty static corruption set
(`{0}`, `{1}`, or `{0, 1}`).

## Scope

* **Part 1 of 2**: single-session, static-corruption, fixed-length, pull-based, pre-shared-key
  endpoint machines, endpoint strict-PPT certificates, and exact nonempty-corruption equality
  (#8377, #5293). The honest-party (`C = ∅`) reduction to `SymmetricCipher.RealIdealAE` and
  `UC.Computational.EmulatesOn` follow in Part 2.
* **Exact equality under key compromise**: because sender `0` and receiver `1` start with a
  pre-shared key `k ← E.keyGen κ`, any nonempty static corruption exposes `k`. The simulator
  `aeSim E` draws from the same `E.keyGen κ` distribution, and its `keyLenBound E κ` guard passes
  on every supported key. Thus `eval_exec_aeProtocol_of_nonempty` needs neither a cryptographic
  assumption on `E` nor PPT/reply-cap hypotheses on `A` or `Z`. It does not claim key exchange,
  forward secrecy, or adaptive-corruption security.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_aeProtocol_of_nonempty`: exact `PMF` equality for all
  nonempty static corruption sets (`{0}`, `{1}`, `{0, 1}`).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability

private def corruptInv (E : SymmetricCipher) (κ : ℕ) (s : RealAEState) : Prop :=
  s.key.length ≤ keyLenBound E κ ∧ ∀ m, s.pending0 = some m → m.length = κ
private def corruptAEState (E : SymmetricCipher) (κ : ℕ) (s : RealAEState) : AEState :=
  { secParam := κ, anyCorrupt := true, pending0 := s.pending0,
    ready1 := s.ready1.map fun c => .plaintext (decryptChecked E κ s.key c), table := [] }
private def corruptRep (E : SymmetricCipher) (C : Finset (Fin 2)) (κ : ℕ) (s : RealAEState) :
    (execMachine faeFixedLen.toProtocol (aeSim E) κ C).State := (s.key, corruptAEState E κ s)

private theorem decryptChecked_filter_length (E : SymmetricCipher) (κ : ℕ) (k c : List Bool) :
    (decryptChecked E κ k c).filter (fun m => m.length == κ) = decryptChecked E κ k c := by
  unfold decryptChecked; cases E.decrypt κ k c with
  | none => rfl
  | some m => by_cases h : (m.length == κ) = true <;> simp [Option.filter, h]

private theorem corruptInv_partyStep (E : SymmetricCipher) (κ : ℕ) (i : Fin 2) (inp : AEInput)
    (s : RealAEState) (hs : corruptInv E κ s) :
    corruptInv E κ (RealAEState.partyStep E κ i inp s).2 := by
  dsimp only [RealAEState.partyStep]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte]
    cases inp with
    | poll => exact hs
    | send m =>
      by_cases hok : (s.pending0.isNone && (m.length == κ)) = true
      · simp only [hok, ↓reduceIte]; simp only [Bool.and_eq_true, beq_iff_eq] at hok
        exact ⟨hs.1, fun m' hm' => by cases hm'; exact hok.2⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte]; exact hs
  · simp only [hi0, ↓reduceIte]
    cases inp with | send _ => exact hs | poll => cases s.ready1 <;> exact hs

private theorem partyStep_corruptRep (E : SymmetricCipher) (κ : ℕ) (i : Fin 2) (inp : AEInput)
    (s : RealAEState) :
    AEState.input (fun κ m => m.length == κ) i inp (corruptAEState E κ s) =
      ((RealAEState.partyStep E κ i inp s).1,
        corruptAEState E κ (RealAEState.partyStep E κ i inp s).2) ∧
    (RealAEState.partyStep E κ i inp s).2.key = s.key := by
  dsimp only [AEState.input, RealAEState.partyStep, corruptAEState]
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte]
    cases inp with | poll => exact ⟨rfl, rfl⟩ | send _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  · simp only [hi0, ↓reduceIte]
    cases inp with
    | send _ => exact ⟨rfl, rfl⟩
    | poll =>
      cases hr : s.ready1 with
      | none => exact ⟨by simp [hr], rfl⟩ | some _ => simp [AEReady1.resolve]

private theorem closeEval_real_handle (E : SymmetricCipher) (C : Finset (Fin 2)) (κ : ℕ)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : RealAEState) :
    Machine.closeEval (((corruptRouter C (aeProtocol E κ C)).handle q).run s) =
      match q with
      | .inl (i, inp) =>
        if i ∈ C then PMF.pure (none, s) else PMF.pure (RealAEState.partyStep E κ i inp s)
      | .inr (.inl (i, inp)) =>
        if i ∈ C then
          let r := RealAEState.partyStep E κ i inp s
          PMF.pure (.inl r.1, r.2)
        else PMF.pure (.inl none, s)
      | .inr (.inr nq) =>
        (RealAEState.netStep E κ C nq s).eval.map fun r => (.inr r.1, r.2) := by
  rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | nq)
  · by_cases hiC : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hiC, hiC, ↓reduceIte]
      erw [StateT.run_pure, Machine.closeEval_pure]
    · simp only [corruptRouter_handle_inl_of_notMem C _ hiC, hiC, ↓reduceIte, aeProtocol]
      erw [Machine.closeEval_pure]
  · by_cases hiC : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hiC, hiC, ↓reduceIte, aeProtocol]
      erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_pure, PMF.pure_map]
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hiC, hiC, ↓reduceIte]
      erw [StateT.run_pure, Machine.closeEval_pure]
  · simp only [corruptRouter_handle_inr_inr, aeProtocol]
    erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample]; rfl

private theorem closeEval_runFrom_liftRight_pure {α : Type} (C : Finset (Fin 2)) (κ : ℕ)
    (a : α) (s : AEState) :
    Machine.closeEval ((corruptRouter C (faeFixedLen.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 AEInput AEOutput)
        (pure a : ProbOracleComp (netSpec _ _) α)) s) =
      PMF.pure (a, s) := by
  erw [Machine.liftRightProgram_pure, Machine.runFrom_pure, Machine.closeEval_pure]; rfl

private theorem closeEval_runFrom_ideal_query {α : Type} (C : Finset (Fin 2)) (κ : ℕ)
    (q : RoutedNetQ 2 AEInput AEBackQ)
    (k : RoutedNetR AEOutput AEBackR → ProbOracleComp (netSpec _ _) α) (s : AEState) :
    Machine.closeEval ((corruptRouter C (faeFixedLen.toProtocol κ C)).runFrom
      (Machine.liftRightProgram (partySpec 2 AEInput AEOutput)
        (ProbOracleComp.query q >>= k)) s) =
      ((match q with
        | .inl (i, inp) =>
          if i ∈ C then
            let r := AEState.input (fun κ m => m.length == κ) i inp s
            PMF.pure (Sum.inl r.1, r.2)
          else PMF.pure (Sum.inl none, s)
        | .inr bq =>
          let r := AEState.backdoor (fun κ m => m.length == κ) bq s
          PMF.pure (Sum.inr r.1, r.2)) : PMF (RoutedNetR AEOutput AEBackR × AEState)).bind
        fun r => Machine.closeEval ((corruptRouter C (faeFixedLen.toProtocol κ C)).runFrom
          (Machine.liftRightProgram (partySpec 2 AEInput AEOutput) (k r.1)) r.2) := by
  simp only [Machine.liftRightProgram_bind, Machine.liftRightProgram_query]
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  rcases q with ⟨i, inp⟩ | bq
  · by_cases hiC : i ∈ C
    · simp only [corruptRouter_handle_inr_inl_of_mem C _ hiC, hiC, ↓reduceIte,
        IdealFunctionality.toProtocol, faeFixedLen, fae]
      erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure,
        PMF.pure_map]; rfl
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hiC, hiC, ↓reduceIte]
      erw [StateT.run_pure, Machine.closeEval_pure]; rfl
  · simp only [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, faeFixedLen, fae]
    erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure,
      PMF.pure_map]; rfl

private theorem corruptStep (E : SymmetricCipher) {C : Finset (Fin 2)} (hC : C.Nonempty) (κ : ℕ)
    (q : Fin 2 × AEInput ⊕ RoutedNetQ 2 AEInput AENetQ) (s : RealAEState) (hs : corruptInv E κ s) :
    (PMF.pure (corruptRep E C κ s)).bind
        (fun s₁ => Machine.closeEval
          (((execMachine faeFixedLen.toProtocol (aeSim E) κ C).handle q).run s₁)) =
      (Machine.closeEval (((corruptRouter C (aeProtocol E κ C)).handle q).run s)).bind
        fun y => (PMF.pure (corruptRep E C κ y.2)).map fun s₁ => (y.1, s₁) := by
  rw [PMF.pure_bind, closeEval_real_handle]
  rcases q with ⟨i, inp⟩ | q
  · by_cases hiC : i ∈ C
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hiC]
      simp only [hiC, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure, PMF.pure_bind,
        PMF.pure_map]
    · obtain ⟨hstep, hkey⟩ := partyStep_corruptRep E κ i inp s
      rw [execMachine_handle_inl_of_notMem _ _ _ _ hiC]
      simp only [hiC, ↓reduceIte, corruptRep, IdealFunctionality.toProtocol, faeFixedLen, fae,
        StateT.run, Functor.map]
      erw [Machine.closeEval_map, Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map,
        PMF.pure_bind, PMF.pure_map]; simp only [hstep, hkey]
  · rw [execMachine_handle_inr]; dsimp only [corruptRep, aeSim, aeSimOf, liftNet, StateT.run]
    rw [Machine.closeEval_map]
    rcases q with ⟨i, inp⟩ | (⟨⟩ | c | ⟨⟩)
    · rw [closeEval_runFrom_ideal_query]; by_cases hiC : i ∈ C
      · obtain ⟨hstep, hkey⟩ := partyStep_corruptRep E κ i inp s
        simp only [hiC, ↓reduceIte, PMF.pure_bind, hstep, hkey, closeEval_runFrom_liftRight_pure]
        erw [PMF.pure_map, PMF.pure_map]
      · simp only [hiC, ↓reduceIte, PMF.pure_bind, closeEval_runFrom_liftRight_pure]
        erw [PMF.pure_map, PMF.pure_map]
    · rw [closeEval_runFrom_ideal_query]; cases hp : s.pending0 with
      | none =>
        simp only [RealAEState.netStep, AEState.backdoor, corruptAEState, hp, Option.map_none,
          ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, closeEval_runFrom_liftRight_pure]
        erw [PMF.pure_map, PMF.pure_map]
      | some m =>
        have hmlen : (m.length == κ) = true := beq_iff_eq.mpr (hs.2 m hp)
        simp only [RealAEState.netStep, AEState.backdoor, corruptAEState, hp, hmlen, hs.1,
          ↓reduceIte, Option.map_some, ProbComp.eval_map, PMF.pure_bind, PMF.bind_map]
        erw [Machine.liftRightProgram_bind, Machine.liftRightProgram_sample, Machine.runFrom_bind,
          Machine.runFrom_sample, Machine.closeEval_bind, Machine.closeEval_map,
          Machine.closeEval_sample, PMF.bind_map, PMF.map_bind]
        refine PMF.bind_congr_on_support _ _ _ fun c _ => ?_
        dsimp only [Function.comp_def]; rw [closeEval_runFrom_ideal_query]
        simp only [AEState.backdoor, ↓reduceIte, closeEval_runFrom_liftRight_pure]
        erw [PMF.pure_bind, PMF.pure_map, PMF.pure_map]
    · rw [closeEval_runFrom_ideal_query]
      simp only [RealAEState.netStep, AEState.backdoor, corruptAEState, hC, ↓reduceIte,
        decryptChecked_filter_length, Option.map_some, ProbComp.eval_pure, PMF.pure_map,
        PMF.pure_bind, closeEval_runFrom_liftRight_pure]
      erw [PMF.pure_bind, PMF.pure_map, PMF.pure_map]
    · rw [closeEval_runFrom_liftRight_pure]
      simp only [RealAEState.netStep, hC, hs.1, ↓reduceIte, decide_true, Bool.and_self,
        ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]; erw [PMF.pure_map, PMF.pure_map]

/-- Exact `PMF` equality (advantage `0`) whenever either party is statically corrupted
(`C = {0}`, `C = {1}`, or `C = {0, 1}`). -/
theorem eval_exec_aeProtocol_of_nonempty {Q R : Type} (E : SymmetricCipher)
    (A : ExecAdversary 2 AEInput AEOutput AENetQ AENetR Q R)
    {C : Finset (Fin 2)} (hC : C.Nonempty)
    (Z : Environment 2 AEInput AEOutput Q R) (κ : ℕ) (z : List Bool) :
    (exec (aeProtocol E) A C Z κ z).eval =
      (exec faeFixedLen.toProtocol (compSim (aeSim E) A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, exec_compSim]
  refine (Machine.eval_run_eq_of_kernel
    (execMachine faeFixedLen.toProtocol (aeSim E) κ C)
    (corruptRouter C (aeProtocol E κ C))
    (corruptInv E κ) (fun s => PMF.pure (corruptRep E C κ s))
    (corruptStep E hC κ) ?_ ?_ ?_ (absorbAdversary C A Z κ z)).symm
  · intro q s hs y hy
    erw [closeEval_real_handle] at hy
    rcases q with ⟨i, inp⟩ | (⟨i, inp⟩ | nq)
    · by_cases hiC : i ∈ C <;> simp only [hiC, ↓reduceIte] at hy <;>
        erw [PMF.mem_support_pure_iff] at hy <;> subst hy
      · exact hs
      · exact corruptInv_partyStep E κ i inp s hs
    · by_cases hiC : i ∈ C <;> simp only [hiC, ↓reduceIte] at hy <;>
        erw [PMF.mem_support_pure_iff] at hy <;> subst hy
      · exact corruptInv_partyStep E κ i inp s hs
      · exact hs
    · obtain ⟨⟨_, s'⟩, hs', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      cases nq with
      | deliverSend => cases hp : s.pending0 with
        | none =>
          simp only [RealAEState.netStep, hp, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs'
          cases hs'; exact hs
        | some m =>
          simp only [RealAEState.netStep, hp, ProbComp.eval_map] at hs'
          obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hs'
          cases (Prod.mk.inj heq).2; exact ⟨hs.1, fun _ h => by simp at h⟩
      | _ =>
        simp only [RealAEState.netStep, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs'
        cases hs'; exact hs
  · simp [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter, aeSim,
      aeSimOf, aeProtocol, IdealFunctionality.toProtocol, faeFixedLen, fae, corruptRep,
      corruptAEState, hC, pmf_norm]; rfl
  · intro s hs
    simp only [corruptRouter, aeProtocol, ProbComp.eval_bind, ProbComp.eval_pure] at hs
    obtain ⟨k, hk, heq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp heq
    exact ⟨keyLenBound_ge E κ k hk, fun _ h => by simp at h⟩

end Cslib.Crypto.Protocols.UC
