/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
-- Internal CommittedOT proof modules: reads unexposed definitions and private proof lemmas.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Steps
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Tape
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.MidMachine
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Invariant
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.InvariantStep
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SubFot
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1SenderDet
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Sender
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1Recv
import all CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1RecvFinish
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# Hop 1 (`comOTProtocol` ↔ `comOTMidMachine`): Exact `0`-Error Intertwining

Assembles `midKernel_init`, `midKernel_step`, `midInv_init`, and `midInv_step` across all party,
subroutine (`fHComAnd` and bidirectional dynamic `fot Bool`), and outer protocol network queries,
establishing exact `0`-error distributional equivalence `eval_exec_comOTReal_eq_mid` between
the real hybrid execution `comOTProtocol` (with the dummy adversary) and `comOTMidMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

private theorem midKernel_init (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (comOTProtocol cap otCap κ C)).init.eval =
      (comOTMidMachine cap otCap κ C).init.eval.bind (midKernel cap otCap κ C) := by
  have hMidInit : (comOTMidMachine cap otCap κ C).init.eval =
      PMF.pure (MidState.init cap otCap κ) := by
    simp [comOTMidMachine, ProbComp.eval_pure]
  erw [real_init_eval, hMidInit, PMF.pure_bind]
  dsimp only [midKernel, MidState.init]
  have hConst : ∀ τ : FullTape (otCap κ) κ,
      packReal cap otCap κ C (realOf C (cap κ) (otCap κ) κ
        { simHCom := HComAndState.init (comOTExtCap cap otCap κ) }
        (ComOTState.init (cap κ) (otCap κ)) (fun _ _ => {}) τ) =
      packReal cap otCap κ C (RealFlatState.init (comOTExtCap cap otCap κ)) := fun τ => by
    congr 1
    rw [RealFlatState.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [realOf, RealFlatState.init]
      congr 1
      · funext p id
        by_cases hp : p ∈ C <;> by_cases hid : id < cap κ <;>
          simp [hp, hid, ComOTState.init, HComAndState.init, HCom2State.init]
      · funext s ot
        by_cases hs : s ∈ C <;> simp [hs, ComOTState.init]
      · funext s ot
        by_cases hr : (1 - s) ∈ C <;> simp [hr, ComOTState.init]
      · funext s ot
        unfold realSenderPhase
        by_cases hs : s ∈ C <;> simp [hs, ComOTState.init]
      · funext s ot
        unfold realRecvPhase
        by_cases hr : (1 - s) ∈ C <;> simp [hr, ComOTState.init]
    · rw [HComAndState.mk.injEq]
      refine ⟨?_, by
        funext p idD
        simp [realOf, RealFlatState.init, ComOTState.init, HComAndState.init]⟩
      rw [HCom2State.mk.injEq]
      funext p
      dsimp only [realOf, RealFlatState.init]
      unfold realBank
      by_cases hp : p ∈ C
      · simp [hp]
      · simp only [hp, ↓reduceIte, ComOTState.init, HComAndState.init, HCom2State.init,
          HComState.mk.injEq, true_and, and_true]
        refine ⟨funext fun id => ?_, funext fun ids => ?_⟩
        · by_cases hid : id < cap κ <;> simp [hid]
        · simp only [ite_self]
    · funext dir sid
      simp [realOf, RealFlatState.init, realFotEntry]
  simp_rw [hConst]
  exact (PMF.map_const _ _).symm

private theorem midKernel_step (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × ComOTInput) ⊕ RoutedNetQ 2 ComOTInput ComOTFullNetQ)
    (st : (comOTMidMachine cap otCap κ C).State) (hInv : midInv cap otCap κ C st) :
    (midKernel cap otCap κ C st).bind
        (fun s₁ => Machine.closeEval (((corruptRouter C
          (comOTProtocol cap otCap κ C)).handle q).run s₁)) =
      (Machine.closeEval (((comOTMidMachine cap otCap κ C).handle q).run st)).bind
        (fun y => (midKernel cap otCap κ C y.2).map fun s₁ => (y.1, s₁)) := by
  cases st with
  | escaped real => exact midKernel_bind_midHandle_escaped cap otCap κ C q real
  | good sim ideal track =>
    rcases q with ⟨i, x⟩ | nq
    · exact midKernel_step_nonOuter cap otCap κ C (.inl (i, x)) (by simp)
        (.good sim ideal track) hInv
    · rcases nq with ⟨i, x⟩ | nq
      · exact midKernel_step_nonOuter cap otCap κ C (.inr (.inl (i, x))) (by simp)
          (.good sim ideal track) hInv
      · rcases nq with nq | ⟨j, sq⟩
        · cases nq with
          | senderStep sender otId =>
            exact midKernel_step_senderStep cap otCap κ C sender otId (.good sim ideal track) hInv
          | deliverCoinR sender otId bit =>
            exact midKernel_step_deliverCoinR cap otCap κ C sender otId bit sim ideal track hInv
          | deliverD sender otId slotC =>
            exact midKernel_step_deliverD cap otCap κ C sender otId slotC sim ideal track hInv
          | recvStep sender otId =>
            exact midKernel_step_recvStep cap otCap κ C sender otId (.good sim ideal track) hInv
          | recvFinish sender otId slot0 slot1 =>
            exact midKernel_step_recvFinish cap otCap κ C sender otId slot0 slot1
              (.good sim ideal track) hInv
        · exact midKernel_step_nonOuter cap otCap κ C (.inr (.inr (.sub j sq))) (by simp)
            (.good sim ideal track) hInv

/-- **Hop 1 (`eval_exec_comOTReal_eq_mid`):** for every static corruption set `C ⊆ Fin 2`, security
parameter `κ`, and arbitrary environment program `prog`, the real hybrid execution of
`comOTProtocol cap otCap` with the dummy adversary has the exact same output distribution as
`comOTMidMachine cap otCap κ C`. -/
theorem eval_exec_comOTReal_eq_mid {α : Type} (cap otCap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (execSpec 2 ComOTInput ComOTOutput
        (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR)) α) :
    ((corruptRouter C (comOTProtocol cap otCap κ C)).run prog).eval =
      ((comOTMidMachine cap otCap κ C).run prog).eval :=
  Machine.eval_run_eq_of_kernel
    (corruptRouter C (comOTProtocol cap otCap κ C))
    (comOTMidMachine cap otCap κ C)
    (midInv cap otCap κ C)
    (midKernel cap otCap κ C)
    (fun q s hs => midKernel_step cap otCap κ C q s hs)
    (fun q s hs y hy => midInv_step cap otCap κ C q s hs y hy)
    (midKernel_init cap otCap κ C)
    (fun s hs => by
      have hMidInit : (comOTMidMachine cap otCap κ C).init.eval =
          PMF.pure (MidState.init cap otCap κ) := by
        simp [comOTMidMachine, ProbComp.eval_pure]
      erw [hMidInit, PMF.mem_support_pure_iff] at hs
      subst hs
      exact midInv_init cap otCap κ C)
    prog

end Cslib.Crypto.Protocols.UC
