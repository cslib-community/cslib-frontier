/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogCFL
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ProofTreeReplay
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.ReplayQuery
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.WeightGenerator
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.CompilerParametersSpace
import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.WorkWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.LayerScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.CodecWordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordMoves
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Reverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Justesen
import Mathlib.Data.Nat.Size

-- The final evaluator reuses the internal buffered-query specification for its callbacks.
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeReplay
-- The proof composes the internal layer sweep with the seed search and verdict stages.
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeLayerSweep

-- Seed retry and verdict processing reuse the internal buffered register transitions.
import all CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.NativeLayerQueries

/-!
# Unambiguous evaluation of compiled semi-unbounded circuits

The compiler reduces a logarithmic-workspace, polynomial-time auxiliary pushdown automaton to a
normal-form semi-unbounded circuit. The evaluator searches fixed-width Justesen seeds in order.
A tied minimum restarts the layer controller with the next seed. The first successful seed produces
one native trace that reports the circuit verdict with either polarity. Every branch runs in
polynomial time and logarithmic work space, with an uncharged stack.

`LogCFL` uses Sudborough's logarithmic-workspace, polynomial-time AuxPDA characterization.
Issue #7920 tracks its equivalence with logspace reducibility to context-free languages.
`UAuxPDA` counts accepting traces of transition occurrences and requires all branches to halt
within the supplied polynomial clock. Only the selected trace can accept, even when
the evaluator reverses the output polarity.

## Main results

* `Cslib.Complexity.LogCFL_eq_UAuxPDA` is the unambiguous auxiliary pushdown characterization.
* `Cslib.Complexity.LogCFL_eq_coUAuxPDA` is its complemented form.

## References

* [A. Pavan and N. V. Vinodchandran, ECCC TR26-340, Section 2][PavanVinodchandran2026LogCFL].
-/

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open _root_.Turing _root_.Turing.CountingAuxPDA
open Cslib.BitString

variable {N k : ℕ} {input : List Bool}

/-! ## Scalar bounds for the compiled controller -/

section CompiledControllerBounds

open MultiTapeTM

private def NextLayerTallyBounded (parent cap : ℕ) : Option LayerScanTally → Prop
  | none => True
  | some t => t.count ≤ parent ∧ t.total ≤ parent * (3 * cap) ∧ t.targetWeight = none

private def NextLayerMinimumBounded (cap : ℕ) : Option OrMinimum → Prop
  | none => True
  | some best => best.weight ≤ cap

private def NextLayerAnswerBounded (cap : ℕ) : Option ℕ → Prop
  | none => True
  | some answer => answer ≤ cap

private def NextLayerContributionBounded (cap : ℕ) : Option (Option ℕ) → Prop
  | some answer => NextLayerAnswerBounded (3 * cap) answer
  | none => True

private def NextLayerState.NativeBounded {I : Type} (state : NextLayerState I)
    (count cap : ℕ) : Prop :=
  state.parent ≤ count ∧ NextLayerTallyBounded state.parent cap state.tally ∧
    match state.phase with
    | .inspect => True
    | .andRight _ partialWeight => partialWeight ≤ 2 * cap
    | .orChildren cursor own best =>
      cursor ≤ count ∧ own ≤ cap ∧ NextLayerMinimumBounded cap best

private def NextLayerResume.NativeBounded {I : Type}
    (resume : NextLayerResume I) (count cap : ℕ) : Prop :=
  match resume with
  | .record partialWeight => partialWeight ≤ 2 * cap
  | .andFirst _ ownWeight => ownWeight ≤ cap
  | .orChild cursor own best =>
    cursor < count ∧ own ≤ cap ∧ NextLayerMinimumBounded cap best

private theorem nextLayerTallyBounded_succ {tally : Option LayerScanTally}
    {contribution : Option (Option ℕ)} {parent cap : ℕ}
    (hTally : NextLayerTallyBounded parent cap tally)
    (hWeight : NextLayerContributionBounded cap contribution) :
    NextLayerTallyBounded (parent + 1) cap (LayerScanTally.extendNext tally contribution) := by
  cases tally with
  | none => trivial
  | some tally =>
    obtain ⟨hc, ht, hz⟩ := hTally
    cases contribution with
    | none => trivial
    | some value =>
      cases value with
      | none =>
        exact ⟨hc.trans (Nat.le_succ _), Nat.le_trans ht
          (Nat.mul_le_mul_right _ (Nat.le_succ _)), hz⟩
      | some weight =>
        refine ⟨Nat.succ_le_succ hc, ?_, hz⟩
        change tally.total + weight ≤ (parent + 1) * (3 * cap)
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add ht hWeight

private theorem NextLayerState.finishGate_nativeBounded {I : Type}
    (state : NextLayerState I) {count cap : ℕ}
    (hParent : state.parent < count) (hTally : NextLayerTallyBounded state.parent cap state.tally)
    (contribution : Option (Option ℕ)) (hWeight : NextLayerContributionBounded cap contribution) :
    (state.finishGate contribution).NativeBounded count cap :=
  ⟨hParent, nextLayerTallyBounded_succ hTally hWeight, trivial⟩

private theorem nextLayerMinimumBounded_step {cap : ℕ} {best : Option OrMinimum}
    {answer : Option ℕ} (hb : NextLayerMinimumBounded cap best)
    (ha : NextLayerAnswerBounded cap answer) :
    NextLayerMinimumBounded cap (OrMinimum.step best answer) := by
  cases answer with
  | none => exact hb
  | some weight =>
    cases best with
    | none => exact ha
    | some best =>
      change NextLayerMinimumBounded cap (if weight < best.weight then some ⟨weight, false⟩
        else if weight = best.weight then some ⟨weight, true⟩ else some best)
      split
      · exact ha
      · split
        · exact ha
        · exact hb

private theorem NextLayerState.continueQuery_nativeBounded {I : Type}
    (state : NextLayerState I) (resume : NextLayerResume I) {count cap : ℕ}
    (hParent : state.parent < count) (hTally : NextLayerTallyBounded state.parent cap state.tally)
    (hResume : resume.NativeBounded count cap) (answer : Option ℕ)
    (hAnswer : NextLayerAnswerBounded cap answer) :
    (state.continueQuery resume answer).NativeBounded count cap := by
  cases resume with
  | record prior =>
    apply state.finishGate_nativeBounded hParent hTally
    cases answer with
    | none => trivial
    | some value =>
      change prior ≤ 2 * cap at hResume
      change value ≤ cap at hAnswer
      change prior + value ≤ 3 * cap
      omega
  | andFirst right own =>
    cases answer with
    | none => exact state.finishGate_nativeBounded hParent hTally _ trivial
    | some value =>
      change own ≤ cap at hResume
      change value ≤ cap at hAnswer
      refine ⟨hParent.le, hTally, ?_⟩
      change own + value ≤ 2 * cap
      omega
  | orChild cursor own best =>
    obtain ⟨hc, hw, hb⟩ := hResume
    exact ⟨hParent.le, hTally, hc, hw, nextLayerMinimumBounded_step hb hAnswer⟩


private def NextLayerAction.NativeBounded {I : Type} (state : NextLayerState I) (count cap : ℕ) :
    NextLayerAction I → Prop
  | .advance next => next.NativeBounded count cap
  | .query _ resume => ∀ answer, NextLayerAnswerBounded cap answer →
      (state.continueQuery resume answer).NativeBounded count cap
  | .done tally => NextLayerTallyBounded count cap tally

private theorem nextLayerTallyBounded_mono {tally : Option LayerScanTally} {parent count cap : ℕ}
    (hParent : parent ≤ count) (hTally : NextLayerTallyBounded parent cap tally) :
    NextLayerTallyBounded count cap tally := by
  cases tally with
  | none => trivial
  | some tally =>
    obtain ⟨hc, ht, hz⟩ := hTally
    exact ⟨hc.trans hParent, ht.trans (Nat.mul_le_mul_right _ hParent), hz⟩

private theorem nextLayerMinimumBounded_finish {cap own : ℕ} {best : Option OrMinimum}
    (ho : own ≤ cap) (hb : NextLayerMinimumBounded cap best) :
    NextLayerContributionBounded cap (OrMinimum.finish own best) := by
  cases best with
  | none => trivial
  | some best =>
    change best.weight ≤ cap at hb
    change NextLayerContributionBounded cap
      (if best.tied then none else some (some (own + best.weight)))
    split
    · trivial
    · change own + best.weight ≤ 3 * cap
      omega

private theorem NextLayerState.selectAction_nativeBounded {I : Type} (state : NextLayerState I)
    (count cap : ℕ) (kinds : Fin count → Option (GateKind I))
    (weights : Fin count → ℕ) (edge : Fin count → Fin count → Option I)
    (hBound : state.NativeBounded count cap) (hWeight : ∀ i, weights i ≤ cap) :
    (state.selectAction count kinds weights edge).NativeBounded state count cap := by
  obtain ⟨parent, tally, phase⟩ := state
  obtain ⟨hp, hTally, hPhase⟩ := hBound
  by_cases hParent : parent < count
  · let g : Fin count := ⟨parent, hParent⟩
    let s : NextLayerState I := ⟨parent, tally, phase⟩
    have hFinish (value) (h : NextLayerContributionBounded cap value) :
        (s.finishGate value).NativeBounded count cap :=
      s.finishGate_nativeBounded hParent hTally value h
    have hResume (resume : NextLayerResume I) (h : resume.NativeBounded count cap) :
        ∀ answer, NextLayerAnswerBounded cap answer →
          (s.continueQuery resume answer).NativeBounded count cap :=
      s.continueQuery_nativeBounded resume hParent hTally h
    unfold NextLayerState.selectAction
    rw [dite_eq_left hParent]
    cases tally with
    | none => exact hFinish none trivial
    | some t =>
      change (s.selectActive count (kinds g) (weights g) (edge g)).NativeBounded s count cap
      cases phase with
      | inspect =>
        cases hk : kinds g with
        | none =>
          simpa only [NextLayerState.selectActive, hk, NextLayerAction.NativeBounded] using
            hFinish (some none) trivial
        | some kind =>
          cases kind with
          | leaf bit =>
            have hv : NextLayerContributionBounded cap (some (if bit then some (weights g)
                else none)) := by
              cases bit
              · trivial
              · change weights g ≤ 3 * cap
                have := hWeight g
                omega
            simpa only [NextLayerState.selectActive, hk, NextLayerAction.NativeBounded] using
              hFinish _ hv
          | and inputs =>
            cases inputs with
            | unary child =>
              have hw : (NextLayerResume.record (weights g) : NextLayerResume I).NativeBounded
                  count cap := by
                change weights g ≤ 2 * cap
                have := hWeight g
                omega
              simpa only [NextLayerState.selectActive, hk, NextLayerAction.NativeBounded] using
                hResume _ hw
            | binary left right =>
              have hw : (NextLayerResume.andFirst right (weights g)).NativeBounded count cap :=
                hWeight g
              simpa only [NextLayerState.selectActive, hk, NextLayerAction.NativeBounded] using
                hResume _ hw
          | or =>
            simp only [NextLayerState.selectActive, NextLayerAction.NativeBounded]
            exact ⟨hp, hTally, Nat.zero_le _, hWeight g, trivial⟩
      | andRight child weight =>
        exact hResume (.record weight) hPhase
      | orChildren cursor own best =>
        obtain ⟨hc, ho, hb⟩ := hPhase
        dsimp only [NextLayerState.selectActive, s]
        by_cases hCursor : cursor < count
        · rw [dite_eq_left hCursor]
          cases he : edge g ⟨cursor, hCursor⟩ with
          | none => exact ⟨hp, hTally, hCursor, ho, hb⟩
          | some child => exact hResume (.orChild cursor own best) ⟨hCursor, ho, hb⟩
        · rw [dite_eq_right hCursor]
          exact hFinish _ (nextLayerMinimumBounded_finish ho hb)
  · unfold NextLayerState.selectAction
    rw [dite_eq_right hParent]
    exact nextLayerTallyBounded_mono hp hTally


private theorem initialNextLayerState_nativeBounded (N cap : ℕ) :
    (initialLayerControllerState : NextLayerState (Fin N)).NativeBounded N cap :=
  ⟨Nat.zero_le _, ⟨le_rfl, Nat.zero_le _, rfl⟩, trivial⟩

private theorem nextLayerTallyBounded_wordLength {tally : Option LayerScanTally} {N cap : ℕ}
    (h : NextLayerTallyBounded N cap tally) :
    (encSilentOption encNativeLayerTally tally).length
      ≤ 2 * N.size + 2 * (N * (3 * cap)).size + 3 := by
  cases tally with
  | none => exact Nat.zero_le _
  | some tally =>
    obtain ⟨hc, ht, hz⟩ := h
    have hcSize := Nat.size_le_size hc
    have htSize := Nat.size_le_size ht
    rw [encSilentOption_some, List.length_cons]
    change (encProd encNat (encProd encNat (encSilentOption encNat))
      (tally.count, tally.total, tally.targetWeight)).length + 1 ≤ _
    simp only [length_encProd, length_encNat_eq_size, hz, encSilentOption_none, List.length_nil]
    omega

private theorem nextLayerMinimumBounded_wordLength {best : Option OrMinimum} {cap : ℕ}
    (h : NextLayerMinimumBounded cap best) :
    (encSilentOption encOrMinimum best).length ≤ 2 * (3 * cap).size + 3 := by
  cases best with
  | none => exact Nat.zero_le _
  | some best =>
    change best.weight ≤ cap at h
    have hw : best.weight.size ≤ (3 * cap).size := Nat.size_le_size (h.trans (by omega))
    have hBit : (encBool best.tied).length = 1 := by cases best.tied <;> rfl
    rw [encSilentOption_some, List.length_cons]
    change (encProd encNat encBool (best.weight, best.tied)).length + 1 ≤ _
    simp only [length_encProd, length_encNat_eq_size, hBit]
    omega

private theorem NextLayerState.nativeBounded_wordLength {N cap : ℕ}
    (state : NextLayerState (Fin N)) (h : state.NativeBounded N cap) :
    (encSilentOption encNextLayerState (some (state.mapIndex Fin.val))).length ≤
      8 * N.size + 4 * (N * (3 * cap)).size + 4 * (3 * cap).size + 16 := by
  obtain ⟨hp, ht, hPhase⟩ := h
  have hpSize := Nat.size_le_size hp
  have htSize := nextLayerTallyBounded_wordLength (nextLayerTallyBounded_mono hp ht)
  have hPhaseSize :
      (encNextLayerPhase (state.mapIndex Fin.val).phase).length ≤
        2 * N.size + 4 * (3 * cap).size + 7 := by
    cases hP : state.phase with
    | inspect =>
      have hWord : (state.mapIndex Fin.val).phase = .inspect := by
        simp [NextLayerState.mapIndex, hP]
      rw [hWord]
      change (encNextLayerPhasePayload (.inl ())).length ≤ _
      have he : encNextLayerPhasePayload (.inl ()) = [false] := rfl
      rw [he]
      simp
    | andRight child weight =>
      have hw : weight ≤ 2 * cap := by rw [hP] at hPhase; exact hPhase
      have hwSize : weight.size ≤ (3 * cap).size := Nat.size_le_size (hw.trans (by omega))
      have hcSize := Nat.size_le_size child.isLt.le
      have hWord : (state.mapIndex Fin.val).phase = .andRight child.val weight := by
        simp [NextLayerState.mapIndex, hP]
      rw [hWord]
      change (encNextLayerPhasePayload (.inr (.inl (child.val, weight)))).length ≤ _
      simp only [encNextLayerPhasePayload, encSum_inr, encSum_inl, List.length_cons,
        length_encProd, length_encNat_eq_size]
      omega
    | orChildren cursor own best =>
      rw [hP] at hPhase
      obtain ⟨hc, hw, hm⟩ := hPhase
      have hcSize := Nat.size_le_size hc
      have hwSize : own.size ≤ (3 * cap).size := Nat.size_le_size (hw.trans (by omega))
      have hmSize := nextLayerMinimumBounded_wordLength hm
      have hWord : (state.mapIndex Fin.val).phase = .orChildren cursor own best := by
        simp [NextLayerState.mapIndex, hP]
      rw [hWord]
      change (encNextLayerPhasePayload (.inr (.inr ⟨cursor, own, best⟩))).length ≤ _
      change (encSum encUnit (encSum (encProd encNat encNat)
        (encProd encNat (encProd encNat (encSilentOption encOrMinimum))))
        (.inr (.inr (cursor, own, best)))).length ≤ _
      simp only [encSum_inr, List.length_cons,
        length_encProd, length_encNat_eq_size]
      omega
  rw [encSilentOption_some, List.length_cons]
  change (encProd encNat (encProd (encSilentOption encNativeLayerTally) encNextLayerPhase)
    (state.parent, state.tally, (state.mapIndex Fin.val).phase)).length + 1 ≤ _
  simp only [length_encProd, length_encNat_eq_size]
  omega


private theorem LayerSweepRequest.controllerWordLength {N cap layers : ℕ} (r : LayerSweepRequest)
    (hLimit : r.limit ≤ N) (hLevel : r.level ≤ layers) (hTarget : r.target ≤ N)
    (hCount : r.expectedCount ≤ N) (hTotal : r.expectedTotal ≤ N * (3 * cap)) :
    (encLayerSweepRequest r).length ≤
      6 * N.size + 2 * layers.size + 2 * r.seed.length + (N * (3 * cap)).size + 5 := by
  have hL := Nat.size_le_size hLimit
  have hLevelSize := Nat.size_le_size hLevel
  have hG := Nat.size_le_size hTarget
  have hCountSize := Nat.size_le_size hCount
  have hTotalSize := Nat.size_le_size hTotal
  change (encProd encNat (encProd encNat (encProd encNat (encProd encBits
      (encProd encNat encNat))))
    (r.limit, r.level, r.target, r.seed, r.expectedCount, r.expectedTotal)).length ≤ _
  simp only [length_encProd, length_encNat_eq_size, encBits_apply]
  omega

/-- A uniform logarithmic width covers the framed context and every reachable controller state. -/
private theorem exists_compiledControllerWordFactor (count cap layers : ℕ → ℕ)
    (hc : Cslib.PolynomiallyBounded count) (hw : Cslib.PolynomiallyBounded cap)
    (hl : Cslib.PolynomiallyBounded layers) :
    ∃ factor, ∀ n (r : LayerSweepRequest) (state : NextLayerState (Fin (count n))),
      r.limit ≤ count n → r.level ≤ layers n → r.target ≤ count n →
      r.seed.length ≤ Cslib.Code.JustesenFamily.codeLength (count n) 0 →
      r.expectedCount ≤ count n → r.expectedTotal ≤ count n * (3 * cap n) →
      state.NativeBounded (count n) (cap n) →
      (encLayerControllerRegisters ⟨r, some (state.mapIndex Fin.val)⟩).length ≤
        factor * (n.log2 + 1) := by
  have h3 : Cslib.PolynomiallyBounded (fun n => 3 * cap n) :=
    (Cslib.PolynomiallyBounded.const 3).mul hw
  obtain ⟨cf, hcf⟩ := exists_log2_size_factor hc
  obtain ⟨lf, hlf⟩ := exists_log2_size_factor hl
  obtain ⟨wf, hwf⟩ := exists_log2_size_factor h3
  obtain ⟨tf, htf⟩ := exists_log2_size_factor (hc.mul h3)
  let seedFactor := 268435456 * cf
  refine ⟨20 * cf + 4 * lf + 4 * seedFactor + 6 * tf + 4 * wf + 27, ?_⟩
  intro n r state hLimit hLevel hTarget hSeed hCount hTotal hState
  let L := n.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hSize := (size_le_log2_add_one (count n)).trans (hcf n)
  have hLayerSize := (size_le_log2_add_one (layers n)).trans (hlf n)
  have hWeightSize := (size_le_log2_add_one (3 * cap n)).trans (hwf n)
  have hTotalSize := (size_le_log2_add_one (count n * (3 * cap n))).trans (htf n)
  have hSeedSize : r.seed.length ≤ seedFactor * L := by
    apply hSeed.trans ((justesenLength_le_natLog (count n)).trans _)
    rw [show seedFactor * L = 268435456 * (cf * L) from Nat.mul_assoc _ _ _]
    exact Nat.mul_le_mul_left _ (hcf n)
  change r.seed.length ≤ seedFactor * (n.log2 + 1) at hSeedSize
  have hReq := r.controllerWordLength hLimit hLevel hTarget hCount hTotal
  have hNext := state.nativeBounded_wordLength hState
  change (encProd encLayerSweepRequest (encSilentOption encNextLayerState)
    ⟨r, some (state.mapIndex Fin.val)⟩).length ≤ _
  simp only [length_encProd, Nat.add_mul, Nat.mul_assoc]
  omega

end CompiledControllerBounds

/-! ## Compiled controller tape layout -/

section CompiledControllerTapeLayout

open MultiTapeTM

variable {input : List Bool}

/-- The nested sweep is followed by the eight controller tapes, the two query blocks,
and four individually addressed retained or scratch tapes. -/
private abbrev controllerTapeCount (nested command reply : ℕ) :=
  nested + 8 + (command + 1 + 1) + (reply + 1 + 1) + 4

private def controllerSweepPad (n k q : ℕ) : Fin n ↪ Fin (controllerTapeCount n k q) :=
  Fin.castLEEmb (by unfold controllerTapeCount; omega)

private def controllerRouteBlock (n k q : ℕ) : Fin 8 ↪ Fin (controllerTapeCount n k q) :=
  (Fin.natAddEmb n).trans (Fin.castLEEmb (by unfold controllerTapeCount; omega))

private def controllerCommandQuery (n k q : ℕ) :
    Fin (k + 1 + 1) ↪ Fin (controllerTapeCount n k q) :=
  (Fin.natAddEmb (n + 8)).trans (Fin.castLEEmb (by unfold controllerTapeCount; omega))

private def controllerReplyQuery (n k q : ℕ) :
    Fin (q + 1 + 1) ↪ Fin (controllerTapeCount n k q) :=
  (Fin.natAddEmb (n + 8 + (k + 1 + 1))).trans
    (Fin.castLEEmb (by unfold controllerTapeCount; omega))

private def controllerExtraBlock (n k q : ℕ) : Fin 4 ↪ Fin (controllerTapeCount n k q) :=
  Fin.natAddEmb (n + 8 + (k + 1 + 1) + (q + 1 + 1))

/-- Reuse the final query position for its input prefix. The retained word, scratch
and result sit off the query block. -/
private def LayerReplyTapes.ofQuery {k m : ℕ} (query : Fin (k + 1 + 1) ↪ Fin m)
    (word scratch result : Fin m)
    (hWord : word ∉ Set.range query) (hScratch : scratch ∉ Set.range query)
    (hResult : result ∉ Set.range query)
    (hWS : word ≠ scratch) (hWR : word ≠ result) (hSR : scratch ≠ result) :
    LayerReplyTapes k m := by
  let header := query (Fin.last (k + 1))
  have hHeader : header ∈ Set.range query := ⟨_, rfl⟩
  have hRegs : Function.Injective ![header, word, scratch, result] := by
    have hn : ([header, word, scratch, result] : List (Fin m)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨fun h => hWord (h ▸ hHeader), fun h => hScratch (h ▸ hHeader),
        fun h => hResult (h ▸ hHeader)⟩, ⟨hWS, hWR⟩, hSR, ⟨id, List.nodup_nil⟩⟩
    apply List.nodup_ofFn.mp
    convert hn using 1
    rfl
  let regs : Fin 4 ↪ Fin m := ⟨![header, word, scratch, result], hRegs⟩
  have hCopy : Function.Injective ![result, query (Fin.last k).castSucc, scratch] := by
    have hs : query (Fin.last k).castSucc ∈ Set.range query := ⟨_, rfl⟩
    have hn : ([result, query (Fin.last k).castSucc, scratch] : List (Fin m)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨fun h => hResult (h.symm ▸ hs), hSR.symm⟩, fun h => hScratch (h ▸ hs),
        ⟨id, List.nodup_nil⟩⟩
    apply List.nodup_ofFn.mp
    convert hn using 1
    rfl
  refine ⟨query, regs, ⟨_, hCopy⟩, rfl, ?_, rfl, rfl, rfl⟩
  intro i
  rintro ⟨j, he⟩
  fin_cases j
  · have hc : Fin.last (k + 1) = i.castSucc := query.injective he
    exact (Fin.castSucc_ne_last i) hc.symm
  · exact hWord ⟨i.castSucc, he.symm⟩
  · exact hScratch ⟨i.castSucc, he.symm⟩
  · exact hResult ⟨i.castSucc, he.symm⟩

private def controllerCommandBank (n k q : ℕ) :
    LayerReplyTapes k (controllerTapeCount n k q) := by
  let extra := controllerExtraBlock n k q
  let route := controllerRouteBlock n k q
  let query := controllerCommandQuery n k q
  have offExtra (j : Fin 4) : extra j ∉ Set.range query := by
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change n + 8 + i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) + j.val at he
    have := i.isLt
    omega
  have offRoute : route 2 ∉ Set.range query := by
    rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change n + 8 + i.val = n + 2 at he
    omega
  refine LayerReplyTapes.ofQuery query (extra 0) (extra 1) (route 2)
    (offExtra 0) (offExtra 1) offRoute (extra.injective.ne (by decide)) ?_ ?_
  · intro h
    have he := congrArg Fin.val h
    change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0 = n + 2 at he
    omega
  · intro h
    have he := congrArg Fin.val h
    change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1 = n + 2 at he
    omega

private def controllerReplyBank (n k q : ℕ) (reply : Fin n) :
    LayerReplyTapes q (controllerTapeCount n k q) := by
  let extra := controllerExtraBlock n k q
  let route := controllerRouteBlock n k q
  let query := controllerReplyQuery n k q
  let pad := controllerSweepPad n k q
  refine LayerReplyTapes.ofQuery query (route 6) (extra 2) (pad reply) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change n + 8 + (k + 1 + 1) + i.val = n + 6 at he
    omega
  · rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change n + 8 + (k + 1 + 1) + i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 2 at he
    have := i.isLt
    omega
  · rintro ⟨i, hi⟩
    have he := congrArg Fin.val hi
    change n + 8 + (k + 1 + 1) + i.val = reply.val at he
    have := reply.isLt
    omega
  · intro h
    have he := congrArg Fin.val h
    change n + 6 = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 2 at he
    omega
  · intro h
    have he := congrArg Fin.val h
    change n + 6 = reply.val at he
    have := reply.isLt
    omega
  · intro h
    have he := congrArg Fin.val h
    change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 2 = reply.val at he
    have := reply.isLt
    omega

private theorem controllerRouteOutside (n k q : ℕ) (j : Fin 8) :
    controllerRouteBlock n k q j ∉ Set.range (controllerSweepPad n k q) := by
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change i.val = n + j.val at he
  have := i.isLt
  omega

private theorem controllerCommandPlacement (n k q : ℕ) :
    LayerControllerSweepPlacement (controllerCommandBank n k q) (controllerRouteBlock n k q)
      (controllerSweepPad n k q) := by
  refine ⟨controllerRouteOutside n k q, ?_, ?_, rfl⟩
  · intro j
    rintro ⟨i, he⟩
    have hi := i.isLt
    have hv := congrArg Fin.val he
    fin_cases j
    · change i.val = n + 8 + (k + 1) at hv
      omega
    · change i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0 at hv
      omega
    · change i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1 at hv
      omega
    · change i.val = n + 2 at hv
      omega
  · intro j
    rintro ⟨i, he⟩
    have hi := i.isLt
    have hv := congrArg Fin.val he
    change i.val = n + 8 + j.val at hv
    omega

private def controllerChildCopy (n k q : ℕ) (request : Fin n) :
    Fin 3 ↪ Fin (controllerTapeCount n k q) := by
  let pad := controllerSweepPad n k q
  let route := controllerRouteBlock n k q
  refine ⟨![pad request, route 7, route 3], List.nodup_ofFn.mp ?_⟩
  have hSeven : pad request ≠ route 7 :=
    fun he => controllerRouteOutside n k q 7 ⟨request, he⟩
  have hThree : pad request ≠ route 3 :=
    fun he => controllerRouteOutside n k q 3 ⟨request, he⟩
  have hRoute : route 7 ≠ route 3 := route.injective.ne (by decide)
  change ([pad request, route 7, route 3] : List (Fin (controllerTapeCount n k q))).Nodup
  simp [hSeven, hThree, hRoute, List.nodup_cons]

private def controllerPublication (n k q : ℕ) (reply : Fin n) :
    Fin 3 ↪ Fin (controllerTapeCount n k q) := by
  let pad := controllerSweepPad n k q
  let route := controllerRouteBlock n k q
  let extra := controllerExtraBlock n k q
  refine ⟨![route 4, pad reply, extra 3], List.nodup_ofFn.mp ?_⟩
  have hRoute : route 4 ≠ pad reply :=
    fun he => controllerRouteOutside n k q 4 ⟨reply, he.symm⟩
  have hExtra : route 4 ≠ extra 3 := by
    intro he
    have h := congrArg Fin.val he
    change n + 4 = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 3 at h
    omega
  have hPad : pad reply ≠ extra 3 := by
    intro he
    have h := congrArg Fin.val he
    change reply.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 3 at h
    have := reply.isLt
    omega
  change ([route 4, pad reply, extra 3] : List (Fin (controllerTapeCount n k q))).Nodup
  simp [hRoute, hExtra, hPad, List.nodup_cons]

private theorem controllerTallySeparate (n k q : ℕ) :
    let tape := controllerRouteBlock n k q 4
    let bank := controllerCommandBank n k q
    let route := layerValueRoute (layerControllerValueTapes (controllerRouteBlock n k q))
    tape ≠ bank.registers 0 ∧ tape ≠ bank.registers 1 ∧
      ¬ LayerControllerBlankTape bank route tape := by
  intro tape bank route
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv := congrArg Fin.val h
    change n + 4 = n + 8 + (k + 1) at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    change n + 4 = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0 at hv
    omega
  · rintro (h | ⟨i, h⟩ | ⟨i, _, h⟩)
    · have hv := congrArg Fin.val h
      change n + 4 = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1 at hv
      omega
    · have hv := congrArg Fin.val h
      change n + 4 = n + 8 + i.val at hv
      omega
    · have hv := congrArg Fin.val h
      change n + 4 = n + i.val at hv
      have := i.isLt
      omega



/-- Outside the sweep, only the controller state and the retained request carry words. -/
private def controllerOuterWord {n k q : ℕ} (r : LayerControllerRegisters)
    (i : Fin (controllerTapeCount n k q)) : List Bool :=
  if i.val = n + 2 then encSilentOption encNextLayerState r.state
  else if i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) then encLayerSweepRequest r.request
  else []

/-- Both query prefixes wait one cell to the right of the origin. -/
private def controllerOuterHead {n k q : ℕ} (i : Fin (controllerTapeCount n k q)) : ℤ :=
  if i.val = n + 8 + (k + 1) ∨ i.val = n + 8 + (k + 1 + 1) + (q + 1) then 1 else 0

private structure CompiledLayerControllerWorkspace {core capacity : ℕ} {S : Type} (k q : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (width : ℕ)
    (cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input)
    (regs : LayerControllerRegisters) : Prop where
  sweep : LayerSweepWorkspaceOn layout (controllerSweepPad (core + 2 + 4 + capacity + 1 + 1) k q)
    marker width cfg
  outer : ∀ (i : Fin (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)),
    i ∉ Set.range (controllerSweepPad (core + 2 + 4 + capacity + 1 + 1) k q) →
    let n := core + 2 + 4 + capacity + 1 + 1
    cfg.tapes.workTapes i = tapeOfList (controllerOuterWord (n := n) (k := k) (q := q) regs i) ∧
      cfg.tapes.workTapePos i = controllerOuterHead (n := n) (k := k) (q := q) i

private theorem controllerSweepPad_notMem {n k q : ℕ} {i : Fin (controllerTapeCount n k q)}
    (hi : n ≤ i.val) : i ∉ Set.range (controllerSweepPad n k q) := by
  rintro ⟨j, hj⟩
  have he : j.val = i.val := congrArg Fin.val hj
  exact (not_lt_of_ge (he ▸ hi)) j.isLt

private theorem CompiledLayerControllerWorkspace.blank_at {core capacity k q : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker width cfg regs) :
    let n := core + 2 + 4 + capacity + 1 + 1
    ∀ i : Fin (controllerTapeCount n k q), n ≤ i.val → i.val ≠ n + 2 →
      i.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) →
      cfg.tapes.workTapes i = tapeOfList [] := by
  intro n i hi hstate hcontext
  rw [(ready.outer i (controllerSweepPad_notMem hi)).1]
  change tapeOfList (if i.val = n + 2 then _ else
    if i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) then _ else []) = _
  rw [ite_eq_right hstate, ite_eq_right hcontext]

private theorem CompiledLayerControllerWorkspace.origin_at {core capacity k q : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker width cfg regs) :
    let n := core + 2 + 4 + capacity + 1 + 1
    ∀ i : Fin (controllerTapeCount n k q), n ≤ i.val → i.val ≠ n + 8 + (k + 1) →
      i.val ≠ n + 8 + (k + 1 + 1) + (q + 1) → cfg.tapes.workTapePos i = 0 := by
  intro n i hi hcmd hreply
  rw [(ready.outer i (controllerSweepPad_notMem hi)).2]
  change (if i.val = n + 8 + (k + 1) ∨
    i.val = n + 8 + (k + 1 + 1) + (q + 1) then (1 : ℤ) else 0) = 0
  rw [ite_eq_right (not_or.mpr ⟨hcmd, hreply⟩)]

private theorem CompiledLayerControllerWorkspace.ready {core capacity k q : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {regs : LayerControllerRegisters}
    (hReady : CompiledLayerControllerWorkspace k q layout marker width cfg regs) :
    let n := core + 2 + 4 + capacity + 1 + 1
    LayerControllerWorkspaceReady layout (controllerSweepPad n k q)
      (controllerCommandBank n k q) (controllerRouteBlock n k q) marker width cfg regs := by
  intro n
  let bank := controllerCommandBank n k q
  let tapes := controllerRouteBlock n k q
  let route := layerValueRoute (layerControllerValueTapes tapes)
  have hPlace := controllerCommandPlacement n k q
  obtain ⟨hInput, hOutput⟩ := hReady.sweep.inputOutput
  refine ⟨⟨⟨hInput, hOutput, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, hReady.sweep, ?_⟩
  · intro j
    fin_cases j
    · exact hReady.blank_at (bank.registers 0)
        (show n ≤ n + 8 + (k + 1) by omega)
        (show n + 8 + (k + 1) ≠ n + 2 by omega) (by change n + 8 + (k + 1) ≠ _; omega)
    · change cfg.tapes.workTapes (bank.registers 1) = _
      rw [(hReady.outer (bank.registers 1) (hPlace.registerOutside 1)).1]
      change tapeOfList (if n + 8 + (k + 1 + 1) + (q + 1 + 1) = n + 2 then _ else
        if n + 8 + (k + 1 + 1) + (q + 1 + 1) = n + 8 + (k + 1 + 1) + (q + 1 + 1)
          then _ else []) = _
      rw [ite_eq_right (by omega), ite_eq_left rfl]
      rfl
    · exact hReady.blank_at (bank.registers 2)
        (by change n ≤ n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1; omega)
        (by change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1 ≠ n + 2; omega)
        (by change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1 ≠ _; omega)
    · change cfg.tapes.workTapes (bank.registers 3) = _
      rw [(hReady.outer (bank.registers 3) (hPlace.registerOutside 3)).1]
      change tapeOfList (if n + 2 = n + 2 then _ else _) = _
      rw [ite_eq_left rfl]
      rfl
  · intro j
    fin_cases j
    · change cfg.tapes.workTapePos (bank.registers 0) = _
      rw [(hReady.outer (bank.registers 0) (hPlace.registerOutside 0)).2]
      change (if n + 8 + (k + 1) = n + 8 + (k + 1) ∨ _ then (1 : ℤ) else 0) = 1
      simp
    · exact hReady.origin_at (bank.registers 1)
        (by change n ≤ n + 8 + (k + 1 + 1) + (q + 1 + 1); omega)
        (by change n + 8 + (k + 1 + 1) + (q + 1 + 1) ≠ _; omega)
        (by change n + 8 + (k + 1 + 1) + (q + 1 + 1) ≠ _; omega)
    · exact hReady.origin_at (bank.registers 2)
        (by change n ≤ n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1; omega)
        (by change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1 ≠ _; omega)
        (by change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1 ≠ _; omega)
    · exact hReady.origin_at (bank.registers 3) (Nat.le_add_right _ _)
        (show n + 2 ≠ n + 8 + (k + 1) by omega)
        (show n + 2 ≠ n + 8 + (k + 1 + 1) + (q + 1) by omega)
  · intro i
    have hi := i.isLt
    have h := hReady.blank_at (bank.query i.castSucc)
      (show n ≤ n + 8 + i.val by omega) (show n + 8 + i.val ≠ n + 2 by omega)
      (show n + 8 + i.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) by omega)
    exact h.trans tapeOfList_nil
  · intro i
    have hi := i.isLt
    exact hReady.origin_at (bank.query i.castSucc)
      (show n ≤ n + 8 + i.val by omega) (show n + 8 + i.val ≠ n + 8 + (k + 1) by omega)
      (show n + 8 + i.val ≠ n + 8 + (k + 1 + 1) + (q + 1) by omega)
  · intro i hi
    have hv := i.isLt
    have hn : i.val ≠ 2 := fun he => hi (Fin.ext he)
    exact (hReady.blank_at (route i) (show n ≤ n + i.val by omega)
      (show n + i.val ≠ n + 2 by omega)
      (show n + i.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) by omega)).trans tapeOfList_nil
  · intro i
    have hi := i.isLt
    exact hReady.origin_at (route i)
      (show n ≤ n + i.val by omega) (show n + i.val ≠ n + 8 + (k + 1) by omega)
      (show n + i.val ≠ n + 8 + (k + 1 + 1) + (q + 1) by omega)
  · intro i h
    have hi := i.isLt
    refine ⟨hReady.blank_at (tapes i) (show n ≤ n + i.val by omega)
      (show n + i.val ≠ n + 2 by omega)
      (show n + i.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) by omega),
      hReady.origin_at (tapes i) (show n ≤ n + i.val by omega)
        (show n + i.val ≠ n + 8 + (k + 1) by omega)
        (show n + i.val ≠ n + 8 + (k + 1 + 1) + (q + 1) by omega)⟩


/-- Initialize the outer controller around the nested sweep's unloaded request tapes. -/
private noncomputable def compiledLayerControllerEntry {core capacity : ℕ} (k q : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (regs : LayerControllerRegisters) :
    AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)
      Bool Bool Unit input :=
  let n := core + 2 + 4 + capacity + 1 + 1
  let nested := appendLayerTallyTape (layerSweepLoadEntry (capacity := capacity) layout
    (fun _ => [])) marker
  nested.embedTapes (controllerSweepPad n k q)
    (fun i => tapeOfList (controllerOuterWord (n := n) (k := k) (q := q) regs i))
    (controllerOuterHead (n := n) (k := k) (q := q))

private theorem compiledLayerControllerEntry_ready {core capacity : ℕ} (k q : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (regs : LayerControllerRegisters)
    (width : ℕ) :
    CompiledLayerControllerWorkspace k q layout marker width
      (compiledLayerControllerEntry (input := input) (capacity := capacity) k q layout marker regs)
      regs := by
  let n := core + 2 + 4 + capacity + 1 + 1
  let pad := controllerSweepPad n k q
  let nested := appendLayerTallyTape (layerSweepLoadEntry (capacity := capacity) (input := input)
    layout (fun _ => [])) marker
  let cells (i : Fin (controllerTapeCount n k q)) :=
    tapeOfList (controllerOuterWord (n := n) (k := k) (q := q) regs i)
  let heads := controllerOuterHead (n := n) (k := k) (q := q)
  let cfg := nested.embedTapes pad cells heads
  refine ⟨LayerSweepWorkspaceOn.of_embedding layout pad marker width nested cfg cells heads
    rfl rfl ⟨fun _ => [], fun _ => Nat.zero_le _, rfl⟩, ?_⟩
  intro i hi
  exact ⟨embed_workTapes_of_notMem_range pad nested.tapes cells heads hi,
    embed_workTapePos_of_notMem_range pad nested.tapes cells heads hi⟩

/-- Routing and packet unpacking leave the query blocks and extra tapes unmodified. -/
private theorem controllerChildLoad_outside {n k q : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg (controllerTapeCount n k q) Bool Bool S input)
    (command : LayerChildCommand) (i : Fin (controllerTapeCount n k q)) (hi : n + 8 ≤ i.val) :
    let tapes := controllerRouteBlock n k q
    let route := layerValueRoute (layerControllerValueTapes tapes)
    let entry := layerCommandHandlerEntry route (some (.child command)) cfg
    let bank := layerControllerChildPacketTapes tapes
    layerChildCallCells bank command entry.tapes.workTapes i = cfg.tapes.workTapes i ∧
      entry.tapes.workTapePos i = cfg.tapes.workTapePos i := by
  intro tapes route entry bank
  have hSep : i ∉ Set.range route := by
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change n + j.val = i.val at he
    have := j.isLt
    omega
  have hWord : i ≠ bank 0 := by
    intro h
    have he := congrArg Fin.val h
    change i.val = n + 6 at he
    omega
  have hRequest : i ≠ bank 1 := by
    intro h
    have he := congrArg Fin.val h
    change i.val = n + 7 at he
    omega
  obtain ⟨_, hKeep⟩ := layerCommandHandlerEntry_tapes route (some (.child command)) cfg
  refine ⟨?_, (hKeep i hSep).2⟩
  rw [layerChildCallCells, Function.update_of_ne hRequest, Function.update_of_ne hWord]
  exact (hKeep i hSep).1

private theorem compiledLayerControllerChild_placements {core capacity k q : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker width cfg regs)
    (command : LayerChildCommand) :
    let n := core + 2 + 4 + capacity + 1 + 1
    ∀ (status reply : Fin n), status ≠ reply →
      let pad := controllerSweepPad n k q
      let tapes := controllerRouteBlock n k q
      let route := layerValueRoute (layerControllerValueTapes tapes)
      let entry := layerCommandHandlerEntry route (some (.child command)) cfg
      let bank := layerControllerChildPacketTapes tapes
      let r := controllerReplyBank n k q reply
      let pub := controllerPublication n k q reply
      let loaded := layerChildCallCells bank command entry.tapes.workTapes
      LayerChildReplyPlacement pad bank reply r loaded entry.tapes.workTapePos ∧
        LayerChildPublicationPlacement pad pub (r.registers 3) (pad status)
          loaded entry.tapes.workTapePos := by
  intro n status reply hSep pad tapes route entry bank r pub loaded
  have hWork (i : Fin (controllerTapeCount n k q)) (hi : n + 8 ≤ i.val)
      (hc : i.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1)) :
      loaded i = tapeOfList [] := by
    have hState : i.val ≠ n + 2 := by omega
    exact (controllerChildLoad_outside cfg command i hi).1.trans
      (ready.blank_at i (by omega) hState hc)
  have hOrigin (i : Fin (controllerTapeCount n k q)) (hi : n + 8 ≤ i.val)
      (hCmd : i.val ≠ n + 8 + (k + 1)) (hReply : i.val ≠ n + 8 + (k + 1 + 1) + (q + 1)) :
      entry.tapes.workTapePos i = 0 :=
    (controllerChildLoad_outside cfg command i hi).2.trans
      (ready.origin_at i (by omega) hCmd hReply)
  have hScratch (i : Fin (controllerTapeCount n k q)) (offset : ℕ) (ho : 0 < offset)
      (hi : i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) + offset) :
      i ∉ Set.range pad ∧ loaded i = tapeOfList [] ∧ entry.tapes.workTapePos i = 0 :=
    ⟨controllerSweepPad_notMem (by omega), hWork i (by omega) (by omega),
      hOrigin i (by omega) (by omega) (by omega)⟩
  have hHeader : entry.tapes.workTapePos (r.registers 0) = 1 := by
    have hr : n + 8 ≤ (r.registers 0).val := by
      change n + 8 ≤ n + 8 + (k + 1 + 1) + (q + 1)
      omega
    rw [(controllerChildLoad_outside cfg command (r.registers 0) hr).2,
      (ready.outer _ (controllerSweepPad_notMem (by omega))).2]
    change (if n + 8 + (k + 1 + 1) + (q + 1) = n + 8 + (k + 1) ∨
      n + 8 + (k + 1 + 1) + (q + 1) = n + 8 + (k + 1 + 1) + (q + 1)
      then (1 : ℤ) else 0) = 1
    simp
  have hEntry := layerChildController_entryTapes tapes command cfg ready.ready.scratch
  obtain ⟨hReplyOutside, hReplyBlank, hReplyOrigin⟩ :=
    hScratch _ 2 (by decide) (show (r.registers 2).val = _ from rfl)
  obtain ⟨hPubOutside, hPubBlank, hPubOrigin⟩ :=
    hScratch _ 3 (by decide) (show (pub 2).val = _ from rfl)
  refine ⟨⟨rfl, rfl, controllerRouteOutside n k q 6, (hEntry 6).2, ?_, ?_,
    hHeader, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, ⟨reply, rfl⟩, ?_,
    controllerRouteOutside n k q 4, ?_, (hEntry 4).2, ?_, ?_, ?_⟩⟩
  · exact controllerSweepPad_notMem (show n ≤ n + 8 + (k + 1 + 1) + (q + 1) by omega)
  · exact hWork _ (show n + 8 ≤ n + 8 + (k + 1 + 1) + (q + 1) by omega)
      (show n + 8 + (k + 1 + 1) + (q + 1) ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) by omega)
  · exact hReplyOutside
  · exact hReplyBlank
  · exact hReplyOrigin
  · intro i
    exact controllerSweepPad_notMem (show n ≤ n + 8 + (k + 1 + 1) + i.val by omega)
  · intro i
    have hi := i.isLt
    exact (hWork _ (show n + 8 ≤ n + 8 + (k + 1 + 1) + i.val by omega)
      (show n + 8 + (k + 1 + 1) + i.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) by omega)).trans
        tapeOfList_nil
  · intro i
    have hi := i.isLt
    exact hOrigin _ (show n + 8 ≤ n + 8 + (k + 1 + 1) + i.val by omega)
      (show n + 8 + (k + 1 + 1) + i.val ≠ n + 8 + (k + 1) by omega)
      (show n + 8 + (k + 1 + 1) + i.val ≠ n + 8 + (k + 1 + 1) + (q + 1) by omega)
  · exact pad.injective.ne hSep
  · change layerChildCallCells bank command entry.tapes.workTapes (tapes 4) = _
    rw [layerChildCallCells,
      Function.update_of_ne (show tapes 4 ≠ bank 1 from
        tapes.injective.ne (by decide : (4 : Fin 8) ≠ 7)),
      Function.update_of_ne (show tapes 4 ≠ bank 0 from
        tapes.injective.ne (by decide : (4 : Fin 8) ≠ 6))]
    exact (hEntry 4).1
  · exact hPubOutside
  · exact hPubBlank
  · exact hPubOrigin

/-- The controller's concrete packet tapes execute a compiled sweep on the supplied
request, with its tape bound and clock propagated through the routing prefix. -/
private theorem compiledLayerControllerChild_raw {core capacity k q : ℕ} {S T : Type} [Finite S]
    {layout : ReplayVisitLayout core} {marker : List Bool} {workspaceWidth : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool T input}
    {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker workspaceWidth cfg regs)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (command : LayerChildCommand) (incoming : Fin 6 → List Bool)
    (sweepClock width radius : ℕ)
    (hHeads : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hPrior : (incoming 5).length ≤ width)
    (hPacket : (layerChildControllerPacketWord command).length ≤ width) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let pad := controllerSweepPad n k q
    let tapes := controllerRouteBlock n k q
    let route := layerValueRoute (layerControllerValueTapes tapes)
    let entry := layerCommandHandlerEntry route (some (.child command)) cfg
    let bank := layerControllerChildPacketTapes tapes
    let slot := layerAppendEmbedding _ (layerSweepEntryDestination layout capacity 5)
    let copy := controllerChildCopy n k q slot
    let prepared := Function.update incoming 5 (encLayerSweepRequest command.request)
    let start := Sequential.start sweep
      (appendLayerTallyTape (layerSweepLoadEntry (capacity := capacity) (input := input)
        layout prepared) marker)
    sweep.HaltsWithin sweepClock start →
    (∀ trace out, sweep.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    NativeLayerChildCallSpec layout pad bank copy sweep input command incoming marker
      entry.tapes.workTapes entry.tapes.workTapePos sweepClock width radius := by
  intro n pad tapes route entry bank slot copy prepared start hSweep hRadius
  have hReady := ready.ready
  have hw := layerChildController_entryTapes tapes command cfg hReady.scratch
  have hOutside (j : Fin 4) : bank j ∉ Set.range pad :=
    controllerRouteOutside n k q (![6, 7, 2, 3] j)
  have hPos : entry.tapes.workTapePos = cfg.tapes.workTapePos :=
    layerCommandHandlerEntry_heads_eq route (some (.child command)) cfg hReady.registers.routeOrigin
  refine nativeLayerChildCall_correct layout pad bank copy hOutside rfl rfl rfl sweep command
    incoming marker entry.tapes.workTapes entry.tapes.workTapePos sweepClock width radius
    ?_ ?_ (hw 6).1 (hw 7).1 (hw 2).1 (hw 3).1 hPrior hPacket hSweep hRadius
  · rw [hPos]
    exact hHeads
  · intro j
    fin_cases j
    · exact (hw 6).2
    · exact (hw 7).2
    · exact (hw 2).2
    · exact (hw 3).2


/-- The next live command has the same outer tape layout, with its new state in
the command register. The nested sweep may hold different bounded scratch words. -/
private theorem CompiledLayerControllerWorkspace.resume {core capacity k q : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {out : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool T input}
    {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker width cfg regs)
    (next : Option (NextLayerState ℕ)) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let pad := controllerSweepPad n k q
    let state := controllerRouteBlock n k q 2
    LayerSweepWorkspaceOn layout pad marker width out →
    out.tapes.workTapes state = tapeOfList (encSilentOption encNextLayerState next) →
    out.tapes.workTapePos state = 0 →
    (∀ i ∉ Set.range pad, i ≠ state →
      out.tapes.workTapes i = cfg.tapes.workTapes i ∧
        out.tapes.workTapePos i = cfg.tapes.workTapePos i) →
    CompiledLayerControllerWorkspace k q layout marker width out ⟨regs.request, next⟩ := by
  intro n pad state hSweep hWritten hOrigin hKeep
  refine ⟨hSweep, ?_⟩
  intro i hi
  by_cases hState : i = state
  · subst i
    refine ⟨hWritten.trans ?_, hOrigin.trans ?_⟩
    · change _ = tapeOfList (if n + 2 = n + 2 then _ else _)
      rw [ite_eq_left rfl]
    · change (0 : ℤ) = if n + 2 = n + 8 + (k + 1) ∨
        n + 2 = n + 8 + (k + 1 + 1) + (q + 1) then 1 else 0
      rw [ite_eq_right (by omega)]
  · obtain ⟨hw, hp⟩ := hKeep i hi hState
    obtain ⟨oldWord, oldHead⟩ := ready.outer i hi
    have hn : i.val ≠ n + 2 := fun he => hState (Fin.ext he)
    refine ⟨hw.trans (oldWord.trans ?_), hp.trans oldHead⟩
    change tapeOfList (if i.val = n + 2 then _ else _) =
      tapeOfList (if i.val = n + 2 then _ else _)
    rw [ite_eq_right hn, ite_eq_right hn]

/-- View the controller after erasing its result word. The erasure preserves the head. -/
private def clearLayerControllerTally {m : ℕ} {S : Type} (tally : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) : AuxPDA.Cfg m Bool Bool S input :=
  { cfg with tapes := { cfg.tapes with
      workTapes := Function.update cfg.tapes.workTapes tally (tapeOfList []) } }

private theorem clearLayerControllerTally_eq_self {m : ℕ} {S : Type} (tally : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input)
    (hBlank : cfg.tapes.workTapes tally = tapeOfList []) :
    clearLayerControllerTally tally cfg = cfg := by
  unfold clearLayerControllerTally
  rw [← hBlank, Function.update_eq_self]

open MultiTapeTM in
/-- Erase a word at its origin while keeping all other tapes and heads in place. -/
private theorem runsBetween_clearLayerControllerTally {m : ℕ} {S : Type} (tally : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool)
    (hWord : cfg.tapes.workTapes tally = tapeOfList word)
    (hOrigin : cfg.tapes.workTapePos tally = 0) :
    let clock := 3 * (word.length + 1) + 3
    RunsBetween (clearWorkTapes Bool [tally]) (cfg.tapes.withState (none : Option Unit))
      ((clearLayerControllerTally tally cfg).tapes.withState none) clock (m * (clock + 1)) := by
  intro clock
  let tm := clearWorkTapes Bool [tally]
  have hClear := runsBetween_clearWorkTapes [tally] (by simp)
    (cfg.tapes.withState (none : Option Unit)) (fun _ => word) (fun _ => 0) (fun _ => 0)
    (by
      intro i hi
      have he := List.mem_singleton.mp hi
      subst i
      change cfg.tapes.workTapes tally = _
      simpa only [sub_zero] using hWord)
    (by
      intro i hi
      have he := List.mem_singleton.mp hi
      subst i
      change cfg.tapes.workTapePos tally = _
      simpa only [Nat.cast_zero, add_zero] using hOrigin)
    (fun _ _ => Nat.zero_le _)
  have hTape (i : Fin m) : (if i ∈ [tally] then (fun _ => none) else cfg.tapes.workTapes i) =
      (clearLayerControllerTally tally cfg).tapes.workTapes i := by
    by_cases h : i = tally
    · subst i
      simp [clearLayerControllerTally, tapeOfList_nil]
    · simp [clearLayerControllerTally, h]
  have hHead (i : Fin m) : (if i ∈ [tally] then 0 else cfg.tapes.workTapePos i) =
      cfg.tapes.workTapePos i := by
    by_cases h : i = tally
    · subst i
      simp [hOrigin]
    · simp [h]
  have he : 0 + 2 + 3 * (word.length + 1) + 1 = clock := by
    dsimp only [clock]
    omega
  apply RunsBetween.of_runFrom
  have hData := hClear.1
  change tm.runFrom ((cfg.tapes.withState (none : Option Unit)).withState (some tm.q₀))
    (0 + 2 + 3 * (word.length + 1) + 1) = _ at hData
  rw [← he, hData]
  exact Cfg.ext rfl rfl (funext hTape) (funext hHead) rfl

open MultiTapeTM in
private noncomputable def clearLayerControllerTallyAux {m : ℕ} (tally : Fin m) :=
  ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic (clearWorkTapes Bool [tally]))

/-- A completed layer leaves the previous context and the nested sweep ready for reuse.
Only its tagged tally needs to be cleared before the next request is installed. -/
private structure CompiledLayerControllerCompletion {core capacity k q : ℕ} {S : Type}
    (layout : ReplayVisitLayout core) (marker : List Bool) (width : ℕ)
    (cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)
      Bool Bool S input) (context : LayerSweepRequest) : Prop where
  tally_origin :
    cfg.tapes.workTapePos (controllerRouteBlock (core + 2 + 4 + capacity + 1 + 1) k q 4) = 0
  cleared : let tally := controllerRouteBlock (core + 2 + 4 + capacity + 1 + 1) k q 4
    CompiledLayerControllerWorkspace k q layout marker width
      (clearLayerControllerTally tally cfg) ⟨context, none⟩

/-- Value commands retain the concrete layout once their tally tape is cleared.
For an ordinary advance that tape is already blank. -/
private theorem CompiledLayerControllerWorkspace.resumeValue {core capacity k q : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {out : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool T input}
    {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker width cfg regs)
    (next : Option (NextLayerState ℕ)) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let pad := controllerSweepPad n k q
    let tapes := controllerRouteBlock n k q
    LayerSweepWorkspaceOn layout pad marker width out →
    out.tapes.workTapes (tapes 2) = tapeOfList (encSilentOption encNextLayerState next) →
    out.tapes.workTapePos (tapes 2) = 0 →
    out.tapes.workTapePos = cfg.tapes.workTapePos →
    (∀ i, i ≠ tapes 2 → i ≠ tapes 4 → out.tapes.workTapes i = cfg.tapes.workTapes i) →
    CompiledLayerControllerWorkspace k q layout marker width
      (clearLayerControllerTally (tapes 4) out) ⟨regs.request, next⟩ := by
  intro n pad tapes hSweep hState hOrigin hHead hOther
  have hPlace := controllerCommandPlacement n k q
  have hClear : LayerSweepWorkspaceOn layout pad marker width
      (clearLayerControllerTally (tapes 4) out) := by
    refine hSweep.congr (Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl) rfl
    change Function.update out.tapes.workTapes (tapes 4) (tapeOfList []) (pad i) = _
    exact Function.update_of_ne (fun he => hPlace.routeOutside 4 ⟨i, he⟩) _ _
  have hWritten : (clearLayerControllerTally (tapes 4) out).tapes.workTapes (tapes 2) =
      tapeOfList (encSilentOption encNextLayerState next) := by
    rw [clearLayerControllerTally]
    change Function.update _ _ _ _ = _
    rw [Function.update_of_ne (tapes.injective.ne (by decide : (2 : Fin 8) ≠ 4)), hState]
  refine ready.resume next hClear hWritten hOrigin ?_
  intro i _ hi
  refine ⟨?_, congrFun hHead i⟩
  change Function.update _ _ _ i = _
  by_cases ht : i = tapes 4
  · subst i
    rw [Function.update_self]
    exact (ready.ready.scratch 4 (by decide)).1.symm
  · rw [Function.update_of_ne ht]
    exact hOther i hi ht

private theorem CompiledLayerControllerCompletion.finish {core capacity k q : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {context : LayerSweepRequest}
    (h : CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
      layout marker width cfg context) :
    CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
      layout marker width (Loop.finish cfg) context := by
  exact ⟨h.tally_origin, h.cleared.sweep.congr rfl rfl, h.cleared.outer⟩

/-- Loaded words and the reset marker do not change the one-cell framing origins. -/
private theorem layerSweepEntry_headRadius {core capacity : ℕ} (layout : ReplayVisitLayout core)
    (words : Fin 6 → List Bool) (marker : List Bool) (radius : ℕ) (hRadius : 1 ≤ radius)
    (hLayout : ∀ i, |layout.origin i| ≤ (radius : ℤ)) :
    ∀ i : Fin (core + 2 + 4 + capacity + 1 + 1),
      |(appendLayerTallyTape (layerSweepLoadEntry (input := input) layout words)
        marker).tapes.workTapePos i| ≤ (radius : ℤ) := by
  intro i
  apply appendLayerTallyTape_abs_workTapePos_le
  change ∀ i, |((⟨0, 0, 0, [], 0, 0⟩ : LayerSweepRequest).initialCfg (input := input)
    (capacity := capacity) (S := Unit) layout).tapes.workTapePos i| ≤ (radius : ℤ)
  intro j
  apply appendLayerTallyTape_abs_workTapePos_le
  let lift := layerReplayTapes core capacity
  let framingTape := layerFrameLayout (core + 2) capacity 0
  intro p
  dsimp only [initialNativeLayerScan, AuxPDA.Cfg.embedTapes]
  change |(embed lift (initialReplayCfg (input := input) (S := Unit) layout 0 []).tapes _
    (fun v => if v = framingTape then 1 else 0)).workTapePos p| ≤ _
  by_cases hp : p ∈ Set.range lift
  · obtain ⟨v, rfl⟩ := hp
    rw [embed_workTapePos_embed]
    change |if v ∈ layout.scratch then layout.origin v else 0| ≤ _
    split
    · exact hLayout v
    · rw [abs_zero]
      exact Int.natCast_nonneg _
  · rw [embed_workTapePos_of_notMem_range _ _ _ _ hp]
    split
    · rw [abs_one]
      exact Int.ofNat_le.mpr hRadius
    · rw [abs_zero]
      exact Int.natCast_nonneg _

/-- A ready controller keeps every work head within the sweep entry's radius. -/
private theorem CompiledLayerControllerWorkspace.headRadius {core capacity k q : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker width cfg regs)
    (radius : ℕ) (hRadius : 1 ≤ radius) (hLayout : ∀ i, |layout.origin i| ≤ (radius : ℤ))
    (i : Fin (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)) :
    |cfg.tapes.workTapePos i| ≤ (radius : ℤ) := by
  let n := core + 2 + 4 + capacity + 1 + 1
  let pad := controllerSweepPad n k q
  by_cases hi : i ∈ Set.range pad
  · obtain ⟨j, rfl⟩ := hi
    obtain ⟨words, _, he⟩ := ready.sweep
    have hp := congrArg (fun c => c.tapes.workTapePos j) he
    change cfg.tapes.workTapePos (pad j) = _ at hp
    rw [hp]
    exact layerSweepEntry_headRadius layout words marker radius hRadius hLayout j
  · rw [(ready.outer i hi).2]
    unfold controllerOuterHead
    split
    · rw [abs_one]
      exact Int.ofNat_le.mpr hRadius
    · rw [abs_zero]
      exact Int.natCast_nonneg _

/-- The command query and child sweep use independent clocks and head bounds. -/
private structure LayerControllerIterationBudget where
  commandClock : ℕ
  commandSpace : ℕ
  wordWidth : ℕ
  sweepClock : ℕ
  sweepRadius : ℕ
  replyClock : ℕ
  replySpace : ℕ
  replyWidth : ℕ

private def LayerControllerIterationBudget.prefixClock (b : LayerControllerIterationBudget) : ℕ :=
  b.commandClock + layerQueryPadding b.wordWidth + (8 * b.wordWidth + 30 + 1)

private def LayerControllerIterationBudget.childClock (b : LayerControllerIterationBudget) : ℕ :=
  (9 * b.wordWidth + 28) + ((6 * b.wordWidth + 16) + b.sweepClock) +
    (max (b.replyClock + layerQueryPadding b.replyWidth) 1 + 1) +
    (6 * b.replyWidth + 23) + layerChildControllerResetClock b.wordWidth b.replyWidth

private def LayerControllerIterationBudget.clock (b : LayerControllerIterationBudget) : ℕ :=
  b.prefixClock + max (23 * b.wordWidth + 46) b.childClock

private def LayerControllerIterationBudget.prefixSpan (b : LayerControllerIterationBudget)
    (m k : ℕ) : ℕ :=
  b.sweepRadius + max (b.commandSpace + (m - (k + 1 + 1)) + layerQueryPadding b.wordWidth)
    (8 * b.wordWidth + 30)

private def LayerControllerIterationBudget.childSpan (b : LayerControllerIterationBudget)
    (m q : ℕ) : ℕ :=
  b.sweepRadius + max (9 * b.wordWidth + 28) (6 * b.wordWidth + 16) + b.replySpace +
    (m - (q + 1 + 1)) + layerQueryPadding b.replyWidth + (6 * b.replyWidth + 23) +
    layerChildControllerResetClock b.wordWidth b.replyWidth

private def LayerControllerIterationBudget.span (b : LayerControllerIterationBudget)
    (m k q : ℕ) : ℕ :=
  max (b.prefixSpan m k) (max (b.sweepRadius + (23 * b.wordWidth + 46)) (b.childSpan m q))

/-- Specialize the uniform machine clocks and logarithmic widths to the input length. -/
private def layerControllerBudgetAt (commandClock sweepClock replyClock : ℕ → ℕ)
    (commandFactor wordFactor sweepFactor replyFactor replyWordFactor n : ℕ) :
    LayerControllerIterationBudget :=
  let L := n.log2 + 1
  ⟨commandClock n, commandFactor * L, wordFactor * L, sweepClock n,
    sweepFactor * L, replyClock n, replyFactor * L, replyWordFactor * L⟩

private theorem layerControllerBudgetAt_clock_polynomiallyBounded
    (commandClock sweepClock replyClock : ℕ → ℕ)
    (commandFactor wordFactor sweepFactor replyFactor replyWordFactor : ℕ)
    (hc : Cslib.PolynomiallyBounded commandClock)
    (hs : Cslib.PolynomiallyBounded sweepClock)
    (hr : Cslib.PolynomiallyBounded replyClock) :
    Cslib.PolynomiallyBounded (fun n =>
      (layerControllerBudgetAt commandClock sweepClock replyClock commandFactor wordFactor
        sweepFactor replyFactor replyWordFactor n).clock) := by
  let factor := 1000 * (wordFactor + replyWordFactor + 1)
  apply (((hc.add hs).add hr).add
    (Cslib.polynomiallyBounded_mul_log2_add_one factor)).mono_of_le
  intro n
  let L := n.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hWidth : max (wordFactor * L) (replyWordFactor * L) ≤
      wordFactor * L + replyWordFactor * L :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hReply : max (replyClock n + 96 * (replyWordFactor * L + 1)) 1 ≤
      replyClock n + 96 * (replyWordFactor * L + 1) + 1 :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  change (commandClock n + 96 * (wordFactor * L + 1) + (8 * (wordFactor * L) + 30 + 1)) +
    max (23 * (wordFactor * L) + 46)
      ((9 * (wordFactor * L) + 28) + ((6 * (wordFactor * L) + 16) + sweepClock n) +
        (max (replyClock n + 96 * (replyWordFactor * L + 1)) 1 + 1) +
        (6 * (replyWordFactor * L) + 23) +
        (26 * max (wordFactor * L) (replyWordFactor * L) + 42)) ≤
    commandClock n + sweepClock n + replyClock n + factor * L
  have hf : factor * L = 1000 * (wordFactor * L + replyWordFactor * L + L) := by
    simp only [factor, Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  rw [hf]
  omega

private theorem layerControllerBudgetAt_span_le
    (commandClock sweepClock replyClock : ℕ → ℕ)
    (commandFactor wordFactor sweepFactor replyFactor replyWordFactor n m k q : ℕ) :
    (layerControllerBudgetAt commandClock sweepClock replyClock commandFactor wordFactor
      sweepFactor replyFactor replyWordFactor n).span m k q ≤
      1000 * (m + commandFactor + wordFactor + sweepFactor + replyFactor + replyWordFactor + 1) *
        (n.log2 + 1) := by
  let L := n.log2 + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hm : m ≤ m * L := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m hL
  have hCmd : m - (k + 1 + 1) ≤ m * L := (Nat.sub_le _ _).trans hm
  have hReply : m - (q + 1 + 1) ≤ m * L := (Nat.sub_le _ _).trans hm
  have hWidth : max (wordFactor * L) (replyWordFactor * L) ≤
      wordFactor * L + replyWordFactor * L :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  change max (sweepFactor * L + max (commandFactor * L + (m - (k + 1 + 1)) +
        96 * (wordFactor * L + 1)) (8 * (wordFactor * L) + 30))
      (max (sweepFactor * L + (23 * (wordFactor * L) + 46))
        (sweepFactor * L + max (9 * (wordFactor * L) + 28) (6 * (wordFactor * L) + 16) +
          replyFactor * L + (m - (q + 1 + 1)) + 96 * (replyWordFactor * L + 1) +
          (6 * (replyWordFactor * L) + 23) +
          (26 * max (wordFactor * L) (replyWordFactor * L) + 42))) ≤
    1000 * (m + commandFactor + wordFactor + sweepFactor + replyFactor + replyWordFactor + 1) * L
  rw [show 1000 * (m + commandFactor + wordFactor + sweepFactor + replyFactor + replyWordFactor +
      1) * L = 1000 * (m * L + commandFactor * L + wordFactor * L + sweepFactor * L +
        replyFactor * L + replyWordFactor * L + L) by
      simp only [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]]
  omega

private noncomputable def compiledLayerControllerChild {core capacity k q : ℕ} {S R : Type}
    (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (replyTM : MultiTapeTM (q + 1) Bool R) :=
  let n := core + 2 + 4 + capacity + 1 + 1
  let pad := controllerSweepPad n k q
  let e := layerControllerChildPacketTapes (controllerRouteBlock n k q)
  let lift := layerAppendEmbedding (core + 2 + 4 + capacity + 1)
  let reply := layerSweepReplySlot (capacity := capacity) layout
  let copy := controllerChildCopy n k q (lift (layerSweepEntryDestination layout capacity 5))
  let pub := controllerPublication n k q reply
  let bank := controllerReplyBank n k q reply
  nativeLayerChildWithPublication pad e copy pub sweep replyTM bank
    (pad (lift (layerSweepStatusTape layout capacity)))

/-- The compiled child route preserves finiteness through loading, reply, and publication. -/
private theorem compiledLayerControllerChild_finite {core capacity k q : ℕ} {S R : Type}
    [Finite S] [Finite R] (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (replyTM : MultiTapeTM (q + 1) Bool R) :
    Finite (layerMachineState (compiledLayerControllerChild (k := k) layout sweep replyTM)) := by
  let nested := core + 2 + 4 + capacity + 1 + 1
  let pad := controllerSweepPad nested k q
  let tapes := controllerRouteBlock nested k q
  let e := layerControllerChildPacketTapes tapes
  let lift := layerAppendEmbedding (core + 2 + 4 + capacity + 1)
  let status := pad (lift (layerSweepStatusTape layout capacity))
  let reply := layerSweepReplySlot (capacity := capacity) layout
  let copy := controllerChildCopy nested k q
    (lift (layerSweepEntryDestination layout capacity 5))
  let r := controllerReplyBank nested k q reply
  let pub := controllerPublication nested k q reply
  let raw := nativeLayerChildCall pad e copy sweep
  let call := nativeLayerSweepNextCall pad copy sweep
  let _ : Finite (layerMachineState call) := nativeLayerSweepNextCall_finite pad copy sweep
  let _ : Finite (layerMachineState raw) := by
    dsimp only [raw, nativeLayerChildCall, loadLayerChildCommand, layerMachineState]
    infer_instance
  let _ : Finite (layerMachineState (nativeLayerReply replyTM r status)) :=
    nativeLayerReply_finite replyTM r status
  let _ : Finite (layerMachineState (publishLayerChildState pub status)) :=
    publishLayerChildState_finite pub status
  change Finite ((layerMachineState raw ⊕ layerMachineState (nativeLayerReply replyTM r status)) ⊕
    layerMachineState (publishLayerChildState pub status))
  infer_instance

private noncomputable def compiledLayerControllerBody {core capacity k q : ℕ} {S Q R : Type}
    (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (commandTM : MultiTapeTM (k + 1) Bool Q) (replyTM : MultiTapeTM (q + 1) Bool R) :=
  let n := core + 2 + 4 + capacity + 1 + 1
  nativeLayerControllerStep commandTM (controllerCommandBank n k q) (controllerRouteBlock n k q)
    (compiledLayerControllerChild (k := k) layout sweep replyTM)

/-- Certification for the nested child sweep on the concrete handler tapes. Its published
report uses the same trace and agrees with the scalar cap on every successful reply. -/
private def CompiledLayerControllerChildReady {core capacity k q : ℕ} {S R T : Type}
    (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (replyTM : MultiTapeTM (q + 1) Bool R) (marker : List Bool)
    (workspaceWidth cap : ℕ) (budget : LayerControllerIterationBudget)
    (cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)
      Bool Bool T input) (command : LayerChildCommand) (answer : Option ℕ) : Prop :=
  let n := core + 2 + 4 + capacity + 1 + 1
  let pad := controllerSweepPad n k q
  let tapes := controllerRouteBlock n k q
  let route := layerValueRoute (layerControllerValueTapes tapes)
  let entry := layerCommandHandlerEntry route (some (.child command)) cfg
  let e := layerControllerChildPacketTapes tapes
  let lift := layerAppendEmbedding (core + 2 + 4 + capacity + 1)
  let status := pad (lift (layerSweepStatusTape layout capacity))
  let reply := layerSweepReplySlot (capacity := capacity) layout
  let r := controllerReplyBank n k q reply
  let pub := controllerPublication n k q reply
  let copy := controllerChildCopy n k q (lift (layerSweepEntryDestination layout capacity 5))
  let raw := nativeLayerChildCall pad e copy sweep
  ∀ words : Fin 6 → List Bool, (∀ i, (words i).length ≤ workspaceWidth) →
    let nested := appendLayerTallyTape (layerSweepLoadEntry (capacity := capacity) (input := input)
      layout words) marker
    let start := Sequential.start raw
      (nested.embedTapes pad entry.tapes.workTapes entry.tapes.workTapePos)
    NativeLayerChildWithPublicationSpec layout pad e copy pub sweep replyTM r status
      input command words marker entry.tapes.workTapes entry.tapes.workTapePos budget.sweepClock
      budget.wordWidth budget.sweepRadius budget.replyClock budget.replySpace budget.replyWidth
      workspaceWidth ∧
    NextLayerAnswerBounded cap answer ∧
      raw.HaltsWithin ((9 * budget.wordWidth + 28) +
        ((6 * budget.wordWidth + 16) + budget.sweepClock)) start ∧
      NativeLayerExactReply raw start status (r.registers 3) budget.replyWidth answer

/-- The concrete child route instantiates the sweep's publication and exact-reply contracts
on each reusable workspace. -/
private theorem compiledLayerControllerChild_readyOfSweep {core capacity k q : ℕ} {S T R : Type}
    [Finite S] {layout : ReplayVisitLayout core} {marker : List Bool} {workspaceWidth cap : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)
      Bool Bool T input} {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker workspaceWidth cfg regs)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (replyTM : MultiTapeTM (q + 1) Bool R) (command : LayerChildCommand)
    (budget : LayerControllerIterationBudget) (expected : Option ℕ)
    (hExpected : NextLayerAnswerBounded cap expected)
    (hRadius : 1 ≤ budget.sweepRadius) (hOrigin : ∀ i, |layout.origin i| ≤ (budget.sweepRadius : ℤ))
    (hWidth : workspaceWidth ≤ budget.wordWidth)
    (hPacket : (layerChildControllerPacketWord command).length ≤ budget.wordWidth) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let pad := controllerSweepPad n k q
    let tapes := controllerRouteBlock n k q
    let route := layerValueRoute (layerControllerValueTapes tapes)
    let entry := layerCommandHandlerEntry route (some (.child command)) cfg
    let bank := layerControllerChildPacketTapes tapes
    let lift := layerAppendEmbedding (core + 2 + 4 + capacity + 1)
    let status := lift (layerSweepStatusTape layout capacity)
    let reply := layerSweepReplySlot (capacity := capacity) layout
    let copy := controllerChildCopy n k q (lift (layerSweepEntryDestination layout capacity 5))
    let pub := controllerPublication n k q reply
    let r := controllerReplyBank n k q reply
    let loaded := layerChildCallCells bank command entry.tapes.workTapes
    (∀ words : Fin 6 → List Bool, (∀ i, (words i).length ≤ workspaceWidth) →
      let prepared := Function.update words 5 (encLayerSweepRequest command.request)
      let nested := appendLayerTallyTape (layerSweepLoadEntry (capacity := capacity)
        (input := input) layout prepared) marker
      let start := Sequential.start sweep nested
      let raw := nativeLayerChildCall pad bank copy sweep
      let old := appendLayerTallyTape (layerSweepLoadEntry (input := input) layout words) marker
      let first := Sequential.start raw
        (old.embedTapes pad entry.tapes.workTapes entry.tapes.workTapePos)
      sweep.HaltsWithin budget.sweepClock start ∧
      (∀ trace out, sweep.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (budget.sweepRadius : ℤ)) ∧
      (NativeLayerChildCallSpec layout pad bank copy sweep input command words marker
          entry.tapes.workTapes entry.tapes.workTapePos budget.sweepClock budget.wordWidth
          budget.sweepRadius →
        LayerChildReplyPlacement pad bank reply r loaded entry.tapes.workTapePos →
        LayerChildPublicationPlacement pad pub (r.registers 3) (pad status)
          loaded entry.tapes.workTapePos →
        NativeLayerChildWithPublicationSpec layout pad bank copy pub sweep replyTM r
          (pad status) input command words marker entry.tapes.workTapes entry.tapes.workTapePos
          budget.sweepClock budget.wordWidth budget.sweepRadius budget.replyClock budget.replySpace
          budget.replyWidth workspaceWidth ∧
        NativeLayerExactReply raw first (pad status) (pad reply) budget.replyWidth expected)) →
    CompiledLayerControllerChildReady layout sweep replyTM marker workspaceWidth cap budget
      cfg command expected := by
  intro n pad tapes route entry bank lift status reply copy pub r loaded hSweep
  unfold CompiledLayerControllerChildReady
  dsimp only
  intro words hw
  have hApart : status ≠ reply := by
    dsimp only [status, reply, layerSweepReplySlot]
    intro he
    exact (layerSweepEntryDestination_ne_status layout (capacity := capacity) 4)
      (lift.injective he).symm
  obtain ⟨hTime, hHead, hPublish⟩ := hSweep words hw
  have hRaw := compiledLayerControllerChild_raw ready sweep command words budget.sweepClock
    budget.wordWidth budget.sweepRadius (ready.headRadius budget.sweepRadius hRadius hOrigin)
    ((hw 5).trans hWidth) hPacket hTime hHead
  obtain ⟨hReply, hPub⟩ := compiledLayerControllerChild_placements ready command status reply hApart
  obtain ⟨hBody, hExact⟩ := hPublish hRaw hReply hPub
  exact ⟨hBody, hExpected, hRaw.halts, hExact⟩

private def LayerControllerCommand.tallyWord : LayerControllerCommand → List Bool
  | .done tally => encLayerControllerTally (some tally)
  | _ => []

private def LayerControllerCommand.progresses (cmd : LayerControllerCommand)
    (reply : Option (Option ℕ)) : Bool :=
  match cmd with
  | .child _ => reply.isSome
  | _ => true

/-- A completed iteration can continue only with a live successor or a tagged tally. -/
private def nativeLayerControllerProgress {m : ℕ} {S : Type}
    (state tally : Fin m) (cfg : AuxPDA.Cfg m Bool Bool S input) : Bool :=
  Loop.test (layerSucceededChoice state) cfg ||
    (cfg.tapes.workTapes tally 0 == some true)

private theorem nativeLayerControllerProgress_of_words {m : ℕ} {S : Type}
    (state tally : Fin m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (cmd : LayerControllerCommand) (reply : Option (Option ℕ))
    (hState : cfg.tapes.workTapes state = tapeOfList (encSilentOption encNextLayerState
      (cmd.nextState reply))) (hOrigin : cfg.tapes.workTapePos state = 0)
    (hTally : cfg.tapes.workTapes tally = tapeOfList cmd.tallyWord) :
    nativeLayerControllerProgress state tally cfg =
      cmd.progresses reply := by
  unfold nativeLayerControllerProgress
  rw [layerControllerGuard_of_word state cfg _ hState hOrigin, hTally, tapeOfList_zero]
  cases cmd with
  | advance s => rfl
  | child c => cases reply <;> rfl
  | done result => rfl

/-- One native controller iteration uses a shared clock and span across its advance, child,
and completion routes. Every halted branch writes its precise successor and tally status.
Exactly one halted trace either leaves a live successor or publishes a tagged tally. -/
private theorem compiledLayerController_iteration {core capacity k q : ℕ} {S Q R T : Type}
    (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (commandTM : MultiTapeTM (k + 1) Bool Q) (replyTM : MultiTapeTM (q + 1) Bool R)
    (marker : List Bool) (workspaceWidth cap : ℕ) (budget : LayerControllerIterationBudget)
    (cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)
      Bool Bool T input) (regs : LayerControllerRegisters) (command : LayerControllerCommand)
    (answer : Option ℕ)
    (hWorkspace : CompiledLayerControllerWorkspace k q layout marker workspaceWidth cfg regs)
    (hRadius : 1 ≤ budget.sweepRadius)
    (hOrigin : ∀ i, |layout.origin i| ≤ (budget.sweepRadius : ℤ))
    (hWord : (encLayerControllerRegisters regs).length ≤ budget.wordWidth)
    (hPacket : (encSilentOption encLayerControllerCommand (some command)).length ≤ budget.wordWidth)
    (hQuery : ReplayBufferedQuery commandTM input (encLayerControllerRegisters regs)
      (encSilentOption encLayerControllerCommand (some command)) budget.commandClock
        budget.commandSpace)
    (hChild : ∀ child, command = .child child →
      CompiledLayerControllerChildReady layout sweep replyTM marker workspaceWidth cap budget
        cfg child answer) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let m := controllerTapeCount n k q
    let bank := controllerCommandBank n k q
    let tapes := controllerRouteBlock n k q
    let machine := compiledLayerControllerBody layout sweep commandTM replyTM
    let start := Sequential.start machine cfg
    let exits (cmd : LayerControllerCommand) : Prop :=
      ∀ trace out, machine.runBranch start trace = some out → out.Halted →
        ∃ reply : Option (Option ℕ), (∀ ans, reply = some ans →
          ans = answer ∧ NextLayerAnswerBounded cap ans) ∧
          let next := cmd.nextState reply
          out.tapes.workTapes (bank.registers 3)
            = tapeOfList (encSilentOption encNextLayerState next) ∧
          out.tapes.workTapePos (bank.registers 3) = 0 ∧
          (next.isSome = true →
            CompiledLayerControllerWorkspace k q layout marker workspaceWidth out
              ⟨regs.request, next⟩) ∧
          out.tapes.workTapes (tapes 4) = tapeOfList cmd.tallyWord ∧
          out.tapes.workTapePos (tapes 4) = 0 ∧
          match cmd with
          | .done _ => CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
              layout marker workspaceWidth out regs.request
          | _ => True
    let progresses (trace : List ℕ) : Prop :=
      ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
        nativeLayerControllerProgress (bank.registers 3) (tapes 4) out = true
    machine.HaltsWithin budget.clock start ∧
    (∀ trace out, machine.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (budget.span m k q : ℤ)) ∧
    exits command ∧ ∃! trace, progresses trace := by
  intro n m bank tapes machine start exits progresses
  let child := compiledLayerControllerChild (k := k) layout sweep replyTM
  let pad := controllerSweepPad n k q
  have placement := controllerCommandPlacement n k q
  have hHeads := hWorkspace.headRadius budget.sweepRadius hRadius hOrigin
  have hPrefix (word : List Bool) (hw : word.length ≤ budget.wordWidth) :
      budget.sweepRadius + max (budget.commandSpace + (m - (k + 1 + 1)) +
        layerQueryPadding budget.wordWidth) (8 * word.length + 30) ≤ budget.span m k q := by
    have hl : 8 * word.length + 30 ≤ 8 * budget.wordWidth + 30 := by omega
    exact (Nat.add_le_add_left (max_le_max_left _ hl) _).trans (le_max_left _ _)
  have hValue (v : LayerCommandValue)
      (hq : ReplayBufferedQuery commandTM input (encLayerControllerRegisters regs)
        (encSilentOption encLayerControllerCommand (some (layerCommandOfValue v)))
        budget.commandClock budget.commandSpace)
      (hw : (encSilentOption encLayerControllerCommand (some (layerCommandOfValue v))).length
        ≤ budget.wordWidth) :
      machine.HaltsWithin budget.clock start ∧
      (∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (budget.span m k q : ℤ)) ∧
      exits (layerCommandOfValue v) ∧ ∃! trace, progresses trace := by
    have h := nativeLayerControllerValue_fromCfg layout pad tapes bank commandTM child placement
      marker workspaceWidth cfg regs v budget.commandClock budget.commandSpace budget.wordWidth
      hq hWord hw hWorkspace.ready (controllerTallySeparate n k q)
    obtain ⟨hTime, hSpace, trace, final, hRun, hHalt, hExit, hSweep, hTally, hHead, hKeep,
      hUnique⟩ := h
    have hCost := layerValueExitClock_le (layerControllerValueTapes tapes) v budget.wordWidth hw
    refine ⟨hTime.mono ?_, ?_, ?_, ?_⟩
    · unfold LayerControllerIterationBudget.clock LayerControllerIterationBudget.prefixClock
      have hp : 8 * (encSilentOption encLayerControllerCommand
          (some (layerCommandOfValue v))).length + 30 + 1 ≤ 8 * budget.wordWidth + 30 + 1 := by
        omega
      exact Nat.add_le_add (Nat.add_le_add_left hp _)
        (hCost.trans (le_max_left _ _))
    · apply hSpace budget.sweepRadius (budget.span m k q) hHeads (hPrefix _ hw)
      exact (Nat.add_le_add_left hCost _).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · intro other out hr hh
      obtain ⟨_, hOut⟩ := hUnique other out hr hh
      subst out
      have hs : final.tapes.workTapes (tapes 2) =
          tapeOfList (encSilentOption encNextLayerState
            ((layerCommandOfValue v).nextState none)) := by
        exact (congrArg final.tapes.workTapes placement.state).trans (hExit.packed.words 3)
      have cleared := hWorkspace.resumeValue _ hSweep hs (hExit.routeOrigin 2) hHead hKeep
      have hOrigin := (congrFun hHead (tapes 4)).trans (hWorkspace.ready.scratch 4 (by decide)).2
      refine ⟨none, (fun _ he => nomatch he), hExit.packed.words 3, hExit.packed.origins 3,
        ?_, ?_, hOrigin, ?_⟩
      · intro hl
        cases v with
        | inl next =>
          have hBlank : final.tapes.workTapes (tapes 4) = tapeOfList [] := hTally
          rwa [clearLayerControllerTally_eq_self _ _ hBlank] at cleared
        | inr tally => cases hl
      · cases v <;> exact hTally
      · cases v with
        | inl next => trivial
        | inr tally => exact ⟨hOrigin, cleared⟩
    · have ht : final.tapes.workTapes (tapes 4) =
          tapeOfList (layerCommandOfValue v).tallyWord := by cases v <;> exact hTally
      have hp := nativeLayerControllerProgress_of_words (bank.registers 3) (tapes 4) final
        (layerCommandOfValue v) none (hExit.packed.words 3) (hExit.packed.origins 3) ht
      have hv : (layerCommandOfValue v).progresses none = true := by cases v <;> rfl
      refine ⟨trace, ⟨final, hRun, hHalt, hp.trans hv⟩, ?_⟩
      rintro other ⟨out, hr, hh, _⟩
      exact (hUnique other out hr hh).1
  cases command with
  | advance next => exact hValue (.inl next) hQuery hPacket
  | done tally => exact hValue (.inr tally) hQuery hPacket
  | child command =>
    let lift := layerAppendEmbedding (core + 2 + 4 + capacity + 1)
    let status := pad (lift (layerSweepStatusTape layout capacity))
    let reply := layerSweepReplySlot (capacity := capacity) layout
    let r := controllerReplyBank n k q reply
    let pub := controllerPublication n k q reply
    let copy := controllerChildCopy n k q (lift (layerSweepEntryDestination layout capacity 5))
    have prepared := hChild command rfl
    have h := nativeLayerControllerChild_fromCfg layout pad tapes bank commandTM
      copy pub sweep replyTM r status placement marker cfg regs command budget.commandClock
      budget.commandSpace budget.wordWidth budget.sweepClock budget.sweepRadius budget.replyClock
      budget.replySpace budget.replyWidth workspaceWidth rfl hQuery hWord hPacket hWorkspace.ready
      (fun words hw => (prepared words hw).1)
    obtain ⟨hTime, hSpace, incoming, hIncoming, equiv, hEffect⟩ := h
    obtain ⟨hExpected, hRawTime, exactReply⟩ := (prepared incoming hIncoming).2
    have tallyBlank {V : Type} (out : AuxPDA.Cfg m Bool Bool V input)
        (keeps : ∀ i ∉ Set.range pad, i ≠ tapes 2 →
          out.tapes.workTapes i = cfg.tapes.workTapes i ∧
            out.tapes.workTapePos i = cfg.tapes.workTapePos i) :
        out.tapes.workTapes (tapes 4) = tapeOfList [] :=
      (keeps (tapes 4) (placement.routeOutside 4) (tapes.injective.ne (by decide))).1.trans
        (hWorkspace.ready.scratch 4 (by decide)).1
    refine ⟨hTime.mono ?_, ?_, ?_, ?_⟩
    · unfold LayerControllerIterationBudget.clock LayerControllerIterationBudget.prefixClock
      have hp : 8 * (layerChildControllerPacketWord command).length + 30 + 1 ≤
          8 * budget.wordWidth + 30 + 1 := by
        change (layerChildControllerPacketWord command).length ≤ budget.wordWidth at hPacket
        omega
      exact Nat.add_le_add (Nat.add_le_add_left hp _) (le_max_right _ _)
    · change (layerChildControllerPacketWord command).length ≤ budget.wordWidth at hPacket
      apply hSpace budget.sweepRadius (budget.span m k q) hHeads (hPrefix _ hPacket)
      exact (le_max_right _ _).trans (le_max_right _ _)
    · intro trace out hr hh
      obtain ⟨source, _, hFinal⟩ := branches_equiv_symm_runBranch equiv hTime hr hh
      obtain ⟨mid, final, hMid, hMidHalt, hRun, _, _, hState, hStatePos, hLive, hKeep⟩ :=
        hEffect source
      obtain rfl := (hFinal final hRun).symm
      refine ⟨nativeLayerSweepObserve status (r.registers 3) budget.replyWidth mid,
        ?_, hState, hStatePos, ?_, ?_⟩
      · intro ans hAns
        have he := exactReply.2 _ ans ⟨mid, hMid, hMidHalt, hAns⟩
        exact ⟨he, he.symm ▸ hExpected⟩
      · intro hl
        exact hWorkspace.resume _ (hLive hl).1.sweep hState hStatePos hKeep
      · have ho := hKeep (tapes 4) (placement.routeOutside 4) (tapes.injective.ne (by decide))
        exact ⟨tallyBlank out hKeep, ho.2.trans (hWorkspace.ready.scratch 4 (by decide)).2,
          trivial⟩
    · obtain ⟨winner, ⟨winnerOut, hWinner, hWinnerHalt, hWinnerObs⟩, hUnique⟩ := exactReply.1
      have hWinnerMem := (mem_branches_iff _ _ _ winner).2
        ⟨hRawTime.length_le hWinner, winnerOut, hWinner, hWinnerHalt⟩
      let source := (⟨winner, hWinnerMem⟩ : {tr // _})
      obtain ⟨mid, final, hMid, _, hRun, hHalt, _, hState, hPos, _, hKeep⟩ := hEffect source
      have hObserve : nativeLayerSweepObserve status (r.registers 3) budget.replyWidth mid =
          some answer := by
        have he : mid = winnerOut := by
          change _ = some mid at hMid
          exact Option.some.inj (hMid.symm.trans hWinner)
        rw [he]
        exact hWinnerObs
      have hProgress := nativeLayerControllerProgress_of_words
        (bank.registers 3) (tapes 4) final (.child command) _ hState hPos
        (tallyBlank final hKeep)
      refine ⟨(equiv source).val, ⟨final, hRun, hHalt, ?_⟩, ?_⟩
      · simpa only [LayerControllerCommand.progresses, hObserve, Option.isSome_some] using
          hProgress
      · rintro other ⟨out, hr, hh, hProgress⟩
        obtain ⟨previous, he, hFinal⟩ := branches_equiv_symm_runBranch equiv hTime hr hh
        obtain ⟨mid', final', hMid', hHalt', hRun', _, _, hState', hPos', _, hKeep'⟩ :=
          hEffect previous
        obtain rfl := (hFinal final' hRun').symm
        have hObs := nativeLayerControllerProgress_of_words
          (bank.registers 3) (tapes 4) out (.child command) _ hState' hPos'
          (tallyBlank out hKeep')
        have hSome := hObs.symm.trans hProgress
        change (nativeLayerSweepObserve status (r.registers 3) budget.replyWidth mid').isSome =
          true at hSome
        obtain ⟨ans, hAns⟩ := Option.isSome_iff_exists.mp hSome
        have hAnsEq := exactReply.2 previous.val ans ⟨mid', hMid', hHalt', hAns⟩
        have hw := hUnique previous.val ⟨mid', hMid', hHalt', hAnsEq ▸ hAns⟩
        have hs : previous = source := Subtype.ext hw
        exact he.symm.trans (congrArg (fun x => (equiv x).val) hs)


/-- Run the ranked controller on its concrete workspace. The callbacks supply the
compiled command query and the nested sweep for each requested gate of the previous layer.
The tagged completion selects one full halting trace. -/
private theorem compiledLayerController_loopBounds {core capacity k q N : ℕ}
    {S Q R : Type} (layout : ReplayVisitLayout core)
    (sweep : CountingAuxPDA (core + 2 + 4 + capacity + 1 + 1) Bool Bool S)
    (commandTM : MultiTapeTM (k + 1) Bool Q) (replyTM : MultiTapeTM (q + 1) Bool R)
    (marker : List Bool) (workspaceWidth cap packetWidth : ℕ)
    (budget : LayerControllerIterationBudget)
    (context : LayerSweepRequest) (C : LayeredSemiUnboundedCircuit (Fin N))
    [DecidableRel C.orChild] (hN : 0 < N)
    (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool)
    (hSeed : context.seed = List.ofFn seed)
    (hWeight : ∀ g, C.generatedGateWeight seed g ≤ cap)
    (hRadius : 1 ≤ budget.sweepRadius)
    (hOrigin : ∀ i, |layout.origin i| ≤ (budget.sweepRadius : ℤ))
    (hPacketWidth : packetWidth ≤ budget.wordWidth)
    (query : Fin N → Option ℕ)
    (hQuery : ∀ state : NextLayerState (Fin N), state.NativeBounded N cap →
      let regs : LayerControllerRegisters := ⟨context, some (state.mapIndex Fin.val)⟩
      let word := encSilentOption encLayerControllerCommand (context.command C hN regs.state)
      (encLayerControllerRegisters regs).length ≤ budget.wordWidth ∧
        word.length ≤ packetWidth ∧
        ReplayBufferedQuery commandTM input (encLayerControllerRegisters regs) word
          budget.commandClock budget.commandSpace)
    (hChild :
      ∀ (cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)
          Bool Bool (layerMachineState
            (compiledLayerControllerBody layout sweep commandTM replyTM)) input)
        (state : NextLayerState (Fin N)),
        CompiledLayerControllerWorkspace k q layout marker workspaceWidth cfg
          ⟨context, some (state.mapIndex Fin.val)⟩ →
        ∀ (target : LayerGate C context.level) (cmd : LayerChildCommand),
          cmd.request = context.retarget target.val.val →
          (layerChildControllerPacketWord cmd).length ≤ packetWidth →
          CompiledLayerControllerChildReady layout sweep replyTM marker workspaceWidth cap budget
            cfg cmd (query target.val)) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let m := controllerTapeCount n k q
    let bank := controllerCommandBank n k q
    let tapes := controllerRouteBlock n k q
    let body := compiledLayerControllerBody layout sweep commandTM replyTM
    let machine := body.repeatWhile (layerSucceededChoice (bank.registers 3))
    ∀ (cfg : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
      (state : NextLayerState (Fin N)),
      CompiledLayerControllerWorkspace k q layout marker workspaceWidth cfg
        ⟨context, some (state.mapIndex Fin.val)⟩ →
      state.RespectsLayer C context.level → state.NativeBounded N cap →
      machine.HaltsWithin ((N * (N + 3) + (N + 2)) * (budget.clock + 1) + 1) (Loop.check cfg) ∧
      (∀ p : machine.toAuxPDA.RunPath input, p.head = Loop.check cfg →
        p.space ≤ m * (2 * budget.span m k q + 1)) ∧
      (∃! trace, ∃ out, machine.runBranch (Loop.check cfg) trace = some out ∧
        out.Halted ∧ out.tapes.workTapes (tapes 4) 0 = some true) ∧
      (∀ trace out, machine.runBranch (Loop.check cfg) trace = some out → out.Halted →
        out.tapes.workTapeSymbols (tapes 4) = out.tapes.workTapes (tapes 4) 0) ∧
      ∀ fuel, state.rank N < fuel → ∀ trace out,
        machine.runBranch (Loop.check cfg) trace = some out → out.Halted →
        out.tapes.workTapes (tapes 4) 0 = some true →
        out.tapes.workTapes (tapes 4) = tapeOfList (encLayerControllerTally
          (some (C.runNextLayerFrom (m := Id) context.level (C.generatedGateWeight seed)
            query fuel state))) ∧
        CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
          layout marker workspaceWidth out context := by
  intro n m bank tapes body machine cfg state ready layer bounded
  let child := compiledLayerControllerChild (k := k) layout sweep replyTM
  let active (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
      (s : NextLayerState (Fin N)) :=
    CompiledLayerControllerWorkspace k q layout marker workspaceWidth c
      ⟨context, some (s.mapIndex Fin.val)⟩ ∧ s.RespectsLayer C context.level ∧ s.NativeBounded N cap
  let stopped (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input) :=
    (c.tapes.workTapes (bank.registers 3) = tapeOfList [] ∧
      c.tapes.workTapePos (bank.registers 3) = 0) ∧
      (∀ i, |c.tapes.workTapePos i| ≤ (budget.span m k q : ℤ)) ∧
      c.tapes.workTapeSymbols (tapes 4) = c.tapes.workTapes (tapes 4) 0
  let valid (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input) :
      Option (NextLayerState (Fin N)) → Prop
    | some s => active c s
    | none => stopped c
  let result := C.runNextLayerFrom (m := Id) context.level (C.generatedGateWeight seed) query
  have hStep (c : AuxPDA.Cfg m Bool Bool (layerMachineState body) input)
      (s : NextLayerState (Fin N)) (hc : active c s) :
      body.HaltsWithin budget.clock (Loop.enter body c) ∧
      (∀ tr out, body.runBranch (Loop.enter body c) tr = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (budget.span m k q : ℤ)) ∧
      (∃! trace, ∃ out, body.runBranch (Loop.enter body c) trace = some out ∧ out.Halted ∧
        nativeLayerControllerProgress (bank.registers 3) (tapes 4) out = true) ∧
      ∀ tr out, body.runBranch (Loop.enter body c) tr = some out → out.Halted →
        ∃ cmd reply next, context.command C hN (some (s.mapIndex Fin.val)) = some cmd ∧
          cmd.nextState reply = next.map (NextLayerState.mapIndex Fin.val) ∧ valid out next ∧
          (nativeLayerControllerProgress (bank.registers 3) (tapes 4) out = true →
            ∀ fuel, match next with
            | none => out.tapes.workTapes (tapes 4) = tapeOfList
                (encLayerControllerTally (some (result (fuel + 1) s))) ∧
                CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
                  layout marker workspaceWidth out context
            | some successor => result (fuel + 1) s = result fuel successor) := by
    obtain ⟨hw, hl, hb⟩ := hc
    let regs : LayerControllerRegisters := ⟨context, some (s.mapIndex Fin.val)⟩
    let action := C.nextLayerAction context.level (C.generatedGateWeight seed) s
    let answer := match action with
      | .query child _ => query child
      | _ => none
    let cmd := (⟨context, s.parent, s.tally⟩ : LayerCommandContext).prepare
      (action.mapIndex Fin.val)
    have hCommand : context.command C hN regs.state = some cmd :=
      context.command_of_indexed C hN seed hSeed s
    have hLayer := C.nextLayerAction_respectsLayer context.level
      (C.generatedGateWeight seed) s hl
    have hBound : action.NativeBounded s N cap := s.selectAction_nativeBounded N cap _ _ _ hb
      hWeight
    change action.RespectsLayer C context.level s at hLayer
    obtain ⟨hWord, hPacket, hCode⟩ := hQuery s hb
    change (encSilentOption encLayerControllerCommand (context.command C hN regs.state)).length ≤
      packetWidth at hPacket
    change ReplayBufferedQuery commandTM input (encLayerControllerRegisters regs)
      (encSilentOption encLayerControllerCommand (context.command C hN regs.state))
      budget.commandClock budget.commandSpace at hCode
    rw [hCommand] at hPacket hCode
    have hPrepare (arg : LayerChildCommand) (hArg : cmd = .child arg) :
        CompiledLayerControllerChildReady layout sweep replyTM marker workspaceWidth cap budget
          c arg answer := by
      cases he : action with
      | advance successor => simp [cmd, he, NextLayerAction.mapIndex,
          LayerCommandContext.prepare] at hArg
      | done tally => simp [cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare] at hArg
      | query target resume =>
        rw [he] at hLayer
        have hTarget : arg.request = context.retarget target.val := by
          simp only [cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare,
            LayerControllerCommand.child.injEq] at hArg
          exact congrArg LayerChildCommand.request hArg.symm
        rw [hArg] at hPacket
        have h := hChild c s hw ⟨target, hLayer.1⟩ arg hTarget hPacket
        simpa only [answer, he] using h
    obtain ⟨hHalt, hSpan, hExit, hUnique⟩ :=
      compiledLayerController_iteration layout sweep commandTM replyTM marker workspaceWidth cap
        budget c regs cmd answer hw hRadius hOrigin hWord (hPacket.trans hPacketWidth)
        hCode hPrepare
    refine ⟨hHalt, hSpan, hUnique, ?_⟩
    intro tr out hr hh
    obtain ⟨reply, hReply, hState, hStatePos, hLive, hTally, hTallyPos, hDone⟩ := hExit tr out hr hh
    have hProgress := nativeLayerControllerProgress_of_words
      (bank.registers 3) (tapes 4) out cmd reply hState hStatePos hTally
    refine ⟨cmd, reply, ?_⟩
    have hStop (hn : cmd.nextState reply = none) : valid out none := by
      rw [hn] at hState
      exact ⟨⟨hState, hStatePos⟩, hSpan tr out hr,
        congrArg (out.tapes.workTapes (tapes 4)) hTallyPos⟩
    have hNext (next : NextLayerState (Fin N))
        (hn : cmd.nextState reply = some (next.mapIndex Fin.val))
        (hnl : next.RespectsLayer C context.level) (hnb : next.NativeBounded N cap) :
        valid out (some next) := by
      have hOk : (cmd.nextState reply).isSome = true := by rw [hn]; rfl
      exact ⟨hn ▸ hLive hOk, hnl, hnb⟩
    have hRead (fuel : ℕ) :
        result (fuel + 1) s = runLayerAction (m := Id) query (result fuel) s action := rfl
    cases he : action with
    | advance next =>
      rw [he] at hLayer hBound
      have hn : cmd.nextState reply = some (next.mapIndex Fin.val) := by
        simp only [cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare,
          LayerControllerCommand.nextState]
      refine ⟨some next, hCommand, hn, hNext next hn hLayer hBound, fun _ fuel => ?_⟩
      change result (fuel + 1) s = result fuel next
      rw [hRead, he]
      rfl
    | query target resume =>
      rw [he] at hLayer hBound
      cases reply with
      | none =>
        have hn : cmd.nextState none = none := by
          simp only [cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare,
            LayerControllerCommand.nextState, applyLayerReply, Option.map_none]
        refine ⟨none, hCommand, hn, hStop hn, ?_⟩
        simp only [hProgress, cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare,
          LayerControllerCommand.progresses, Option.isSome_none, Bool.false_eq_true, false_implies]
      | some ans =>
        have hAns : ans = query target := by simpa only [answer, he] using (hReply ans rfl).1
        have hb := hBound ans (hReply ans rfl).2
        let next := s.continueQuery resume ans
        have hn : cmd.nextState (some ans) = some (next.mapIndex Fin.val) := by
          simp only [cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare,
            LayerControllerCommand.nextState, applyLayerReply_of_indexed, next]
        refine ⟨some next, hCommand, hn, hNext next hn (hLayer.2 ans) hb, fun _ fuel => ?_⟩
        change result (fuel + 1) s = result fuel next
        rw [hRead, he]
        change result fuel (s.continueQuery resume (query target)) = result fuel next
        rw [← hAns]
    | done tally =>
      have hn : cmd.nextState reply = none := by
        simp only [cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare,
          LayerControllerCommand.nextState]
      refine ⟨none, hCommand, hn, hStop hn, fun _ fuel => ⟨?_, ?_⟩⟩
      · rw [hRead, he]
        change out.tapes.workTapes (tapes 4) =
          tapeOfList (encLayerControllerTally (some tally))
        simpa only [cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare,
          LayerControllerCommand.tallyWord] using hTally
      · simpa only [cmd, he, NextLayerAction.mapIndex, LayerCommandContext.prepare] using hDone
  have hEntrySpan : budget.sweepRadius ≤ budget.span m k q :=
    (Nat.le_add_right _ _).trans (le_max_left _ _)
  have hBounds : machine.HaltsWithin
      ((N * (N + 3) + (N + 2)) * (budget.clock + 1) + 1) (Loop.check cfg) ∧
      (∀ p : machine.toAuxPDA.RunPath input, p.head = Loop.check cfg →
        p.space ≤ m * (2 * budget.span m k q + 1)) ∧
      ∀ trace out, machine.runBranch (Loop.check cfg) trace = some out → out.Halted →
        ∃ last, valid last none ∧ out = Loop.finish last := by
    apply nativeLayerControllerLoop_bounds commandTM bank tapes child context C hN seed hSeed
      budget.clock (budget.span m k q) cfg valid
    · exact fun c s h => h.1.ready.registers
    · exact fun c h => h.1
    · intro c s hv i
      cases s with
      | none => exact hv.2.1 i
      | some s =>
        exact (hv.1.headRadius budget.sweepRadius hRadius hOrigin i).trans
          (Int.ofNat_le.mpr hEntrySpan)
    · exact fun c s h => ⟨(hStep c s h).1, (hStep c s h).2.1⟩
    · intro c s h trace out hr hh
      obtain ⟨cmd, reply, next, hCommand, hn, hv, _⟩ := (hStep c s h).2.2.2 trace out hr hh
      exact ⟨cmd, reply, next, hCommand, hn, hv⟩
    · exact ⟨some state, ready, layer, bounded⟩
  have hGuard (c) (s) (hv : active c s) :
      Loop.test (layerSucceededChoice (bank.registers 3)) c = true :=
    layerControllerGuard_of_word (bank.registers 3) c _
      (hv.1.ready.registers.packed.words 3) (hv.1.ready.registers.packed.origins 3)
  have hCorrect (fuel : ℕ) (hf : state.rank N < fuel) :=
    Loop.existsUnique_selectedTrace body (layerSucceededChoice (bank.registers 3))
      (fun out => out.tapes.workTapes (tapes 4) 0 == some true)
      (fun out => out.tapes.workTapes (tapes 4) =
          tapeOfList (encLayerControllerTally (some (result fuel state))) ∧
        CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
          layout marker workspaceWidth out context)
      (fun c r => ∃ s, active c s ∧ s.rank N < r ∧ result r s = result fuel state)
      (fun c _ ⟨s, hs, _, _⟩ => hGuard c s hs)
      (by
        rintro c r ⟨s, hs, hRank, hResult⟩
        obtain ⟨_, _, hUnique, hExit⟩ := hStep c s hs
        refine ⟨hUnique, ?_⟩
        intro trace out hRun hHalt hProgress
        obtain ⟨cmd, reply, next, hCommand, hNext, hValid, hEffect⟩ := hExit trace out hRun hHalt
        obtain ⟨remaining, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        have h := hEffect hProgress remaining
        cases next with
        | none =>
          have he := layerControllerGuard_of_word (bank.registers 3) out none
            hValid.1.1 hValid.1.2
          rw [he, Option.isSome_none, ite_eq_right Bool.false_ne_true]
          obtain ⟨hWord, hCompleted⟩ := h
          change _ = tapeOfList (encLayerControllerTally (some (result (remaining + 1) s))) at hWord
          rw [hResult] at hWord
          exact ⟨hWord, hCompleted.finish⟩
        | some successor =>
          rw [hGuard out successor hValid, ite_eq_left rfl]
          have hDecrease := context.command_resumes_rank_lt C hN seed hSeed s successor
            cmd reply hCommand hNext
          exact ⟨remaining, Nat.lt_succ_self _, successor, hValid, by omega, h.symm.trans hResult⟩)
      cfg fuel ⟨state, ⟨ready, layer, bounded⟩, hf, rfl⟩
  refine ⟨hBounds.1, hBounds.2.1, ?_, ?_, ?_⟩
  · simpa only [beq_iff_eq] using (hCorrect _ (Nat.lt_succ_self _)).1
  · intro trace out hr hh
    obtain ⟨last, hv, rfl⟩ := hBounds.2.2 trace out hr hh
    exact hv.2.2
  · intro fuel hFuel
    simpa only [beq_iff_eq] using (hCorrect fuel hFuel).2

open AuxPDACompiler in
private theorem compiledProofTree_weight_le {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (word : List Bool) (s timeFactor timeDegree : ℕ) :
    let t := timeFactor * (word.length + 1) ^ timeDegree
    let N := compiledGateCount mStack mState k word.length s t
    let C := compileAuxPDA M eStack eState word s t
    ∀ (seed : Fin (Cslib.Code.JustesenFamily.codeLength N 0) → Bool) {g : Fin N}
      (p : ProofTree C g),
      p.weight (C.generatedGateWeight seed) ≤ compiledLayerWeightBound N
        (depthConstant timeFactor timeDegree) := by
  intro t N C seed g p
  exact generatedProofTree_weight_le C _ (compileAuxPDA_andLevel_le_log_gateCount M eStack
    eState word s t timeFactor timeDegree le_rfl) seed p

open AuxPDA AuxPDACompiler Classical in
private theorem exists_compiledLayerControllerLoop {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    ∃ (core capacity kCmd kReply : ℕ) (layout : ReplayVisitLayout core)
      (markerFactor workspaceFactor : ℕ),
      let nested := core + 2 + 4 + capacity + 1 + 1
      let m := controllerTapeCount nested kCmd kReply
      ∃ (Control : Type) (body : CountingAuxPDA m Bool Bool Control)
        (clock : ℕ → ℕ) (spaceFactor : ℕ),
      let bank := controllerCommandBank nested kCmd kReply
      let machine := body.repeatWhile (layerSucceededChoice (bank.registers 3))
      let tally := controllerRouteBlock nested kCmd kReply 4
      Finite Control ∧ Cslib.PolynomiallyBounded clock ∧
      ∀ (a : A) (level : ℕ)
        (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool),
        level ≤ 2 * compiledRounds (t (n a)) + 4 →
        let w := (C a).generatedGateWeight seed
        let reference := LayerTranscript.minimum (C a) level w
        (∀ g : LayerGate (C a) level, (C a).Eval g.val →
          ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
        let context : LayerSweepRequest :=
          ⟨count (n a), level, 0, List.ofFn seed, reference.selected.card,
            ∑ child ∈ reference.selected, reference.weightAt w child⟩
        let marker := layerSweepResetMarker markerFactor (n a)
        let workspaceWidth := workspaceFactor * ((n a).log2 + 1)
        ∀ cfg : AuxPDA.Cfg m Bool Bool Control (encA a),
        CompiledLayerControllerWorkspace (capacity := capacity) kCmd kReply layout marker
          workspaceWidth cfg ⟨context, some initialLayerControllerState⟩ →
        let start := Loop.check cfg
        let next := LayerTranscript.minimum (C a) (level + 1) w
        let expected : Option LayerScanTally :=
          if ∀ g : LayerGate (C a) (level + 1), (C a).Eval g.val →
            ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p
          then some ⟨next.selected.card, ∑ g ∈ next.selected, next.weightAt w g, none⟩
          else none
        machine.HaltsWithin (clock (n a)) start ∧
        (∀ path : machine.toAuxPDA.RunPath (encA a), path.head = start →
          path.space ≤ spaceFactor * ((n a).log2 + 1)) ∧
        (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
          out.tapes.workTapes tally 0 = some true) ∧
        (∀ trace out, machine.runBranch start trace = some out → out.Halted →
          out.tapes.workTapeSymbols tally = out.tapes.workTapes tally 0) ∧
        ∀ trace out, machine.runBranch start trace = some out → out.Halted →
          out.tapes.workTapes tally 0 = some true →
          out.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some expected)) ∧
          CompiledLayerControllerCompletion (capacity := capacity) (k := kCmd) (q := kReply)
            layout marker workspaceWidth out context := by
  classical
  intro n s t count C
  let depth := depthConstant timeFactor timeDegree
  let cap (n : ℕ) := compiledLayerWeightBound (count n) depth
  let layers (n : ℕ) := 2 * compiledRounds (t n) + 4
  let const := Cslib.PolynomiallyBounded.const
  have hCountPoly : Cslib.PolynomiallyBounded count :=
    compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor timeDegree
  have hCapPoly : Cslib.PolynomiallyBounded cap := compiledLayerWeightBound_poly hCountPoly depth
  have hTimePoly : Cslib.PolynomiallyBounded t :=
    (const timeFactor).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow timeDegree)
  have hLayersPoly : Cslib.PolynomiallyBounded layers :=
    compiledLayerCount_polynomiallyBounded hTimePoly
  obtain ⟨inputFactor, hInput⟩ :=
    exists_compiledControllerWordFactor count cap layers hCountPoly hCapPoly hLayersPoly
  obtain ⟨kCmd, Q, hQ, commandTM, B, D, commandSpace, outputFactor, commandQuery⟩ :=
    exists_compiledLayerCommandQuery encA M eStack eState spaceWindow timeFactor timeDegree
      inputFactor
  obtain ⟨core, capacity, layout, S, sweep, sweepClock, sweepFactor, workspaceFactor,
    markerFactor, kReply, R, replyTM, replyClock,
    replySpace, replyWidth, hS, hR, hOrigin, hSweepPos, hReplyClock, hSweepClock, hLayer⟩ :=
    exists_compiledReusableLayerScan (encA := encA) M eStack eState spaceWindow timeFactor
      timeDegree outputFactor
  let commandClock (n : ℕ) := B * (n + 1) ^ D
  have hCommandClock : Cslib.PolynomiallyBounded commandClock :=
    (const B).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow D)
  let wordFactor := max inputFactor (max outputFactor workspaceFactor)
  let budget := layerControllerBudgetAt commandClock sweepClock replyClock commandSpace wordFactor
    sweepFactor replySpace replyWidth
  have hBudgetClock : Cslib.PolynomiallyBounded (fun n => (budget n).clock) :=
    layerControllerBudgetAt_clock_polynomiallyBounded commandClock sweepClock replyClock
      commandSpace wordFactor sweepFactor replySpace replyWidth
      hCommandClock hSweepClock hReplyClock
  let iterations (n : ℕ) := count n * (count n + 3) + (count n + 2)
  have hIterations : Cslib.PolynomiallyBounded iterations :=
    (hCountPoly.mul (hCountPoly.add (const 3))).add (hCountPoly.add (const 2))
  let clock (n : ℕ) := iterations n * ((budget n).clock + 1) + 1
  have hClock : Cslib.PolynomiallyBounded clock :=
    (hIterations.mul (hBudgetClock.add (const 1))).add (const 1)
  let nested := core + 2 + 4 + capacity + 1 + 1
  let m := controllerTapeCount nested kCmd kReply
  let spanFactor := 1000 *
    (m + commandSpace + wordFactor + sweepFactor + replySpace + replyWidth + 1)
  let body := compiledLayerControllerBody layout sweep commandTM replyTM
  let bank := controllerCommandBank nested kCmd kReply
  let _ : Finite S := hS
  let _ : Finite Q := hQ
  let _ : Finite R := hR
  let _ : Finite (layerMachineState (compiledLayerControllerChild (k := kCmd)
      layout sweep replyTM)) := compiledLayerControllerChild_finite layout sweep replyTM
  let _ : Finite (layerMachineState body) :=
    nativeLayerControllerStep_finite commandTM bank (controllerRouteBlock nested kCmd kReply)
      (compiledLayerControllerChild (k := kCmd) layout sweep replyTM)
  refine ⟨core, capacity, kCmd, kReply, layout, markerFactor, workspaceFactor,
    layerMachineState body, body, clock, m * (2 * spanFactor + 1), inferInstance, hClock, ?_⟩
  intro a level seed hLevel w reference hIso context marker workspaceWidth cfg hReady start
    next expected
  let _ : DecidableRel (C a).orChild := fun _ _ => Classical.propDecidable _
  let N := count (n a)
  let L := (n a).log2 + 1
  let b := budget (n a)
  let initialState : NextLayerState (Fin N) := initialLayerControllerState
  have hStart : start = Loop.check cfg := rfl
  have hSeed : context.seed = List.ofFn seed := rfl
  have hDepth (g : Fin N) : (C a).andLevel g ≤ depth * (N.log2 + 1) :=
    compileAuxPDA_andLevel_le_log_gateCount M eStack eState (encA a) _ _
      timeFactor timeDegree le_rfl g
  have hProof (g : LayerGate (C a) level) (p : ProofTree (C a) g.val) :
      p.weight w ≤ cap (n a) :=
    compiledProofTree_weight_le M eStack eState (encA a) _ timeFactor timeDegree seed p
  have hWeight (g : Fin N) : w g ≤ cap (n a) := by
    apply ((C a).generatedGateWeight_lt_bound seed g (hDepth g)).le.trans
    change generatedGateWeightBound N (depth * (N.log2 + 1)) ≤
      (2 * (N + 1)) ^ (2 * depth + 2) * generatedGateWeightBound N (depth * (N.log2 + 1))
    have hOne : 1 ≤ (2 * (N + 1)) ^ (2 * depth + 2) :=
      Nat.succ_le_of_lt (Nat.pow_pos (by omega))
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right (generatedGateWeightBound N (depth * (N.log2 + 1))) hOne
  obtain ⟨hCount, hTotal⟩ := reference.tally_bounds w (cap (n a)) hProof
  have hWidthIn : inputFactor * L ≤ b.wordWidth :=
    Nat.mul_le_mul_right L (le_max_left _ _)
  have hWidthOut : outputFactor * L ≤ b.wordWidth :=
    Nat.mul_le_mul_right L ((le_max_left _ _).trans (le_max_right _ _))
  have hWidthWork : workspaceWidth ≤ b.wordWidth :=
    Nat.mul_le_mul_right L ((le_max_right _ _).trans (le_max_right _ _))
  have hL : 1 ≤ L := Nat.succ_pos _
  have hRadius : 1 ≤ b.sweepRadius := Nat.mul_le_mul hSweepPos hL
  have hLayout (i) : |layout.origin i| ≤ (b.sweepRadius : ℤ) :=
    (hOrigin i).trans (Int.ofNat_le.mpr hRadius)
  change CompiledLayerControllerWorkspace kCmd kReply layout marker workspaceWidth cfg
    ⟨context, some (initialState.mapIndex Fin.val)⟩ at hReady
  have hLevelInit : initialState.RespectsLayer (C a) level := fun _ => trivial
  have hBoundsInit := initialNextLayerState_nativeBounded N (cap (n a))
  have hLayerTime := hLayer a level seed
  let query (g : Fin N) : Option ℕ :=
    if h : (C a).layer g = level then (reference ⟨g, h⟩).map (ProofTree.weight w) else none
  have hQueryValue (g : LayerGate (C a) level) :
      query g.val = (reference g).map (ProofTree.weight w) := by
    simp only [query, dite_eq_left g.property]
  have hResult : (C a).runNextLayerController (m := Id) level w query = expected := by
    have h := (C a).checkNextLayerM_correct (m := Id) (level := level) w query hQueryValue hIso
    rw [runNextLayerController_eq_checkNextLayerM]
    unfold expected
    split
    · rename_i hIsoNext
      exact h.1 hIsoNext
    · rename_i hTie
      exact h.2 hTie
  have hController := compiledLayerController_loopBounds layout sweep commandTM replyTM
    marker
    workspaceWidth (cap (n a)) (outputFactor * L) b context (C a) (Nat.zero_lt_succ _)
    seed hSeed hWeight hRadius hLayout hWidthOut query ?_ ?_ cfg initialState hReady hLevelInit
    hBoundsInit
  · obtain ⟨hTime, hSpace, hUnique, hObserve, hValue⟩ := hController
    rw [hStart]
    refine ⟨hTime, (fun path hp => (hSpace path hp).trans ?_), hUnique, hObserve, ?_⟩
    · have hSpan : b.span m kCmd kReply ≤ spanFactor * L :=
        layerControllerBudgetAt_span_le commandClock sweepClock replyClock commandSpace wordFactor
          sweepFactor replySpace replyWidth (n a) m kCmd kReply
      change m * (2 * b.span m kCmd kReply + 1) ≤ m * (2 * spanFactor + 1) * L
      rw [Nat.mul_assoc m (2 * spanFactor + 1) L]
      apply Nat.mul_le_mul_left m
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    · intro trace out hr hh hTagged
      have hFuel : initialState.rank N < N * (N + 3) + (N + 2) + 1 :=
        Nat.lt_succ_of_le (initialState.rank_le N)
      obtain ⟨h, hCompleted⟩ := hValue _ hFuel trace out hr hh hTagged
      change out.tapes.workTapes (controllerRouteBlock nested kCmd kReply 4) =
        tapeOfList (encLayerControllerTally
          (some ((C a).runNextLayerController (m := Id) level w query))) at h
      rw [hResult] at h
      exact ⟨h, hCompleted⟩
  · intro state hs regs word
    have hTotal' : context.expectedTotal ≤ N * (3 * cap (n a)) :=
      hTotal.trans (Nat.mul_le_mul_left _ (by omega))
    have hin : (encLayerControllerRegisters regs).length ≤ inputFactor * L :=
      hInput (n a) context state le_rfl hLevel (Nat.zero_le _) (by simp [context])
        hCount hTotal' hs
    obtain ⟨hQuery, hPacket⟩ := commandQuery regs a hin
    change ReplayBufferedQuery commandTM (encA a) (encLayerControllerRegisters regs) word
      b.commandClock b.commandSpace at hQuery
    change word.length ≤ outputFactor * L at hPacket
    refine ⟨?_, ?_, ?_⟩
    · exact hin.trans hWidthIn
    · exact hPacket
    · exact hQuery
  · intro current state hCurrent target cmd hTarget hPacket
    have hReq : cmd.request =
        ⟨N, level, target.val.val, List.ofFn seed, reference.selected.card,
          ∑ child ∈ reference.selected, reference.weightAt w child⟩ := hTarget
    let expected := (reference target).map (ProofTree.weight w)
    have hExpected : NextLayerAnswerBounded (cap (n a)) expected := by
      cases he : reference target with
      | none => change NextLayerAnswerBounded (cap (n a)) ((reference target).map _)
                rw [he]
                trivial
      | some p =>
        change NextLayerAnswerBounded (cap (n a)) ((reference target).map _)
        rw [he]
        exact hProof target p
    rw [hQueryValue target]
    refine compiledLayerControllerChild_readyOfSweep hCurrent sweep replyTM cmd b expected
      hExpected hRadius hLayout hWidthWork (hPacket.trans hWidthOut) ?_
    intro words hw prepared sweepEntry start raw old first
    have hPrepared : prepared 5 = encLayerSweepRequest
        ⟨N, level, target.val.val, List.ofFn seed, reference.selected.card,
          ∑ child ∈ reference.selected, reference.weightAt w child⟩ := by
      change (Function.update words 5 (encLayerSweepRequest cmd.request)) 5 = _
      rw [Function.update_self, hReq]
    have hRest (i : Fin 6) (hi : i ≠ 5) : (prepared i).length ≤ 3 * workspaceWidth := by
      change ((Function.update words 5 (encLayerSweepRequest cmd.request)) i).length ≤ _
      rw [Function.update_of_ne hi]
      exact (hw i).trans (by omega)
    obtain ⟨hRun, hPublish⟩ := hLayerTime target reference.selected.card
      (∑ child ∈ reference.selected, reference.weightAt w child) prepared hCount hTotal
      hPrepared hRest
    refine ⟨hRun.1, hRun.2, ?_⟩
    intro hRaw hPlace hPub
    have hKept : Function.update prepared 5 (words 5) = words := by
      change Function.update (Function.update words 5 (encLayerSweepRequest cmd.request))
        5 (words 5) = words
      rw [Function.update_idem, Function.update_eq_self]
    have hCommand : (⟨cmd.resume, ⟨N, level, target.val.val, List.ofFn seed,
        reference.selected.card, ∑ child ∈ reference.selected, reference.weightAt w child⟩⟩ :
          LayerChildCommand) = cmd := by
      cases cmd
      cases hReq
      rfl
    have hPublish := hPublish hIso rfl rfl
    let routed := layerCommandHandlerEntry
      (layerValueRoute (layerControllerValueTapes (controllerRouteBlock nested kCmd kReply)))
      (some (.child cmd)) current
    have hSpecial := hPublish _ (controllerSweepPad nested kCmd kReply)
      (layerControllerChildPacketTapes (controllerRouteBlock nested kCmd kReply))
      (controllerChildCopy nested kCmd kReply (layerAppendEmbedding _
        (layerSweepEntryDestination layout capacity 5)))
      (controllerPublication nested kCmd kReply (layerSweepReplySlot layout))
      (controllerReplyBank nested kCmd kReply (layerSweepReplySlot layout))
      routed.tapes.workTapes routed.tapes.workTapePos (words 5) cmd.resume b.wordWidth
    dsimp only at hSpecial
    rw [hKept, hCommand] at hSpecial
    exact hSpecial hPacket hRaw hPlace hPub

/-- Replace the count and total by the verified tally and move to the next layer. -/
private def LayerSweepRequest.advanceLayer (request : LayerSweepRequest)
    (tally : LayerScanTally) : LayerSweepRequest :=
  { request with
    level := request.level + 1
    target := 0
    expectedCount := tally.count
    expectedTotal := tally.total }

private def layerAdvancePad (m a : ℕ) : Fin m ↪ Fin (m + (a + 1 + 1)) :=
  Fin.castLEEmb (Nat.le_add_right _ _)

private def layerAdvanceQuery (m a : ℕ) : Fin (a + 1 + 1) ↪ Fin (m + (a + 1 + 1)) :=
  Fin.natAddEmb m

private theorem layerAdvancePad_notMem (m a : ℕ) (j : Fin m) :
    layerAdvancePad m a j ∉ Set.range (layerAdvanceQuery m a) := by
  rintro ⟨i, hi⟩
  have he := congrArg Fin.val hi
  change m + i.val = j.val at he
  omega

private def layerAdvanceBank (n k q a : ℕ) :
    LayerReplyTapes a (controllerTapeCount n k q + (a + 1 + 1)) :=
  let m := controllerTapeCount n k q
  let pad := layerAdvancePad m a
  let route := controllerRouteBlock n k q
  let extra := controllerExtraBlock n k q
  let distinct (i j : Fin 4) (h : i ≠ j) := pad.injective.ne (extra.injective.ne h)
  LayerReplyTapes.ofQuery (layerAdvanceQuery m a) (pad (route 4)) (pad (extra 1)) (pad (extra 0))
    (layerAdvancePad_notMem m a _) (layerAdvancePad_notMem m a _) (layerAdvancePad_notMem m a _)
    (by
      intro h
      have he := congrArg Fin.val (pad.injective h)
      change n + 4 = n + 8 + (k + 1 + 1) + (q + 1 + 1) + 1 at he
      omega)
    (by
      intro h
      have he := congrArg Fin.val (pad.injective h)
      change n + 4 = n + 8 + (k + 1 + 1) + (q + 1 + 1) at he
      omega)
    (distinct 1 0 (by decide))

/-- The added query block has a blank prefix tape at position one. -/
private def padLayerAdvance {m : ℕ} {S : Type} (a : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) :
    AuxPDA.Cfg (m + (a + 1 + 1)) Bool Bool S input :=
  cfg.embedTapes (layerAdvancePad m a) (fun _ _ => none)
    (fun i => if i = layerAdvanceQuery m a (Fin.last (a + 1)) then 1 else 0)

/-- Projecting a configuration and reinstating the standard query block recovers it
when the extra tapes are blank at their designated positions. -/
private theorem padLayerAdvance_viewCfg_eq {m a : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg (m + (a + 1 + 1)) Bool Bool S input)
    (hExtra : ∀ i ∉ Set.range (layerAdvancePad m a),
      cfg.tapes.workTapes i = (fun _ => none) ∧
      cfg.tapes.workTapePos i = if i = layerAdvanceQuery m a (Fin.last (a + 1)) then 1 else 0) :
    padLayerAdvance a ⟨viewCfg (layerAdvancePad m a) cfg.tapes, cfg.stack⟩ = cfg := by
  let pad := layerAdvancePad m a
  let cells : Fin (m + (a + 1 + 1)) → ℤ → Option Bool := fun _ _ => none
  let heads : Fin (m + (a + 1 + 1)) → ℤ :=
    fun i => if i = layerAdvanceQuery m a (Fin.last (a + 1)) then 1 else 0
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl) rfl
  · change (embed pad (viewCfg pad cfg.tapes) cells heads).workTapes i = _
    by_cases hi : i ∈ Set.range pad
    · obtain ⟨j, rfl⟩ := hi
      exact embed_workTapes_embed pad (viewCfg pad cfg.tapes) cells heads j
    · exact (embed_workTapes_of_notMem_range pad (viewCfg pad cfg.tapes) cells heads hi).trans
        (hExtra i hi).1.symm
  · change (embed pad (viewCfg pad cfg.tapes) cells heads).workTapePos i = _
    by_cases hi : i ∈ Set.range pad
    · obtain ⟨j, rfl⟩ := hi
      exact embed_workTapePos_embed pad (viewCfg pad cfg.tapes) cells heads j
    · exact (embed_workTapePos_of_notMem_range pad (viewCfg pad cfg.tapes) cells heads hi).trans
        (hExtra i hi).2.symm

/-- The result and retained context of a completed layer are exactly the operands of the
packed context update. The current layer controller's scratch remains available. -/
private theorem layerAdvanceBank_ready {core capacity k q : ℕ} {S : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {context : LayerSweepRequest} (a : ℕ)
    (complete : CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
      layout marker width cfg context) (tally : Option LayerScanTally)
    (hWord : cfg.tapes.workTapes (controllerRouteBlock (core + 2 + 4 + capacity + 1 + 1) k q 4) =
      tapeOfList (encLayerControllerTally (some tally))) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let bank := layerAdvanceBank n k q a
    let padded := padLayerAdvance a cfg
    PackedReplayRegistersReady bank.registers padded
      (encLayerControllerTally (some tally)) (encLayerSweepRequest context) ∧
    (∀ i : Fin (a + 1), padded.tapes.workTapes (bank.query i.castSucc) = fun _ => none) ∧
    (∀ i : Fin (a + 1), padded.tapes.workTapePos (bank.query i.castSucc) = 0) := by
  intro n bank padded
  let m := controllerTapeCount n k q
  let pad := layerAdvancePad m a
  let route := controllerRouteBlock n k q
  let extra := controllerExtraBlock n k q
  let query := layerAdvanceQuery m a
  let head := query (Fin.last (a + 1))
  have hOff (j : Fin (a + 1 + 1)) : query j ∉ Set.range pad := by
    rintro ⟨i, hi⟩
    exact layerAdvancePad_notMem m a i ⟨j, hi.symm⟩
  have hWordOn (i : Fin m) : padded.tapes.workTapes (pad i) = cfg.tapes.workTapes i :=
    embed_workTapes_embed pad cfg.tapes _ _ i
  have hPosOn (i : Fin m) : padded.tapes.workTapePos (pad i) = cfg.tapes.workTapePos i :=
    embed_workTapePos_embed pad cfg.tapes _ _ i
  have hBlank (j : Fin (a + 1 + 1)) : padded.tapes.workTapes (query j) = fun _ => none :=
    embed_workTapes_of_notMem_range pad cfg.tapes _ _ (hOff j)
  have hOrigin (j : Fin (a + 1 + 1)) :
      padded.tapes.workTapePos (query j) = if query j = head then 1 else 0 :=
    embed_workTapePos_of_notMem_range pad cfg.tapes _ _ (hOff j)
  have hNe (i : Fin 4) : extra i ≠ route 4 := by
    intro h
    have he := congrArg Fin.val h
    change n + 8 + (k + 1 + 1) + (q + 1 + 1) + i.val = n + 4 at he
    omega
  have hPacked := complete.cleared.ready.registers.packed
  have hReq := hPacked.words 1
  change Function.update cfg.tapes.workTapes (route 4) (tapeOfList []) (extra 0) =
    tapeOfList (encLayerSweepRequest context) at hReq
  rw [Function.update_of_ne (hNe 0)] at hReq
  have hScratch := hPacked.words 2
  change Function.update cfg.tapes.workTapes (route 4) (tapeOfList []) (extra 1) =
    tapeOfList [] at hScratch
  rw [Function.update_of_ne (hNe 1)] at hScratch
  refine ⟨⟨hPacked.inputOrigin, hPacked.outputBlank, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hBlank (Fin.last (a + 1))).trans tapeOfList_nil.symm
    · exact (hWordOn (route 4)).trans hWord
    · exact (hWordOn (extra 1)).trans hScratch
    · exact (hWordOn (extra 0)).trans hReq
  · intro i
    fin_cases i
    · exact (hOrigin (Fin.last (a + 1))).trans (ite_eq_left rfl)
    · exact (hPosOn (route 4)).trans complete.tally_origin
    · exact (hPosOn (extra 1)).trans (hPacked.origins 2)
    · exact (hPosOn (extra 0)).trans (hPacked.origins 1)
  · intro i
    exact hBlank i.castSucc
  · intro i
    exact (hOrigin i.castSucc).trans (ite_eq_right (query.injective.ne (Fin.castSucc_ne_last i)))

open MultiTapeTM in
/-- The framed completion word followed by the retained request. -/
private abbrev encLayerCompletionQuery := encProd encLayerControllerTally encLayerSweepRequest

/-- Between seeds, replace the prior request by a base-layer request.
The boot request has a nonzero target and already contains the first seed. -/
private def nextSeedRequest (r : LayerSweepRequest) : LayerSweepRequest :=
  ⟨r.limit, 0, 0, if r.target = 0 then Cslib.BitString.increment r.seed else r.seed, 1, 0⟩

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem nextSeedRequest_inSpace :
    ComputableInSpace nextSeedRequest encLayerSweepRequest encLayerSweepRequest
      (fun r => (encLayerSweepRequest r).length) := by
  have h := budget_id (enc := encLayerSweepRequest) (.refl _)
  have hSeed := encLayerSweepRequest_seed_budget h
  have hTarget := budget_natIsZero (encLayerSweepRequest_target_budget h)
  have hNext := budget_ite hTarget (budget_bitsIncrement hSeed) hSeed
  have he : ComputableInSpace (fun r => if r.target = 0 then Cslib.BitString.increment r.seed
      else r.seed) encLayerSweepRequest encBits (fun r => (encLayerSweepRequest r).length) := by
    refine hNext.of_enc_eq fun r => congrArg encBits ?_
    by_cases hz : r.target = 0 <;> simp [hz]
  exact encLayerSweepRequest_mk_budget (encLayerSweepRequest_limit_budget h)
    (budget_const 0) (budget_const 0) he (budget_const 1) (budget_const 0)

private theorem nextSeedRequest_increment_of_lt {w i : ℕ} (r : LayerSweepRequest)
    (hTarget : r.target = 0) (hSeed : r.seed = Cslib.BitString.lowBits w i)
    (hi : i + 1 < 2 ^ w) :
    nextSeedRequest r = ⟨r.limit, 0, 0, Cslib.BitString.lowBits w (i + 1), 1, 0⟩ := by
  unfold nextSeedRequest
  rw [ite_eq_left hTarget, hSeed]
  congr 1
  apply Cslib.BitString.lsbValue_injective
  · simp only [Cslib.BitString.length_increment, Cslib.BitString.length_lowBits]
  · rw [Cslib.BitString.lsbValue_increment, Cslib.BitString.lsbValue_lowBits hi,
      Cslib.BitString.lsbValue_lowBits (by omega : i < 2 ^ w)]
    rw [Cslib.BitString.lsbValue_lowBits (by omega : i < 2 ^ w),
      Cslib.BitString.length_lowBits]
    exact hi

private def layerRestartRequest (p : Option (Option LayerScanTally) × LayerSweepRequest) :
    LayerSweepRequest :=
  (p.1.join.map (p.2.advanceLayer ·)).getD (nextSeedRequest p.2)

open MultiTapeTM MultiTapeTM.ComputableInSpace in
private theorem layerRestartRequest_inSpace :
    ComputableInSpace layerRestartRequest encLayerCompletionQuery encLayerSweepRequest
      (fun p => (encLayerCompletionQuery p).length) := by
  let payload := encProd encLayerSweepRequest encNativeLayerTally
  have h := budget_id (enc := payload) (.refl _)
  have hStep := encLayerSweepRequest_mk_budget (encLayerSweepRequest_limit_budget h.fst')
    (budget_natSucc (encLayerSweepRequest_level_budget h.fst'))
    (budget_const (encB := encNat) 0) (encLayerSweepRequest_seed_budget h.fst')
    (encNativeLayerTally_count_budget h.snd') (encNativeLayerTally_total_budget h.snd')
  have hKeep := nextSeedRequest_inSpace
  have hCases := optionElimSnd hKeep (optionElimSnd hKeep hStep)
  have hInput := budget_id (enc := encLayerCompletionQuery) (.refl _)
  apply (budget_comp_linear hCases (budget_prod hInput.snd' hInput.fst')).of_enc_eq
  rintro ⟨reply, request⟩
  cases reply with
  | none => rfl
  | some tally => cases tally <;> rfl

open MultiTapeTM MultiTapeTM.ComputableInSpace in
/-- Query the tagged tally and retained request on a completed layer, overwriting the old
request with the encoded result of the query. -/
private theorem exists_nativeLayerCompletionQuery {A O : Type}
    (encA : A ↪ List Bool) (factor : ℕ) (encO : O ↪ List Bool)
    {f : Option (Option LayerScanTally) × LayerSweepRequest → O}
    (hf : ComputableInSpace f encLayerCompletionQuery encO
      (fun p => (encLayerCompletionQuery p).length)) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (B D W F : ℕ),
      ∀ a (context : LayerSweepRequest) (tally : Option LayerScanTally),
        let p := (some tally, context)
        (encLayerCompletionQuery p).length ≤ factor * ((encA a).length.log2 + 1) →
        let answer := encO (f p)
        let width := max factor F * ((encA a).length.log2 + 1)
        ∀ {core capacity kCmd kReply : ℕ} {S : Type} (layout : ReplayVisitLayout core)
          (marker : List Bool) (workspaceWidth : ℕ),
          let nested := core + 2 + 4 + capacity + 1 + 1
          let base := controllerTapeCount nested kCmd kReply
          let m := base + (k + 1 + 1)
          ∀ (cfg : AuxPDA.Cfg base Bool Bool S (encA a)),
          CompiledLayerControllerCompletion (capacity := capacity) (k := kCmd) (q := kReply)
            layout marker workspaceWidth cfg context →
          cfg.tapes.workTapes (controllerRouteBlock nested kCmd kReply 4) =
            tapeOfList (encLayerControllerTally (some tally)) →
          let bank := layerAdvanceBank nested kCmd kReply k
          let padded := padLayerAdvance k cfg
          let machine := updatePackedReplayRegister tm bank.query bank.registers bank.copy
          let start := Sequential.start machine padded
          let data : Cfg m Bool Unit (encA a) :=
            { padded.tapes.withState none with
              workTapes := Function.update padded.tapes.workTapes (bank.registers 3)
                (tapeOfList answer) }
          let out : AuxPDA.Cfg m Bool Bool (layerMachineState machine) (encA a) :=
            ⟨data.withState none, padded.stack⟩
          let clock := B * ((encA a).length + 1) ^ D + layerQueryPadding width
          machine.HaltsWithin clock start ∧
          (∃ trace, machine.runBranch start trace = some out ∧
            ∀ other done, machine.runBranch start other = some done → done.Halted →
              other = trace ∧ done = out) ∧
          ∀ radius : ℕ, (∀ i, |padded.tapes.workTapePos i| ≤ (radius : ℤ)) →
            ∀ trace done, machine.runBranch start trace = some done →
              ∀ i, |done.tapes.workTapePos i| ≤
                (radius + W * ((encA a).length.log2 + 1) + (m - (k + 1 + 1)) +
                  layerQueryPadding width : ℕ) := by
  obtain ⟨C, hC⟩ := hf.length_le
  obtain ⟨k, Q, hQ, tm, B, D, W, hRun⟩ :=
    exists_replayRegisterQuery encA factor hf
  let F := C * (factor + 1)
  refine ⟨k, Q, hQ, tm, B, D, W, F, ?_⟩
  intro a context tally p hp answer width core capacity kCmd kReply S layout marker
    workspaceWidth nested base m cfg hComplete hWord bank padded machine start data out clock
  obtain ⟨ready, blank, heads⟩ := layerAdvanceBank_ready k hComplete tally hWord
  let L := (encA a).length.log2 + 1
  have hInput : (encLayerCompletionQuery p).length ≤ width :=
    hp.trans (Nat.mul_le_mul_right L (le_max_left _ _))
  have hOutput : answer.length ≤ width := by
    have hLen : answer.length ≤ F * L := by
      refine (hC p).trans ?_
      dsimp only [F]
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
      exact Nat.mul_le_mul_left C (Nat.add_le_add hp (Nat.succ_pos _ : 1 ≤ L))
    exact hLen.trans (Nat.mul_le_mul_right L (le_max_right _ _))
  exact updateEncodedReplayRegister_fromCfg tm bank.query bank.registers bank.copy
    bank.shared bank.separate bank.dest bank.source bank.scratch
    encLayerControllerTally encLayerSweepRequest encO p (f p)
    _ _ width (hRun p a hp) hInput hOutput padded ready blank heads

section LayerContinuation

open MultiTapeTM

private abbrev StaticWorkAction (m : ℕ) := Fin m → Option (Option Bool) × SignType

private def staticWorkScript {m : ℕ} (script : List (StaticWorkAction m)) :
    MultiTapeTM m Bool (Fin (script.length + 1)) :=
  MultiTapeTM.ofTr 0 fun q _ _ =>
    if h : q.val < script.length then
      ⟨0, script[q.val], none, some ⟨q.val + 1, Nat.succ_lt_succ h⟩⟩
    else ⟨0, fun _ => (none, 0), none, none⟩

private def applyStaticWorkAction {m : ℕ}
    (cfg : Cfg m Bool Unit input) (action : StaticWorkAction m) : Cfg m Bool Unit input :=
  (⟨0, action, none, none⟩ : Turing.Action m Bool Unit).apply cfg

private theorem runFrom_staticWorkScript {m : ℕ} (script : List (StaticWorkAction m))
    (suffix : List (StaticWorkAction m)) (index : Fin (script.length + 1))
    (hSuffix : script.drop index.val = suffix) (cfg : Cfg m Bool Unit input) :
    (staticWorkScript script).runFrom (cfg.withState (some index)) (suffix.length + 1) =
      (suffix.foldl applyStaticWorkAction cfg).withState none := by
  induction suffix generalizing index cfg with
  | nil =>
    have hIndex : ¬ index.val < script.length := by
      have he := congrArg List.length hSuffix
      simp only [List.length_drop, List.length_nil] at he
      omega
    rw [List.length_nil, Nat.zero_add, runFrom_one, step_of_state rfl]
    simp only [staticWorkScript, tr_ofTr, dite_eq_right hIndex, List.foldl_nil]
    refine Cfg.ext rfl ?_ ?_ ?_ ?_
    · simp [Action.apply_inputPos, Cfg.withState]
    · funext i j
      simp [Action.apply_workTapes, Cfg.withState]
    · funext i
      simp [Action.apply_workTapePos, Cfg.withState]
    · simp [Action.apply_output, Cfg.withState]
  | cons action rest ih =>
    have hIndex : index.val < script.length := by
      have he := congrArg List.length hSuffix
      simp only [List.length_drop, List.length_cons] at he
      omega
    have hGet : script[index.val] = action := by
      have he := congrArg (fun xs => xs[0]?) hSuffix
      simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero,
        List.getElem?_eq_getElem hIndex, Option.some.injEq] at he
      exact he
    have hRest : script.drop (index.val + 1) = rest := by
      have he := congrArg (List.drop 1) hSuffix
      rw [List.drop_drop] at he
      simpa only [List.drop_succ_cons, List.drop_zero] using he
    let next : Fin (script.length + 1) := ⟨index.val + 1, Nat.succ_lt_succ hIndex⟩
    rw [List.length_cons, show rest.length + 1 + 1 = 1 + (rest.length + 1) by omega,
      runFrom_add, runFrom_one, step_of_state rfl]
    simp only [staticWorkScript, tr_ofTr, dite_eq_left hIndex, hGet, List.foldl_cons]
    change (staticWorkScript script).runFrom
      ((applyStaticWorkAction cfg action).withState (some next)) (rest.length + 1) = _
    exact ih next hRest (applyStaticWorkAction cfg action)

private def fixedWriteActions {m : ℕ} (words : Fin m → List Bool) (width : ℕ) :
    List (StaticWorkAction m) :=
  (List.range width).map fun j i => (((words i)[j]?).map some, 1)

private theorem foldl_fixedWriteActions {m : ℕ} (words : Fin m → List Bool) (width : ℕ)
    (c : Cfg m Bool Unit input) (hState : c.state = none)
    (hBlank : ∀ i j, c.workTapes i j = none)
    (hHeads : ∀ i, c.workTapePos i = 0) :
    (fixedWriteActions words width).foldl applyStaticWorkAction c =
      { c with state := none, workTapes := fun i => tapeOfList ((words i).take width)
               workTapePos := fun _ => (width : ℤ) } := by
  induction width with
  | zero =>
    change c = _
    refine Cfg.ext hState rfl (funext fun i => ?_) (funext hHeads) rfl
    simpa only [List.take_zero, tapeOfList_nil] using funext (hBlank i)
  | succ width ih =>
    rw [fixedWriteActions, List.range_succ, List.map_append, List.foldl_append]
    change applyStaticWorkAction ((fixedWriteActions words width).foldl applyStaticWorkAction c)
      (fun i => (((words i)[width]?).map some, 1)) = _
    rw [ih]
    refine Cfg.ext rfl ?_ ?_ ?_ ?_
    · simp [applyStaticWorkAction, Action.apply_inputPos]
    · funext i
      have hTake : (words i).take (width + 1) =
          (words i).take width ++ ((words i)[width]?).toList := List.take_add_one
      change _ = tapeOfList ((words i).take (width + 1))
      rw [hTake]
      cases hGet : (words i)[width]? with
      | none => simp [applyStaticWorkAction, Action.apply_workTapes, hGet]
      | some bit =>
        obtain ⟨hIndex, _⟩ := List.getElem?_eq_some_iff.mp hGet
        have hLen : ((words i).take width).length = width := by
          simp [List.length_take, hIndex.le]
        simp only [applyStaticWorkAction, Action.apply_workTapes, hGet, Option.map_some,
          Option.toList_some]
        rw [tapeOfList_append_single, hLen]
    · funext i
      simp [applyStaticWorkAction, Action.apply_workTapePos]
    · simp [applyStaticWorkAction, Action.apply_output]

private def fixedMoveActions {m : ℕ} (offset : Fin m → ℤ) (steps : ℕ) :
    List (StaticWorkAction m) :=
  (List.range steps).map fun j i =>
    (none, if j < (offset i).natAbs then if 0 ≤ offset i then 1 else -1 else 0)

private theorem foldl_fixedMoveActions {m : ℕ} (offset : Fin m → ℤ) (steps : ℕ)
    (c : Cfg m Bool Unit input) (hState : c.state = none) :
    (fixedMoveActions offset steps).foldl applyStaticWorkAction c =
      { c with
        state := none
        workTapePos := fun i =>
          c.workTapePos i +
            if 0 ≤ offset i then (↑(min steps (offset i).natAbs) : ℤ)
            else -(↑(min steps (offset i).natAbs) : ℤ) } := by
  induction steps with
  | zero =>
    change c = _
    refine Cfg.ext hState rfl rfl (funext fun i => ?_) rfl
    simp
  | succ steps ih =>
    rw [fixedMoveActions, List.range_succ, List.map_append, List.foldl_append]
    change applyStaticWorkAction
      ((fixedMoveActions offset steps).foldl applyStaticWorkAction c)
      (fun i => (none, if steps < (offset i).natAbs then if 0 ≤ offset i then 1 else -1 else 0)) = _
    rw [ih]
    refine Cfg.ext rfl ?_ ?_ (funext fun i => ?_) ?_
    · simp [applyStaticWorkAction, Action.apply_inputPos]
    · funext i j
      simp [applyStaticWorkAction, Action.apply_workTapes]
    · have inc : min (steps + 1) (offset i).natAbs =
          min steps (offset i).natAbs + if steps < (offset i).natAbs then 1 else 0 := by
        split <;> omega
      simp only [applyStaticWorkAction, Action.apply_workTapePos, inc]
      by_cases hLess : steps < (offset i).natAbs <;> by_cases hSign : 0 ≤ offset i <;>
        simp [hLess, hSign] <;> omega
    · simp [applyStaticWorkAction, Action.apply_output]

private noncomputable def initializeFixedWorkTapes {m : ℕ}
    (words : Fin m → List Bool) (heads : Fin m → ℤ) :=
  let width := ∑ i, (words i).length
  let offset i := heads i - (width : ℤ)
  let steps := ∑ i, (offset i).natAbs
  staticWorkScript (fixedWriteActions words width ++ fixedMoveActions offset steps)

/-- A finite schedule installs a fixed layout on otherwise blank work tapes. -/
private theorem runsBetween_initializeFixedWorkTapes {m : ℕ}
    (words : Fin m → List Bool) (heads : Fin m → ℤ) (cfg : Cfg m Bool Unit input)
    (hState : cfg.state = none)
    (hBlank : ∀ i j, cfg.workTapes i j = none) (hOrigin : ∀ i, cfg.workTapePos i = 0) :
    let width := ∑ i, (words i).length
    let steps := ∑ i, (heads i - (width : ℤ)).natAbs
    RunsBetween (initializeFixedWorkTapes words heads) cfg
      { cfg with state := none, workTapes := fun i => tapeOfList (words i), workTapePos := heads }
      (width + steps + 1) (m * (width + steps + 2)) := by
  intro width steps
  let offset (i : Fin m) := heads i - (width : ℤ)
  let write := fixedWriteActions words width
  let move := fixedMoveActions offset steps
  have hLen : (write ++ move).length = width + steps := by
    simp [write, move, fixedWriteActions, fixedMoveActions]
  have hRun := runFrom_staticWorkScript (write ++ move) (write ++ move) 0 rfl cfg
  change (initializeFixedWorkTapes words heads).runFrom _ _ = _ at hRun
  conv at hRun =>
    lhs
    arg 2
    rw [hLen]
  rw [List.foldl_append] at hRun
  have hWrite := foldl_fixedWriteActions words width cfg hState hBlank hOrigin
  have hAllWord (i : Fin m) : (words i).length ≤ width :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (words j).length) (Finset.mem_univ i)
  have hTapes : (fun i => tapeOfList ((words i).take width)) = fun i => tapeOfList (words i) :=
    funext fun i => congrArg tapeOfList (List.take_of_length_le (hAllWord i))
  rw [hTapes] at hWrite
  apply RunsBetween.of_runFrom
  refine hRun.trans ?_
  rw [hWrite]
  have hEnd := foldl_fixedMoveActions offset steps
    { cfg with state := none, workTapes := fun i => tapeOfList (words i)
               workTapePos := fun _ => (width : ℤ) } rfl
  rw [hEnd]
  refine Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl
  have hOffset : (offset i).natAbs ≤ steps :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (offset j).natAbs) (Finset.mem_univ i)
  change (width : ℤ) +
    (if 0 ≤ offset i then (↑(min steps (offset i).natAbs) : ℤ)
      else -(↑(min steps (offset i).natAbs) : ℤ)) = heads i
  rw [min_eq_right hOffset]
  by_cases hi : 0 ≤ offset i
  · rw [ite_eq_left hi, Int.natAbs_of_nonneg hi]
    dsimp only [offset]
    omega
  · rw [ite_eq_right hi, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hi), neg_neg]
    dsimp only [offset]
    omega

private noncomputable def writeLayerRestartWord {m : ℕ} (dest : Fin m) (word : List Bool) :=
  (initializeFixedWorkTapes (fun _ : Fin 1 => word) (fun _ => 0)).extendTapes (tapeEmb dest)

private theorem runsBetween_writeLayerRestartWord {m : ℕ} (dest : Fin m) (word : List Bool)
    (cfg : Cfg m Bool Unit input) (hBlank : cfg.workTapes dest = tapeOfList [])
    (hOrigin : cfg.workTapePos dest = 0) :
    let clock := word.length + 1 + word.length + 2
    let out : Cfg m Bool Unit input :=
      { cfg with workTapes := Function.update cfg.workTapes dest (tapeOfList word) }
    RunsBetween (writeLayerRestartWord dest word) cfg out clock (m * (clock + 1)) := by
  intro clock out
  let view := (viewCfg (tapeEmb dest) cfg).withState (none : Option Unit)
  let finish : Cfg 1 Bool Unit input :=
    { view with state := none, workTapes := fun _ => tapeOfList word, workTapePos := fun _ => 0 }
  have hSmall := runsBetween_initializeFixedWorkTapes (fun _ : Fin 1 => word) (fun _ => 0)
    view rfl
    (fun i j => by
      change cfg.workTapes (tapeEmb dest i) j = none
      rw [tapeEmb_apply, hBlank, tapeOfList_nil])
    (fun i => by
      change cfg.workTapePos (tapeEmb dest i) = 0
      rw [tapeEmb_apply, hOrigin])
  have hRun : RunsBetween (initializeFixedWorkTapes (fun _ : Fin 1 => word) (fun _ => 0))
      view finish clock (clock + 1) := by
    apply hSmall.mono
    · simp [clock]
      omega
    · simp [clock]
      omega
  have hView : RunsBetween (initializeFixedWorkTapes (fun _ : Fin 1 => word) (fun _ => 0))
      (viewCfg (tapeEmb dest) cfg) finish clock (clock + 1) := hRun
  have hExt := hView.extendTapes (tapeEmb dest)
  apply RunsBetween.of_runFrom
  refine hExt.1.trans (Cfg.ext rfl rfl ?_ ?_ rfl)
  · funext i
    change (embed (tapeEmb dest) finish cfg.workTapes cfg.workTapePos).workTapes i =
      Function.update cfg.workTapes dest (tapeOfList word) i
    by_cases hi : i = dest
    · subst i
      rw [Function.update_self]
      exact embed_workTapes_embed (tapeEmb dest) finish _ _ 0
    · rw [Function.update_of_ne hi]
      exact embed_workTapes_of_notMem_range (tapeEmb dest) finish _ _ (by
        rintro ⟨j, hj⟩
        exact hi (hj.symm.trans (tapeEmb_apply dest j)))
  · funext i
    by_cases hi : i = dest
    · subst i
      exact (embed_workTapePos_embed (tapeEmb dest) finish
        cfg.workTapes cfg.workTapePos 0).trans hOrigin.symm
    · exact embed_workTapePos_of_notMem_range (tapeEmb dest) finish
        cfg.workTapes cfg.workTapePos (by
          rintro ⟨j, hj⟩
          exact hi (hj.symm.trans (tapeEmb_apply dest j)))

private noncomputable def restartLayerAfterRequestTM {m : ℕ} (tally state : Fin m) :=
  (clearWorkTapes Bool [tally]).seq
    (writeLayerRestartWord state
      (encSilentOption encNextLayerState (some initialLayerControllerState)))

/-- Clear the prior tally and start the next controller scan. The head, stack and request
are retained, and there is exactly one completed auxiliary trace. -/
private theorem restartLayerAfterRequest_runBranch {m : ℕ} {S : Type} {tally state : Fin m}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (oldWord : List Bool)
    (hDistinct : state ≠ tally)
    (hTally : cfg.tapes.workTapes tally = tapeOfList oldWord)
    (hTallyOrigin : cfg.tapes.workTapePos tally = 0)
    (hBlank : cfg.tapes.workTapes state = tapeOfList [])
    (hStateOrigin : cfg.tapes.workTapePos state = 0) :
    let tm := restartLayerAfterRequestTM tally state
    let machine := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
    let start := Sequential.start machine cfg
    let word := encSilentOption encNextLayerState (some initialLayerControllerState)
    let clock := 3 * (oldWord.length + 1) + 3 + (word.length + 1 + word.length + 2)
    let erased := clearLayerControllerTally tally cfg
    let data : Cfg m Bool Unit input := { erased.tapes.withState none with
      workTapes := Function.update erased.tapes.workTapes state (tapeOfList word) }
    let out : AuxPDA.Cfg m Bool Bool (layerMachineState machine) input :=
      ⟨data.withState none, cfg.stack⟩
    machine.HaltsWithin clock start ∧
      (∃ trace, machine.runBranch start trace = some out ∧
        ∀ other done, machine.runBranch start other = some done → done.Halted →
          other = trace ∧ done = out) ∧
      ∀ radius : ℕ, (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace done, machine.runBranch start trace = some done →
          ∀ i, |done.tapes.workTapePos i| ≤ (radius + clock : ℕ) := by
  intro tm machine start word clock erased data out
  have hClear := runsBetween_clearLayerControllerTally tally cfg oldWord hTally hTallyOrigin
  have hErased : (erased.tapes.withState (none : Option Unit)).workTapes state = tapeOfList [] :=
    (Function.update_of_ne hDistinct _ _).trans hBlank
  have hWrite := runsBetween_writeLayerRestartWord state word (erased.tapes.withState none)
    hErased hStateOrigin
  obtain ⟨hTime, hDone⟩ := deterministicAux_runBetween tm cfg data (hClear.seq hWrite)
  refine ⟨hTime, hDone, ?_⟩
  intro radius hHeads trace done hRun i
  exact abs_workTapePos_le_of_length_le hRun hHeads (hTime.length_le hRun) i

/-- Replace the retained request and the controller state while keeping the nested sweep. -/
private def installLayerControllerRegisters {n k q : ℕ} {S T : Type}
    (cfg : AuxPDA.Cfg (controllerTapeCount n k q) Bool Bool S input)
    (regs : LayerControllerRegisters) (control : Option T) :
    AuxPDA.Cfg (controllerTapeCount n k q) Bool Bool T input :=
  let ctx := controllerExtraBlock n k q 0
  let state := controllerRouteBlock n k q 2
  let data : Cfg (controllerTapeCount n k q) Bool T input :=
    { cfg.tapes.withState control with
      workTapes := Function.update
        (Function.update cfg.tapes.workTapes ctx (tapeOfList (encLayerSweepRequest regs.request)))
        state (tapeOfList (encSilentOption encNextLayerState regs.state)) }
  ⟨data, cfg.stack⟩

private theorem CompiledLayerControllerWorkspace.installRegisters
    {core capacity k q : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker width cfg regs)
    (next : LayerControllerRegisters) (control : Option T) :
    CompiledLayerControllerWorkspace k q layout marker width
      (installLayerControllerRegisters cfg next control) next := by
  let n := core + 2 + 4 + capacity + 1 + 1
  let pad := controllerSweepPad n k q
  let ctx := controllerExtraBlock n k q 0
  let state := controllerRouteBlock n k q 2
  have hCtx : ctx ∉ Set.range pad :=
    controllerSweepPad_notMem (show n ≤ n + 8 + (k + 1 + 1) + (q + 1 + 1) by omega)
  have hState : state ∉ Set.range pad :=
    controllerSweepPad_notMem (show n ≤ n + 2 by omega)
  let revised :=
    Function.update cfg.tapes.workTapes ctx (tapeOfList (encLayerSweepRequest next.request))
  let words := Function.update revised state
    (tapeOfList (encSilentOption encNextLayerState next.state))
  refine ⟨?_, ?_⟩
  · refine ready.sweep.congr (Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl) rfl
    change words (pad i) = cfg.tapes.workTapes (pad i)
    have hs : pad i ≠ state := fun h => hState ⟨i, h⟩
    have hc : pad i ≠ ctx := fun h => hCtx ⟨i, h⟩
    rw [show words (pad i) = revised (pad i) from Function.update_of_ne hs _ _]
    exact Function.update_of_ne hc _ _
  · intro i hi
    refine ⟨?_, (ready.outer i hi).2⟩
    change words i = tapeOfList (controllerOuterWord (n := n) (k := k) (q := q) next i)
    have hDifferent : ctx ≠ state := by
      intro h
      have he := congrArg Fin.val h
      change n + 8 + (k + 1 + 1) + (q + 1 + 1) = n + 2 at he
      omega
    by_cases hs : i = state
    · subst i
      change words state = tapeOfList (if state.val = n + 2 then _ else _)
      rw [ite_eq_left (show state.val = n + 2 from rfl)]
      exact Function.update_self state
        (tapeOfList (encSilentOption encNextLayerState next.state)) revised
    · by_cases hc : i = ctx
      · subst i
        rw [show words ctx = revised ctx from Function.update_of_ne hDifferent _ _]
        have h := Function.update_self ctx (tapeOfList (encLayerSweepRequest next.request))
          cfg.tapes.workTapes
        change revised ctx = tapeOfList (if ctx.val = n + 2 then _ else
          if ctx.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) then _ else [])
        have hNot : ctx.val ≠ n + 2 := fun hEq => hDifferent (Fin.ext hEq)
        have hIndex : ctx.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) := rfl
        rw [ite_eq_right hNot, ite_eq_left hIndex]
        exact h
      · have hss : i.val ≠ n + 2 := fun h => hs (Fin.ext h)
        have hcc : i.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) :=
          fun h => hc (Fin.ext h)
        rw [show words i = revised i from Function.update_of_ne hs _ _]
        rw [show revised i = cfg.tapes.workTapes i from Function.update_of_ne hc _ _]
        rw [(ready.outer i hi).1]
        change tapeOfList (if i.val = n + 2 then _ else
          if i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) then _ else []) =
          tapeOfList (if i.val = n + 2 then _ else
          if i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) then _ else [])
        rw [ite_eq_right hss, ite_eq_right hcc, ite_eq_right hss, ite_eq_right hcc]


/-- After the packed context update, erase the old tally and lay out the next scan's state.
The controller regains its workspace invariant and the added query tapes stay prepared. -/
private theorem CompiledLayerControllerCompletion.restartWithRequest
    {core capacity k q : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {context : LayerSweepRequest}
    (complete : CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
      layout marker width cfg context)
    (a : ℕ) (nextContext : LayerSweepRequest) (oldWord : List Bool) (control : Option T)
    (hTally : cfg.tapes.workTapes (controllerRouteBlock (core + 2 + 4 + capacity + 1 + 1) k q 4) =
      tapeOfList oldWord) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let pad := layerAdvancePad (controllerTapeCount n k q) a
    let oldTally := controllerRouteBlock n k q 4
    let state := controllerRouteBlock n k q 2
    let contextTape := controllerExtraBlock n k q 0
    let padded := padLayerAdvance a cfg
    let updated := {
      padded.tapes.withState control with
      workTapes := Function.update padded.tapes.workTapes (pad contextTape)
        (tapeOfList (encLayerSweepRequest nextContext)) }
    let entry : AuxPDA.Cfg _ Bool Bool T input := ⟨updated, padded.stack⟩
    let machine := ofMultiTapeCTM (StackSym := Bool) <|
      MultiTapeCTM.ofDeterministic (restartLayerAfterRequestTM (pad oldTally) (pad state))
    let start := Sequential.start machine entry
    let word := encSilentOption encNextLayerState (some initialLayerControllerState)
    let clock := 3 * (oldWord.length + 1) + 3 + (word.length + 1 + word.length + 2)
    machine.HaltsWithin clock start ∧
      (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted) ∧
      (∀ radius : ℕ, (∀ i, |entry.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (radius + clock : ℕ)) ∧
      ∀ trace out, machine.runBranch start trace = some out → out.Halted →
        padLayerAdvance a ⟨viewCfg pad out.tapes, out.stack⟩ = out ∧
          CompiledLayerControllerWorkspace k q layout marker width
            ⟨viewCfg pad out.tapes, out.stack⟩ ⟨nextContext, some initialLayerControllerState⟩ := by
  intro n pad oldTally state contextTape padded updated entry machine start word clock
  have hDistinct : state ≠ oldTally :=
    (controllerRouteBlock n k q).injective.ne (by decide : (2 : Fin 8) ≠ 4)
  have hContext (i : Fin 8) : controllerRouteBlock n k q i ≠ contextTape := by
    intro h
    have hv := congrArg Fin.val h
    change n + i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) at hv
    omega
  have hOn (i : Fin (controllerTapeCount n k q)) (hi : i ≠ contextTape) :
      entry.tapes.workTapes (pad i) = cfg.tapes.workTapes i := by
    change Function.update padded.tapes.workTapes (pad contextTape)
      (tapeOfList (encLayerSweepRequest nextContext)) (pad i) = _
    rw [Function.update_of_ne (pad.injective.ne hi)]
    exact embed_workTapes_embed pad cfg.tapes _ _ i
  have hHeads (i : Fin (controllerTapeCount n k q)) :
      entry.tapes.workTapePos (pad i) = cfg.tapes.workTapePos i := by
    change padded.tapes.workTapePos (pad i) = _
    exact embed_workTapePos_embed pad cfg.tapes _ _ i
  have hPacked := complete.cleared.ready.registers.packed
  have hBlank : cfg.tapes.workTapes state = tapeOfList [] := by
    have h := hPacked.words 3
    change Function.update cfg.tapes.workTapes oldTally (tapeOfList []) state =
      tapeOfList (encSilentOption encNextLayerState none) at h
    simpa only [Function.update_of_ne hDistinct, encSilentOption_none] using h
  have hOrigin : cfg.tapes.workTapePos state = 0 := hPacked.origins 3
  obtain ⟨hTime, ⟨canonical, hRun, hUnique⟩, hBound⟩ :=
    restartLayerAfterRequest_runBranch entry oldWord (pad.injective.ne hDistinct)
      ((hOn oldTally (hContext 4)).trans hTally) ((hHeads oldTally).trans complete.tally_origin)
      ((hOn state (hContext 2)).trans hBlank) ((hHeads state).trans hOrigin)
  refine ⟨hTime, ⟨canonical, ⟨_, hRun, rfl⟩, ?_⟩, hBound, ?_⟩
  · rintro trace ⟨out, hr, hh⟩
    exact (hUnique trace out hr hh).1
  · intro trace out hr hh
    let regs : LayerControllerRegisters := ⟨nextContext, some initialLayerControllerState⟩
    let installed := installLayerControllerRegisters (clearLayerControllerTally oldTally cfg) regs
      (none : Option (layerMachineState machine))
    have hReady := complete.cleared.installRegisters regs
      (none : Option (layerMachineState machine))
    have hOut := (hUnique trace out hr hh).2
    rw [hOut]
    refine ⟨?_, ?_⟩
    · apply padLayerAdvance_viewCfg_eq
      intro i hi
      have hOff (j) : i ≠ pad j := fun e => hi ⟨j, e.symm⟩
      refine ⟨?_, ?_⟩
      · change Function.update
          (Function.update (Function.update padded.tapes.workTapes (pad contextTape)
            (tapeOfList (encLayerSweepRequest nextContext))) (pad oldTally) (tapeOfList []))
            (pad state) (tapeOfList word) i = _
        rw [Function.update_of_ne (hOff state), Function.update_of_ne (hOff oldTally),
          Function.update_of_ne (hOff contextTape)]
        exact embed_workTapes_of_notMem_range pad cfg.tapes _ _ hi
      · change padded.tapes.workTapePos i = _
        exact embed_workTapePos_of_notMem_range pad cfg.tapes _ _ hi
    suffices he : (⟨viewCfg pad _ , entry.stack⟩ :
        AuxPDA.Cfg _ Bool Bool (layerMachineState machine) input) = installed by
      rw [he]
      exact hReady
    congr 1
    refine Cfg.ext rfl rfl ?_ (funext hHeads) rfl
    change Function.update
      (Function.update (Function.update padded.tapes.workTapes (pad contextTape)
        (tapeOfList (encLayerSweepRequest nextContext))) (pad oldTally) (tapeOfList []))
        (pad state) (tapeOfList word) ∘ pad =
      Function.update
        (Function.update (Function.update cfg.tapes.workTapes oldTally (tapeOfList []))
          contextTape (tapeOfList (encLayerSweepRequest nextContext)))
        state (tapeOfList word)
    have hbase : padded.tapes.workTapes ∘ pad = cfg.tapes.workTapes :=
      funext fun i => embed_workTapes_embed pad cfg.tapes _ _ i
    simp only [Function.update_comp_eq_of_injective _ pad.injective, hbase]
    rw [Function.update_comm (hContext 4)]


private noncomputable def nativeLayerRequestThenRestart {a n k q : ℕ} {Q : Type}
    (tm : MultiTapeTM (a + 1) Bool Q) :=
  let m := controllerTapeCount n k q
  let pad := layerAdvancePad m a
  let bank := layerAdvanceBank n k q a
  let restart := restartLayerAfterRequestTM (pad (controllerRouteBlock n k q 4))
    (pad (controllerRouteBlock n k q 2))
  (updatePackedReplayRegister tm bank.query bank.registers bank.copy).seq
    (ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic restart))

private theorem nativeLayerRequestThenRestart_finite {a n k q : ℕ} {Q : Type} [Finite Q]
    (tm : MultiTapeTM (a + 1) Bool Q) :
    Finite (layerMachineState (nativeLayerRequestThenRestart (n := n) (k := k) (q := q) tm)) := by
  let m := controllerTapeCount n k q
  let pad := layerAdvancePad m a
  let bank := layerAdvanceBank n k q a
  let _ := updatePackedReplayRegister_finite tm bank.query bank.registers bank.copy
  dsimp only [nativeLayerRequestThenRestart, restartLayerAfterRequestTM, writeLayerRestartWord,
    initializeFixedWorkTapes, staticWorkScript, layerMachineState]
  infer_instance

private theorem nativeLayerRequestThenRestart_deterministic {a n k q : ℕ} {Q : Type}
    (tm : MultiTapeTM (a + 1) Bool Q) :
    let machine := nativeLayerRequestThenRestart (n := n) (k := k) (q := q) tm
    ∀ cfg : AuxPDA.Cfg _ Bool Bool (layerMachineState machine) input,
      (machine.actions cfg).length ≤ 1 := by
  intro machine
  let pad := layerAdvancePad (controllerTapeCount n k q) a
  let bank := layerAdvanceBank n k q a
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let restart := restartLayerAfterRequestTM (pad (controllerRouteBlock n k q 4))
    (pad (controllerRouteBlock n k q 2))
  exact seq_actions_length_le_one update _
    (updatePackedReplayRegister_deterministic tm bank.query bank.registers bank.copy)
    (ofDeterministic_actions_length_le_one restart)

private abbrev NativeLayerRestartSpec {A : Type} (encA : A ↪ List Bool) (factor : ℕ)
    {k : ℕ} {Q : Type} (tm : MultiTapeTM (k + 1) Bool Q) (B D W F : ℕ)
    (transform : Option (Option LayerScanTally) × LayerSweepRequest → LayerSweepRequest) : Prop :=
  ∀ a (context : LayerSweepRequest) (tally : Option LayerScanTally),
    let oldWord := encLayerControllerTally (some tally)
    let nextContext := transform (some tally, context)
    let word := encSilentOption encNextLayerState (some initialLayerControllerState)
    let updateWidth := max factor F * ((encA a).length.log2 + 1)
    let updateClock := B * ((encA a).length + 1) ^ D + layerQueryPadding updateWidth
    let restartClock := (3 * factor + (6 + (word.length + 1 + word.length + 2))) *
      ((encA a).length.log2 + 1)
    (encLayerCompletionQuery (some tally, context)).length ≤
      factor * ((encA a).length.log2 + 1) →
    ∀ {core capacity kCmd kReply : ℕ} {S : Type} (layout : ReplayVisitLayout core)
      (marker : List Bool) (width : ℕ),
      let nested := core + 2 + 4 + capacity + 1 + 1
      let m := controllerTapeCount nested kCmd kReply
      let pad := layerAdvancePad m k
      ∀ (cfg : AuxPDA.Cfg m Bool Bool S (encA a)),
      CompiledLayerControllerCompletion (capacity := capacity) (k := kCmd) (q := kReply)
        layout marker width cfg context →
      cfg.tapes.workTapes (controllerRouteBlock nested kCmd kReply 4) = tapeOfList oldWord →
      let padded := padLayerAdvance k cfg
      let machine := nativeLayerRequestThenRestart (n := nested) (k := kCmd) (q := kReply) tm
      let start := Sequential.start machine padded
      machine.HaltsWithin (updateClock + restartClock) start ∧
      (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted) ∧
      (∀ radius : ℕ, (∀ i, |padded.tapes.workTapePos i| ≤ (radius : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤
            (radius + W * ((encA a).length.log2 + 1) + m + layerQueryPadding updateWidth +
              restartClock : ℕ)) ∧
      ∀ trace out, machine.runBranch start trace = some out → out.Halted →
        padLayerAdvance k ⟨viewCfg pad out.tapes, out.stack⟩ = out ∧
          CompiledLayerControllerWorkspace kCmd kReply layout marker width
            ⟨viewCfg pad out.tapes, out.stack⟩
            ⟨nextContext, some initialLayerControllerState⟩

/-- Replace the retained request and restart the scan after a tagged tally.
The continuation has a unique completed trace and restores the nested workspace. -/
private theorem exists_nativeLayerRequestThenRestart {A : Type}
    (encA : A ↪ List Bool) (factor : ℕ)
    (transform : Option (Option LayerScanTally) × LayerSweepRequest → LayerSweepRequest)
    (hTransform : ComputableInSpace transform encLayerCompletionQuery encLayerSweepRequest
      (fun p => (encLayerCompletionQuery p).length)) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (B D W F : ℕ),
      NativeLayerRestartSpec encA factor tm B D W F transform := by
  obtain ⟨k, Q, hQ, tm, B, D, W, F, hUpdate⟩ :=
    exists_nativeLayerCompletionQuery encA factor encLayerSweepRequest hTransform
  refine ⟨k, Q, hQ, tm, B, D, W, F, ?_⟩
  intro a context tally oldWord nextContext word updateWidth updateClock restartClock hSize
    core capacity
    kCmd kReply S layout marker width nested m pad cfg hComplete hTally padded machine start
  let bank := layerAdvanceBank nested kCmd kReply k
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let restart := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (restartLayerAfterRequestTM (pad (controllerRouteBlock nested kCmd kReply 4))
      (pad (controllerRouteBlock nested kCmd kReply 2))))
  obtain ⟨hTime, ⟨before, hPrefix, hUniquePrefix⟩, hBound⟩ :=
    hUpdate a context tally hSize layout marker width cfg hComplete hTally
  obtain ⟨hRestartExact, ⟨after, ⟨final, hSuffix, hHalt⟩, _⟩, _, hReady⟩ :=
    hComplete.restartWithRequest k nextContext oldWord
      (none : Option (layerMachineState update)) hTally
  let L := (encA a).length.log2 + 1
  have hOldSize : oldWord.length ≤ factor * L := by
    change (encProd encLayerControllerTally encLayerSweepRequest
      (some tally, context)).length ≤ factor * L at hSize
    rw [length_encProd] at hSize
    change 2 * oldWord.length + 1 + (encLayerSweepRequest context).length ≤ factor * L at hSize
    omega
  have hRestart := hRestartExact.mono (larger := restartClock) (by
    change 3 * (oldWord.length + 1) + 3 + (word.length + 1 + word.length + 2) ≤
      (3 * factor + (6 + (word.length + 1 + word.length + 2))) * L
    have hConstant := Nat.mul_le_mul_left (6 + (word.length + 1 + word.length + 2))
      (show 1 ≤ L from Nat.succ_pos _)
    simp only [Nat.mul_one] at hConstant
    rw [Nat.add_mul, Nat.mul_assoc]
    omega)
  have hStart : start = Sequential.left restart (Sequential.start update padded) := by
    change Sequential.start (update.seq restart) padded = _
    exact Sequential.start_seq update restart _
  have hDet := updatePackedReplayRegister_deterministic (input := encA a)
    tm bank.query bank.registers bank.copy
  have hDetFull := nativeLayerRequestThenRestart_deterministic (input := encA a)
    (n := nested) (k := kCmd) (q := kReply) tm
  have hExact : machine.runBranch start (before ++ after) = some (Sequential.right final) :=
    hStart.symm ▸ Sequential.runBranch_append update restart hPrefix rfl hSuffix
  have hEnd : (Sequential.right (First := layerMachineState update) final).Halted :=
    Option.map_eq_none_iff.mpr hHalt
  refine ⟨?_,
    ⟨before ++ after, ⟨_, hExact, hEnd⟩, ?_⟩, ?_, ?_⟩
  · rw [hStart]
    exact Sequential.haltsWithin_left_of_unique_first update restart hTime
      (fun trace out hr hh => (hUniquePrefix trace out hr hh).2) hRestart
  · rintro trace ⟨out, hr, hh⟩
    exact runBranch_unique_of_actions_length_le_one machine hDetFull hr hExact hh hEnd
  · intro radius hOrigin trace out hr
    rw [hStart] at hr
    apply Sequential.abs_workTapePos_le_of_short_second update restart
      hDet hPrefix rfl _ hRestart hr
    intro trace out run i
    simpa only [Nat.add_sub_cancel] using hBound radius hOrigin trace out run i
  · intro trace out hr hh
    have he := runBranch_unique_of_actions_length_le_one machine hDetFull hr hExact hh hEnd
    rw [he, hExact, Option.some.injEq] at hr
    subst out
    obtain ⟨hPad, hw, ho⟩ := hReady after final hSuffix hHalt
    exact ⟨congrArg (Sequential.right (First := layerMachineState update)) hPad,
      hw.congr rfl rfl, ho⟩

open MultiTapeTM.ComputableInSpace AuxPDACompiler

/-- A successful final tally decides whether the output gate is true.
An unfinished scan or an isolation tie does not publish a verdict. -/
private def layerTallyVerdict (tag : Option (Option LayerScanTally)) : Option Bool :=
  tag.join.map fun tally => !decide (tally.count = 0)

private theorem layerTallyVerdict_inSpace :
    ComputableInSpace layerTallyVerdict encLayerControllerTally (encSilentOption encBool)
      (fun tag => (encLayerControllerTally tag).length) := by
  have h := budget_id (enc := encNativeLayerTally) (.refl _)
  have hCount := encNativeLayerTally_count_budget h
  have hVerdict := budget_optionSome (budget_boolNot (budget_natIsZero hCount))
  exact (optionElim none (optionElim none hVerdict)).of_enc_eq fun tag => by
    rcases tag with _ | (_ | tally) <;> rfl

private theorem layerCompletionVerdict_inSpace :
    ComputableInSpace (fun p : Option (Option LayerScanTally) × LayerSweepRequest =>
      layerTallyVerdict p.1) encLayerCompletionQuery (encSilentOption encBool)
      (fun p => (encLayerCompletionQuery p).length) :=
  budget_comp_linear layerTallyVerdict_inSpace (fst encLayerControllerTally encLayerSweepRequest)

/-- Read the payload cell after a present option tag without writing on any tape. -/
private def advanceLayerTag {m : ℕ} (tape : Fin m) : Turing.Action m Bool Bool :=
  ⟨0, (fun i => (none, if i = tape then 1 else 0)), none, some true⟩

private theorem advanceLayerTag_apply {m : ℕ} (tape : Fin m) (cfg : Cfg m Bool Bool input) :
    (advanceLayerTag tape).apply cfg =
      ⟨some true, cfg.inputPos, cfg.workTapes,
        (fun i => cfg.workTapePos i + (if i = tape then 1 else 0)), cfg.output⟩ := by
  refine Cfg.ext rfl ?_ (funext fun _ => rfl) ?_ ?_
  · simp [advanceLayerTag, Action.apply_inputPos]
  · funext i
    by_cases hi : i = tape <;> simp [advanceLayerTag, Action.apply_workTapePos, hi]
  · simp [advanceLayerTag, Action.apply_output]

/-- The first step checks the option tag. A present tag advances to the payload
and lets the caller choose its action there. -/
private noncomputable def readLayerTag {m : ℕ} (tape : Fin m)
    (readPayload : (Fin m → Option Bool) → Turing.Action m Bool Bool) :
    MultiTapeTM m Bool Bool :=
  MultiTapeTM.ofTr false fun read _ work =>
    if read then readPayload work
    else if work tape = some true then advanceLayerTag tape
    else ⟨0, (fun _ => (none, 0)), none, none⟩

private theorem readLayerTag_step_tagged {m : ℕ} (tape : Fin m)
    (readPayload : (Fin m → Option Bool) → Turing.Action m Bool Bool)
    (cfg : Cfg m Bool Unit input) (hRead : cfg.workTapeSymbols tape = some true) :
    (readLayerTag tape readPayload).step (cfg.withState (some false)) =
      ⟨some true, cfg.inputPos, cfg.workTapes,
        (fun i => cfg.workTapePos i + (if i = tape then 1 else 0)), cfg.output⟩ := by
  rw [step_of_state rfl]
  have hTag : (cfg.withState (some false)).workTapeSymbols tape = some true := hRead
  simp only [readLayerTag, tr_ofTr, Bool.false_eq_true, ite_false, hTag, ite_true]
  exact advanceLayerTag_apply tape (cfg.withState (some false))

private theorem readLayerTag_step_untagged {m : ℕ} (tape : Fin m)
    (readPayload : (Fin m → Option Bool) → Turing.Action m Bool Bool)
    (cfg : Cfg m Bool Unit input) (hRead : cfg.workTapeSymbols tape ≠ some true) :
    (readLayerTag tape readPayload).step (cfg.withState (some false)) = cfg.withState none := by
  rw [step_of_state rfl]
  have hTag : (cfg.withState (some false)).workTapeSymbols tape ≠ some true := hRead
  simp only [readLayerTag, tr_ofTr, Bool.false_eq_true, ite_false, hTag]
  refine Cfg.ext rfl ?_ (funext fun _ => rfl) ?_ ?_
  · simp [Action.apply_inputPos, Cfg.withState]
  · funext i
    simp [Action.apply_workTapePos, Cfg.withState]
  · simp [Action.apply_output, Cfg.withState]

/-- Read the tagged verdict at its origin and emit the chosen decision bit. -/
private noncomputable def publishLayerVerdict {m : ℕ}
    (tape : Fin m) (acceptOn : Bool) : MultiTapeTM m Bool Bool :=
  readLayerTag tape fun work =>
    ⟨0, (fun i => (none, if i = tape then -1 else 0)),
      (work tape).map (· == acceptOn), none⟩

private theorem runsBetween_publishLayerVerdict {m : ℕ} (tape : Fin m) (acceptOn : Bool)
    (cfg : Cfg m Bool Unit input) (verdict : Option Bool)
    (hWord : cfg.workTapes tape = tapeOfList (encSilentOption encBool verdict))
    (hOrigin : cfg.workTapePos tape = 0) :
    let out := { cfg with output := cfg.output ++ (verdict.map (· == acceptOn)).toList }
    RunsBetween (publishLayerVerdict tape acceptOn) cfg out 2 (m * 3) := by
  intro out
  let tm := publishLayerVerdict tape acceptOn
  apply RunsBetween.of_runFrom
  change tm.runFrom (cfg.withState (some false)) 2 = out.withState none
  cases verdict with
  | none =>
    have hFirst : tm.step (cfg.withState (some false)) = cfg.withState none := by
      apply readLayerTag_step_untagged
      change cfg.workTapes tape (cfg.workTapePos tape) ≠ some true
      rw [hWord, hOrigin]
      decide
    rw [runFrom_succ, runFrom_one, hFirst, step_of_halt rfl]
    exact Cfg.ext rfl rfl rfl rfl (List.append_nil _).symm
  | some val =>
    let next : Cfg m Bool Bool input :=
      ⟨some true, cfg.inputPos, cfg.workTapes,
        (fun i => cfg.workTapePos i + (if i = tape then 1 else 0)), cfg.output⟩
    have hFirst : tm.step (cfg.withState (some false)) = next := by
      apply readLayerTag_step_tagged
      change cfg.workTapes tape (cfg.workTapePos tape) = some true
      rw [hWord, hOrigin]
      rfl
    have hVal : next.workTapeSymbols tape = some val := by
      change cfg.workTapes tape (cfg.workTapePos tape + (if tape = tape then 1 else 0)) = some val
      rw [hWord, hOrigin, ite_eq_left rfl, zero_add]
      rfl
    have hSecond : tm.step next = out.withState none := by
      rw [step_of_state rfl]
      simp only [tm, publishLayerVerdict, readLayerTag, tr_ofTr, ite_true, hVal, Option.map_some]
      refine Cfg.ext rfl ?_ ?_ ?_ ?_
      · simp [Action.apply_inputPos, next, out, Cfg.withState]
      · funext i
        rfl
      · funext i
        by_cases hi : i = tape <;> simp [Action.apply_workTapePos, hi, next, out, Cfg.withState]
      · rfl
    rw [runFrom_succ, runFrom_one, hFirst, hSecond]


private noncomputable def nativeLayerPublishVerdict {a n k q : ℕ} {Q : Type}
    (tm : MultiTapeTM (a + 1) Bool Q) (acceptOn : Bool) :=
  let bank := layerAdvanceBank n k q a
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let emit := publishLayerVerdict (bank.registers 3) acceptOn
  update.seq (ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic emit))

private theorem nativeLayerPublishVerdict_finite {a n k q : ℕ} {Q : Type} [Finite Q]
    (tm : MultiTapeTM (a + 1) Bool Q) (acceptOn : Bool) :
    Finite (layerMachineState
      (nativeLayerPublishVerdict (n := n) (k := k) (q := q) tm acceptOn)) := by
  let bank := layerAdvanceBank n k q a
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let _ : Finite (layerMachineState update) :=
    updatePackedReplayRegister_finite tm bank.query bank.registers bank.copy
  change Finite (layerMachineState update ⊕ Bool)
  infer_instance

private theorem nativeLayerPublishVerdict_deterministic {a n k q : ℕ} {Q : Type}
    (tm : MultiTapeTM (a + 1) Bool Q) (acceptOn : Bool) :
    let machine := nativeLayerPublishVerdict (n := n) (k := k) (q := q) tm acceptOn
    ∀ cfg : AuxPDA.Cfg _ Bool Bool (layerMachineState machine) input,
      (machine.actions cfg).length ≤ 1 := by
  intro machine
  let bank := layerAdvanceBank n k q a
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let emit := publishLayerVerdict (bank.registers 3) acceptOn
  exact seq_actions_length_le_one update _
    (updatePackedReplayRegister_deterministic tm bank.query bank.registers bank.copy)
    (ofDeterministic_actions_length_le_one emit)

/-- On a completed final-layer tally, emit the Boolean answer selected by polarity.
A tagged tie preserves an empty output. The query and publication add a deterministic trace. -/
private theorem exists_nativeLayerPublishVerdict {A : Type} (encA : A ↪ List Bool)
    (factor : ℕ) (acceptOn : Bool) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM (k + 1) Bool Q) (B D W F : ℕ),
      ∀ a (context : LayerSweepRequest) (tally : Option LayerScanTally),
        let p := (some tally, context)
        (encLayerCompletionQuery p).length ≤ factor * ((encA a).length.log2 + 1) →
        let width := max factor F * ((encA a).length.log2 + 1)
        ∀ {core capacity kCmd kReply : ℕ} {S : Type} (layout : ReplayVisitLayout core)
          (marker : List Bool) (workspaceWidth : ℕ),
          let nested := core + 2 + 4 + capacity + 1 + 1
          let base := controllerTapeCount nested kCmd kReply
          ∀ (cfg : AuxPDA.Cfg base Bool Bool S (encA a)),
          CompiledLayerControllerCompletion (capacity := capacity) (k := kCmd) (q := kReply)
            layout marker workspaceWidth cfg context →
          cfg.tapes.workTapes (controllerRouteBlock nested kCmd kReply 4) =
            tapeOfList (encLayerControllerTally p.1) →
          let padded := padLayerAdvance k cfg
          let machine := nativeLayerPublishVerdict (n := nested) (k := kCmd) (q := kReply)
            tm acceptOn
          let start := Sequential.start machine padded
          let clock := B * ((encA a).length + 1) ^ D + layerQueryPadding width + 2
          machine.HaltsWithin clock start ∧
          (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted) ∧
          (∀ trace out, machine.runBranch start trace = some out → out.Halted →
            out.tapes.output = ((layerTallyVerdict p.1).map (· == acceptOn)).toList) ∧
          ∀ radius : ℕ, (∀ i, |padded.tapes.workTapePos i| ≤ (radius : ℤ)) →
            ∀ trace out, machine.runBranch start trace = some out →
              ∀ i, |out.tapes.workTapePos i| ≤
                (radius + W * ((encA a).length.log2 + 1) + base + layerQueryPadding width + 2 :
                  ℕ) := by
  obtain ⟨k, Q, hQ, tm, B, D, W, F, hRun⟩ :=
    exists_nativeLayerCompletionQuery encA factor (encSilentOption encBool)
      layerCompletionVerdict_inSpace
  refine ⟨k, Q, hQ, tm, B, D, W, F, ?_⟩
  intro a context tally p hSize width core capacity kCmd kReply S layout marker workspaceWidth
    nested base cfg hComplete hTally padded machine start clock
  let bank := layerAdvanceBank nested kCmd kReply k
  let update := updatePackedReplayRegister tm bank.query bank.registers bank.copy
  let emit := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic
    (publishLayerVerdict (bank.registers 3) acceptOn))
  obtain ⟨hTime, ⟨before, hBefore, hUniqueBefore⟩, hRadius⟩ :=
    hRun a context tally hSize layout marker workspaceWidth cfg hComplete hTally
  obtain ⟨hReady, _, _⟩ := layerAdvanceBank_ready k hComplete tally hTally
  let verdict := layerTallyVerdict p.1
  let data : Cfg (base + (k + 1 + 1)) Bool Unit (encA a) :=
    { padded.tapes.withState none with
      workTapes := Function.update padded.tapes.workTapes (bank.registers 3)
        (tapeOfList (encSilentOption encBool verdict)) }
  let middle : AuxPDA.Cfg _ Bool Bool (layerMachineState update) (encA a) :=
    ⟨data.withState none, padded.stack⟩
  let published := { data with output := data.output ++ (verdict.map (· == acceptOn)).toList }
  have hMiddleWord : data.workTapes (bank.registers 3) =
      tapeOfList (encSilentOption encBool verdict) := Function.update_self ..
  have hEmit := runsBetween_publishLayerVerdict (bank.registers 3) acceptOn data verdict
    hMiddleWord (hReady.origins 3)
  obtain ⟨hEmitTime, ⟨after, hAfter, _⟩⟩ := deterministicAux_runBetween
    (publishLayerVerdict (bank.registers 3) acceptOn) middle published hEmit
  let last : AuxPDA.Cfg _ Bool Bool Bool (encA a) := ⟨published.withState none, padded.stack⟩
  have hStart : start = Sequential.left emit (Sequential.start update padded) :=
    Sequential.start_seq update emit _
  have hExact : machine.runBranch start (before ++ after) = some (Sequential.right last) :=
    hStart.symm ▸ Sequential.runBranch_append update emit hBefore rfl hAfter
  have hBeforeDet := updatePackedReplayRegister_deterministic (input := encA a)
    tm bank.query bank.registers bank.copy
  have hDet := nativeLayerPublishVerdict_deterministic (input := encA a)
    (n := nested) (k := kCmd) (q := kReply) tm acceptOn
  have hLast : (Sequential.right (First := layerMachineState update) last).Halted := rfl
  have hUnique trace out (h : machine.runBranch start trace = some out) (hDone : out.Halted) :
      trace = before ++ after := runBranch_unique_of_actions_length_le_one machine hDet
    h hExact hDone hLast
  refine ⟨?_, ⟨before ++ after, ⟨_, hExact, hLast⟩, ?_⟩, ?_, ?_⟩
  · rw [hStart]
    exact Sequential.haltsWithin_left_of_unique_first update emit hTime
      (fun trace out hr hh => (hUniqueBefore trace out hr hh).2) hEmitTime
  · rintro trace ⟨out, hOut, hDone⟩
    exact hUnique trace out hOut hDone
  · intro trace out hOut hDone
    rw [hUnique trace out hOut hDone, hExact, Option.some.injEq] at hOut
    rw [← hOut]
    change padded.tapes.output ++ (verdict.map (· == acceptOn)).toList = _
    rw [hReady.outputBlank, List.nil_append]
  · intro radius hHeads trace out hOut
    rw [hStart] at hOut
    apply Sequential.abs_workTapePos_le_of_short_second update emit
      hBeforeDet hBefore rfl _ hEmitTime hOut
    intro trace out hr i
    simpa only [Nat.add_sub_cancel] using hRadius radius hHeads trace out hr i

private theorem balancedGate_layer_eq_outputLayer_iff {V : Type} {R : ℕ}
    (g : BalancedGate V R) : g.layer = 2 * R + 4 ↔ g = .output := by
  cases g <;> simp [BalancedGate.layer] <;> omega

/-- The final layer of the compiled circuit contains its output gate alone. -/
private theorem compiledLayer_eq_outputLayer_iff
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s t : ℕ)
    (g : Fin (compiledGateCount mStack mState k input.length s t)) :
    (compileAuxPDA M eStack eState input s t).layer g = 2 * compiledRounds t + 4 ↔
      g = compiledOutputGate mStack mState k input.length s t := by
  let e := balancedGateEquivFin (compiledSurfaceCount mStack mState k input.length s)
    (compiledRounds t)
  change (e.symm g).layer = 2 * compiledRounds t + 4 ↔ g = e .output
  rw [balancedGate_layer_eq_outputLayer_iff]
  exact e.symm_apply_eq

open Classical in
/-- At the final layer, the number of true gates is the Boolean output of the compiled circuit. -/
private theorem compiledOutputLayer_selectedCard
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s t : ℕ) :
    let C := compileAuxPDA M eStack eState input s t
    let output := compiledOutputGate mStack mState k input.length s t
    let top := 2 * compiledRounds t + 4
    ∀ w, (LayerTranscript.minimum C top w).selected.card = if C.Eval output then 1 else 0 := by
  classical
  intro C output top w
  have hLayer (g) : C.layer g = top ↔ g = output :=
    compiledLayer_eq_outputLayer_iff M eStack eState input s t g
  let gate : LayerGate C top := ⟨output, (hLayer output).2 rfl⟩
  have hGate (g : LayerGate C top) : g = gate := Subtype.ext ((hLayer g.val).1 g.property)
  rw [LayerTranscript.selected_minimum]
  by_cases hEval : C.Eval output
  · rw [ite_eq_left hEval]
    have h : Finset.univ.filter (fun g : LayerGate C top => C.Eval g.val) = {gate} := by
      ext g
      rw [hGate g]
      simp [gate, hEval]
    rw [h, Finset.card_singleton]
  · rw [ite_eq_right hEval]
    have h : Finset.univ.filter (fun g : LayerGate C top => C.Eval g.val) = ∅ := by
      ext g
      rw [hGate g]
      simp [gate, hEval]
    rw [h, Finset.card_empty]

open Classical in
/-- A successful tally at the compiled circuit's last layer publishes its evaluation bit. -/
private theorem compiledOutputLayer_tallyVerdict
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s t : ℕ) :
    let C := compileAuxPDA M eStack eState input s t
    let output := compiledOutputGate mStack mState k input.length s t
    let top := 2 * compiledRounds t + 4
    ∀ w total,
      layerTallyVerdict (some (some ⟨(LayerTranscript.minimum C top w).selected.card,
        total, none⟩)) = some (decide (C.Eval output)) := by
  intro C output top w total
  have hCard := compiledOutputLayer_selectedCard M eStack eState input s t w
  change (LayerTranscript.minimum C top w).selected.card =
    (if C.Eval output then 1 else 0) at hCard
  have hValue : layerTallyVerdict (some (some
      ⟨(LayerTranscript.minimum C top w).selected.card, total, none⟩)) =
      some (!decide ((LayerTranscript.minimum C top w).selected.card = 0)) := rfl
  rw [hValue, hCard]
  by_cases h : C.Eval output <;> simp [h]

/-- Inspect the two leading option tags, retaining the tally and both head positions.
An untagged branch leaves the flag blank. A tie writes false and a tally writes true. -/
private noncomputable def inspectLayerTallyTag {m : ℕ} (tally flag : Fin m) :
    MultiTapeTM m Bool Bool :=
  readLayerTag tally fun work =>
    ⟨0, (fun i => if i = tally then (none, -1) else if i = flag then
      (some (some (work tally == some true)), 0) else (none, 0)), none, none⟩

private theorem runsBetween_inspectLayerTallyTag_untagged {m : ℕ} (tally flag : Fin m)
    (cfg : Cfg m Bool Unit input) (hRead : cfg.workTapeSymbols tally ≠ some true) :
    RunsBetween (inspectLayerTallyTag tally flag) cfg cfg 2 (m * 3) := by
  let tm := inspectLayerTallyTag tally flag
  apply RunsBetween.of_runFrom
  change tm.runFrom (cfg.withState (some false)) 2 = cfg.withState none
  have hStep : tm.step (cfg.withState (some false)) = cfg.withState none :=
    readLayerTag_step_untagged _ _ cfg hRead
  rw [runFrom_succ, runFrom_one, hStep, step_of_halt rfl]

private theorem runsBetween_inspectLayerTallyTag_tagged {m : ℕ} (tally flag : Fin m)
    (cfg : Cfg m Bool Unit input) (value : Option LayerScanTally) (hDistinct : tally ≠ flag)
    (hWord : cfg.workTapes tally = tapeOfList (encLayerControllerTally (some value)))
    (hOrigin : cfg.workTapePos tally = 0)
    (hBlank : cfg.workTapes flag = tapeOfList []) (hFlag : cfg.workTapePos flag = 0) :
    let out := { cfg with
      workTapes := Function.update cfg.workTapes flag (tapeOfList [value.isSome]) }
    RunsBetween (inspectLayerTallyTag tally flag) cfg out 2 (m * 3) := by
  intro out
  let tm := inspectLayerTallyTag tally flag
  apply RunsBetween.of_runFrom
  change tm.runFrom (cfg.withState (some false)) 2 = out.withState none
  let next : Cfg m Bool Bool input := ⟨some true, cfg.inputPos, cfg.workTapes,
    (fun i => cfg.workTapePos i + (if i = tally then 1 else 0)), cfg.output⟩
  have hFirst : tm.step (cfg.withState (some false)) = next := by
    apply readLayerTag_step_tagged
    change cfg.workTapes tally (cfg.workTapePos tally) = some true
    rw [hWord, hOrigin]
    rfl
  have hVal : (next.workTapeSymbols tally == some true) = value.isSome := by
    change (cfg.workTapes tally (cfg.workTapePos tally + (if tally = tally then 1 else 0)) ==
      some true) = value.isSome
    rw [hWord, hOrigin, ite_eq_left rfl, zero_add]
    cases value <;> rfl
  have hWritten : Function.update (cfg.workTapes flag) 0 (some value.isSome) =
      tapeOfList [value.isSome] := by
    rw [hBlank]
    simpa only [List.nil_append, List.length_nil, Nat.cast_zero] using
      (tapeOfList_append_single ([] : List Bool) value.isSome).symm
  have hSecond : tm.step next = out.withState none := by
    rw [step_of_state rfl]
    simp only [tm, inspectLayerTallyTag, readLayerTag, tr_ofTr, ite_true, hVal]
    refine Cfg.ext rfl ?_ ?_ ?_ ?_
    · simp [Action.apply_inputPos, next, out, Cfg.withState]
    · funext i
      by_cases h : i = flag
      · subst i
        have hp : next.workTapePos flag = 0 := by simp [next, hDistinct.symm, hFlag]
        rw [Action.apply_workTapes]
        simp only [hDistinct.symm, ite_false, ite_true, Cfg.withState, out, Function.update_self]
        change Function.update (cfg.workTapes flag) (next.workTapePos flag) (some value.isSome) = _
        rw [hp]
        exact hWritten
      · by_cases hi : i = tally <;>
          simp [Action.apply_workTapes, next, out, Cfg.withState, hi, h, hDistinct]
    · funext i
      by_cases hi : i = tally <;> by_cases h : i = flag <;>
        simp [Action.apply_workTapePos, hi, h, hDistinct.symm, next, out, Cfg.withState]
    · simp [Action.apply_output, next, out, Cfg.withState]
  rw [runFrom_succ, runFrom_one, hFirst, hSecond]


private inductive LayerExitRoute where
  | reject
  | tie
  | next
  | verdict
  deriving DecidableEq

private def layerExitRoute (tag : Option (Option LayerScanTally)) (visited marks : ℕ) :
    LayerExitRoute :=
  match tag with
  | none => .reject
  | some none => .tie
  | some (some _) => if visited < marks then .next else .verdict

private def selectLayerExitRoute {m : ℕ} (flag marker : Fin m)
    (_ : Option Bool) (work : Fin m → Option Bool) (_ : Option Bool) : LayerExitRoute :=
  match work flag with
  | none => .reject
  | some false => .tie
  | some true => if work marker = some true then .next else .verdict

private theorem selectLayerExitRoute_of_words {m : ℕ} {S : Type} {input : List Bool}
    (flag marker : Fin m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (tag : Option (Option LayerScanTally)) (visited marks : ℕ)
    (hFlag : cfg.tapes.workTapes flag = tapeOfList (tag.map Option.isSome).toList)
    (hFlagHead : cfg.tapes.workTapePos flag = 0)
    (hMarks : cfg.tapes.workTapes marker = tapeOfList (List.replicate marks true))
    (hMarkHead : cfg.tapes.workTapePos marker = (visited : ℤ)) :
    Dispatch.selected (selectLayerExitRoute flag marker) cfg =
      layerExitRoute tag visited marks := by
  have hBit : cfg.tapes.workTapeSymbols flag = tag.map Option.isSome := by
    change cfg.tapes.workTapes flag (cfg.tapes.workTapePos flag) = _
    rw [hFlag, hFlagHead]
    cases tag <;> rfl
  have hClock : cfg.tapes.workTapeSymbols marker =
      if visited < marks then some true else none := by
    change cfg.tapes.workTapes marker (cfg.tapes.workTapePos marker) = _
    rw [hMarks, hMarkHead, tapeOfList_ofNat, List.getElem?_replicate]
  unfold Dispatch.selected selectLayerExitRoute
  rw [hBit, hClock]
  rcases tag with _ | (_ | tally)
  · rfl
  · rfl
  · by_cases h : visited < marks <;> simp [layerExitRoute, h]


private noncomputable def inspectAndDispatchLayerExit {m : ℕ} {State : LayerExitRoute → Type}
    (phase : ∀ route, CountingAuxPDA m Bool Bool (State route))
    (tally flag marker : Fin m) :=
  let inspect := inspectLayerTallyTag tally flag
  let read := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic inspect)
  read.seq (dispatch phase (selectLayerExitRoute flag marker))

/-- A fixed inspection prefix reads the tally tag and selects one continuation from the current
layer marker. This works both on a tagged scan and on a failed branch. -/
private theorem inspectAndDispatchLayerExit_spec
    {m : ℕ} {S : Type} {State : LayerExitRoute → Type}
    (phase : ∀ route, CountingAuxPDA m Bool Bool (State route))
    (tally flag marker : Fin m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (tag : Option (Option LayerScanTally)) (visited marks : ℕ) (hSeparate : tally ≠ flag)
    (hTag : match tag with
      | none => cfg.tapes.workTapeSymbols tally ≠ some true
      | some value =>
          cfg.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some value)) ∧
            cfg.tapes.workTapePos tally = 0)
    (hBlank : cfg.tapes.workTapes flag = tapeOfList []) (hFlag : cfg.tapes.workTapePos flag = 0)
    (hMarks : cfg.tapes.workTapes marker = tapeOfList (List.replicate marks true))
    (hMarker : cfg.tapes.workTapePos marker = (visited : ℤ)) (hFlagMarker : marker ≠ flag) :
    let data : Cfg m Bool Unit input := { cfg.tapes.withState none with
      workTapes := Function.update cfg.tapes.workTapes flag
        (tapeOfList (tag.map Option.isSome).toList) }
    let middle : AuxPDA.Cfg m Bool Bool Bool input := ⟨data.withState none, cfg.stack⟩
    let route := layerExitRoute tag visited marks
    let machine := inspectAndDispatchLayerExit phase tally flag marker
    let start := Sequential.start machine cfg
    ∃ before : List ℕ,
      (∀ clock, (phase route).HaltsWithin clock (Dispatch.start phase route middle) →
        machine.HaltsWithin (2 + (clock + 1)) start) ∧
      (∀ i tail, machine.runBranch start (before ++ i :: tail) =
        if i = 0 then ((phase route).runBranch (Dispatch.start phase route middle) tail).map
          (fun reached => Sequential.right (Dispatch.embed route reached)) else none) ∧
      (∀ trace out, machine.runBranch start trace = some out → out.Halted →
        ∃ tail reached, trace = before ++ (0 :: tail) ∧
          (phase route).runBranch (Dispatch.start phase route middle) tail = some reached ∧
          reached.Halted ∧ out = Sequential.right (Dispatch.embed route reached)) ∧
      ∀ (radius bound : ℕ), radius + 2 ≤ bound →
        (∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) →
        (∀ trace out, (phase route).runBranch (Dispatch.start phase route middle) trace =
          some out → ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ) := by
  intro data middle route machine start
  let readTag := inspectLayerTallyTag tally flag
  let readAux := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic readTag)
  let select := selectLayerExitRoute flag marker
  let choice := dispatch phase select
  have hData : RunsBetween readTag (cfg.tapes.withState (none : Option Unit)) data 2 (m * 3) := by
    cases tag with
    | none =>
      have hSame : data = cfg.tapes.withState (none : Option Unit) := by
        refine Cfg.ext rfl rfl ?_ rfl rfl
        change Function.update cfg.tapes.workTapes flag (tapeOfList []) = cfg.tapes.workTapes
        rw [← hBlank, Function.update_eq_self]
      rw [hSame]
      exact runsBetween_inspectLayerTallyTag_untagged tally flag _ hTag
    | some value =>
      exact runsBetween_inspectLayerTallyTag_tagged tally flag _ value hSeparate
        hTag.1 hTag.2 hBlank hFlag
  obtain ⟨hTime, ⟨before, hBefore, hUnique⟩⟩ := deterministicAux_runBetween readTag cfg data hData
  have hRead : Dispatch.selected select middle = route :=
    selectLayerExitRoute_of_words flag marker middle tag visited marks
      (Function.update_self ..) hFlag
      ((Function.update_of_ne hFlagMarker _ _).trans hMarks) hMarker
  have hStart : start = Sequential.left choice (Sequential.start readAux cfg) :=
    Sequential.start_seq readAux choice _
  refine ⟨before, ?_, ?_, ?_, ?_⟩
  · intro clock hClock
    rw [hStart]
    apply Sequential.haltsWithin_left readAux choice hTime
    intro before' mid hr hh
    rw [(hUnique before' mid hr hh).2]
    have h := Dispatch.haltsWithin_entry phase select middle clock
    rw [hRead] at h
    exact h hClock
  · intro i after
    change (readAux.seq choice).runBranch start (before ++ i :: after) = _
    have hPrefix : readAux.runBranch (Sequential.start readAux cfg) before = some middle := hBefore
    rw [hStart, Sequential.runBranch_suffix readAux choice hPrefix (show middle.Halted from rfl)]
    change (((dispatch phase select).runBranch (Dispatch.entry State middle) (i :: after)).map
      Sequential.right) = _
    rw [Dispatch.runBranch_entry, hRead]
    split
    · rw [Option.map_map]
      rfl
    · rfl
  · intro indices out hRun hHalt
    rw [hStart] at hRun
    obtain ⟨first, reached, after, dispatchOut, hSplit, hFirst, hReached, hDispatch, hDone, hOut⟩ :=
      Sequential.exists_runBranch_split readAux choice hRun hHalt
    obtain ⟨hFirstEq, hReachedEq⟩ := hUnique first reached hFirst hReached
    subst first
    subst reached
    change choice.runBranch (Dispatch.entry State middle) after = some dispatchOut at hDispatch
    cases after with
    | nil =>
      have hLive : ¬ (Dispatch.entry State middle).Halted := by
        intro h
        change some _ = none at h
        contradiction
      exact (hLive (Option.some.inj hDispatch ▸ hDone)).elim
    | cons i tail =>
      change (dispatch phase select).runBranch (Dispatch.entry State middle) (i :: tail) =
        some dispatchOut at hDispatch
      rw [Dispatch.runBranch_entry_eq_some_iff, hRead] at hDispatch
      obtain ⟨rfl, final, hFinal, rfl⟩ := hDispatch
      exact ⟨tail, final, hSplit, hFinal, (Dispatch.embed_halted_iff route final).mp hDone, hOut⟩
  · intro radius bound hBound hEntry hPhase trace out hr i
    rw [hStart] at hr
    have hPrefix : readAux.runBranch (Sequential.start readAux cfg) before =
        some middle := hBefore
    have hDet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool) readTag
    have hChoice indices branch (hAfter : choice.runBranch (Sequential.start choice middle)
        indices = some branch) (j : Fin m) :
        |branch.tapes.workTapePos j| ≤ (bound : ℤ) := by
      change choice.runBranch (Dispatch.entry State middle) indices = some branch at hAfter
      cases indices with
      | nil =>
        obtain rfl := Option.some.inj hAfter
        exact (hEntry j).trans (Int.ofNat_le.mpr (by omega))
      | cons index tail =>
        change (dispatch phase select).runBranch (Dispatch.entry State middle)
          (index :: tail) = some branch at hAfter
        rw [Dispatch.runBranch_entry_eq_some_iff, hRead] at hAfter
        obtain ⟨_, last, hLast, rfl⟩ := hAfter
        exact hPhase tail last hLast j
    have h := Sequential.abs_workTapePos_le_of_deterministic_first readAux choice
      hDet hPrefix rfl (hTime.length_le hPrefix) hEntry hChoice hr i
    rwa [max_eq_right hBound] at h

/-- The controller, two independent packed-query banks, the live flag and the layer marker. -/
private abbrev layerExitTapeCount (m a b : ℕ) := m + (a + 1 + 1) + (b + 1 + 1) + 2

private def layerExitAdvancePad (m a b : ℕ) :
    Fin (m + (a + 1 + 1)) ↪ Fin (layerExitTapeCount m a b) :=
  Fin.castLEEmb (by unfold layerExitTapeCount; omega)

private def layerExitVerdictPad (m a b : ℕ) :
    Fin (m + (b + 1 + 1)) ↪ Fin (layerExitTapeCount m a b) :=
  ⟨fun i => ⟨if i.val < m then i.val else i.val + (a + 1 + 1), by
    unfold layerExitTapeCount
    have hi := i.isLt
    split <;> omega⟩, by
      intro i j h
      apply Fin.ext
      have he := congrArg Fin.val h
      change (if i.val < m then i.val else i.val + (a + 1 + 1)) =
        (if j.val < m then j.val else j.val + (a + 1 + 1)) at he
      split_ifs at he <;> omega⟩

private def layerExitFlag (m a b : ℕ) : Fin (layerExitTapeCount m a b) :=
  ⟨m + (a + 1 + 1) + (b + 1 + 1), by unfold layerExitTapeCount; omega⟩

private def layerExitMarker (m a b : ℕ) : Fin (layerExitTapeCount m a b) :=
  ⟨m + (a + 1 + 1) + (b + 1 + 1) + 1, by unfold layerExitTapeCount; omega⟩

private theorem layerExitVerdictPad_base (m a b : ℕ) (i : Fin m) :
    layerExitVerdictPad m a b (layerAdvancePad m b i) =
      layerExitAdvancePad m a b (layerAdvancePad m a i) := by
  apply Fin.ext
  change (if i.val < m then i.val else i.val + (a + 1 + 1)) = i.val
  exact ite_eq_left i.isLt

private theorem layerExitVerdictPad_query_outside (m a b : ℕ) (i : Fin (b + 1 + 1)) :
    layerExitVerdictPad m a b (layerAdvanceQuery m b i) ∉ Set.range (layerExitAdvancePad m a b) :=
  by
    rintro ⟨j, h⟩
    have hj := j.isLt
    have he := congrArg Fin.val h
    change j.val = (if m + i.val < m then m + i.val else m + i.val + (a + 1 + 1)) at he
    rw [ite_eq_right (by omega)] at he
    omega

private abbrev layerExitScratchCells (m a b : ℕ) (flag : List Bool) (marks : ℕ)
    (i : Fin (layerExitTapeCount m a b)) : ℤ → Option Bool :=
  if i = layerExitFlag m a b then tapeOfList flag
  else if i = layerExitMarker m a b then tapeOfList (List.replicate marks true)
  else fun _ => none

private abbrev layerExitScratchHeads (m a b visited : ℕ)
    (i : Fin (layerExitTapeCount m a b)) : ℤ :=
  if i = layerExitMarker m a b then (visited : ℤ)
  else if i = layerExitVerdictPad m a b (layerAdvanceQuery m b (Fin.last (b + 1))) then 1 else 0

private def padLayerExit {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : List Bool) (marks visited : ℕ) :
    AuxPDA.Cfg (layerExitTapeCount m a b) Bool Bool S input :=
  (padLayerAdvance a cfg).embedTapes (layerExitAdvancePad m a b)
    (layerExitScratchCells m a b flag marks) (layerExitScratchHeads m a b visited)

private theorem viewCfg_padLayerExit_advance {m : ℕ} {S : Type}
    (a b : ℕ) (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : List Bool) (marks visited : ℕ) :
    viewCfg (layerExitAdvancePad m a b) (padLayerExit a b cfg flag marks visited).tapes =
      (padLayerAdvance a cfg).tapes :=
  viewCfg_embed _ _ _ _

private theorem viewCfg_padLayerExit_verdict {m : ℕ} {S : Type}
    (a b : ℕ) (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : List Bool) (marks visited : ℕ) :
    viewCfg (layerExitVerdictPad m a b) (padLayerExit a b cfg flag marks visited).tapes =
      (padLayerAdvance b cfg).tapes := by
  let adv := layerExitAdvancePad m a b
  let vote := layerExitVerdictPad m a b
  let left := padLayerAdvance a cfg
  let right := padLayerAdvance b cfg
  let large := padLayerExit a b cfg flag marks visited
  let outerCells := layerExitScratchCells m a b flag marks
  let outerHeads := layerExitScratchHeads m a b visited
  have hRight (j : Fin (b + 1 + 1)) :
      layerAdvanceQuery m b j ∉ Set.range (layerAdvancePad m b) := by
    rintro ⟨i, h⟩
    exact layerAdvancePad_notMem m b i ⟨j, h.symm⟩
  have hOff (j : Fin (b + 1 + 1)) :
      vote (layerAdvanceQuery m b j) ≠ layerExitFlag m a b ∧
      vote (layerAdvanceQuery m b j) ≠ layerExitMarker m a b := by
    have hj := j.isLt
    have hVal : (vote (layerAdvanceQuery m b j)).val = m + j.val + (a + 1 + 1) := by
      change (if m + j.val < m then m + j.val else m + j.val + (a + 1 + 1)) = _
      exact ite_eq_right (by omega)
    constructor <;> intro h
    · have he := congrArg Fin.val h
      change _ = m + (a + 1 + 1) + (b + 1 + 1) at he
      omega
    · have he := congrArg Fin.val h
      change _ = m + (a + 1 + 1) + (b + 1 + 1) + 1 at he
      omega
  have hw (i : Fin (m + (b + 1 + 1))) :
      large.tapes.workTapes (vote i) = right.tapes.workTapes i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change large.tapes.workTapes (vote (layerAdvancePad m b j)) =
        right.tapes.workTapes (layerAdvancePad m b j)
      rw [layerExitVerdictPad_base]
      exact (embed_workTapes_embed adv left.tapes _ _ (layerAdvancePad m a j)).trans
        ((embed_workTapes_embed (layerAdvancePad m a) cfg.tapes _ _ j).trans
          (embed_workTapes_embed (layerAdvancePad m b) cfg.tapes _ _ j).symm)
    · change large.tapes.workTapes (vote (layerAdvanceQuery m b j)) =
        right.tapes.workTapes (layerAdvanceQuery m b j)
      have hL := embed_workTapes_of_notMem_range adv left.tapes outerCells outerHeads
        (layerExitVerdictPad_query_outside m a b j)
      have hR : right.tapes.workTapes (layerAdvanceQuery m b j) = fun _ => none :=
        embed_workTapes_of_notMem_range (layerAdvancePad m b) cfg.tapes _ _ (hRight j)
      rw [hR]
      refine hL.trans ?_
      let atQuery := vote (layerAdvanceQuery m b j)
      change (if atQuery = layerExitFlag m a b then tapeOfList flag
        else if atQuery = layerExitMarker m a b then tapeOfList (List.replicate marks true)
        else fun _ => none) = _
      have hFlag : atQuery ≠ layerExitFlag m a b := (hOff j).1
      have hMarker : atQuery ≠ layerExitMarker m a b := (hOff j).2
      rw [ite_eq_right hFlag, ite_eq_right hMarker]
  have hp (i : Fin (m + (b + 1 + 1))) :
      large.tapes.workTapePos (vote i) = right.tapes.workTapePos i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change large.tapes.workTapePos (vote (layerAdvancePad m b j)) =
        right.tapes.workTapePos (layerAdvancePad m b j)
      rw [layerExitVerdictPad_base]
      exact (embed_workTapePos_embed adv left.tapes _ _ (layerAdvancePad m a j)).trans
        ((embed_workTapePos_embed (layerAdvancePad m a) cfg.tapes _ _ j).trans
          (embed_workTapePos_embed (layerAdvancePad m b) cfg.tapes _ _ j).symm)
    · change large.tapes.workTapePos (vote (layerAdvanceQuery m b j)) =
        right.tapes.workTapePos (layerAdvanceQuery m b j)
      have hL := embed_workTapePos_of_notMem_range adv left.tapes outerCells outerHeads
        (layerExitVerdictPad_query_outside m a b j)
      have hR : right.tapes.workTapePos (layerAdvanceQuery m b j) =
          if layerAdvanceQuery m b j = layerAdvanceQuery m b (Fin.last (b + 1))
            then 1 else 0 :=
        embed_workTapePos_of_notMem_range (layerAdvancePad m b) cfg.tapes _ _ (hRight j)
      rw [hR]
      refine hL.trans ?_
      let atQuery := vote (layerAdvanceQuery m b j)
      change (if atQuery = layerExitMarker m a b then (visited : ℤ) else
        if vote (layerAdvanceQuery m b j) = vote (layerAdvanceQuery m b (Fin.last (b + 1)))
          then 1 else 0) = _
      have hMarker : atQuery ≠ layerExitMarker m a b := (hOff j).2
      rw [ite_eq_right hMarker]
      by_cases h : layerAdvanceQuery m b j = layerAdvanceQuery m b (Fin.last (b + 1))
      · rw [ite_eq_left (congrArg vote h), ite_eq_left h]
      · rw [ite_eq_right (vote.injective.ne h), ite_eq_right h]
  exact Cfg.ext rfl rfl (funext hw) (funext hp) rfl

private theorem layerExitFlag_outside (m a b : ℕ) :
    layerExitFlag m a b ∉ Set.range (layerExitAdvancePad m a b) := by
  rintro ⟨i, h⟩
  have hi := i.isLt
  have he := congrArg Fin.val h
  change i.val = m + (a + 1 + 1) + (b + 1 + 1) at he
  omega

private theorem layerExitMarker_outside (m a b : ℕ) :
    layerExitMarker m a b ∉ Set.range (layerExitAdvancePad m a b) := by
  rintro ⟨i, h⟩
  have hi := i.isLt
  have he := congrArg Fin.val h
  change i.val = m + (a + 1 + 1) + (b + 1 + 1) + 1 at he
  omega

private theorem layerExitFlag_ne_marker (m a b : ℕ) :
    layerExitFlag m a b ≠ layerExitMarker m a b := by
  intro h
  have he := congrArg Fin.val h
  change m + (a + 1 + 1) + (b + 1 + 1) =
    m + (a + 1 + 1) + (b + 1 + 1) + 1 at he
  omega

private theorem padLayerExit_flag {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (marks visited : ℕ) :
    let padded := padLayerExit a b cfg word marks visited
    let flag := layerExitFlag m a b
    padded.tapes.workTapes flag = tapeOfList word ∧ padded.tapes.workTapePos flag = 0 := by
  intro padded flag
  let adv := layerExitAdvancePad m a b
  let vote := layerExitVerdictPad m a b
  let left := padLayerAdvance a cfg
  let head := vote (layerAdvanceQuery m b (Fin.last (b + 1)))
  have hHead : flag ≠ head := by
    intro h
    have he := congrArg Fin.val h
    change m + (a + 1 + 1) + (b + 1 + 1) =
      (if m + (b + 1) < m then m + (b + 1) else m + (b + 1) + (a + 1 + 1)) at he
    rw [ite_eq_right (by omega)] at he
    omega
  have hOff := layerExitFlag_outside m a b
  refine ⟨?_, ?_⟩
  · have h : padded.tapes.workTapes flag =
        (if flag = layerExitFlag m a b then tapeOfList word
          else if flag = layerExitMarker m a b then tapeOfList (List.replicate marks true)
          else fun _ => none) := embed_workTapes_of_notMem_range adv left.tapes _ _ hOff
    exact h.trans (ite_eq_left rfl)
  · have h : padded.tapes.workTapePos flag =
        (if flag = layerExitMarker m a b then (visited : ℤ) else if flag = head then 1 else 0) :=
      embed_workTapePos_of_notMem_range adv left.tapes _ _ hOff
    rw [h, ite_eq_right (layerExitFlag_ne_marker m a b), ite_eq_right hHead]

private theorem padLayerExit_flagSymbol {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (marks visited : ℕ) :
    (padLayerExit a b cfg word marks visited).tapes.workTapeSymbols (layerExitFlag m a b) =
      word[0]? := by
  obtain ⟨hw, hp⟩ := padLayerExit_flag a b cfg word marks visited
  change (padLayerExit a b cfg word marks visited).tapes.workTapes (layerExitFlag m a b)
    ((padLayerExit a b cfg word marks visited).tapes.workTapePos (layerExitFlag m a b)) = _
  rw [hp, hw]
  exact tapeOfList_ofNat word 0

private theorem padLayerExit_marker {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (marks visited : ℕ) :
    let padded := padLayerExit a b cfg word marks visited
    let marker := layerExitMarker m a b
    padded.tapes.workTapes marker = tapeOfList (List.replicate marks true) ∧
      padded.tapes.workTapePos marker = (visited : ℤ) := by
  intro padded marker
  let adv := layerExitAdvancePad m a b
  let vote := layerExitVerdictPad m a b
  let left := padLayerAdvance a cfg
  let head := vote (layerAdvanceQuery m b (Fin.last (b + 1)))
  have hOff := layerExitMarker_outside m a b
  refine ⟨?_, ?_⟩
  · have h : padded.tapes.workTapes marker =
        (if marker = layerExitFlag m a b then tapeOfList word
          else if marker = layerExitMarker m a b then tapeOfList (List.replicate marks true)
          else fun _ => none) := embed_workTapes_of_notMem_range adv left.tapes _ _ hOff
    rw [h, ite_eq_right (layerExitFlag_ne_marker m a b).symm, ite_eq_left rfl]
  · have h : padded.tapes.workTapePos marker =
        (if marker = layerExitMarker m a b then (visited : ℤ)
          else if marker = head then 1 else 0) :=
      embed_workTapePos_of_notMem_range adv left.tapes _ _ hOff
    exact h.trans (ite_eq_left rfl)

private theorem padLayerExit_replaceFlag {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (old word : List Bool) (marks visited : ℕ) :
    let before := padLayerExit a b cfg old marks visited
    let flag := layerExitFlag m a b
    let cells := Function.update before.tapes.workTapes flag (tapeOfList word)
    { before with tapes := { before.tapes with workTapes := cells } } =
      padLayerExit a b cfg word marks visited := by
  intro before flag cells
  let after := padLayerExit a b cfg word marks visited
  let adv := layerExitAdvancePad m a b
  let left := padLayerAdvance a cfg
  let extras (value : List Bool) := layerExitScratchCells m a b value marks
  let heads := layerExitScratchHeads m a b visited
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl) rfl
  change Function.update before.tapes.workTapes flag (tapeOfList word) i = after.tapes.workTapes i
  by_cases hFlag : i = flag
  · subst i
    rw [Function.update_self]
    exact (padLayerExit_flag a b cfg word marks visited).1.symm
  · rw [Function.update_of_ne hFlag]
    by_cases h : i ∈ Set.range adv
    · obtain ⟨j, rfl⟩ := h
      exact (embed_workTapes_embed adv left.tapes (extras old) heads j).trans
        (embed_workTapes_embed adv left.tapes (extras word) heads j).symm
    · have hEq : extras old i = extras word i := by
        change (if i = flag then tapeOfList old else _) = (if i = flag then tapeOfList word else _)
        rw [ite_eq_right hFlag, ite_eq_right hFlag]
      exact (embed_workTapes_of_notMem_range adv left.tapes (extras old) heads h).trans
        (hEq.trans (embed_workTapes_of_notMem_range adv left.tapes (extras word) heads h).symm)

private theorem padLayerExit_moveMarker {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (marks visited : ℕ) :
    let before := padLayerExit a b cfg word marks visited
    let marker := layerExitMarker m a b
    let heads : Fin (layerExitTapeCount m a b) → ℤ :=
      fun i => before.tapes.workTapePos i + (if i = marker then 1 else 0)
    { before with tapes := { before.tapes with workTapePos := heads } } =
      padLayerExit a b cfg word marks (visited + 1) := by
  intro before marker heads
  let after := padLayerExit a b cfg word marks (visited + 1)
  let adv := layerExitAdvancePad m a b
  let left := padLayerAdvance a cfg
  let extras := layerExitScratchCells m a b word marks
  let positions := layerExitScratchHeads m a b
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl) rfl
  change before.tapes.workTapePos i + (if i = marker then 1 else 0) = after.tapes.workTapePos i
  by_cases hMarker : i = marker
  · subst i
    rw [ite_eq_left rfl, (padLayerExit_marker a b cfg word marks visited).2,
      (padLayerExit_marker a b cfg word marks (visited + 1)).2, Nat.cast_succ]
  · rw [ite_eq_right hMarker, add_zero]
    by_cases h : i ∈ Set.range adv
    · obtain ⟨j, rfl⟩ := h
      exact (embed_workTapePos_embed adv left.tapes extras (positions visited) j).trans
        (embed_workTapePos_embed adv left.tapes extras (positions (visited + 1)) j).symm
    · have hEq : positions visited i = positions (visited + 1) i := by
        change (if i = marker then (visited : ℤ) else _) =
          (if i = marker then ((visited + 1 : ℕ) : ℤ) else _)
        rw [ite_eq_right hMarker, ite_eq_right hMarker]
      have hAfter := embed_workTapePos_of_notMem_range adv left.tapes extras
        (positions (visited + 1)) h
      exact (embed_workTapePos_of_notMem_range adv left.tapes extras (positions visited) h).trans
        (hEq.trans hAfter.symm)

/-- Changing the advance query's view preserves the verdict bank, flag and layer marker. -/
private theorem padLayerExit_embedAdvance {m : ℕ} {S T : Type} (a b : ℕ)
    (old : AuxPDA.Cfg m Bool Bool S input) (next : AuxPDA.Cfg m Bool Bool T input)
    (word : List Bool) (marks visited : ℕ) :
    let before := padLayerExit a b old word marks visited
    (padLayerAdvance a next).embedTapes (layerExitAdvancePad m a b)
      before.tapes.workTapes before.tapes.workTapePos =
        padLayerExit a b next word marks visited := by
  intro before
  let adv := layerExitAdvancePad m a b
  let cells := layerExitScratchCells m a b word marks
  let heads := layerExitScratchHeads m a b visited
  let left := (padLayerAdvance a next).tapes
  let start := (padLayerAdvance a old).tapes
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl) rfl
  · change (embed adv left before.tapes.workTapes before.tapes.workTapePos).workTapes i =
      (embed adv left cells heads).workTapes i
    by_cases h : i ∈ Set.range adv
    · obtain ⟨j, rfl⟩ := h
      exact (embed_workTapes_embed adv left _ _ j).trans
        (embed_workTapes_embed adv left cells heads j).symm
    · exact (embed_workTapes_of_notMem_range adv left _ _ h).trans
        ((embed_workTapes_of_notMem_range adv start cells heads h).trans
          (embed_workTapes_of_notMem_range adv left cells heads h).symm)
  · change (embed adv left before.tapes.workTapes before.tapes.workTapePos).workTapePos i =
      (embed adv left cells heads).workTapePos i
    by_cases h : i ∈ Set.range adv
    · obtain ⟨j, rfl⟩ := h
      exact (embed_workTapePos_embed adv left _ _ j).trans
        (embed_workTapePos_embed adv left cells heads j).symm
    · exact (embed_workTapePos_of_notMem_range adv left _ _ h).trans
        ((embed_workTapePos_of_notMem_range adv start cells heads h).trans
          (embed_workTapePos_of_notMem_range adv left cells heads h).symm)

/-- Apply fixed work-head moves and optionally emit a bit, then halt. -/
private noncomputable def layerBoundaryAction {m : ℕ}
    (moves : Fin m → SignType) (bit : Option Bool) : MultiTapeTM m Bool Unit :=
  ofTr () fun _ _ _ => ⟨0, (fun i => (none, moves i)), bit, none⟩

private theorem runsBetween_layerBoundaryAction {m : ℕ}
    (moves : Fin m → SignType) (bit : Option Bool) (cfg : Cfg m Bool Unit input) :
    let out := { cfg with
      workTapePos := fun i => cfg.workTapePos i + (moves i : ℤ)
      output := cfg.output ++ bit.toList }
    RunsBetween (layerBoundaryAction moves bit) cfg out 1 (m * 2) := by
  intro out
  apply RunsBetween.of_runFrom
  rw [runFrom_one, step_of_state rfl]
  simp only [layerBoundaryAction, tr_ofTr]
  refine Cfg.ext rfl ?_ (funext fun _ => rfl) rfl rfl
  simp [Action.apply_inputPos, Cfg.withState, out]

private theorem rejectBit_prevents_acceptance (out : List Bool) : out ++ [false] ≠ [true] := by
  intro h
  have he := congrArg List.getLast? h
  simp at he


private noncomputable def layerExitBoundary {m : ℕ} (moves : Fin m → SignType)
    (output : Option Bool) :=
  let tm := layerBoundaryAction moves output
  ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)

private def layerExitBasePad (m a b : ℕ) : Fin m ↪ Fin (layerExitTapeCount m a b) :=
  (layerAdvancePad m a).trans (layerExitAdvancePad m a b)

private def LayerExitPhaseState (Advance Verdict : Type) : LayerExitRoute → Type
  | .reject => Unit
  | .tie => Unit
  | .next => Advance ⊕ Unit
  | .verdict => Verdict ⊕ Unit

/-- A rejected replay terminates with a false bit. A tagged tie stops the current seed attempt.
A successful nonfinal scan restarts the controller and advances the marker. A final scan
publishes the verdict and moves the live flag's head past its tag. -/
private noncomputable def nativeLayerExitPhase {m a b : ℕ} {Advance Verdict : Type}
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict) :
    ∀ route, CountingAuxPDA (layerExitTapeCount m a b) Bool Bool
      (LayerExitPhaseState Advance Verdict route)
  | .reject => layerExitBoundary (fun _ => 0) (some false)
  | .tie => layerExitBoundary (fun _ => 0) none
  | .next => (advance.extendTapes (layerExitAdvancePad m a b)).seq
      (layerExitBoundary (fun i => if i = layerExitMarker m a b then 1 else 0) none)
  | .verdict => (verdict.extendTapes (layerExitVerdictPad m a b)).seq
      (layerExitBoundary (fun i => if i = layerExitFlag m a b then 1 else 0) none)

/-- Clear the live flag, scan one layer, then select the continuation from the observed
tally and remaining marker. Only a successful nonfinal scan restores a true live flag. -/
private noncomputable def nativeLayerRound {m a b : ℕ} {Scan Advance Verdict : Type}
    (scan : CountingAuxPDA m Bool Bool Scan)
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict) (tally : Fin m) :=
  let pad := layerExitBasePad m a b
  let flag := layerExitFlag m a b
  let marker := layerExitMarker m a b
  let follow := inspectAndDispatchLayerExit (nativeLayerExitPhase advance verdict)
    (pad tally) flag marker
  (clearLayerControllerTallyAux flag).seq ((scan.extendTapes pad).seq follow)

private instance instFintypeLayerExitRoute : Fintype LayerExitRoute :=
  ⟨{.reject, .tie, .next, .verdict}, fun route => by cases route <;> simp⟩

private theorem nativeLayerRound_finite {m a b : ℕ} {Scan Advance Verdict : Type}
    [Finite Scan] [Finite Advance] [Finite Verdict] (scan : CountingAuxPDA m Bool Bool Scan)
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict) (tally : Fin m) :
    Finite (layerMachineState (nativeLayerRound scan advance verdict tally)) := by
  have hCase (route : LayerExitRoute) :
      Finite (LayerExitPhaseState Advance Verdict route) := by
    cases route <;> unfold LayerExitPhaseState <;> infer_instance
  let _ := hCase
  change Finite (layerMachineState (clearLayerControllerTallyAux (layerExitFlag m a b)) ⊕
    (Scan ⊕ Bool ⊕ Option
      ((tag : LayerExitRoute) × LayerExitPhaseState Advance Verdict tag)))
  dsimp only [clearLayerControllerTallyAux, layerMachineState]
  infer_instance


/-- The selected advance view runs from the outer exit layout and keeps its auxiliary tapes. -/
private theorem padLayerExit_advance_spec {m a b : ℕ} {S T : Type}
    (phase : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool T)
    (previous : AuxPDA.Cfg m Bool Bool S input) (next : AuxPDA.Cfg m Bool Bool T input)
    (flag : List Bool) (marks visited clock : ℕ) {trace : List ℕ}
    (hTime : phase.HaltsWithin clock (Sequential.start phase (padLayerAdvance a previous)))
    (hDet : ∀ c : AuxPDA.Cfg _ Bool Bool T input, (phase.actions c).length ≤ 1)
    (hRun : phase.runBranch (Sequential.start phase (padLayerAdvance a previous)) trace =
      some (padLayerAdvance a next)) :
    let pad := layerExitAdvancePad m a b
    let lifted := phase.extendTapes pad
    let start := Sequential.start lifted (padLayerExit a b previous flag marks visited)
    start.viewTapes pad = Sequential.start phase (padLayerAdvance a previous) ∧
      lifted.runBranch start trace = some (padLayerExit a b next flag marks visited) ∧
      lifted.HaltsWithin clock start ∧
      ∀ c : AuxPDA.Cfg _ Bool Bool T input, (lifted.actions c).length ≤ 1 := by
  intro pad lifted start
  have hView : start.viewTapes pad = Sequential.start phase (padLayerAdvance a previous) :=
    AuxPDA.Cfg.ext (congrArg (fun c => c.withState (some phase.q₀))
      (viewCfg_padLayerExit_advance a b previous flag marks visited)) rfl
  refine ⟨hView, ?_, HaltsWithin.extendTapes_view (hView.symm ▸ hTime), ?_⟩
  · rw [runBranch_extendTapes_view, hView, hRun, Option.map_some]
    exact congrArg some (padLayerExit_embedAdvance a b previous next flag marks visited)
  · exact extendTapes_actions_length_le_one phase pad hDet

/-- A deterministic phase followed by the exit boundary has one complete trace. -/
private theorem layerExitBoundary_after_run {m clock : ℕ} {S : Type}
    (phase : CountingAuxPDA m Bool Bool S) (move : Fin m → SignType)
    {start reached : AuxPDA.Cfg m Bool Bool S input} {before : List ℕ}
    (hTime : phase.HaltsWithin clock start)
    (hDet : ∀ c : AuxPDA.Cfg m Bool Bool S input, (phase.actions c).length ≤ 1)
    (hRun : phase.runBranch start before = some reached) (hHalt : reached.Halted)
    (out : Cfg m Bool Unit input)
    (hMove : RunsBetween (layerBoundaryAction move none)
      (reached.tapes.withState (none : Option Unit)) out 1 (m * 2)) :
    let boundary := layerExitBoundary move none
    let machine := phase.seq boundary
    let entry := Sequential.left boundary start
    let final := Sequential.right (First := S)
      (⟨out.withState none, reached.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input)
    machine.HaltsWithin (clock + 1) entry ∧
      ∃ trace, machine.runBranch entry trace = some final ∧
        ∀ other endCfg, machine.runBranch entry other = some endCfg → endCfg.Halted →
          other = trace ∧ endCfg = final := by
  intro boundary machine entry final
  obtain ⟨hFinish, ⟨after, hAfter, _⟩⟩ :=
    deterministicAux_runBetween (layerBoundaryAction move none) reached out hMove
  have hExact : machine.runBranch entry (before ++ after) = some final :=
    Sequential.runBranch_append phase boundary hRun hHalt hAfter
  refine ⟨Sequential.haltsWithin_left_of_deterministic_first phase boundary
    hDet hTime hRun hHalt hFinish, before ++ after, hExact, ?_⟩
  intro other endCfg hr hh
  have hActions := seq_actions_length_le_one phase boundary hDet
    (ofDeterministic_actions_length_le_one (layerBoundaryAction move none))
  have he := runBranch_unique_of_actions_length_le_one machine hActions hr hExact hh rfl
  exact ⟨he, Option.some.inj ((he ▸ hr).symm.trans hExact)⟩

/-- Lift a completed advance into the outer workspace and move only its marker. -/
private theorem nativeLayerNextPhase_of_run {m a b : ℕ} {S Advance Verdict : Type}
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict)
    (previous : AuxPDA.Cfg m Bool Bool S input) (next : AuxPDA.Cfg m Bool Bool Advance input)
    (marks visited clock : ℕ) (hHalt : next.Halted)
    (hTime : advance.HaltsWithin clock (Sequential.start advance (padLayerAdvance a previous)))
    (hDet : ∀ c : AuxPDA.Cfg _ Bool Bool Advance input, (advance.actions c).length ≤ 1)
    (before : List ℕ) (hRun : advance.runBranch
      (Sequential.start advance (padLayerAdvance a previous)) before =
        some (padLayerAdvance a next)) :
    let machine := nativeLayerExitPhase advance verdict .next
    let padded := padLayerExit a b previous [true] marks visited
    let start := Sequential.start machine padded
    let next' : AuxPDA.Cfg m Bool Bool (Advance ⊕ Unit) input :=
      ⟨next.tapes.withState none, next.stack⟩
    let out := padLayerExit a b next' [true] marks (visited + 1)
    machine.HaltsWithin (clock + 1) start ∧
      (∃ trace, machine.runBranch start trace = some out ∧
        ∀ other final, machine.runBranch start other = some final → final.Halted →
          other = trace ∧ final = out) := by
  intro machine padded start next' out
  let pad := layerExitAdvancePad m a b
  let marker := layerExitMarker m a b
  let move i := if i = marker then (1 : SignType) else 0
  let lifted := advance.extendTapes pad
  let liftedStart := Sequential.start lifted padded
  let boundary := layerExitBoundary move none
  let liftedOut := padLayerExit a b next [true] marks visited
  have hStart : start = Sequential.left boundary liftedStart :=
    Sequential.start_seq lifted boundary _
  obtain ⟨_, hLifted, hLiftedTime, hLDet⟩ :=
    padLayerExit_advance_spec (b := b) advance previous next [true] marks visited clock
      hTime hDet hRun
  have hLiftedHalt : liftedOut.Halted := hHalt
  let destination : AuxPDA.Cfg m Bool Bool Unit input := ⟨next.tapes.withState none, next.stack⟩
  let arrived := padLayerExit a b destination [true] marks (visited + 1)
  have hMove : RunsBetween (layerBoundaryAction move none)
      (liftedOut.tapes.withState (none : Option Unit)) arrived.tapes 1
      (layerExitTapeCount m a b * 2) := by
    have hStep := runsBetween_layerBoundaryAction move none
      (liftedOut.tapes.withState (none : Option Unit))
    have hMoved := congrArg AuxPDA.Cfg.tapes (padLayerExit_moveMarker
      a b destination [true] marks visited)
    have hHeads := congrArg Cfg.workTapePos hMoved
    apply RunsBetween.of_runFrom
    refine hStep.1.trans (Cfg.ext rfl rfl rfl ?_ ?_)
    · exact funext fun i => by
        change liftedOut.tapes.workTapePos i + (move i : ℤ) = arrived.tapes.workTapePos i
        rw [← (show
          (padLayerExit a b destination [true] marks visited).tapes.workTapePos i +
            (if i = marker then 1 else 0) = arrived.tapes.workTapePos i from congrFun hHeads i)]
        have hSame : liftedOut.tapes.workTapePos =
            (padLayerExit a b destination [true] marks visited).tapes.workTapePos := rfl
        rw [hSame]
        by_cases hi : i = marker <;> simp [move, hi]
    · exact List.append_nil _
  rw [hStart]
  exact layerExitBoundary_after_run lifted move hLiftedTime hLDet hLifted hLiftedHalt
    arrived.tapes hMove

private theorem layerExitFlag_outside_verdict (m a b : ℕ) :
    layerExitFlag m a b ∉ Set.range (layerExitVerdictPad m a b) := by
  rintro ⟨i, h⟩
  have hi := i.isLt
  have he := congrArg Fin.val h
  change (if i.val < m then i.val else i.val + (a + 1 + 1)) =
    m + (a + 1 + 1) + (b + 1 + 1) at he
  split_ifs at he <;> omega

/-- Preserve the emitted word and move the head past the live flag's tag. The loop can stop
while its trace still records a successful final scan. -/
private theorem nativeLayerVerdictPhase_of_run {m a b : ℕ} {S Advance Verdict : Type}
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict)
    (cfg : AuxPDA.Cfg m Bool Bool S input)
    (result : AuxPDA.Cfg (m + (b + 1 + 1)) Bool Bool Verdict input)
    (marks visited clock : ℕ) (hHalt : result.Halted)
    (hTime : verdict.HaltsWithin clock (Sequential.start verdict (padLayerAdvance b cfg)))
    (hDet : ∀ c : AuxPDA.Cfg _ Bool Bool Verdict input, (verdict.actions c).length ≤ 1)
    (before : List ℕ) (hRun : verdict.runBranch
      (Sequential.start verdict (padLayerAdvance b cfg)) before = some result) :
    let machine := nativeLayerExitPhase advance verdict .verdict
    let padded := padLayerExit a b cfg [true] marks visited
    let flag := layerExitFlag m a b
    let start := Sequential.start machine padded
    machine.HaltsWithin (clock + 1) start ∧
      (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted) ∧
      ∀ trace out, machine.runBranch start trace = some out → out.Halted →
        out.tapes.output = result.tapes.output ∧ out.tapes.workTapeSymbols flag = none ∧
          out.tapes.workTapes flag 0 = some true := by
  intro machine padded flag start
  let pad := layerExitVerdictPad m a b
  let lifted := verdict.extendTapes pad
  let liftedStart := Sequential.start lifted padded
  let move i := if i = flag then (1 : SignType) else 0
  let boundary := layerExitBoundary move none
  let liftedOut := result.embedTapes pad padded.tapes.workTapes padded.tapes.workTapePos
  have hStart : start = Sequential.left boundary liftedStart :=
    Sequential.start_seq lifted boundary _
  have hView : liftedStart.viewTapes pad = Sequential.start verdict (padLayerAdvance b cfg) := by
    have h := viewCfg_padLayerExit_verdict a b cfg [true] marks visited
    exact AuxPDA.Cfg.ext (congrArg (fun c => c.withState (some verdict.q₀)) h) rfl
  have hLifted : lifted.runBranch liftedStart before = some liftedOut := by
    rw [runBranch_extendTapes_view, hView, hRun]
    rfl
  have hLiftedTime : lifted.HaltsWithin clock liftedStart :=
    HaltsWithin.extendTapes_view (hView.symm ▸ hTime)
  have hLDet := extendTapes_actions_length_le_one verdict pad hDet
  have hLiftedHalt : liftedOut.Halted := hHalt
  have hOutside : flag ∉ Set.range pad := layerExitFlag_outside_verdict m a b
  have hFlag : liftedOut.tapes.workTapes flag = tapeOfList [true] :=
    (embed_workTapes_of_notMem_range pad result.tapes _ _ hOutside).trans
      (padLayerExit_flag a b cfg [true] marks visited).1
  have hOrigin : liftedOut.tapes.workTapePos flag = 0 :=
    (embed_workTapePos_of_notMem_range pad result.tapes _ _ hOutside).trans
      (padLayerExit_flag a b cfg [true] marks visited).2
  let walked := { liftedOut.tapes.withState (none : Option Unit) with
    workTapePos := fun i => liftedOut.tapes.workTapePos i + (move i : ℤ)
    output := liftedOut.tapes.output ++ [] }
  have hWalk := runsBetween_layerBoundaryAction move none
    (liftedOut.tapes.withState (none : Option Unit))
  let last := Sequential.right (First := Verdict)
    (⟨walked.withState none, liftedOut.stack⟩ : AuxPDA.Cfg _ Bool Bool Unit input)
  rw [hStart]
  obtain ⟨hTime', trace, hExact, hUnique⟩ :=
    layerExitBoundary_after_run lifted move hLiftedTime hLDet hLifted hLiftedHalt walked hWalk
  refine ⟨hTime', ⟨trace, ⟨last, hExact, rfl⟩, ?_⟩, ?_⟩
  · rintro tr ⟨out, hr, hh⟩
    exact (hUnique tr out hr hh).1
  · intro tr out hr hh
    have hEq : out = last := (hUnique tr out hr hh).2
    subst out
    refine ⟨List.append_nil _, ?_, ?_⟩
    · change liftedOut.tapes.workTapes flag (liftedOut.tapes.workTapePos flag + (move flag : ℤ)) =
        none
      have hStep : (move flag : ℤ) = 1 := by simp [move]
      calc
        _ = tapeOfList [true] 1 := by rw [hFlag, hOrigin, hStep, zero_add]
        _ = none := rfl
    · change liftedOut.tapes.workTapes flag 0 = some true
      exact congrFun hFlag 0

/-- The scan sees exactly the original controller tapes. -/
private theorem viewTapes_padLayerExit_base {m : ℕ} {S : Type}
    (a b : ℕ) (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : List Bool) (marks visited : ℕ) :
    (padLayerExit a b cfg flag marks visited).viewTapes (layerExitBasePad m a b) = cfg := by
  refine AuxPDA.Cfg.ext ?_ rfl
  let large := padLayerExit a b cfg flag marks visited
  change viewCfg (layerAdvancePad m a) (viewCfg (layerExitAdvancePad m a b) large.tapes) =
    cfg.tapes
  rw [viewCfg_padLayerExit_advance]
  exact viewCfg_embed _ _ _ _

/-- Lifting a completed layer scan keeps both query banks and the external progress markers. -/
private theorem padLayerExit_embedBase {m : ℕ} {S T : Type} (a b : ℕ)
    (old : AuxPDA.Cfg m Bool Bool S input) (next : AuxPDA.Cfg m Bool Bool T input)
    (flag : List Bool) (marks visited : ℕ) :
    let before := padLayerExit a b old flag marks visited
    next.embedTapes (layerExitBasePad m a b) before.tapes.workTapes before.tapes.workTapePos =
      padLayerExit a b next flag marks visited := by
  intro before
  let after := padLayerExit a b next flag marks visited
  let base := layerExitBasePad m a b
  let advance := layerExitAdvancePad m a b
  let inner := layerAdvancePad m a
  let cells := layerExitScratchCells m a b flag marks
  let heads := layerExitScratchHeads m a b visited
  have viewOld := viewCfg_padLayerExit_advance a b old flag marks visited
  have viewNew := viewCfg_padLayerExit_advance a b next flag marks visited
  have hOutside (i : Fin (layerExitTapeCount m a b)) (hi : i ∉ Set.range base) :
      before.tapes.workTapes i = after.tapes.workTapes i ∧
        before.tapes.workTapePos i = after.tapes.workTapePos i := by
    by_cases h : i ∈ Set.range advance
    · obtain ⟨j, rfl⟩ := h
      have hj : j ∉ Set.range inner := by
        rintro ⟨k, hEq⟩
        exact hi ⟨k, congrArg advance hEq⟩
      have hwOld := congrFun (congrArg Cfg.workTapes viewOld) j
      have hpOld := congrFun (congrArg Cfg.workTapePos viewOld) j
      have hwNext := congrFun (congrArg Cfg.workTapes viewNew) j
      have hpNext := congrFun (congrArg Cfg.workTapePos viewNew) j
      refine ⟨hwOld.trans ?_, hpOld.trans ?_⟩
      · refine (embed_workTapes_of_notMem_range inner old.tapes _ _ hj).trans ?_
        exact (embed_workTapes_of_notMem_range inner next.tapes _ _ hj).symm.trans hwNext.symm
      · refine (embed_workTapePos_of_notMem_range inner old.tapes _ _ hj).trans ?_
        exact (embed_workTapePos_of_notMem_range inner next.tapes _ _ hj).symm.trans hpNext.symm
    · let left := (padLayerAdvance a old).tapes
      let right := (padLayerAdvance a next).tapes
      exact ⟨(embed_workTapes_of_notMem_range advance left cells heads h).trans
        (embed_workTapes_of_notMem_range advance right cells heads h).symm,
        (embed_workTapePos_of_notMem_range advance left cells heads h).trans
          (embed_workTapePos_of_notMem_range advance right cells heads h).symm⟩
  have hView := viewTapes_padLayerExit_base a b next flag marks visited
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl) rfl
  · change (embed base next.tapes before.tapes.workTapes before.tapes.workTapePos).workTapes i =
      after.tapes.workTapes i
    by_cases h : i ∈ Set.range base
    · obtain ⟨j, rfl⟩ := h
      exact (embed_workTapes_embed base next.tapes _ _ j).trans
        (congrFun (congrArg (fun c => c.tapes.workTapes) hView) j).symm
    · exact (embed_workTapes_of_notMem_range base next.tapes _ _ h).trans (hOutside i h).1
  · change (embed base next.tapes before.tapes.workTapes before.tapes.workTapePos).workTapePos i =
      after.tapes.workTapePos i
    by_cases h : i ∈ Set.range base
    · obtain ⟨j, rfl⟩ := h
      exact (embed_workTapePos_embed base next.tapes _ _ j).trans
        (congrFun (congrArg (fun c => c.tapes.workTapePos) hView) j).symm
    · exact (embed_workTapePos_of_notMem_range base next.tapes _ _ h).trans (hOutside i h).2

/-- The lifted scan has the same occurrence trace and clock. All other work tapes retain their
prepared words and origins. -/
private theorem nativeLayerScan_lift {m : ℕ} {S Scan : Type}
    (a b : ℕ) (scan : CountingAuxPDA m Bool Bool Scan)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : List Bool) (marks visited clock : ℕ)
    (hTime : scan.HaltsWithin clock (Sequential.start scan cfg)) :
    let large := scan.extendTapes (layerExitBasePad m a b)
    let start := Sequential.start large (padLayerExit a b cfg flag marks visited)
    large.HaltsWithin clock start ∧
      ∀ trace, large.runBranch start trace =
        (scan.runBranch (Sequential.start scan cfg) trace).map
          (fun out => padLayerExit a b out flag marks visited) := by
  intro large start
  let pad := layerExitBasePad m a b
  have hView : start.viewTapes pad = Sequential.start scan cfg := by
    have h := viewTapes_padLayerExit_base a b cfg flag marks visited
    exact AuxPDA.Cfg.ext (congrArg (fun c => c.tapes.withState (some scan.q₀)) h) rfl
  refine ⟨CountingAuxPDA.HaltsWithin.extendTapes_view (hView.symm ▸ hTime), ?_⟩
  intro trace
  change (scan.extendTapes pad).runBranch start trace = _
  rw [CountingAuxPDA.runBranch_extendTapes_view, hView]
  apply congrArg (fun f => (scan.runBranch (Sequential.start scan cfg) trace).map f)
  funext out
  exact padLayerExit_embedBase a b cfg out flag marks visited

/-- Inspecting a padded scan updates only the flag before dispatch. The selected phase starts
on the same controller, query banks and position in the layer marker. -/
private theorem inspectPaddedLayerExit_spec {m : ℕ} {S : Type} {Control : LayerExitRoute → Type}
    (a b : ℕ) (phase : ∀ route, CountingAuxPDA (layerExitTapeCount m a b) Bool Bool (Control route))
    (tally : Fin m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (tag : Option (Option LayerScanTally)) (marks visited : ℕ)
    (hTag : match tag with
      | none => cfg.tapes.workTapeSymbols tally ≠ some true
      | some value =>
          cfg.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some value)) ∧
            cfg.tapes.workTapePos tally = 0) :
    let pad := layerExitBasePad m a b
    let flag := layerExitFlag m a b
    let marker := layerExitMarker m a b
    let padded := padLayerExit a b cfg [] marks visited
    let afterTag : AuxPDA.Cfg m Bool Bool Bool input := ⟨cfg.tapes.withState none, cfg.stack⟩
    let marked := padLayerExit a b afterTag (tag.map Option.isSome).toList marks visited
    let route := layerExitRoute tag visited marks
    let machine := inspectAndDispatchLayerExit phase (pad tally) flag marker
    let start := Sequential.start machine padded
    ∃ before : List ℕ,
      (∀ clock, (phase route).HaltsWithin clock (Dispatch.start phase route marked) →
        machine.HaltsWithin (2 + (clock + 1)) start) ∧
      (∀ i tail, machine.runBranch start (before ++ i :: tail) =
        if i = 0 then ((phase route).runBranch (Dispatch.start phase route marked) tail).map
          (fun reached => Sequential.right (Dispatch.embed route reached)) else none) ∧
      (∀ trace out, machine.runBranch start trace = some out → out.Halted →
        ∃ tail reached, trace = before ++ (0 :: tail) ∧
          (phase route).runBranch (Dispatch.start phase route marked) tail = some reached ∧
          reached.Halted ∧ out = Sequential.right (Dispatch.embed route reached)) ∧
      ∀ (radius bound : ℕ), radius + 2 ≤ bound →
        (∀ i, |padded.tapes.workTapePos i| ≤ (radius : ℤ)) →
        (∀ trace out, (phase route).runBranch (Dispatch.start phase route marked) trace =
          some out → ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ) := by
  intro pad flag marker padded afterTag marked route machine start
  have hView := viewTapes_padLayerExit_base a b cfg [] marks visited
  have hSymbols : padded.tapes.workTapeSymbols (pad tally) = cfg.tapes.workTapeSymbols tally :=
    congrArg (fun c => c.tapes.workTapeSymbols tally) hView
  have hWords : padded.tapes.workTapes (pad tally) = cfg.tapes.workTapes tally :=
    congrArg (fun c => c.tapes.workTapes tally) hView
  have hHeads : padded.tapes.workTapePos (pad tally) = cfg.tapes.workTapePos tally :=
    congrArg (fun c => c.tapes.workTapePos tally) hView
  have hTag' : match tag with
      | none => padded.tapes.workTapeSymbols (pad tally) ≠ some true
      | some value =>
          padded.tapes.workTapes (pad tally) = tapeOfList (encLayerControllerTally (some value)) ∧
            padded.tapes.workTapePos (pad tally) = 0 := by
    cases tag with
    | none => exact fun h => hTag (hSymbols.symm.trans h)
    | some value => exact ⟨hWords.trans hTag.1, hHeads.trans hTag.2⟩
  have hDistinct : pad tally ≠ flag := fun h =>
    layerExitFlag_outside m a b ⟨layerAdvancePad m a tally, h⟩
  have hFlag := padLayerExit_flag a b cfg [] marks visited
  have hMark := padLayerExit_marker a b cfg [] marks visited
  have hBoth := inspectAndDispatchLayerExit_spec phase (pad tally) flag marker padded
    tag visited marks hDistinct (by cases tag <;> exact hTag') hFlag.1 hFlag.2 hMark.1 hMark.2
    (layerExitFlag_ne_marker m a b).symm
  let middle : AuxPDA.Cfg _ Bool Bool Bool input :=
    ⟨{ (padded.tapes.withState (none : Option Bool)) with
      workTapes := Function.update padded.tapes.workTapes flag
        (tapeOfList (tag.map Option.isSome).toList) }, padded.stack⟩
  have hEq : middle = marked := by
    have hReplace := padLayerExit_replaceFlag a b cfg [] (tag.map Option.isSome).toList
      marks visited
    have he := congrArg (fun c => c.tapes.withState (none : Option Bool)) hReplace
    exact AuxPDA.Cfg.ext he rfl
  obtain ⟨before, hTime, hRun, hAfter, hRadius⟩ := hBoth
  refine ⟨before, ?_, ?_, ?_, ?_⟩
  · intro clock hClock
    have hh : (phase route).HaltsWithin clock (Dispatch.start phase route middle) :=
      hEq.symm ▸ hClock
    exact hTime clock hh
  · intro i tail
    have ht := hRun i tail
    change machine.runBranch start (before ++ i :: tail) =
      (if i = 0 then ((phase route).runBranch (Dispatch.start phase route middle) tail).map
        (fun reached => Sequential.right (Dispatch.embed route reached)) else none) at ht
    exact hEq ▸ ht
  · intro trace out hr hh
    have hSplit := hAfter trace out hr hh
    change ∃ tail reached, trace = before ++ (0 :: tail) ∧
      (phase route).runBranch (Dispatch.start phase route middle) tail = some reached ∧
      reached.Halted ∧ out = Sequential.right (Dispatch.embed route reached) at hSplit
    exact hEq ▸ hSplit
  · intro radius bound hBound hEntry hPhase trace out hr
    apply hRadius radius bound hBound hEntry _ trace out hr
    intro tail final hf
    exact hPhase tail final (hEq ▸ hf)

private theorem embedTapes_headRadius {m n : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (pad : Fin m ↪ Fin n)
    (words : Fin n → ℤ → Option Bool) (heads : Fin n → ℤ) (bound : ℕ)
    (hHeads : ∀ i, |cfg.tapes.workTapePos i| ≤ (bound : ℤ))
    (hExtra : ∀ i ∉ Set.range pad, |heads i| ≤ (bound : ℤ)) :
    ∀ i, |(cfg.embedTapes pad words heads).tapes.workTapePos i| ≤ (bound : ℤ) :=
  abs_workTapePos_embed_le pad cfg.tapes words heads bound hHeads hExtra

private theorem paddedLayerExit_headRadius {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (marks visited bound : ℕ)
    (hBase : ∀ i, |cfg.tapes.workTapePos i| ≤ (bound : ℤ))
    (hVisited : visited ≤ bound) (hOne : 1 ≤ bound) :
    ∀ i, |(padLayerExit a b cfg word marks visited).tapes.workTapePos i| ≤ (bound : ℤ) := by
  have hBit (p : Prop) [Decidable p] : |(if p then 1 else 0 : ℤ)| ≤ (bound : ℤ) := by
    split
    · rw [abs_one]
      exact Int.ofNat_le.mpr hOne
    · simp
  unfold padLayerExit
  apply embedTapes_headRadius
  · unfold padLayerAdvance
    exact embedTapes_headRadius _ _ _ _ _ hBase (fun i _ => hBit _)
  · intro i _
    unfold layerExitScratchHeads
    split
    · rw [abs_of_nonneg (Int.natCast_nonneg _), Int.ofNat_le]
      exact hVisited
    · exact hBit _

private theorem abs_workTapePos_le_extendTapes {m n : ℕ} {S : Type}
    (M : CountingAuxPDA m Bool Bool S) (pad : Fin m ↪ Fin n)
    (cfg : AuxPDA.Cfg n Bool Bool S input) (radius : ℕ)
    (hEntry : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hView : ∀ trace out, M.runBranch (cfg.viewTapes pad) trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ))
    {trace out} (hRun : (M.extendTapes pad).runBranch cfg trace = some out) :
    ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  rw [runBranch_extendTapes_view] at hRun
  obtain ⟨result, hr, rfl⟩ := Option.map_eq_some_iff.mp hRun
  exact embedTapes_headRadius result pad _ _ radius (hView trace result hr)
    (fun i _ => hEntry i)

private theorem layerExitBoundary_haltsWithin_one {m : ℕ} {S : Type}
    (moves : Fin m → SignType) (bit : Option Bool) (cfg : AuxPDA.Cfg m Bool Bool S input) :
    (layerExitBoundary moves bit).HaltsWithin 1
      (Sequential.start (layerExitBoundary moves bit) cfg) := by
  let original := cfg.tapes.withState (none : Option Unit)
  let out := { original with
    workTapePos := fun i => original.workTapePos i + (moves i : ℤ)
    output := original.output ++ bit.toList }
  exact (deterministicAux_runBetween (layerBoundaryAction moves bit) cfg out
    (runsBetween_layerBoundaryAction moves bit original)).1

private theorem layerExitPhase_headRadius {m n : ℕ} {S T : Type}
    (phase : CountingAuxPDA m Bool Bool S) (pad : Fin m ↪ Fin n)
    (moves : Fin n → SignType) (cfg : AuxPDA.Cfg n Bool Bool T input) (radius : ℕ)
    (hEntry : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ))
    (hView : ∀ trace out, phase.runBranch
      ((Sequential.start (phase.extendTapes pad) cfg).viewTapes pad) trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let large := phase.extendTapes pad
    let stop := layerExitBoundary moves none
    ∀ trace out, (large.seq stop).runBranch (Sequential.start (large.seq stop) cfg) trace =
      some out → ∀ i, |out.tapes.workTapePos i| ≤ (radius + 1 : ℕ) := by
  intro large stop trace out hr
  let start := Sequential.start large cfg
  have hStart : Sequential.start (large.seq stop) cfg = Sequential.left stop start :=
    Sequential.start_seq large stop _
  rw [hStart] at hr
  have hHead before middle (h : large.runBranch start before = some middle) :=
    abs_workTapePos_le_extendTapes phase pad start radius hEntry hView h
  exact Sequential.abs_workTapePos_le_of_second_haltsWithin large stop hHead
    (fun _ middle _ _ => layerExitBoundary_haltsWithin_one moves none middle) hr

/-- The fixed entry erasure is followed by exactly the scan's occurrence trace and the
continuation on its padded endpoint. -/
private theorem nativeLayerRound_split {m a b : ℕ} {S Scan Advance Verdict : Type}
    (scan : CountingAuxPDA m Bool Bool Scan)
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict)
    (tally : Fin m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (marks visited scanClock : ℕ)
    (hScan : scan.HaltsWithin scanClock (Sequential.start scan cfg)) :
    let pad := layerExitBasePad m a b
    let flag := layerExitFlag m a b
    let marker := layerExitMarker m a b
    let follow := inspectAndDispatchLayerExit (nativeLayerExitPhase advance verdict)
      (pad tally) flag marker
    let machine := nativeLayerRound scan advance verdict tally
    let start := Sequential.start machine (padLayerExit a b cfg [true] marks visited)
    ∃ setup,
      (∀ tailClock,
        (∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw → raw.Halted →
          follow.HaltsWithin tailClock
            (Sequential.start follow (padLayerExit a b raw [] marks visited))) →
        machine.HaltsWithin (9 + (scanClock + tailClock)) start) ∧
      (∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw → raw.Halted →
        ∀ after, machine.runBranch start (setup ++ (trace ++ after)) =
          (follow.runBranch (Sequential.start follow (padLayerExit a b raw [] marks visited))
            after).map (fun final => Sequential.right (Sequential.right final))) ∧
      (∀ trace out, machine.runBranch start trace = some out → out.Halted →
        ∃ before raw after final, trace = setup ++ (before ++ after) ∧
          scan.runBranch (Sequential.start scan cfg) before = some raw ∧ raw.Halted ∧
          follow.runBranch (Sequential.start follow (padLayerExit a b raw [] marks visited)) after =
            some final ∧ final.Halted ∧ out = Sequential.right (Sequential.right final)) ∧
      ∀ (radius bound : ℕ), radius + 9 ≤ bound → visited ≤ radius → 1 ≤ radius →
        (∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw →
          ∀ i, |raw.tapes.workTapePos i| ≤ (radius : ℤ)) →
        (∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw → raw.Halted →
          ∀ after final, follow.runBranch
            (Sequential.start follow (padLayerExit a b raw [] marks visited)) after = some final →
            ∀ i, |final.tapes.workTapePos i| ≤ (bound : ℤ)) →
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (bound : ℤ) := by
  intro pad flag marker follow machine start
  let root := padLayerExit a b cfg [true] marks visited
  let blank := padLayerExit a b cfg [] marks visited
  let clear := clearLayerControllerTallyAux flag
  let lifted := scan.extendTapes pad
  let rest := lifted.seq follow
  let clearEntry := Sequential.start clear root
  let liftedEntry := Sequential.start lifted blank
  have hEntry : start = Sequential.left rest clearEntry :=
    Sequential.start_seq clear rest _
  have hFlag := padLayerExit_flag a b cfg [true] marks visited
  have hErase := runsBetween_clearLayerControllerTally flag root [true] hFlag.1 hFlag.2
  have hBlank : clearLayerControllerTally flag root = blank :=
    padLayerExit_replaceFlag a b cfg [true] [] marks visited
  rw [hBlank] at hErase
  obtain ⟨hEraseClock, ⟨setup, hSetup, _⟩⟩ :=
    deterministicAux_runBetween (clearWorkTapes Bool [flag]) root
      (blank.tapes.withState none) hErase
  let cleaned : AuxPDA.Cfg _ Bool Bool (layerMachineState clear) input :=
    ⟨blank.tapes.withState none, blank.stack⟩
  have hSetupRun : clear.runBranch clearEntry setup = some cleaned := hSetup
  have hDet := ofDeterministic_actions_length_le_one (input := input) (Stack := Bool)
    (clearWorkTapes Bool [flag])
  have hRest : Sequential.start rest cleaned = Sequential.left follow liftedEntry :=
    Sequential.start_seq lifted follow _
  obtain ⟨hLiftedTime, hLiftedRun⟩ := nativeLayerScan_lift a b scan cfg [] marks visited
    scanClock hScan
  refine ⟨setup, ?_, ?_, ?_, ?_⟩
  · intro tailClock hTail
    rw [hEntry]
    apply Sequential.haltsWithin_left_of_deterministic_first clear rest hDet hEraseClock
      hSetupRun rfl
    rw [hRest]
    apply Sequential.haltsWithin_left lifted follow hLiftedTime
    intro trace reached run done
    rw [hLiftedRun trace] at run
    obtain ⟨raw, hb, rfl⟩ := Option.map_eq_some_iff.mp run
    exact hTail trace raw hb done
  · intro before raw hr hh after
    change (clear.seq rest).runBranch start (setup ++ (before ++ after)) = _
    rw [hEntry, Sequential.runBranch_suffix clear rest hSetupRun rfl, hRest]
    have hPrefix : lifted.runBranch liftedEntry before =
        some (padLayerExit a b raw [] marks visited) := by
      rw [hLiftedRun before, hr, Option.map_some]
    rw [Sequential.runBranch_suffix lifted follow hPrefix hh, Option.map_map]
    rfl
  · intro trace out hr hh
    rw [hEntry] at hr
    obtain ⟨afterSetup, last, hSplit, hAfterSetup, hLast, hOut⟩ :=
      (Sequential.runBranch_eq_some_iff_halted_after_deterministic_first clear rest hDet
        hSetupRun rfl out hh trace).mp hr
    rw [hRest] at hAfterSetup
    obtain ⟨before, reached, after, final, hSplit', hBefore, hBeforeDone,
      hAfter, hAfterDone, rfl⟩ :=
      Sequential.exists_runBranch_split lifted follow hAfterSetup hLast
    rw [hLiftedRun before] at hBefore
    obtain ⟨raw, hRaw, rfl⟩ := Option.map_eq_some_iff.mp hBefore
    exact ⟨before, raw, after, final, hSplit.trans (congrArg (setup ++ ·) hSplit'),
      hRaw, hBeforeDone, hAfter, hAfterDone, hOut.symm⟩
  · intro radius bound hRadius hVisited hOne hHead hFollow trace out hr i
    rw [hEntry] at hr
    have hEntryHead := paddedLayerExit_headRadius a b cfg [true] marks visited radius
      (hHead [] (Sequential.start scan cfg) rfl) hVisited hOne
    have hRestHeads indices bodyOut (hRun : rest.runBranch (Sequential.start rest cleaned)
        indices = some bodyOut) :
        ∀ j, |bodyOut.tapes.workTapePos j| ≤ (bound : ℤ) := by
      rw [hRest] at hRun
      apply Sequential.runBranch_workTapePos lifted follow liftedEntry
        (P := fun pos => ∀ j, |pos j| ≤ (bound : ℤ)) _ _ hRun
      · intro before reached hReached
        rw [hLiftedRun before] at hReached
        obtain ⟨raw, hRun, rfl⟩ := Option.map_eq_some_iff.mp hReached
        have h := paddedLayerExit_headRadius a b raw [] marks visited radius
          (hHead before raw hRun) hVisited hOne
        exact fun j => (h j).trans (Int.ofNat_le.mpr (by omega))
      · intro before reached hReached hDone after final hFinal
        rw [hLiftedRun before] at hReached
        obtain ⟨raw, hRun, rfl⟩ := Option.map_eq_some_iff.mp hReached
        exact hFollow before raw hRun hDone after final hFinal
    have h := Sequential.abs_workTapePos_le_of_deterministic_first clear rest
      hDet hSetupRun rfl (hEraseClock.length_le hSetupRun) hEntryHead hRestHeads hr i
    change |out.tapes.workTapePos i| ≤ (max (radius + 9) bound : ℕ) at h
    rwa [max_eq_right hRadius] at h

private def layerExitSelected {m : ℕ} {S : Type} (flag : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) : Bool :=
  (cfg.tapes.workTapeSymbols flag).isSome || (cfg.tapes.workTapes flag 0 == some true)

private def layerExitDataOnly {m : ℕ} {S : Type} (cfg : AuxPDA.Cfg m Bool Bool S input) :
    AuxPDA.Cfg m Bool Bool Unit input := ⟨cfg.tapes.withState none, cfg.stack⟩

private structure LayerExitContinuationSpec {m : ℕ} {S : Type}
    (phase : CountingAuxPDA m Bool Bool S) (start : AuxPDA.Cfg m Bool Bool S input)
    (flag : Fin m) (clock : ℕ) (selected : Bool)
    (result : AuxPDA.Cfg m Bool Bool Unit input → Prop) : Prop where
  halts : phase.HaltsWithin clock start
  unique : selected = true →
    ∃! trace, ∃ out, phase.runBranch start trace = some out ∧ out.Halted
  outcome : ∀ trace out, phase.runBranch start trace = some out → out.Halted →
    layerExitSelected flag out = selected ∧
      (selected = true → result (layerExitDataOnly out)) ∧
      (selected = false → out.tapes.output ≠ [true])

/-- The unique tagged scan followed by its deterministic selected continuation determines
the round's unique progressing trace. All other completed traces reject. -/
private theorem nativeLayerRound_of_continuations {m a b : ℕ} {S Scan Advance Verdict : Type}
    (scan : CountingAuxPDA m Bool Bool Scan)
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict)
    (tally : Fin m) (cfg : AuxPDA.Cfg m Bool Bool S input)
    (marks visited scanClock tailClock scanRadius tailRadius : ℕ)
    (tags : AuxPDA.Cfg m Bool Bool Scan input → Option (Option LayerScanTally))
    (result : AuxPDA.Cfg (layerExitTapeCount m a b) Bool Bool Unit input → Prop)
    (hClock : scan.HaltsWithin scanClock (Sequential.start scan cfg))
    (hScan : ∃! trace, ∃ raw, scan.runBranch (Sequential.start scan cfg) trace = some raw ∧
      raw.Halted ∧ (tags raw).isSome = true)
    (hTag : ∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw → raw.Halted →
      match tags raw with
      | none => raw.tapes.workTapeSymbols tally ≠ some true
      | some value =>
          raw.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some value)) ∧
            raw.tapes.workTapePos tally = 0)
    (hVisited : visited ≤ scanRadius) (hOne : 1 ≤ scanRadius)
    (hScanHead : ∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw →
      ∀ i, |raw.tapes.workTapePos i| ≤ (scanRadius : ℤ))
    (hPhase : ∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw →
      raw.Halted →
      let phase := nativeLayerExitPhase advance verdict
      let route := layerExitRoute (tags raw) visited marks
      let data : AuxPDA.Cfg m Bool Bool Bool input := ⟨raw.tapes.withState none, raw.stack⟩
      let marked := padLayerExit a b data ((tags raw).map Option.isSome).toList marks visited
      LayerExitContinuationSpec (phase route) (Dispatch.start phase route marked)
        (layerExitFlag m a b) tailClock (tags raw).isSome result ∧
        ∀ after final, (phase route).runBranch (Dispatch.start phase route marked) after =
          some final → ∀ i, |final.tapes.workTapePos i| ≤ (scanRadius + tailRadius + 9 : ℕ)) :
    let flag := layerExitFlag m a b
    let machine := nativeLayerRound scan advance verdict tally
    let start := Sequential.start machine (padLayerExit a b cfg [true] marks visited)
    machine.HaltsWithin (9 + (scanClock + (2 + (tailClock + 1)))) start ∧
      (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
        layerExitSelected flag out = true) ∧
      (∀ trace out, machine.runBranch start trace = some out → out.Halted →
        (layerExitSelected flag out = true → result (layerExitDataOnly out)) ∧
        (layerExitSelected flag out = false → out.tapes.output ≠ [true])) ∧
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (scanRadius + tailRadius + 9 : ℕ) := by
  intro flag machine start
  let phase := nativeLayerExitPhase advance verdict
  let route raw := layerExitRoute (tags raw) visited marks
  obtain ⟨setup, hTime, hForward, hSplit, hHeads⟩ :=
    nativeLayerRound_split scan advance verdict tally cfg marks visited scanClock hClock
  have hInspect trace raw (hr : scan.runBranch (Sequential.start scan cfg) trace = some raw)
      (hh : raw.Halted) :=
    inspectPaddedLayerExit_spec a b phase tally raw (tags raw) marks visited
      (hTag trace raw hr hh)
  have hBound : machine.HaltsWithin (9 + (scanClock + (2 + (tailClock + 1)))) start := by
    apply hTime
    intro trace raw hr hh
    obtain ⟨_, hThen, _, _, _⟩ := hInspect trace raw hr hh
    exact hThen tailClock (hPhase trace raw hr hh).1.halts
  let retag (raw : AuxPDA.Cfg m Bool Bool Scan input)
      (out : AuxPDA.Cfg (layerExitTapeCount m a b) Bool Bool
        (LayerExitPhaseState Advance Verdict (route raw)) input) :
      AuxPDA.Cfg (layerExitTapeCount m a b) Bool Bool (layerMachineState machine) input :=
    Sequential.right (Sequential.right (Sequential.right (Dispatch.embed (route raw) out)))
  have hFinish trace out (hr : machine.runBranch start trace = some out) (hh : out.Halted) :
      (layerExitSelected flag out = true → result (layerExitDataOnly out)) ∧
      (layerExitSelected flag out = false → out.tapes.output ≠ [true]) := by
    obtain ⟨before, raw, after, final, _, hRaw, hRawDone, hAfter, hAfterDone, rfl⟩ :=
      hSplit trace out hr hh
    obtain ⟨_, _, _, hRoute, _⟩ := hInspect before raw hRaw hRawDone
    obtain ⟨tail, reached, _, hReached, hHalted, rfl⟩ := hRoute after final hAfter hAfterDone
    have hObs := (hPhase before raw hRaw hRawDone).1.outcome tail reached hReached hHalted
    exact ⟨fun h => hObs.2.1 (hObs.1.symm.trans h),
      fun h => hObs.2.2 (hObs.1.symm.trans h)⟩
  obtain ⟨before, ⟨raw, hRaw, hRawDone, hGood⟩, hUniqueScan⟩ := hScan
  obtain ⟨inspection, _, hFollow, hFollowSplit, _⟩ := hInspect before raw hRaw hRawDone
  obtain ⟨tail, ⟨reached, hReached, hReachedDone⟩, hUniquePhase⟩ :=
    (hPhase before raw hRaw hRawDone).1.unique hGood
  let selected := setup ++ (before ++ (inspection ++ 0 :: tail))
  let canonical := retag raw reached
  have hCanonical : machine.runBranch start selected = some canonical := by
    change machine.runBranch start (setup ++ (before ++ (inspection ++ 0 :: tail))) = _
    rw [hForward before raw hRaw hRawDone, hFollow 0 tail, ite_eq_left rfl, hReached]
    rfl
  have hCanonicalDone : canonical.Halted := by
    exact Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr (Option.map_eq_none_iff.mpr
      ((Dispatch.embed_halted_iff (route raw) reached).mpr hReachedDone)))
  have hCanonicalGood : layerExitSelected flag canonical = true :=
    ((hPhase before raw hRaw hRawDone).1.outcome tail reached hReached hReachedDone).1.trans hGood
  refine ⟨hBound, ⟨selected, ⟨canonical, hCanonical, hCanonicalDone, hCanonicalGood⟩, ?_⟩,
    hFinish, ?_⟩
  · rintro trace ⟨out, hr, hh, hs⟩
    obtain ⟨first, mid, after, final, hTrace, hMid, hMidDone, hAfter, hAfterDone, hOut⟩ :=
      hSplit trace out hr hh
    obtain ⟨_, _, _, hFollowHead, _⟩ := hInspect first mid hMid hMidDone
    obtain ⟨_, phaseOut, _, hPhaseRun, hPhaseHalt, rfl⟩ :=
      hFollowHead after final hAfter hAfterDone
    have hm : (tags mid).isSome = true := by
      have h := (hPhase first mid hMid hMidDone).1.outcome _ phaseOut hPhaseRun hPhaseHalt
      have he := congrArg (layerExitSelected flag) hOut
      exact h.1.symm.trans (he.symm.trans hs)
    have hFirst := hUniqueScan first ⟨mid, hMid, hMidDone, hm⟩
    subst first
    have hMidEq : mid = raw := Option.some.inj (hMid.symm.trans hRaw)
    subst mid
    obtain ⟨other, endpoint, hSuffix, hEndpoint, hEndpointDone, _⟩ :=
      hFollowSplit after _ hAfter hAfterDone
    have hTailEq := hUniquePhase other ⟨endpoint, hEndpoint, hEndpointDone⟩
    rw [hTrace, hSuffix, hTailEq]
  · apply hHeads scanRadius (scanRadius + tailRadius + 9) (by omega) hVisited hOne hScanHead
    intro trace raw hr hh
    obtain ⟨_, _, _, _, hTail⟩ := hInspect trace raw hr hh
    apply hTail scanRadius (scanRadius + tailRadius + 9) (by omega)
    · exact paddedLayerExit_headRadius a b raw [] marks visited scanRadius
        (hScanHead trace raw hr) hVisited hOne
    · exact (hPhase trace raw hr hh).2

/-- The one-step terminal actions leave the observed flag unchanged. -/
private theorem layerExitBoundary_spec {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : Fin m) (bit : Option Bool)
    (clock : ℕ) (hClock : 1 ≤ clock) (selected : Bool)
    (result : AuxPDA.Cfg m Bool Bool Unit input → Prop)
    (hSelected : layerExitSelected flag cfg = selected)
    (hReady : selected = true →
      result ⟨{ cfg.tapes.withState none with output := cfg.tapes.output ++ bit.toList },
        cfg.stack⟩)
    (hReject : selected = false → cfg.tapes.output ++ bit.toList ≠ [true]) :
    let machine := layerExitBoundary (fun _ => 0) bit
    LayerExitContinuationSpec machine (Sequential.start machine cfg) flag clock
      selected result := by
  intro machine
  let tm := layerBoundaryAction (fun _ : Fin m => 0) bit
  let data : Cfg m Bool Unit input :=
    { cfg.tapes.withState none with output := cfg.tapes.output ++ bit.toList }
  have hStep : RunsBetween tm (cfg.tapes.withState (none : Option Unit)) data 1 (m * 2) := by
    have h := runsBetween_layerBoundaryAction (fun _ : Fin m => 0) bit
      (cfg.tapes.withState (none : Option Unit))
    apply RunsBetween.of_runFrom
    refine h.1.trans (Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl)
    change cfg.tapes.workTapePos i + ↑(0 : SignType) = cfg.tapes.workTapePos i
    simp
  obtain ⟨hTime, ⟨before, hRun, hUnique⟩⟩ := deterministicAux_runBetween tm cfg data hStep
  refine ⟨hTime.mono hClock, fun _ => ⟨before, ⟨_, hRun, rfl⟩, ?_⟩, ?_⟩
  · rintro trace ⟨out, hr, hh⟩
    exact (hUnique trace out hr hh).1
  · intro trace out hr hh
    have he := (hUnique trace out hr hh).2
    subst out
    exact ⟨hSelected, hReady, hReject⟩

/-- An untagged completion has a blank flag and the rejection continuation emits false. -/
private theorem layerExitReject_spec {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : Fin m)
    (hBlank : cfg.tapes.workTapes flag = tapeOfList []) (clock : ℕ) (hClock : 1 ≤ clock)
    (result : AuxPDA.Cfg m Bool Bool Unit input → Prop) :
    let machine := layerExitBoundary (fun _ => 0) (some false)
    LayerExitContinuationSpec machine (Sequential.start machine cfg) flag clock false result := by
  exact layerExitBoundary_spec cfg flag (some false) clock hClock false result
    (by simp [layerExitSelected, Cfg.workTapeSymbols, hBlank, tapeOfList_nil])
    (fun h => Bool.noConfusion h) (fun _ => rejectBit_prevents_acceptance _)

/-- The tie continuation preserves the state data and its explicit false flag. -/
private theorem layerExitTie_spec {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : Fin m)
    (hWord : cfg.tapes.workTapes flag = tapeOfList [false])
    (hOrigin : cfg.tapes.workTapePos flag = 0) (clock : ℕ) (hClock : 1 ≤ clock)
    (result : AuxPDA.Cfg m Bool Bool Unit input → Prop) (hResult : result (layerExitDataOnly cfg)) :
    let machine := layerExitBoundary (fun _ => 0) none
    LayerExitContinuationSpec machine (Sequential.start machine cfg) flag clock true result := by
  apply layerExitBoundary_spec cfg flag none clock hClock true result
  · have hFlag : cfg.tapes.workTapeSymbols flag = some false := by
      change cfg.tapes.workTapes flag (cfg.tapes.workTapePos flag) = _
      rw [hOrigin, hWord]
      rfl
    simp [layerExitSelected, hFlag]
  · intro _
    let data : Cfg m Bool Unit input :=
      { cfg.tapes.withState none with output := cfg.tapes.output ++ [] }
    have hEq : (⟨data, cfg.stack⟩ : AuxPDA.Cfg m Bool Bool Unit input) = layerExitDataOnly cfg :=
      AuxPDA.Cfg.ext (Cfg.ext rfl rfl rfl rfl (List.append_nil _)) rfl
    change result ⟨data, cfg.stack⟩
    exact hEq.symm ▸ hResult
  · intro h
    exact Bool.noConfusion h

/-- A nonfinal tally restarts with the supplied successor data and keeps the live flag true. -/
private theorem layerExitAdvance_spec_of_run {m a b : ℕ} {S Advance Verdict : Type}
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict)
    (previous : AuxPDA.Cfg m Bool Bool S input) (next : AuxPDA.Cfg m Bool Bool Advance input)
    (marks visited clock bound : ℕ) (hBound : clock + 1 ≤ bound) (hHalt : next.Halted)
    (hTime : advance.HaltsWithin clock (Sequential.start advance (padLayerAdvance a previous)))
    (hDet : ∀ c : AuxPDA.Cfg _ Bool Bool Advance input, (advance.actions c).length ≤ 1)
    (before : List ℕ) (hRun : advance.runBranch
      (Sequential.start advance (padLayerAdvance a previous)) before =
        some (padLayerAdvance a next))
    (result : AuxPDA.Cfg (layerExitTapeCount m a b) Bool Bool Unit input → Prop)
    (hResult : result (padLayerExit a b (layerExitDataOnly next) [true] marks (visited + 1))) :
    let machine := nativeLayerExitPhase advance verdict .next
    let padded := padLayerExit a b previous [true] marks visited
    LayerExitContinuationSpec machine (Sequential.start machine padded)
      (layerExitFlag m a b) bound true result := by
  intro machine padded
  obtain ⟨hClock, trace, hCanonical, hEnd⟩ := nativeLayerNextPhase_of_run advance verdict previous
    next marks visited clock hHalt hTime hDet before hRun
  let next' : AuxPDA.Cfg m Bool Bool (Advance ⊕ Unit) input :=
    ⟨next.tapes.withState none, next.stack⟩
  let out := padLayerExit a b next' [true] marks (visited + 1)
  have hFlag : out.tapes.workTapes (layerExitFlag m a b) 0 = some true :=
    congrFun (padLayerExit_flag a b next' [true] marks (visited + 1)).1 0
  refine ⟨hClock.mono hBound, fun _ => ⟨trace, ⟨out, hCanonical, rfl⟩, ?_⟩, ?_⟩
  · rintro other ⟨last, hr, hh⟩
    exact (hEnd other last hr hh).1
  · intro other last hr hh
    have hLast : last = out := (hEnd other last hr hh).2
    rw [hLast]
    refine ⟨?_, fun _ => hResult, fun h => Bool.noConfusion h⟩
    simp [layerExitSelected, hFlag]

/-- A final tally retains its output and leaves the successful tag behind the head. -/
private theorem layerExitVerdict_spec_of_run {m a b : ℕ} {S Advance Verdict : Type}
    (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
    (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict)
    (cfg : AuxPDA.Cfg m Bool Bool S input)
    (final : AuxPDA.Cfg (m + (b + 1 + 1)) Bool Bool Verdict input)
    (marks visited clock bound : ℕ) (hBound : clock + 1 ≤ bound) (hHalt : final.Halted)
    (hTime : verdict.HaltsWithin clock (Sequential.start verdict (padLayerAdvance b cfg)))
    (hDet : ∀ c : AuxPDA.Cfg _ Bool Bool Verdict input, (verdict.actions c).length ≤ 1)
    (before : List ℕ) (hRun : verdict.runBranch
      (Sequential.start verdict (padLayerAdvance b cfg)) before = some final)
    (result : AuxPDA.Cfg (layerExitTapeCount m a b) Bool Bool Unit input → Prop)
    (hResult : ∀ out, out.tapes.output = final.tapes.output →
      out.tapes.workTapeSymbols (layerExitFlag m a b) = none →
      out.tapes.workTapes (layerExitFlag m a b) 0 = some true → result out) :
    let machine := nativeLayerExitPhase advance verdict .verdict
    let padded := padLayerExit a b cfg [true] marks visited
    let flag := layerExitFlag m a b
    LayerExitContinuationSpec machine (Sequential.start machine padded) flag bound true result := by
  intro machine padded flag
  obtain ⟨hClock, hUnique, hEnd⟩ := nativeLayerVerdictPhase_of_run advance verdict cfg final
    marks visited clock hHalt hTime hDet before hRun
  refine ⟨hClock.mono hBound, fun _ => hUnique, ?_⟩
  intro trace out hr hh
  obtain ⟨hOutput, hHead, hFlag⟩ := hEnd trace out hr hh
  refine ⟨?_, fun _ => hResult (layerExitDataOnly out) hOutput hHead hFlag,
    fun h => Bool.noConfusion h⟩
  exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr hFlag))

private theorem CompiledLayerControllerWorkspace.withState
    {core capacity k q : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {regs : LayerControllerRegisters}
    (h : CompiledLayerControllerWorkspace k q layout marker width cfg regs) (state : Option T) :
    CompiledLayerControllerWorkspace k q layout marker width
      ⟨cfg.tapes.withState state, cfg.stack⟩ regs :=
  ⟨h.sweep.congr rfl rfl, h.outer⟩

private theorem CompiledLayerControllerCompletion.withState
    {core capacity k q : ℕ} {S T : Type}
    {layout : ReplayVisitLayout core} {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) Bool Bool S input}
    {context : LayerSweepRequest}
    (h : CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
      layout marker width cfg context)
    (state : Option T) :
    CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
      layout marker width ⟨cfg.tapes.withState state, cfg.stack⟩ context :=
  ⟨h.tally_origin, h.cleared.withState state⟩

/-- The three selected outcomes are a reusable successor, a tagged tie, or the final
Boolean verdict. The rejected scan traces are handled separately by the controller. -/
private def CompiledLayerRoundOutcome {core capacity k q : ℕ}
    (a b : ℕ) (layout : ReplayVisitLayout core) (marker : List Bool) (width : ℕ)
    (context : LayerSweepRequest) (expected : Option LayerScanTally) (marks visited : ℕ)
    (acceptOn : Bool)
    (out : AuxPDA.Cfg (layerExitTapeCount (controllerTapeCount
      (core + 2 + 4 + capacity + 1 + 1) k q) a b) Bool Bool Unit input) : Prop :=
  let n := core + 2 + 4 + capacity + 1 + 1
  let m := controllerTapeCount n k q
  let flag := layerExitFlag m a b
  match expected with
  | none => ∃ raw : AuxPDA.Cfg m Bool Bool Unit input,
      out = padLayerExit a b raw [false] marks visited ∧
        CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
          layout marker width raw context ∧
        raw.tapes.workTapes (controllerRouteBlock n k q 4) =
          tapeOfList (encLayerControllerTally (some none))
  | some tally => if visited < marks then
      ∃ raw : AuxPDA.Cfg m Bool Bool Unit input,
        out = padLayerExit a b raw [true] marks (visited + 1) ∧
          CompiledLayerControllerWorkspace k q layout marker width raw
            ⟨context.advanceLayer tally, some initialLayerControllerState⟩
    else
      out.tapes.output = [(!decide (tally.count = 0)) == acceptOn] ∧
        out.tapes.workTapeSymbols flag = none ∧ out.tapes.workTapes flag 0 = some true


/-- Connect the observed scan to the executable restart and verdict continuations. -/
private theorem compiledLayerRound_of_runs {core capacity k q a b : ℕ}
    {S Scan Advance Verdict : Type} (layout : ReplayVisitLayout core)
    (marker : List Bool) (width : ℕ) (context : LayerSweepRequest)
    (expected : Option LayerScanTally) (marks visited : ℕ) (acceptOn : Bool)
    (scanRadius tailRadius : ℕ) (hVisited : visited ≤ scanRadius) (hOne : 1 ≤ scanRadius) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let m := controllerTapeCount n k q
    let tally := controllerRouteBlock n k q 4
    ∀ (scan : CountingAuxPDA m Bool Bool Scan)
      (advance : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool Advance)
      (verdict : CountingAuxPDA (m + (b + 1 + 1)) Bool Bool Verdict)
      (cfg : AuxPDA.Cfg m Bool Bool S input) (scanClock advanceClock verdictClock : ℕ),
      scan.HaltsWithin scanClock (Sequential.start scan cfg) →
      (∃! trace, ∃ raw, scan.runBranch (Sequential.start scan cfg) trace = some raw ∧
        raw.Halted ∧ raw.tapes.workTapes tally 0 = some true) →
      (∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw → raw.Halted →
        raw.tapes.workTapeSymbols tally = raw.tapes.workTapes tally 0) →
      (∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw → raw.Halted →
        raw.tapes.workTapes tally 0 = some true →
        raw.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some expected)) ∧
        CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
          layout marker width raw context) →
      (∀ c : AuxPDA.Cfg _ Bool Bool Advance input, (advance.actions c).length ≤ 1) →
      (∀ c : AuxPDA.Cfg _ Bool Bool Verdict input, (verdict.actions c).length ≤ 1) →
      (∀ trace raw, scan.runBranch (Sequential.start scan cfg) trace = some raw →
        ∀ i, |raw.tapes.workTapePos i| ≤ (scanRadius : ℤ)) →
      (∀ (value : LayerScanTally), expected = some value → visited < marks →
        ∀ raw : AuxPDA.Cfg m Bool Bool Scan input,
        (∀ i, |raw.tapes.workTapePos i| ≤ (scanRadius : ℤ)) →
        raw.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some (some value))) →
        CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
          layout marker width raw context →
        let start := Sequential.start advance (padLayerAdvance a raw)
        advance.HaltsWithin advanceClock start ∧
          (∃ (before : List ℕ) (next : AuxPDA.Cfg m Bool Bool Advance input), next.Halted ∧
            advance.runBranch start before = some (padLayerAdvance a next) ∧
            CompiledLayerControllerWorkspace k q layout marker width next
              ⟨context.advanceLayer value, some initialLayerControllerState⟩) ∧
          ∀ trace out, advance.runBranch start trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (scanRadius + tailRadius : ℕ)) →
      (∀ (value : LayerScanTally), expected = some value → ¬ visited < marks →
        ∀ raw : AuxPDA.Cfg m Bool Bool Scan input,
        (∀ i, |raw.tapes.workTapePos i| ≤ (scanRadius : ℤ)) →
        raw.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some (some value))) →
        CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
          layout marker width raw context →
        let start := Sequential.start verdict (padLayerAdvance b raw)
        verdict.HaltsWithin verdictClock start ∧
          (∃ before final, verdict.runBranch start before = some final ∧ final.Halted ∧
            final.tapes.output = [(!decide (value.count = 0)) == acceptOn]) ∧
          ∀ trace out, verdict.runBranch start trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (scanRadius + tailRadius : ℕ)) →
      let flag := layerExitFlag m a b
      let machine := nativeLayerRound scan advance verdict tally
      let start := Sequential.start machine (padLayerExit a b cfg [true] marks visited)
      let tailClock := max (advanceClock + 1) (verdictClock + 1)
      machine.HaltsWithin (9 + (scanClock + (2 + (tailClock + 1)))) start ∧
        (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
          layerExitSelected flag out = true) ∧
        (∀ trace out, machine.runBranch start trace = some out → out.Halted →
          (layerExitSelected flag out = true →
            CompiledLayerRoundOutcome (capacity := capacity) (k := k) (q := q)
              a b layout marker width context expected marks visited acceptOn
              (layerExitDataOnly out)) ∧
          (layerExitSelected flag out = false → out.tapes.output ≠ [true])) ∧
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (scanRadius + tailRadius + 9 : ℕ) := by
  classical
  intro n m tally scan advance verdict cfg scanClock advanceClock verdictClock
    hClock hUnique hObserve hTagged hAdvDet hVerdictDet hScanHead hAdvance hVerdict
    flag machine start tailClock
  let tags (raw : AuxPDA.Cfg m Bool Bool Scan input) :=
    if raw.tapes.workTapes tally 0 = some true then some expected else none
  let outcome := CompiledLayerRoundOutcome (capacity := capacity) (k := k) (q := q)
    a b layout marker width context expected marks visited acceptOn (input := input)
  have hTagIff (raw : AuxPDA.Cfg m Bool Bool Scan input) :
      (tags raw).isSome = true ↔ raw.tapes.workTapes tally 0 = some true := by
    by_cases h : raw.tapes.workTapes tally 0 = some true <;> simp [tags, h]
  have hPicked : ∃! trace, ∃ raw, scan.runBranch (Sequential.start scan cfg) trace = some raw ∧
      raw.Halted ∧ (tags raw).isSome = true := by
    simpa only [hTagIff] using hUnique
  have hBudget : 1 ≤ tailClock :=
    (Nat.succ_le_succ (Nat.zero_le advanceClock)).trans (le_max_left _ _)
  refine nativeLayerRound_of_continuations scan advance verdict tally cfg marks visited
    scanClock tailClock scanRadius tailRadius tags outcome hClock hPicked ?_
    hVisited hOne hScanHead ?_
  · intro trace raw hr hh
    by_cases h : raw.tapes.workTapes tally 0 = some true
    · obtain ⟨hw, complete⟩ := hTagged trace raw hr hh h
      have ht : tags raw = some expected := ite_eq_left h
      rw [ht]
      exact ⟨hw, complete.tally_origin⟩
    · have ht : tags raw = none := ite_eq_right h
      rw [ht]
      change raw.tapes.workTapeSymbols tally ≠ some true
      rwa [hObserve trace raw hr hh]
  · intro trace raw hr hh
    let data : AuxPDA.Cfg m Bool Bool Bool input := ⟨raw.tapes.withState none, raw.stack⟩
    have hPadded (word : List Bool) (i : Fin (layerExitTapeCount m a b)) :
        |(padLayerExit a b data word marks visited).tapes.workTapePos i| ≤ (scanRadius : ℤ) :=
      paddedLayerExit_headRadius a b data word marks visited scanRadius
        (hScanHead trace raw hr) hVisited hOne i
    have hTailHeads {paddedTapes : ℕ} {S : Type}
        (phase : CountingAuxPDA paddedTapes Bool Bool S)
        (pad : Fin paddedTapes ↪ Fin (layerExitTapeCount m a b))
        (moves : Fin (layerExitTapeCount m a b) → SignType)
        (entry : AuxPDA.Cfg paddedTapes Bool Bool S input)
        (hView : (Sequential.start (phase.extendTapes pad)
          (padLayerExit a b data [true] marks visited)).viewTapes pad = entry)
        (hHeads : ∀ trace out, phase.runBranch entry trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (scanRadius + tailRadius : ℕ)) :=
      fun indices out hr' i =>
        (layerExitPhase_headRadius phase pad moves (padLayerExit a b data [true] marks visited)
          (scanRadius + tailRadius)
          (fun j => (hPadded [true] j).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _)))
          (fun tr mid ht => hHeads tr mid (hView ▸ ht)) indices out hr' i).trans
          (Int.ofNat_le.mpr (Nat.add_le_add_left (by decide : 1 ≤ 9) _))
    have hShort (word : List Bool) (bit : Option Bool) indices out
        (hr' : (layerExitBoundary (fun _ => 0) bit).runBranch
          (Sequential.start (layerExitBoundary (fun _ => 0) bit)
            (padLayerExit a b data word marks visited)) indices = some out)
        (i : Fin (layerExitTapeCount m a b)) :
        |out.tapes.workTapePos i| ≤ (scanRadius + tailRadius + 9 : ℕ) :=
      (abs_workTapePos_le_of_length_le hr' (hPadded word)
        ((layerExitBoundary_haltsWithin_one _ _ _).length_le hr') i).trans
        (Int.ofNat_le.mpr (by omega))
    by_cases h : raw.tapes.workTapes tally 0 = some true
    · obtain ⟨hw, complete⟩ := hTagged trace raw hr hh h
      have ht : tags raw = some expected := ite_eq_left h
      rw [ht]
      cases he : expected with
      | none =>
        have hWord : raw.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some none)) :=
          by simpa only [he] using hw
        let padded := padLayerExit a b data [false] marks visited
        have hp := padLayerExit_flag a b data [false] marks visited
        refine ⟨layerExitTie_spec padded flag hp.1 hp.2 tailClock hBudget outcome ?_,
          hShort [false] none⟩
        change outcome (layerExitDataOnly padded)
        unfold outcome CompiledLayerRoundOutcome
        rw [he]
        exact ⟨layerExitDataOnly raw, rfl, complete.withState none, hWord⟩
      | some value =>
        have hWord : raw.tapes.workTapes tally =
            tapeOfList (encLayerControllerTally (some (some value))) := by
          simpa only [he] using hw
        by_cases hMore : visited < marks
        · have hRoute : layerExitRoute (some (some value)) visited marks = .next := by
            simp [layerExitRoute, hMore]
          rw [hRoute]
          simp only [Option.isSome_some, Option.map_some, Option.toList_some]
          obtain ⟨hAdvClock, ⟨before, next, hDone, hRun, hReady⟩, hHeads⟩ :=
            hAdvance value he hMore raw (hScanHead trace raw hr) hWord complete
          refine ⟨layerExitAdvance_spec_of_run advance verdict raw next marks visited advanceClock
            tailClock (le_max_left _ _) hDone hAdvClock hAdvDet before hRun outcome ?_, ?_⟩
          · unfold outcome CompiledLayerRoundOutcome
            simp only [he, ite_eq_left hMore]
            exact ⟨layerExitDataOnly next, rfl, hReady.withState none⟩
          · exact hTailHeads advance (layerExitAdvancePad m a b)
              (fun j => if j = layerExitMarker m a b then 1 else 0)
              (Sequential.start advance (padLayerAdvance a raw))
              (AuxPDA.Cfg.ext (congrArg (fun c => c.withState (some advance.q₀))
                (viewCfg_padLayerExit_advance a b data [true] marks visited)) rfl) hHeads
        · have hRoute : layerExitRoute (some (some value)) visited marks = .verdict := by
            simp [layerExitRoute, hMore]
          rw [hRoute]
          simp only [Option.isSome_some, Option.map_some, Option.toList_some]
          obtain ⟨hProofClock, ⟨before, final, hRun, hDone, hOutput⟩, hHeads⟩ :=
            hVerdict value he hMore raw (hScanHead trace raw hr) hWord complete
          refine ⟨layerExitVerdict_spec_of_run advance verdict raw final marks visited verdictClock
            tailClock (le_max_right _ _) hDone hProofClock hVerdictDet before hRun outcome ?_, ?_⟩
          · intro out hOutputEq hHead hTag
            unfold outcome CompiledLayerRoundOutcome
            simp only [he, ite_eq_right hMore]
            exact ⟨hOutputEq.trans hOutput, hHead, hTag⟩
          · exact hTailHeads verdict (layerExitVerdictPad m a b)
              (fun j => if j = flag then 1 else 0)
              (Sequential.start verdict (padLayerAdvance b raw))
              (AuxPDA.Cfg.ext (congrArg (fun c => c.withState (some verdict.q₀))
                (viewCfg_padLayerExit_verdict a b data [true] marks visited)) rfl) hHeads
    · have ht : tags raw = none := ite_eq_right h
      rw [ht]
      let padded := padLayerExit a b data [] marks visited
      have hp := padLayerExit_flag a b data [] marks visited
      exact ⟨layerExitReject_spec padded flag hp.1 tailClock hBudget outcome,
        hShort [] (some false)⟩

/-- The context-update packet has logarithmic width under the same bounds as the scan. -/
private theorem exists_compiledLayerAdvanceWordFactor (count cap layers : ℕ → ℕ)
    (hc : Cslib.PolynomiallyBounded count) (hw : Cslib.PolynomiallyBounded cap)
    (hl : Cslib.PolynomiallyBounded layers) :
    ∃ factor, ∀ n (r : LayerSweepRequest) (tally : Option LayerScanTally),
      r.limit ≤ count n → r.level ≤ layers n → r.target ≤ count n →
      r.seed.length ≤ Cslib.Code.JustesenFamily.codeLength (count n) 0 →
      r.expectedCount ≤ count n → r.expectedTotal ≤ count n * (3 * cap n) →
      NextLayerTallyBounded (count n) (cap n) tally →
      (encLayerCompletionQuery (some tally, r)).length ≤ factor * (n.log2 + 1) := by
  obtain ⟨F, hF⟩ := exists_compiledControllerWordFactor count cap layers hc hw hl
  refine ⟨2 * F + 1, ?_⟩
  intro n r tally hLimit hLevel hTarget hSeed hCount hTotal hTally
  let state : NextLayerState (Fin (count n)) := ⟨count n, tally, .inspect⟩
  have hState : state.NativeBounded (count n) (cap n) := ⟨le_rfl, hTally, trivial⟩
  have hLen := hF n r state hLimit hLevel hTarget hSeed hCount hTotal hState
  let cursor : ℕ := count n
  let tag := encLayerControllerTally (some tally)
  let request := encLayerSweepRequest r
  change (encProd encLayerSweepRequest (encSilentOption encNextLayerState)
    ⟨r, some (state.mapIndex Fin.val)⟩).length ≤ _ at hLen
  change (encProd encLayerControllerTally encLayerSweepRequest (some tally, r)).length ≤ _
  rw [length_encProd] at hLen ⊢
  have hCarries : tag.length ≤
      (encSilentOption encNextLayerState (some (state.mapIndex Fin.val))).length := by
    change _ ≤ (encSilentOption encNextLayerState (some ⟨cursor, tally, .inspect⟩)).length
    rw [encSilentOption_some, List.length_cons]
    change (encSilentOption (encSilentOption encNativeLayerTally) (some tally)).length ≤
      (encProd encNat (encProd (encSilentOption encNativeLayerTally) encNextLayerPhase)
        (cursor, tally, .inspect)).length + 1
    simp only [encSilentOption_some, List.length_cons, length_encProd]
    omega
  have hOne : 1 ≤ n.log2 + 1 := Nat.succ_pos _
  change 2 * tag.length + 1 + request.length ≤ _
  change 2 * request.length + 1 +
    (encSilentOption encNextLayerState (some (state.mapIndex Fin.val))).length ≤ _ at hLen
  rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega


private theorem add_layerPhaseRadius {start a b c d bound : ℕ}
    (h : a + b + c + d ≤ bound) : start + a + b + c + d ≤ start + bound := by
  omega

private theorem runsBetween_rewindLayerMarker {m : ℕ} (tape : Fin m)
    (cfg : Cfg m Bool Unit input) (marks visited : ℕ) (hb : visited ≤ marks)
    (hWord : cfg.workTapes tape = tapeOfList (List.replicate marks true))
    (hPos : cfg.workTapePos tape = (visited : ℤ)) :
    RunsBetween ((rewindWork Bool).extendTapes (tapeEmb tape)) cfg
      { cfg with workTapePos := Function.update cfg.workTapePos tape 0 }
      (visited + 2) (visited + 3 + (m - 1)) := by
  let small : Cfg 1 Bool Unit input := ⟨cfg.state, cfg.inputPos,
    fun _ => cfg.workTapes tape, fun _ => (visited : ℤ), cfg.output⟩
  have hView : viewCfg (tapeEmb tape) cfg = small :=
    Cfg.ext rfl rfl (funext fun _ => rfl) (funext fun _ => hPos) rfl
  let dst : Cfg 1 Bool Unit input := { small with state := none, workTapePos := fun _ => 0 }
  have hExact : RunsBetween (rewindWork Bool) (viewCfg (tapeEmb tape) cfg) dst
      (visited + 2) (visited + 3) := by
    rw [hView]
    have h : RunsBetween (rewindWork Bool) small dst (visited + 2) (1 * (visited + 2 + 1)) := by
      apply RunsBetween.of_runFrom
      exact runFrom_rewindWork_none cfg.inputPos (cfg.workTapes tape) cfg.output hWord
        (by simpa using hb)
    simpa only [Nat.one_mul] using h
  have h := hExact.extendTapes (tapeEmb tape) (c := cfg)
  refine ⟨?_, h.2⟩
  rw [h.1, embed_tapeEmb]
  refine Cfg.ext rfl rfl ?_ rfl rfl
  exact Function.update_eq_self _ _

private def activateLayerFlag {m : ℕ} (flag : Fin m) : MultiTapeTM m Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ =>
    ⟨0, (fun i => (if i = flag then some (some true) else none, 0)), none, none⟩

private theorem runsBetween_activateLayerFlag {m : ℕ} (flag : Fin m)
    (cfg : Cfg m Bool Unit input)
    (hWord : cfg.workTapes flag = tapeOfList [false]) (hPos : cfg.workTapePos flag = 0) :
    RunsBetween (activateLayerFlag flag) cfg
      { cfg with workTapes := Function.update cfg.workTapes flag (tapeOfList [true]) }
      1 (m * 2) := by
  apply RunsBetween.of_runFrom
  rw [runFrom_one, step_of_state rfl]
  simp only [activateLayerFlag, tr_ofTr]
  refine Cfg.ext rfl ?_ (funext fun i => ?_) ?_ ?_
  · simp [Action.apply_inputPos, Cfg.withState]
  · by_cases hi : i = flag
    · subst i
      simp only [Action.apply_workTapes, ite_true]
      change Function.update (cfg.workTapes flag) (cfg.workTapePos flag) (some true) =
        Function.update cfg.workTapes flag (tapeOfList [true]) flag
      rw [hWord, hPos, Function.update_self]
      have h (b : Bool) : tapeOfList [b] =
          Function.update (tapeOfList ([] : List Bool)) 0 (some b) := by
        simpa only [List.nil_append, List.length_nil, Nat.cast_zero] using
          (tapeOfList_append_single ([] : List Bool) b)
      rw [h false, h true, Function.update_idem]
    · simp [Action.apply_workTapes, hi, Cfg.withState]
  · funext i
    simp [Action.apply_workTapePos, Cfg.withState]
  · simp [Action.apply_output, Cfg.withState]

private theorem padLayerExit_updateMarker {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (flag : List Bool) (marks old next : ℕ) :
    let padded := padLayerExit a b cfg flag marks old
    { padded with
      tapes := { padded.tapes with
        workTapePos := Function.update padded.tapes.workTapePos (layerExitMarker m a b)
          (next : ℤ) } } =
      padLayerExit a b cfg flag marks next := by
  intro padded
  let marker := layerExitMarker m a b
  let adv := layerExitAdvancePad m a b
  let head := layerExitVerdictPad m a b (layerAdvanceQuery m b (Fin.last (b + 1)))
  let base := padLayerAdvance a cfg
  let last := padLayerExit a b cfg flag marks next
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl rfl (funext fun i => ?_) rfl) rfl
  change Function.update padded.tapes.workTapePos marker (next : ℤ) i = last.tapes.workTapePos i
  by_cases hi : i = marker
  · rw [hi, Function.update_self]
    exact (padLayerExit_marker a b cfg flag marks next).2.symm
  · rw [Function.update_of_ne hi]
    by_cases hj : i ∈ Set.range adv
    · obtain ⟨j, rfl⟩ := hj
      exact (embed_workTapePos_embed adv base.tapes _ _ j).trans
        (embed_workTapePos_embed adv base.tapes _ _ j).symm
    · have hOld : padded.tapes.workTapePos i =
          if i = marker then (old : ℤ) else if i = head then 1 else 0 :=
        embed_workTapePos_of_notMem_range adv base.tapes _ _ hj
      have hNew : last.tapes.workTapePos i =
          if i = marker then (next : ℤ) else if i = head then 1 else 0 :=
        embed_workTapePos_of_notMem_range adv base.tapes _ _ hj
      rw [hOld, hNew, ite_eq_right hi, ite_eq_right hi]

private noncomputable def seedRetryFinish (m a b : ℕ) :=
  ((rewindWork Bool).extendTapes (tapeEmb (layerExitMarker m a b))).seq
    (activateLayerFlag (layerExitFlag m a b))

/-- Rewind the unary layer marker and restore the live flag after installing a seed request. -/
private theorem runsBetween_seedRetryFinish {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (marks visited : ℕ) (hb : visited ≤ marks) :
    RunsBetween (seedRetryFinish m a b)
      ((padLayerExit a b cfg [false] marks visited).tapes.withState (none : Option Unit))
      ((padLayerExit a b cfg [true] marks 0).tapes.withState (none : Option Unit))
      (visited + 3) (visited + 3 + (layerExitTapeCount m a b - 1) +
        layerExitTapeCount m a b * 2) := by
  let before := padLayerExit a b cfg [false] marks visited
  let rewound := padLayerExit a b cfg [false] marks 0
  let flag := layerExitFlag m a b
  let mark := layerExitMarker m a b
  let c := before.tapes.withState (none : Option Unit)
  obtain ⟨hm, hp⟩ := padLayerExit_marker a b cfg [false] marks visited
  have hRead := runsBetween_rewindLayerMarker mark c marks visited hb hm hp
  have hTape := congrArg (fun c => c.tapes.withState (none : Option Unit))
    (padLayerExit_updateMarker a b cfg [false] marks visited 0)
  change { c with workTapePos := Function.update c.workTapePos mark 0 } =
    rewound.tapes.withState (none : Option Unit) at hTape
  rw [hTape] at hRead
  obtain ⟨word, pos⟩ := padLayerExit_flag a b cfg [false] marks 0
  have hWrite := runsBetween_activateLayerFlag flag
    (rewound.tapes.withState (none : Option Unit)) word pos
  have hWord := congrArg (fun c => c.tapes.withState (none : Option Unit))
    (padLayerExit_replaceFlag a b cfg [false] [true] marks 0)
  let c₀ := rewound.tapes.withState (none : Option Unit)
  change { c₀ with workTapes := Function.update c₀.workTapes flag (tapeOfList [true]) } =
    (padLayerExit a b cfg [true] marks 0).tapes.withState (none : Option Unit) at hWord
  rw [hWord] at hWrite
  exact hRead.seq hWrite

private noncomputable def nativeSeedRetry {m a b : ℕ} {S : Type}
    (restart : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool S) :=
  (restart.extendTapes (layerExitAdvancePad m a b)).seq
    (ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic (seedRetryFinish m a b)))

private theorem nativeSeedRetry_finite {m a b : ℕ} {S : Type} [Finite S]
    (restart : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool S) :
    Finite (layerMachineState (nativeSeedRetry (b := b) restart)) := by
  change Finite (S ⊕ (RewindWorkState ⊕ Unit))
  infer_instance

/-- Restart on a tagged tie, in the same query bank used by the layer controller. -/
private theorem nativeSeedRetry_of_run {m a b : ℕ} {S T : Type}
    (restart : CountingAuxPDA (m + (a + 1 + 1)) Bool Bool T)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (next : AuxPDA.Cfg m Bool Bool T input)
    (marks visited clock radius : ℕ) (hb : visited ≤ marks) (hDone : next.Halted)
    (hTime : restart.HaltsWithin clock (Sequential.start restart (padLayerAdvance a cfg)))
    (hDet : ∀ c : AuxPDA.Cfg _ Bool Bool T input, (restart.actions c).length ≤ 1)
    (before : List ℕ)
    (hRun : restart.runBranch (Sequential.start restart (padLayerAdvance a cfg)) before =
      some (padLayerAdvance a next))
    (hStartHeads : ∀ i, |(padLayerExit a b cfg [false] marks visited).tapes.workTapePos i| ≤
      (radius : ℤ))
    (hHead : ∀ trace out, restart.runBranch (Sequential.start restart (padLayerAdvance a cfg))
      trace = some out → ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let machine := nativeSeedRetry (b := b) restart
    let start := Sequential.start machine (padLayerExit a b cfg [false] marks visited)
    let target := padLayerExit a b next [true] marks 0
    machine.HaltsWithin (clock + (visited + 3)) start ∧
    (∃ trace, machine.runBranch start trace = some ⟨target.tapes.withState none, target.stack⟩) ∧
    ∀ trace out, machine.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius + (visited + 3) : ℕ) := by
  intro machine start target
  let pad := layerExitAdvancePad m a b
  let padded := padLayerExit a b cfg [false] marks visited
  let lifted := restart.extendTapes pad
  let liftedStart := Sequential.start lifted padded
  let middle := padLayerExit a b next [false] marks visited
  let rearm := seedRetryFinish m a b
  let finish := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic rearm)
  have hEntry : start = Sequential.left finish liftedStart :=
    Sequential.start_seq lifted finish _
  obtain ⟨hView, hLifted, hLiftTime, hLiftDet⟩ :=
    padLayerExit_advance_spec (b := b) restart cfg next [false] marks visited clock hTime hDet hRun
  have hLiftHead tr out (hr : lifted.runBranch liftedStart tr = some out) :=
    abs_workTapePos_le_extendTapes restart pad liftedStart radius hStartHeads
      (fun tr out hb => hHead tr out (hView ▸ hb)) hr
  have hEnd := runsBetween_seedRetryFinish a b next marks visited hb
  obtain ⟨hFinishTime, ⟨after, hAfter, _⟩⟩ := deterministicAux_runBetween rearm middle
    (target.tapes.withState none) hEnd
  have hMiddle : middle.Halted := hDone
  refine ⟨?_, ?_, ?_⟩
  · rw [hEntry]
    exact Sequential.haltsWithin_left_of_deterministic_first lifted finish hLiftDet hLiftTime
      hLifted hMiddle hFinishTime
  · exact ⟨before ++ after, hEntry.symm ▸
      Sequential.runBranch_append lifted finish hLifted hMiddle hAfter⟩
  · intro trace out hr
    rw [hEntry] at hr
    exact Sequential.abs_workTapePos_le_of_short_second lifted finish hLiftDet hLifted hMiddle
      hLiftHead hFinishTime hr

private structure SeedPacketFits (count cap layers : ℕ) (context : LayerSweepRequest) : Prop where
  limit_le : context.limit ≤ count
  level_le : context.level ≤ layers
  target_le : context.target ≤ count
  seed_le : context.seed.length ≤ Cslib.Code.JustesenFamily.codeLength count 0
  count_le : context.expectedCount ≤ count
  total_le : context.expectedTotal ≤ count * (3 * cap)

private abbrev CompiledSeedRetryRun {A : Type} (encA : A ↪ List Bool)
    {core capacity k q : ℕ} (layout : ReplayVisitLayout core) (aBank vBank : ℕ)
    (marker : A → List Bool) (width : A → ℕ) (count cap marks : ℕ → ℕ) {State : Type}
    (machine : CountingAuxPDA (layerExitTapeCount
      (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) aBank vBank) Bool Bool State)
    (clock : ℕ → ℕ) (radiusFactor : ℕ) : Prop :=
  ∀ (a : A) (visited : ℕ) (context : LayerSweepRequest),
    let n := (encA a).length
    let m := controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q
    visited ≤ marks n → SeedPacketFits (count n) (cap n) (marks n + 1) context →
    ∀ {S : Type} (base : AuxPDA.Cfg m Bool Bool S (encA a)),
    CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
      layout (marker a) (width a) base context →
    base.tapes.workTapes (controllerRouteBlock (core + 2 + 4 + capacity + 1 + 1) k q 4) =
      tapeOfList (encLayerControllerTally (some none)) →
    let start := Sequential.start machine (padLayerExit aBank vBank base [false] (marks n) visited)
    machine.HaltsWithin (clock n) start ∧
    (∃ (trace : List ℕ) (next : AuxPDA.Cfg m Bool Bool Unit (encA a)),
      CompiledLayerControllerWorkspace k q layout (marker a) (width a) next
        ⟨nextSeedRequest context, some initialLayerControllerState⟩ ∧
      let target := padLayerExit aBank vBank next [true] (marks n) 0
      machine.runBranch start trace = some ⟨target.tapes.withState none, target.stack⟩) ∧
    ∀ trace out, machine.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radiusFactor * (n.log2 + 1) : ℕ)

private structure CompiledSeedRetry {A : Type} (encA : A ↪ List Bool)
    {core capacity k q : ℕ} (layout : ReplayVisitLayout core) (aBank vBank : ℕ)
    (marker : A → List Bool) (width : A → ℕ) (count cap marks : ℕ → ℕ) where
  State : Type
  machine : CountingAuxPDA (layerExitTapeCount
    (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) aBank vBank) Bool Bool State
  finite : Finite State
  clock : ℕ → ℕ
  clock_poly : Cslib.PolynomiallyBounded clock
  radiusFactor : ℕ
  deterministic : ∀ {word : List Bool} (cfg : AuxPDA.Cfg _ Bool Bool State word),
    (machine.actions cfg).length ≤ 1
  run : CompiledSeedRetryRun encA (capacity := capacity) (k := k) (q := q)
    layout aBank vBank marker width count cap marks machine clock radiusFactor

/-- Viewing a subset of the work tapes preserves a uniform head bound. -/
private theorem abs_workTapePos_le_of_viewCfg_eq {k m : ℕ} {S : Type}
    {e : Fin k ↪ Fin m} {outer : Cfg m Bool S input} {inner : Cfg k Bool S input} {radius : ℕ}
    (hView : viewCfg e outer = inner)
    (hHeads : ∀ i, |outer.workTapePos i| ≤ (radius : ℤ)) :
    ∀ i, |inner.workTapePos i| ≤ (radius : ℤ) := by
  subst inner
  exact fun i => hHeads (e i)

/-- The sum of the tape origins bounds each initial head, with one cell to spare. -/
private theorem abs_layerOrigin_le {core : ℕ} (layout : ReplayVisitLayout core) (i : Fin core) :
    |layout.origin i| ≤ ((1 + ∑ j, (layout.origin j).natAbs : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs, Int.ofNat_le]
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (layout.origin j).natAbs)
    (Finset.mem_univ i)).trans (Nat.le_add_left _ _)

private theorem controllerOrigin_le_scaled (origin extra scale : ℕ) (hScale : 1 ≤ scale) :
    origin ≤ (origin + extra) * scale :=
  (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ hScale)

private theorem CompiledLayerControllerWorkspace.scaledHeadRadius
    {core capacity k q : ℕ} {S : Type} {layout : ReplayVisitLayout core}
    {marker : List Bool} {width : ℕ}
    {cfg : AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)
      Bool Bool S input} {regs : LayerControllerRegisters}
    (ready : CompiledLayerControllerWorkspace k q layout marker width cfg regs)
    (extra scale : ℕ) (hScale : 1 ≤ scale) (i : Fin _) :
    |cfg.tapes.workTapePos i| ≤ (((1 + ∑ j, (layout.origin j).natAbs) + extra) * scale : ℕ) :=
  (ready.headRadius _ (Nat.le_add_right _ _) (abs_layerOrigin_le layout) i).trans
    (Int.ofNat_le.mpr (controllerOrigin_le_scaled _ _ _ hScale))

private def layerRestartCost (factor : ℕ) : ℕ :=
  let word := encSilentOption encNextLayerState (some initialLayerControllerState)
  3 * factor + (6 + (word.length + 1 + word.length + 2))

private def layerQueryClock (B D width n : ℕ) : ℕ :=
  B * (n + 1) ^ D + layerQueryPadding (width * (n.log2 + 1))

private theorem layerQueryClock_polynomiallyBounded (B D width : ℕ) :
    Cslib.PolynomiallyBounded (layerQueryClock B D width) :=
  let const := Cslib.PolynomiallyBounded.const
  ((const B).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow D)).add
    (layerQueryPadding_polynomiallyBounded width)

private def layerRestartClock (B D width restartCost n : ℕ) : ℕ :=
  layerQueryClock B D width n + restartCost * (n.log2 + 1)

private theorem layerRestartClock_polynomiallyBounded (B D width restartCost : ℕ) :
    Cslib.PolynomiallyBounded (layerRestartClock B D width restartCost) :=
  (layerQueryClock_polynomiallyBounded B D width).add
    (Cslib.polynomiallyBounded_mul_log2_add_one restartCost)

private def layerPhaseRadiusFactor (querySpace tapeCount width finishCost : ℕ) : ℕ :=
  querySpace + tapeCount + (96 * width + 96) + finishCost

private theorem layerPhaseRadius_le_scale (querySpace tapeCount width cost costFactor scale : ℕ)
    (hScale : 1 ≤ scale) (hCost : cost ≤ costFactor * scale) :
    querySpace * scale + tapeCount + layerQueryPadding (width * scale) + cost ≤
      layerPhaseRadiusFactor querySpace tapeCount width costFactor * scale := by
  rw [layerPhaseRadiusFactor, Nat.add_mul, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ hScale) _) (layerQueryPadding_le_scale _ _ hScale)) hCost

private theorem compiledSeedRetry_run {A : Type} (encA : A ↪ List Bool)
    {core capacity k q : ℕ} (layout : ReplayVisitLayout core)
    (marker : A → List Bool) (width : A → ℕ) (aBank vBank : ℕ)
    (count cap marks : ℕ → ℕ) (factor B D W F markFactor : ℕ)
    (hMark : ∀ a, marks (encA a).length ≤ markFactor * ((encA a).length.log2 + 1))
    (hFit : ∀ n (r : LayerSweepRequest), SeedPacketFits (count n) (cap n) (marks n + 1) r →
      (encLayerCompletionQuery (some none, r)).length ≤ factor * (n.log2 + 1))
    {Q : Type} (tm : MultiTapeTM (aBank + 1) Bool Q)
    (hRestart : NativeLayerRestartSpec encA factor tm B D W F layerRestartRequest) :
    let m := controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q
    let restart := nativeLayerRequestThenRestart (n := core + 2 + 4 + capacity + 1 + 1)
      (k := k) (q := q) tm
    let restartCost := layerRestartCost factor
    let kernelClock := layerRestartClock B D (max factor F) restartCost
    let clock (n : ℕ) := kernelClock n + (markFactor * (n.log2 + 1) + 3)
    let origin := 1 + ∑ i, (layout.origin i).natAbs
    let kernelSpace := layerPhaseRadiusFactor W m (max factor F) restartCost
    CompiledSeedRetryRun encA (capacity := capacity) (k := k) (q := q) layout aBank vBank
      marker width count cap marks (nativeSeedRetry (b := vBank) restart)
      clock (origin + markFactor + kernelSpace + markFactor + 3) := by
  intro m restart restartCost kernelClock clock origin kernelSpace
  let entryFactor := origin + markFactor
  let radiusFactor := entryFactor + kernelSpace + markFactor + 3
  intro a visited context n _ hVisited fits S cfg complete hTally start
  let L := n.log2 + 1
  let entry := entryFactor * L
  let span := entry + kernelSpace * L
  have hL : 1 ≤ L := Nat.succ_pos _
  have hPositive : 1 ≤ origin := Nat.le_add_right _ _
  have hScale : origin ≤ entry := controllerOrigin_le_scaled origin markFactor L hL
  have hCfg i : |cfg.tapes.workTapePos i| ≤ (entry : ℤ) :=
    complete.cleared.scaledHeadRadius markFactor L hL i
  have hPos : visited ≤ entry := hVisited.trans ((hMark a).trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  have hWide := paddedLayerExit_headRadius aBank vBank cfg [false] (marks n) visited
    entry hCfg hPos (hPositive.trans hScale)
  have hPadded : ∀ i, |(padLayerAdvance aBank cfg).tapes.workTapePos i| ≤ (entry : ℤ) :=
    abs_workTapePos_le_of_viewCfg_eq
      (viewCfg_padLayerExit_advance aBank vBank cfg [false] (marks n) visited) hWide
  have hInput := hFit n context fits
  obtain ⟨hTime, ⟨before, ⟨out, hr, hh⟩, _⟩, hHeads, hFinish⟩ :=
    hRestart a context none hInput layout (marker a) (width a) cfg complete hTally
  obtain ⟨he, hReady⟩ := hFinish before out hr hh
  let next := out.viewTapes (layerAdvancePad m aBank)
  have hRun : restart.runBranch (Sequential.start restart (padLayerAdvance aBank cfg)) before =
      some (padLayerAdvance aBank next) := hr.trans (congrArg some he.symm)
  have hKernelCost :
      W * L + m + layerQueryPadding (max factor F * L) + restartCost * L ≤ kernelSpace * L :=
    layerPhaseRadius_le_scale W m (max factor F) _ restartCost L hL le_rfl
  have hKernel trace out (hr : restart.runBranch
      (Sequential.start restart (padLayerAdvance aBank cfg)) trace = some out) i :
      |out.tapes.workTapePos i| ≤ (span : ℤ) :=
    (hHeads entry hPadded trace out hr i).trans (Int.ofNat_le.mpr
      (add_layerPhaseRadius hKernelCost))
  obtain ⟨hTime', ⟨trace, hExact⟩, hSpace⟩ :=
    nativeSeedRetry_of_run (b := vBank) restart cfg next (marks n) visited (kernelClock n)
      span hVisited hh hTime (nativeLayerRequestThenRestart_deterministic tm) before hRun
      (fun i => (hWide i).trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))) hKernel
  refine ⟨hTime'.mono ?_, ⟨trace, layerExitDataOnly next, hReady.withState none, hExact⟩, ?_⟩
  · exact Nat.add_le_add_left (Nat.add_le_add_right (hVisited.trans (hMark a)) _) _
  · intro trace out hr i
    apply (hSpace trace out hr i).trans
    apply Int.ofNat_le.mpr
    change span + (visited + 3) ≤ radiusFactor * L
    have hc : visited ≤ markFactor * L := hVisited.trans (hMark a)
    simp only [radiusFactor, span, entry, Nat.add_mul]
    omega

private noncomputable def CompiledSeedRetry.of_restart {A : Type} (encA : A ↪ List Bool)
    {core capacity k q : ℕ} (layout : ReplayVisitLayout core)
    (marker : A → List Bool) (width : A → ℕ) (aBank vBank : ℕ)
    (count cap marks : ℕ → ℕ) (factor B D W F markFactor : ℕ)
    (hMark : ∀ a, marks (encA a).length ≤ markFactor * ((encA a).length.log2 + 1))
    (hFit : ∀ n (r : LayerSweepRequest), SeedPacketFits (count n) (cap n) (marks n + 1) r →
      (encLayerCompletionQuery (some none, r)).length ≤ factor * (n.log2 + 1))
    {Q : Type} [Finite Q] (tm : MultiTapeTM (aBank + 1) Bool Q)
    (hRestart : NativeLayerRestartSpec encA factor tm B D W F layerRestartRequest) :
    CompiledSeedRetry encA (capacity := capacity) (k := k) (q := q) layout aBank vBank
      marker width count cap marks :=
  let m := controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q
  let restart := nativeLayerRequestThenRestart (n := core + 2 + 4 + capacity + 1 + 1)
    (k := k) (q := q) tm
  let retry := nativeSeedRetry (b := vBank) restart
  let restartCost := layerRestartCost factor
  let kernelClock := layerRestartClock B D (max factor F) restartCost
  let clock (n : ℕ) := kernelClock n + (markFactor * (n.log2 + 1) + 3)
  let origin := 1 + ∑ i, (layout.origin i).natAbs
  let kernelSpace := layerPhaseRadiusFactor W m (max factor F) restartCost
  let radiusFactor := origin + markFactor + kernelSpace + markFactor + 3
  letI : Finite (layerMachineState restart) := nativeLayerRequestThenRestart_finite tm
  { State := layerMachineState retry
    machine := retry
    finite := nativeSeedRetry_finite restart
    clock := clock
    clock_poly := (layerRestartClock_polynomiallyBounded B D (max factor F) restartCost).add
      ((Cslib.polynomiallyBounded_mul_log2_add_one markFactor).add
        (Cslib.PolynomiallyBounded.const 3))
    radiusFactor := radiusFactor
    deterministic := seq_actions_length_le_one _ _
      (extendTapes_actions_length_le_one restart (layerExitAdvancePad m aBank vBank)
        (nativeLayerRequestThenRestart_deterministic tm))
      (ofDeterministic_actions_length_le_one (seedRetryFinish m aBank vBank))
    run := compiledSeedRetry_run encA (capacity := capacity) (k := k) (q := q)
      layout marker width aBank vBank count cap marks factor B D W F markFactor
      hMark hFit tm hRestart }

open AuxPDA AuxPDACompiler Classical in
/-- The compiled layer round runs one uniform machine. From an isolated predecessor, its
unique selected trace keeps the successor workspace, reports a tie, or publishes the final bit. -/
private theorem exists_compiledLayerRound {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) (acceptOn : Bool) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let cap (n : ℕ) := compiledLayerWeightBound (count n) (depthConstant timeFactor timeDegree)
    let markCount (n : ℕ) := 2 * compiledRounds (t n) + 3
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    ∃ (core capacity kCmd kReply aBank vBank : ℕ) (layout : ReplayVisitLayout core)
      (markerFactor workspaceFactor : ℕ),
      let nested := core + 2 + 4 + capacity + 1 + 1
      let m := controllerTapeCount nested kCmd kReply
      ∃ (Control : Type) (machine : CountingAuxPDA (layerExitTapeCount m aBank vBank) Bool Bool
          Control) (clock : ℕ → ℕ) (spaceFactor : ℕ)
        (_ : CompiledSeedRetry encA (capacity := capacity) (k := kCmd) (q := kReply)
          layout aBank vBank (fun a => layerSweepResetMarker markerFactor (n a))
          (fun a => workspaceFactor * ((n a).log2 + 1)) count cap markCount),
      Finite Control ∧ Cslib.PolynomiallyBounded clock ∧
        ∀ (a : A) (level : ℕ)
          (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool),
          level ≤ 2 * compiledRounds (t (n a)) + 3 →
          let w := (C a).generatedGateWeight seed
          let prev := LayerTranscript.minimum (C a) level w
          (∀ g : LayerGate (C a) level, (C a).Eval g.val →
            ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p) →
          let context : LayerSweepRequest := ⟨count (n a), level, 0, List.ofFn seed,
            prev.selected.card, ∑ g ∈ prev.selected, prev.weightAt w g⟩
          let next := LayerTranscript.minimum (C a) (level + 1) w
          let expected : Option LayerScanTally :=
            if ∀ g : LayerGate (C a) (level + 1), (C a).Eval g.val →
              ∃! p : ProofTree (C a) g.val, IsMinOn (ProofTree.weight w) Set.univ p
            then some ⟨next.selected.card, ∑ g ∈ next.selected, next.weightAt w g, none⟩
            else none
          let marker := layerSweepResetMarker markerFactor (n a)
          let width := workspaceFactor * ((n a).log2 + 1)
          let marks := 2 * compiledRounds (t (n a)) + 3
          let flag := layerExitFlag m aBank vBank
          ∀ {S : Type} (cfg : AuxPDA.Cfg m Bool Bool S (encA a)),
          CompiledLayerControllerWorkspace (capacity := capacity) kCmd kReply layout marker
            width cfg ⟨context, some initialLayerControllerState⟩ →
          let start := Sequential.start machine (padLayerExit aBank vBank cfg [true] marks level)
          machine.HaltsWithin (clock (n a)) start ∧
            (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
              layerExitSelected flag out = true) ∧
            (∀ trace out, machine.runBranch start trace = some out → out.Halted →
              (layerExitSelected flag out = true →
                CompiledLayerRoundOutcome (capacity := capacity) (k := kCmd) (q := kReply)
                  aBank vBank layout marker width context expected marks level acceptOn
                  (layerExitDataOnly out)) ∧
              (layerExitSelected flag out = false → out.tapes.output ≠ [true])) ∧
            ∀ trace out, machine.runBranch start trace = some out →
              ∀ i, |out.tapes.workTapePos i| ≤ (spaceFactor * ((n a).log2 + 1) : ℕ) := by
  classical
  intro n s t count cap markCount C
  let depth := depthConstant timeFactor timeDegree
  let layers (n : ℕ) := 2 * compiledRounds (t n) + 4
  let const := Cslib.PolynomiallyBounded.const
  have hCount := compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow
    timeFactor timeDegree
  have hCap := compiledLayerWeightBound_poly hCount depth
  have hTime : Cslib.PolynomiallyBounded t :=
    (const timeFactor).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow timeDegree)
  obtain ⟨factor, hFactor⟩ := exists_compiledLayerAdvanceWordFactor count cap layers hCount hCap
    (compiledLayerCount_polynomiallyBounded hTime)
  obtain ⟨core, capacity, kCmd, kReply, layout, markerFactor, workspaceFactor, Control, body,
    scanClock, scanSpace, hScanFinite, hScanClock, hScan⟩ := exists_compiledLayerControllerLoop
      (encA := encA) M eStack eState spaceWindow timeFactor timeDegree
  let nested := core + 2 + 4 + capacity + 1 + 1
  let m := controllerTapeCount nested kCmd kReply
  let bank := controllerCommandBank nested kCmd kReply
  let tally := controllerRouteBlock nested kCmd kReply 4
  let scan := body.repeatWhile (layerSucceededChoice (bank.registers 3))
  obtain ⟨aBank, QA, hQA, tmA, BA, DA, WA, FA, hAdvance⟩ :=
    exists_nativeLayerRequestThenRestart encA factor layerRestartRequest layerRestartRequest_inSpace
  obtain ⟨vBank, QV, hQV, tmV, BV, DV, WV, FV, hVerdict⟩ :=
    exists_nativeLayerPublishVerdict encA factor acceptOn
  let advance := nativeLayerRequestThenRestart (n := nested) (k := kCmd) (q := kReply) tmA
  let verdict := nativeLayerPublishVerdict (n := nested) (k := kCmd) (q := kReply) tmV acceptOn
  let machine := nativeLayerRound scan advance verdict tally
  obtain ⟨markFactor, hMark⟩ := (compiledLayerMarks_inSpace encA timeFactor timeDegree).2
  let originRadius := 1 + ∑ i, (layout.origin i).natAbs
  let entryFactor := originRadius + markFactor
  let scanFactor := scanSpace + entryFactor
  let restartCost := layerRestartCost factor
  let advanceFactor := layerPhaseRadiusFactor WA m (max factor FA) restartCost
  let verdictFactor := layerPhaseRadiusFactor WV m (max factor FV) 2
  let tailFactor := advanceFactor + verdictFactor
  let spaceFactor := scanFactor + tailFactor + 9
  let advClock := layerRestartClock BA DA (max factor FA) restartCost
  let verClock (n : ℕ) := layerQueryClock BV DV (max factor FV) n + 2
  let tailClock (n : ℕ) := max (advClock n + 1) (verClock n + 1)
  let clock (n : ℕ) := 9 + (scanClock n + (2 + (tailClock n + 1)))
  have hAdvClock := layerRestartClock_polynomiallyBounded BA DA (max factor FA) restartCost
  have hVerClock : Cslib.PolynomiallyBounded verClock :=
    (layerQueryClock_polynomiallyBounded BV DV (max factor FV)).add (const 2)
  have hTailClock : Cslib.PolynomiallyBounded tailClock :=
    (hAdvClock.add (const 1)).max (hVerClock.add (const 1))
  have hClock : Cslib.PolynomiallyBounded clock :=
    (const 9).add (hScanClock.add ((const 2).add (hTailClock.add (const 1))))
  let _ : Finite Control := hScanFinite
  let _ : Finite QA := hQA
  let _ : Finite QV := hQV
  let _ : Finite (layerMachineState advance) := nativeLayerRequestThenRestart_finite tmA
  let _ : Finite (layerMachineState verdict) := nativeLayerPublishVerdict_finite tmV acceptOn
  let retry := CompiledSeedRetry.of_restart encA (capacity := capacity) (k := kCmd) (q := kReply)
    layout (fun a => layerSweepResetMarker markerFactor (n a))
    (fun a => workspaceFactor * ((n a).log2 + 1)) aBank vBank count cap markCount
    factor BA DA WA FA markFactor hMark (fun n r fits =>
      hFactor n r none fits.limit_le fits.level_le fits.target_le fits.seed_le fits.count_le
        fits.total_le trivial) tmA hAdvance
  refine ⟨core, capacity, kCmd, kReply, aBank, vBank, layout, markerFactor, workspaceFactor,
    layerMachineState machine, machine, clock, spaceFactor, retry,
    nativeLayerRound_finite scan advance verdict tally, hClock, ?_⟩
  intro a level seed hLevel w prev hIso context next expected marker width marks
    flag S cfg hReady start
  let L := (n a).log2 + 1
  let scanRadius := scanFactor * L
  let tailRadius := tailFactor * L
  have hL : 1 ≤ L := Nat.succ_pos _
  have hOriginOne : 1 ≤ originRadius := Nat.le_add_right _ _
  have hEntryOrigin : originRadius ≤ entryFactor * L :=
    controllerOrigin_le_scaled originRadius markFactor L hL
  have hReadyHead i : |cfg.tapes.workTapePos i| ≤ (entryFactor * L : ℕ) :=
    hReady.scaledHeadRadius markFactor L hL i
  have hMarks : marks ≤ markFactor * L := hMark a
  have hVisited : level ≤ scanRadius := hLevel.trans (hMarks.trans
    (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))))
  have hScanOne : 1 ≤ scanRadius := hOriginOne.trans (hEntryOrigin.trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  let source : AuxPDA.Cfg m Bool Bool Control (encA a) := ⟨cfg.tapes.withState none, cfg.stack⟩
  have hStart : Sequential.start scan cfg = Loop.check source := by
    refine AuxPDA.Cfg.ext (Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some scan.q₀ = some none
    simp only [scan, repeatWhile_q₀]
  obtain ⟨hScanTime, hScanSpace, hUnique, hObserve, hTagged⟩ :=
    hScan a level seed (hLevel.trans (Nat.le_succ _)) hIso source (hReady.withState none)
  have hTree (level : ℕ) (g : LayerGate (C a) level) (p : ProofTree (C a) g.val) :
      p.weight w ≤ cap (n a) :=
    compiledProofTree_weight_le M eStack eState (encA a) _ timeFactor timeDegree seed p
  obtain ⟨hPrevCount, hPrevWeight⟩ := prev.tally_bounds w (cap (n a)) (hTree level)
  obtain ⟨hNextCount, hNextWeight⟩ := next.tally_bounds w (cap (n a)) (hTree (level + 1))
  have hExpected : NextLayerTallyBounded (count (n a)) (cap (n a)) expected := by
    unfold expected
    split
    · exact ⟨hNextCount, hNextWeight.trans (Nat.mul_le_mul_left _ (by omega)), rfl⟩
    · trivial
  have hInput : (encLayerCompletionQuery (some expected, context)).length ≤
      factor * ((n a).log2 + 1) := by
    apply hFactor (n a) context expected le_rfl (hLevel.trans (Nat.le_succ _)) (Nat.zero_le _)
    · simp only [context, List.length_ofFn]
      exact le_rfl
    · exact hPrevCount
    · exact hPrevWeight.trans (Nat.mul_le_mul_left _ (by omega))
    · exact hExpected
  rw [← hStart] at hScanTime hScanSpace hUnique hObserve hTagged
  have hScanHeads trace raw (hr : scan.runBranch (Sequential.start scan cfg) trace = some raw)
      (i : Fin m) : |raw.tapes.workTapePos i| ≤ (scanRadius : ℤ) := by
    let x := raw.tapes.workTapePos i
    let y := cfg.tapes.workTapePos i
    have hMove : |x - y| ≤ (scanSpace * L : ℕ) :=
      scan.abs_workTapePos_sub_le_of_space_le hScanSpace hr i
    calc
      |x| = |x - y + y| := by rw [sub_add_cancel]
      _ ≤ |x - y| + |y| := abs_add_le _ _
      _ ≤ (scanRadius : ℤ) := by
        simpa only [scanRadius, scanFactor, Nat.add_mul, Nat.cast_add] using
          add_le_add hMove (hReadyHead i)
  have hAdvanceCost :
      WA * L + m + layerQueryPadding (max factor FA * L) + restartCost * L ≤ tailRadius :=
    (layerPhaseRadius_le_scale WA m (max factor FA) _ restartCost L hL le_rfl).trans
      (Nat.mul_le_mul_right L (Nat.le_add_right _ _))
  have hVerdictCost : WV * L + m + layerQueryPadding (max factor FV * L) + 2 ≤ tailRadius :=
    (layerPhaseRadius_le_scale WV m (max factor FV) 2 2 L hL
      (Nat.le_mul_of_pos_right _ hL)).trans (Nat.mul_le_mul_right L (Nat.le_add_left _ _))
  have hPadded {S : Type} (raw : AuxPDA.Cfg m Bool Bool S (encA a))
      (hRaw : ∀ i, |raw.tapes.workTapePos i| ≤ (scanRadius : ℤ)) :=
    paddedLayerExit_headRadius aBank vBank raw [true] marks level scanRadius
      hRaw hVisited hScanOne
  have hRoundBound : scanRadius + tailRadius + 9 ≤ spaceFactor * L := by
    simp only [spaceFactor, scanRadius, tailRadius, Nat.add_mul]
    omega
  refine
    let ⟨hTime', hUnique', hEnd', hHead'⟩ :=
      compiledLayerRound_of_runs layout marker width context expected marks level acceptOn
        scanRadius tailRadius hVisited hScanOne
        scan advance verdict cfg (scanClock (n a)) (advClock (n a)) (verClock (n a))
        hScanTime hUnique hObserve hTagged (nativeLayerRequestThenRestart_deterministic tmA)
        (nativeLayerPublishVerdict_deterministic tmV acceptOn) hScanHeads ?_ ?_
    ⟨hTime', hUnique', hEnd', fun tr out hr i =>
      (hHead' tr out hr i).trans (Int.ofNat_le.mpr hRoundBound)⟩
  · intro value he _ raw hRaw hw complete
    have hl : (encLayerCompletionQuery (some (some value), context)).length ≤ factor * L := by
      simpa only [he] using hInput
    obtain ⟨hBound, ⟨trace, ⟨out, hr, hh⟩, _⟩, hHead, hEnd⟩ :=
      hAdvance a context (some value) hl layout marker width raw complete hw
    have hReady := hEnd trace out hr hh
    refine ⟨hBound, ⟨trace, ⟨viewCfg (layerAdvancePad m aBank) out.tapes, out.stack⟩,
      hh, hr.trans (congrArg some hReady.1.symm), hReady.2⟩, ?_⟩
    intro tr branch hb i
    have hPad := abs_workTapePos_le_of_viewCfg_eq
      (viewCfg_padLayerExit_advance aBank vBank raw [true] marks level) (hPadded raw hRaw)
    have hBig := hHead scanRadius hPad tr branch hb i
    exact hBig.trans (Int.ofNat_le.mpr (add_layerPhaseRadius hAdvanceCost))
  · intro value he _ raw hRaw hw complete
    have hl : (encLayerCompletionQuery (some (some value), context)).length ≤ factor * L := by
      simpa only [he] using hInput
    obtain ⟨hBound, ⟨trace, ⟨out, hr, hh⟩, _⟩, hEnd, hHead⟩ :=
      hVerdict a context (some value) hl layout marker width raw complete hw
    refine ⟨hBound, ⟨trace, out, hr, hh, ?_⟩, ?_⟩
    · simpa [layerTallyVerdict] using hEnd trace out hr hh
    · intro tr branch hb i
      have hPad := abs_workTapePos_le_of_viewCfg_eq
        (viewCfg_padLayerExit_verdict aBank vBank raw [true] marks level) (hPadded raw hRaw)
      have hBig := hHead scanRadius hPad tr branch hb i
      exact hBig.trans (Int.ofNat_le.mpr (add_layerPhaseRadius hVerdictCost))

/-- A bounded branch run with one selected completion and an effect for every halted branch. -/
private structure SelectedRunSpec {m : ℕ} {S : Type} {input : List Bool}
    (machine : CountingAuxPDA m Bool Bool S) (start : AuxPDA.Cfg m Bool Bool S input)
    (clock radius : ℕ) (selected : AuxPDA.Cfg m Bool Bool S input → Bool)
    (effect : AuxPDA.Cfg m Bool Bool S input → Prop) : Prop where
  halts : machine.HaltsWithin clock start
  unique : ∃! tr, ∃ out, machine.runBranch start tr = some out ∧ out.Halted ∧ selected out = true
  complete : ∀ tr out, machine.runBranch start tr = some out → out.Halted →
    (selected out = true → effect out) ∧ (selected out = false → out.tapes.output ≠ [true])
  headBound : ∀ tr out, machine.runBranch start tr = some out →
    ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)

/-- Compose selected occurrence traces across a decreasing loop. A rejected iteration
stops the loop and preserves rejection. A single head bound applies to all iterations. -/
private theorem selectedCountdownLoop {m : ℕ} {Control : Type}
    (body : CountingAuxPDA m Bool Bool Control)
    (guard : Option Bool → (Fin m → Option Bool) → Option Bool → Bool)
    (selected : AuxPDA.Cfg m Bool Bool Unit input → Bool)
    (result : AuxPDA.Cfg m Bool Bool Unit input → Prop)
    (active : AuxPDA.Cfg m Bool Bool Control input → ℕ → Prop) (clock radius : ℕ)
    (hGuard : ∀ c r, active c r → Loop.test guard c = true ∧ 0 < r)
    (hSelect : ∀ c : AuxPDA.Cfg m Bool Bool Control input,
      Loop.test guard c = true → selected (layerExitDataOnly c) = true)
    (hStep : ∀ c r, active c r →
      SelectedRunSpec body (Loop.enter body c) clock radius
        (fun out => selected (layerExitDataOnly out))
        (fun out => if Loop.test guard out then ∃ r' < r, active out r'
          else result (layerExitDataOnly out)))
    (cfg : AuxPDA.Cfg m Bool Bool Control input) (r : ℕ) (hActive : active cfg r) :
    let machine := body.repeatWhile guard
    let start := Loop.check cfg
    machine.HaltsWithin (r * (clock + 1) + 1) start ∧
    (∃! tr, ∃ out, machine.runBranch start tr = some out ∧ out.Halted ∧
      selected (layerExitDataOnly out) = true) ∧
    (∀ tr out, machine.runBranch start tr = some out → out.Halted →
      (selected (layerExitDataOnly out) = true → result (layerExitDataOnly out)) ∧
      (selected (layerExitDataOnly out) = false → out.tapes.output ≠ [true])) ∧
    ∀ tr out, machine.runBranch start tr = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  classical
  intro machine start
  let Entry := AuxPDA.Cfg m Bool Bool Control input
  let tagged (c : Entry) := selected (layerExitDataOnly c)
  let live (c : Entry) := ∃ r, active c r
  let terminal (c : Entry) :=
    Loop.test guard c = false ∧
    (tagged c = true → result (layerExitDataOnly c)) ∧
    (tagged c = false → c.tapes.output ≠ [true]) ∧
    ∀ i, |c.tapes.workTapePos i| ≤ (radius : ℤ)
  let valid (c : Entry) := live c ∨ terminal c
  let rank (c : Entry) := if hx : live c then Nat.find hx else 0
  have hRank (c : Entry) (hx : live c) : rank c = Nat.find hx := dite_eq_left hx
  have hBody c (hv : valid c) (hg : Loop.test guard c = true) :
      body.HaltsWithin clock (Loop.enter body c) := by
    rcases hv with ⟨i, ha⟩ | ht
    · exact (hStep c i ha).halts
    · exact Bool.noConfusion (ht.1.symm.trans hg)
  have hDecrease c (hv : valid c) (hg : Loop.test guard c = true) tr out
      (hr : body.runBranch (Loop.enter body c) tr = some out) (hh : out.Halted) :
      valid out ∧ rank out < rank c := by
    have hc : live c := hv.resolve_right fun ht => Bool.noConfusion (ht.1.symm.trans hg)
    have ha := Nat.find_spec hc
    obtain ⟨hNext, hReject⟩ := (hStep c (Nat.find hc) ha).complete tr out hr hh
    have hHead := (hStep c (Nat.find hc) ha).headBound tr out hr
    rw [hRank c hc]
    by_cases hGo : Loop.test guard out = true
    · obtain ⟨i, hi, ha'⟩ := (ite_eq_left hGo ▸ hNext (hSelect out hGo))
      have hx : live out := ⟨i, ha'⟩
      exact ⟨.inl hx, (hRank out hx).symm ▸ (Nat.find_min' hx ha').trans_lt hi⟩
    · have hf : Loop.test guard out = false := Bool.eq_false_iff.mpr hGo
      have hDone (h : tagged out = true) : result (layerExitDataOnly out) := by
        have hResult := hNext h
        rwa [ite_eq_right hGo] at hResult
      have hx : ¬ live out := fun ⟨i, hi⟩ => hGo (hGuard out i hi).1
      refine ⟨.inr ⟨hf, hDone, hReject, hHead⟩, ?_⟩
      have he : rank out = 0 := dite_eq_right hx
      rw [he]
      exact (hGuard c (Nat.find hc) ha).2
  have hNext c hc hg tr out hr hh := (hDecrease c hc hg tr out hr hh).1
  have hValid : valid cfg := .inl ⟨r, hActive⟩
  have hProgress (out : Entry) :
      (Loop.test guard out || selected (layerExitDataOnly (Loop.finish out))) = true ↔
        tagged out = true := by
    change (Loop.test guard out || tagged out) = true ↔ tagged out = true
    rw [Bool.or_eq_true]
    exact ⟨fun h => h.elim (hSelect out) id, Or.inr⟩
  have hUnique := (Loop.existsUnique_selectedTrace body guard
    (fun c => selected (layerExitDataOnly c)) (fun c => result (layerExitDataOnly c))
    active (fun c i hi => (hGuard c i hi).1) ?_ cfg r hActive).1
  · refine ⟨?_, hUnique, ?_, ?_⟩
    · have h := Loop.haltsWithin_of_rank body guard valid rank clock hBody hDecrease cfg hValid
      refine h.mono ?_
      have hLive : live cfg := ⟨r, hActive⟩
      rw [hRank cfg hLive]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.find_min' hLive hActive)) _
    · intro tr out hr hh
      obtain ⟨last, hv, hz, rfl⟩ :=
        Loop.exists_finish_of_runBranch body guard valid hNext hValid hr hh
      rcases hv with ⟨i, hi⟩ | ht
      · exact Bool.noConfusion (hz.symm.trans (hGuard last i hi).1)
      · exact ⟨ht.2.1, ht.2.2.1⟩
    · intro tr out hr
      apply Loop.runBranch_workTapePos_of_invariant body guard valid
        (P := fun _ j => |j| ≤ (radius : ℤ)) ?_ ?_ hNext cfg hValid hr
      · intro c hc i
        rcases hc with ⟨j, hj⟩ | ht
        · exact (hStep c j hj).headBound [] (Loop.enter body c) rfl i
        · exact ht.2.2.2 i
      · intro c hc hg trace reached hr
        rcases hc with ⟨j, hj⟩ | ht
        · exact (hStep c j hj).headBound trace reached hr
        · exact Bool.noConfusion (ht.1.symm.trans hg)
  · intro c i hi
    refine ⟨?_, ?_⟩
    · simpa only [hProgress] using (hStep c i hi).unique
    · intro tr out hr hh hp
      exact (hStep c i hi).complete tr out hr hh |>.1 ((hProgress out).mp hp)

private abbrev IsolatesLayer {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (w : Fin N → ℕ) (level : ℕ) : Prop :=
  ∀ g : LayerGate C level, C.Eval g.val →
    ∃! p : ProofTree C g.val, IsMinOn (ProofTree.weight w) Set.univ p

open Classical in
private noncomputable def minimumLayerTally {N : ℕ}
    (C : LayeredSemiUnboundedCircuit (Fin N)) (w : Fin N → ℕ) (level : ℕ) :
    LayerScanTally :=
  let next := LayerTranscript.minimum C level w
  ⟨next.selected.card, ∑ g ∈ next.selected, next.weightAt w g, none⟩

private def minimumLayerRequest (N : ℕ) (seed : List Bool) (level : ℕ) (tally : LayerScanTally) :
    LayerSweepRequest :=
  ⟨N, level, 0, seed, tally.count, tally.total⟩

/-- A selected seed sweep either retains a tagged tie for retry or publishes a final verdict
for a min-isolating seed. -/
private def CompiledLayerSeedOutcome {core capacity k q N : ℕ} {S : Type}
    (a b : ℕ) (layout : ReplayVisitLayout core) (marker : List Bool) (width marks : ℕ)
    (C : LayeredSemiUnboundedCircuit (Fin N)) (w : Fin N → ℕ)
    (seed : List Bool) (result acceptOn : Bool)
    (out : AuxPDA.Cfg (layerExitTapeCount (controllerTapeCount
      (core + 2 + 4 + capacity + 1 + 1) k q) a b) Bool Bool S input) : Prop :=
  let n := core + 2 + 4 + capacity + 1 + 1
  let m := controllerTapeCount n k q
  let flag := layerExitFlag m a b
  (∃ (level : ℕ), level ≤ marks ∧ ¬ IsolatesLayer C w (level + 1) ∧
    ∃ base : AuxPDA.Cfg m Bool Bool Unit input,
      layerExitDataOnly out = padLayerExit a b base [false] marks level ∧
      CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
        layout marker width base (minimumLayerRequest N seed level (minimumLayerTally C w level)) ∧
      base.tapes.workTapes (controllerRouteBlock n k q 4) =
        tapeOfList (encLayerControllerTally (some none))) ∨
  (C.IsMinIsolating w ∧ out.tapes.output = [result == acceptOn] ∧
    out.tapes.workTapeSymbols flag = none ∧ out.tapes.workTapes flag 0 = some true)

open Classical in
/-- Run every layer for one seed, stopping at the first tie or at the circuit's output.
Selected traces return exactly one of these outcomes. Failed replay traces halt and reject. -/
private theorem compiledLayerSeedLoop {core capacity k q a b N : ℕ} {Control S : Type}
    (body : CountingAuxPDA (layerExitTapeCount (controllerTapeCount
      (core + 2 + 4 + capacity + 1 + 1) k q) a b) Bool Bool Control)
    (layout : ReplayVisitLayout core) (marker : List Bool) (width marks clock radius : ℕ)
    (C : LayeredSemiUnboundedCircuit (Fin N)) (w : Fin N → ℕ)
    (seed : List Bool) (result acceptOn : Bool)
    (hTop : ∀ g : Fin N, C.layer g ≤ marks + 1)
    (hValue : (!decide ((minimumLayerTally C w (marks + 1)).count = 0)) = result) :
    let m := controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q
    let flag := layerExitFlag m a b
    let guard := layerSucceededChoice flag
    let machine := body.repeatWhile guard
    let request (level : ℕ) := minimumLayerRequest N seed level (minimumLayerTally C w level)
    let validBase {T : Type} (base : AuxPDA.Cfg m Bool Bool T input) (level : ℕ) :=
      CompiledLayerControllerWorkspace (capacity := capacity) (k := k) (q := q)
        layout marker width base ⟨request level, some initialLayerControllerState⟩
    let verdict {T : Type} (out : AuxPDA.Cfg (layerExitTapeCount m a b) Bool Bool T input) :=
      CompiledLayerSeedOutcome (capacity := capacity) (k := k) (q := q)
        a b layout marker width marks C w seed result acceptOn out
    (∀ (level : ℕ), level ≤ marks → IsolatesLayer C w level →
      ∀ (base : AuxPDA.Cfg m Bool Bool Unit input), validBase base level →
        let start := Sequential.start body (padLayerExit a b base [true] marks level)
        let expected := if IsolatesLayer C w (level + 1) then
          some (minimumLayerTally C w (level + 1)) else none
        body.HaltsWithin clock start ∧
          (∃! trace, ∃ out, body.runBranch start trace = some out ∧ out.Halted ∧
            layerExitSelected flag out = true) ∧
          (∀ trace out, body.runBranch start trace = some out → out.Halted →
            (layerExitSelected flag out = true →
              CompiledLayerRoundOutcome (capacity := capacity) (k := k) (q := q)
                a b layout marker width (request level) expected marks level acceptOn
                (layerExitDataOnly out)) ∧
            (layerExitSelected flag out = false → out.tapes.output ≠ [true])) ∧
          ∀ trace out, body.runBranch start trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    ∀ (base : AuxPDA.Cfg m Bool Bool S input), validBase base 0 →
      IsolatesLayer C w 0 →
      let start := Sequential.start machine (padLayerExit a b base [true] marks 0)
      machine.HaltsWithin ((marks + 1) * (clock + 1) + 1) start ∧
      (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
        layerExitSelected flag out = true) ∧
      (∀ trace out, machine.runBranch start trace = some out → out.Halted →
        (layerExitSelected flag out = true → verdict out) ∧
        (layerExitSelected flag out = false → out.tapes.output ≠ [true])) ∧
      ∀ trace out, machine.runBranch start trace = some out →
        ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  classical
  intro m flag guard machine request validBase verdict hRound base hBase hZero start
  let Cfg := AuxPDA.Cfg (layerExitTapeCount m a b) Bool Bool Control input
  let active (cfg : Cfg) (level : ℕ) :=
    level ≤ marks ∧ (∀ j ≤ level, IsolatesLayer C w j) ∧
      ∃ raw : AuxPDA.Cfg m Bool Bool Unit input,
        layerExitDataOnly cfg = padLayerExit a b raw [true] marks level ∧ validBase raw level
  have hGuard (cfg : Cfg) (level : ℕ) (ha : active cfg level) :
      Loop.test guard cfg = true := by
    obtain ⟨_, _, raw, he, _⟩ := ha
    have h := congrArg (fun c => c.tapes.workTapeSymbols flag) he
    change cfg.tapes.workTapeSymbols flag = _ at h
    rw [padLayerExit_flagSymbol] at h
    change (cfg.tapes.workTapeSymbols flag == some true) = true
    rw [h]
    rfl
  have hSelect (cfg : Cfg) (hg : Loop.test guard cfg = true) :
      layerExitSelected flag cfg = true := by
    have hv : cfg.tapes.workTapeSymbols flag = some true := beq_iff_eq.mp hg
    simp [layerExitSelected, hv]
  let entry : Cfg := ⟨(padLayerExit a b base [true] marks 0).tapes.withState none, base.stack⟩
  have hStart : start = Loop.check entry := by
    refine AuxPDA.Cfg.ext (Turing.Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some machine.q₀ = some none
    simp only [machine, repeatWhile_q₀]
  have hEntry : active entry 0 := ⟨Nat.zero_le _, fun j hj =>
    (Nat.eq_zero_of_le_zero hj).symm ▸ hZero,
    ⟨base.tapes.withState none, base.stack⟩, rfl, hBase.withState none⟩
  let decreasing (c : Cfg) (r : ℕ) := ∃ level, active c level ∧ r = marks + 1 - level
  have hLive c r (h : decreasing c r) : Loop.test guard c = true ∧ 0 < r := by
    obtain ⟨l, ha, rfl⟩ := h
    exact ⟨hGuard c l ha, Nat.sub_pos_of_lt (Nat.lt_succ_of_le ha.1)⟩
  rw [hStart]
  refine selectedCountdownLoop body guard (layerExitSelected flag) (fun c => verdict c)
    decreasing clock radius hLive hSelect ?_ entry (marks + 1) ⟨0, hEntry, rfl⟩
  intro cfg r h
  obtain ⟨level, hActive, rfl⟩ := h
  obtain ⟨hLevel, hIso, raw, he, hw⟩ := hActive
  have hEntry : Loop.enter body cfg = Sequential.start body
      (padLayerExit a b raw [true] marks level) :=
    congrArg (Sequential.start body) he
  rw [hEntry]
  obtain ⟨hClock, hUnique, hOut, hHead⟩ := hRound level hLevel (hIso level le_rfl) raw hw
  refine ⟨hClock, hUnique, ?_, hHead⟩
  intro trace out hr hh
  obtain ⟨hChosen, hReject⟩ := hOut trace out hr hh
  cases hs : layerExitSelected flag out with
  | false =>
    exact ⟨fun h => Bool.noConfusion (hs.symm.trans h), hReject⟩
  | true =>
    have hEnd := hChosen hs
    unfold CompiledLayerRoundOutcome at hEnd
    by_cases hNext : IsolatesLayer C w (level + 1)
    · rw [ite_eq_left hNext] at hEnd
      dsimp only at hEnd
      by_cases hMore : level < marks
      · rw [ite_eq_left hMore] at hEnd
        obtain ⟨next, heNext, hReady⟩ := hEnd
        have hn : active out (level + 1) := by
          refine ⟨hMore, ?_, next, heNext, hReady⟩
          intro j hj
          by_cases he : j = level + 1
          · exact he ▸ hNext
          · exact hIso j (by omega)
        refine ⟨fun _ => ?_, fun h => Bool.noConfusion (hs.symm.trans h)⟩
        rw [ite_eq_left (hGuard out (level + 1) hn)]
        exact ⟨marks + 1 - (level + 1), by omega, level + 1, hn, rfl⟩
      · rw [ite_eq_right hMore] at hEnd
        have hLast : level = marks := by omega
        obtain ⟨hOutput, hStop, hDone⟩ := hEnd
        refine ⟨fun _ => ?_, fun h => Bool.noConfusion (hs.symm.trans h)⟩
        have hGuardFalse : Loop.test guard out ≠ true := by
          change (out.tapes.workTapeSymbols flag == some true) ≠ true
          change out.tapes.workTapeSymbols flag = none at hStop
          simp [hStop]
        rw [ite_eq_right hGuardFalse]
        refine .inr ⟨?_, ?_, hStop, hDone⟩
        · intro g hg
          have hi : C.layer g ≤ marks + 1 := hTop g
          by_cases he : C.layer g = level + 1
          · exact hNext ⟨g, he⟩ hg
          · exact hIso (C.layer g) (by omega) ⟨g, rfl⟩ hg
        · exact hOutput.trans (congrArg (fun v => [v == acceptOn]) (hLast.symm ▸ hValue))
    · rw [ite_eq_right hNext] at hEnd
      dsimp only at hEnd
      obtain ⟨next, heNext, hComplete, hTally⟩ := hEnd
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion (hs.symm.trans h)⟩
      have hc := congrArg (fun c => c.tapes.workTapeSymbols flag) heNext
      change out.tapes.workTapeSymbols flag = _ at hc
      rw [padLayerExit_flagSymbol] at hc
      have hGuardFalse : Loop.test guard out ≠ true := by
        change (out.tapes.workTapeSymbols flag == some true) ≠ true
        rw [show out.tapes.workTapeSymbols flag = some false from hc]
        decide
      rw [ite_eq_right hGuardFalse]
      exact .inl ⟨level, hLevel, hNext, next, heNext, hComplete, hTally⟩

open AuxPDA AuxPDACompiler Classical in
/-- A single native machine checks a seed layer by layer for every encoded input. Its
selected trace either reports a nonisolating layer or emits the circuit output bit. -/
private theorem exists_compiledLayerSeedLoop {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) (acceptOn : Bool) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let count (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let cap (n : ℕ) := compiledLayerWeightBound (count n) (depthConstant timeFactor timeDegree)
    let markCount (n : ℕ) := 2 * compiledRounds (t n) + 3
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    ∃ (core capacity kCmd kReply aBank vBank : ℕ) (layout : ReplayVisitLayout core)
      (markerFactor workspaceFactor : ℕ),
      let nested := core + 2 + 4 + capacity + 1 + 1
      let m := controllerTapeCount nested kCmd kReply
      ∃ (Control : Type) (machine : CountingAuxPDA (layerExitTapeCount m aBank vBank) Bool Bool
          Control) (clock : ℕ → ℕ) (spaceFactor : ℕ)
        (_ : CompiledSeedRetry encA (capacity := capacity) (k := kCmd) (q := kReply)
          layout aBank vBank (fun a => layerSweepResetMarker markerFactor (n a))
          (fun a => workspaceFactor * ((n a).log2 + 1)) count cap markCount),
      Finite Control ∧ Cslib.PolynomiallyBounded clock ∧
        ∀ (a : A) (seed : Fin (Cslib.Code.JustesenFamily.codeLength (count (n a)) 0) → Bool),
        let w := (C a).generatedGateWeight seed
        let marks := 2 * compiledRounds (t (n a)) + 3
        let marker := layerSweepResetMarker markerFactor (n a)
        let width := workspaceFactor * ((n a).log2 + 1)
        let request (level : ℕ) :=
          minimumLayerRequest (count (n a)) (List.ofFn seed) level (minimumLayerTally (C a) w level)
        let flag := layerExitFlag m aBank vBank
        let result := decide ((C a).Eval
          (compiledOutputGate mStack mState k (n a) (s (n a)) (t (n a))))
        ∀ {S : Type} (base : AuxPDA.Cfg m Bool Bool S (encA a)),
        CompiledLayerControllerWorkspace (capacity := capacity) kCmd kReply layout marker width
          base ⟨request 0, some initialLayerControllerState⟩ →
        IsolatesLayer (C a) w 0 →
        let start := Sequential.start machine (padLayerExit aBank vBank base [true] marks 0)
        machine.HaltsWithin (clock (n a)) start ∧
        (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
          layerExitSelected flag out = true) ∧
        (∀ trace out, machine.runBranch start trace = some out → out.Halted →
          (layerExitSelected flag out = true →
            CompiledLayerSeedOutcome (capacity := capacity) (k := kCmd) (q := kReply)
              aBank vBank layout marker width marks (C a) w (List.ofFn seed) result acceptOn out) ∧
          (layerExitSelected flag out = false → out.tapes.output ≠ [true])) ∧
        ∀ trace out, machine.runBranch start trace = some out →
          ∀ i, |out.tapes.workTapePos i| ≤ (spaceFactor * ((n a).log2 + 1) : ℕ) := by
  classical
  intro n s t count cap markCount C
  obtain ⟨core, capacity, kCmd, kReply, aBank, vBank, layout, markerFactor, workspaceFactor,
    Control, body, roundClock, spaceFactor, retry, hFinite, hClock, hRound⟩ :=
    exists_compiledLayerRound (encA := encA) M eStack eState spaceWindow timeFactor
      timeDegree acceptOn
  let m := controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) kCmd kReply
  let flag := layerExitFlag m aBank vBank
  let machine := body.repeatWhile (layerSucceededChoice flag)
  let const := Cslib.PolynomiallyBounded.const
  let clock (n : ℕ) := (2 * compiledRounds (t n) + 4) * (roundClock n + 1) + 1
  have hTime : Cslib.PolynomiallyBounded t :=
    (const timeFactor).mul ((Cslib.PolynomiallyBounded.id.add (const 1)).pow timeDegree)
  have hPoly : Cslib.PolynomiallyBounded clock :=
    ((compiledLayerCount_polynomiallyBounded hTime).mul (hClock.add (const 1))).add (const 1)
  let _ : Finite Control := hFinite
  refine ⟨core, capacity, kCmd, kReply, aBank, vBank, layout, markerFactor, workspaceFactor,
    Option Control, machine, clock, spaceFactor, retry, inferInstance, hPoly, ?_⟩
  intro a seed w marks marker width request _ result S base hBase hZero start
  have hTop (g : Fin (count (n a))) : (C a).layer g ≤ marks + 1 := by
    let e := balancedGateEquivFin (compiledSurfaceCount mStack mState k (n a) (s (n a)))
      (compiledRounds (t (n a)))
    change (e.symm g).layer ≤ marks + 1
    cases e.symm g <;> simp only [BalancedGate.layer, marks] <;> omega
  have hValue : (!decide ((minimumLayerTally (C a) w (marks + 1)).count = 0)) = result := by
    apply Option.some.inj
    exact compiledOutputLayer_tallyVerdict M eStack eState (encA a) (s (n a)) (t (n a)) w _
  refine compiledLayerSeedLoop (capacity := capacity) (k := kCmd) (q := kReply)
    body layout marker width marks (roundClock (n a)) (spaceFactor * ((n a).log2 + 1))
    (C a) w (List.ofFn seed) result acceptOn hTop hValue ?_ base hBase hZero
  intro level hLevel hIso raw hw
  exact hRound a level seed hLevel hIso raw hw

section SeedSearch

open AuxPDA AuxPDACompiler Cslib.Code.JustesenFamily

open Classical in
/-- The compiled circuit's base layer consists of its single true leaf. -/
private theorem compiledBaseLayer_minimumTally {k mStack mState : ℕ}
    {StackSym State : Type} (M : AuxPDA k Bool StackSym State)
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (space time : ℕ) :
    let count := compiledGateCount mStack mState k input.length space time
    let C := compileAuxPDA M eStack eState input space time
    ∀ (seed : Fin (codeLength count 0) → Bool),
      let w := C.generatedGateWeight seed
      minimumLayerTally C w 0 = ⟨1, 0, none⟩ ∧ IsolatesLayer C w 0 := by
  classical
  intro count C seed w
  obtain ⟨_, hTotal, hIso⟩ := baseLayerTally_spec C
    (compileAuxPDA_inNormalForm M eStack eState input space time) seed
  let e := balancedGateEquivFin (compiledSurfaceCount mStack mState k input.length space)
    (compiledRounds time)
  let gate : LayerGate C 0 := ⟨e (.leafTrue), by
    change (e.symm (e (.leafTrue))).layer = 0
    rw [e.symm_apply_apply]
    rfl⟩
  have hOnly (g : LayerGate C 0) : g = gate := by
    have hLayer : (e.symm g.val).layer = 0 := g.property
    have hLeaf : e.symm g.val = .leafTrue := by
      generalize e.symm g.val = source at hLayer ⊢
      cases source <;> simp [BalancedGate.layer] at hLayer ⊢
    exact Subtype.ext (e.symm_apply_eq.mp hLeaf)
  have hKind : C.kind gate.val = .leaf true := by
    change ((balancedCircuit _ _ _ _ _).kind (e.symm (e (.leafTrue)))).map e = _
    rw [e.symm_apply_apply]
    rfl
  have hSelect : (LayerTranscript.minimum C 0 w).selected = {gate} := by
    rw [LayerTranscript.selected_minimum]
    ext g
    rw [hOnly g]
    exact by simp [(C.eval_leaf hKind).mpr rfl]
  refine ⟨?_, hIso⟩
  change (⟨(LayerTranscript.minimum C 0 w).selected.card,
    ∑ g ∈ (LayerTranscript.minimum C 0 w).selected, (LayerTranscript.minimum C 0 w).weightAt w g,
    none⟩ : LayerScanTally) = _
  rw [hTotal, hSelect, Finset.card_singleton]

/-- The cold entry already stores the first fixed-width seed. Its nonzero target
distinguishes initialization from a retry of a completed attempt. -/
private def coldSeedRequest (count : ℕ) : LayerSweepRequest :=
  ⟨count, 0, 1, Cslib.BitString.lowBits (codeLength count 0) 0, 0, 0⟩

private theorem coldSeedRequest_inSpace {A : Type} (encA : A ↪ List Bool)
    (k mStack mState spaceWindow timeFactor timeDegree : ℕ) :
    let S (a : A) := (encA a).length.log2 + 1
    let s (a : A) := spaceWindow * S a
    let t (a : A) := timeFactor * ((encA a).length + 1) ^ timeDegree
    let N (a : A) := compiledGateCount mStack mState k (encA a).length (s a) (t a)
    ComputableInSpace (fun a => coldSeedRequest (N a)) encA encLayerSweepRequest
      (fun a => (encA a).length.log2) := by
  intro S s t N
  obtain ⟨hs, ht⟩ := compileAuxPDA_window_clock_inSpace encA spaceWindow timeFactor timeDegree
  have hRadius : s ≼ S := .of_le_linear spaceWindow 0 fun _ => by simp [s]
  have hN : ComputableInSpace N encA encNat S :=
    compiledGateCount_inSpace mStack mState k (inputLength_inSpace encA) hs hRadius ht
  have hSize : ComputableInSpace (fun a => codeLength (N a) 0) encA encNat S :=
    budget_comp_linear codeLength_inSpace (budget_prod hN (budget_const 0))
  obtain ⟨factor, hFactor⟩ := exists_log2_size_factor
    (compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor timeDegree)
  have hWidth : (fun a => codeLength (N a) 0) ≼ S := by
    refine .of_le_linear (268435456 * factor) 0 fun a => ?_
    rw [Nat.add_zero, Nat.mul_assoc]
    exact (justesenLength_le_natLog (N a)).trans
      (Nat.mul_le_mul_left _ (hFactor (encA a).length))
  have hSeed := budget_comp_linear listToBits
    (budget_lowBits hSize (budget_const 0) hWidth)
  have h := encLayerSweepRequest_mk_budget hN (budget_const 0) (budget_const 1)
    hSeed (budget_const 0) (budget_const 0)
  exact h.weaken (.of_le_linear 1 1 fun _ => by simp [S])

private noncomputable def coldSeedControllerEntry {core capacity : ℕ} (k q : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (context : LayerSweepRequest) :
    AuxPDA.Cfg (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q)
      Bool Bool Unit input :=
  let base := compiledLayerControllerEntry (input := input) (capacity := capacity)
    k q layout marker ⟨context, none⟩
  let tally := controllerRouteBlock (core + 2 + 4 + capacity + 1 + 1) k q 4
  { base with tapes := { base.tapes with
    workTapes := Function.update base.tapes.workTapes tally
      (tapeOfList (encLayerControllerTally (some none))) } }

/-- The cold entry uses the same tagged completion layout as a seed retry. -/
private theorem coldSeedControllerEntry_complete {core capacity : ℕ} (k q : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (context : LayerSweepRequest)
    (width : ℕ) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let entry := coldSeedControllerEntry (input := input) (capacity := capacity) k q
      layout marker context
    CompiledLayerControllerCompletion (capacity := capacity) (k := k) (q := q)
      layout marker width entry context ∧
    entry.tapes.workTapes (controllerRouteBlock n k q 4) =
      tapeOfList (encLayerControllerTally (some none)) := by
  intro n entry
  let tally := controllerRouteBlock n k q 4
  let c := compiledLayerControllerEntry (input := input) (capacity := capacity)
    k q layout marker ⟨context, none⟩
  have ready := compiledLayerControllerEntry_ready (input := input) (capacity := capacity)
    k q layout marker ⟨context, none⟩ width
  have hOutside : n ≤ tally.val := Nat.le_add_right _ _
  have hNotState : tally.val ≠ n + 2 := by
    change n + 4 ≠ n + 2
    omega
  have hNotRequest : tally.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) := by
    change n + 4 ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1)
    omega
  have hBlank := ready.blank_at tally hOutside hNotState hNotRequest
  have hOrigin : c.tapes.workTapePos tally = 0 := by
    apply ready.origin_at tally hOutside
    · change n + 4 ≠ n + 8 + (k + 1)
      omega
    · change n + 4 ≠ n + 8 + (k + 1 + 1) + (q + 1)
      omega
  refine ⟨⟨hOrigin, ?_⟩, Function.update_self ..⟩
  have hClear : clearLayerControllerTally tally entry = c := by
    refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl ?_ rfl rfl) rfl
    change Function.update
      (Function.update c.tapes.workTapes tally (tapeOfList (encLayerControllerTally (some none))))
      tally (tapeOfList []) = c.tapes.workTapes
    rw [Function.update_idem, ← hBlank, Function.update_eq_self]
  change CompiledLayerControllerWorkspace k q layout marker width
    (clearLayerControllerTally tally entry) ⟨context, none⟩
  rw [hClear]
  exact ready

/-- Exhaustive enumeration of the fixed-width Justesen seeds has polynomial length
when the gate-count family is polynomially bounded. -/
private theorem compiledLayerSeedCount_polynomiallyBounded (count : ℕ → ℕ)
    (hCount : Cslib.PolynomiallyBounded count) :
    Cslib.PolynomiallyBounded
      (fun n => 2 ^ (Cslib.Code.JustesenFamily.codeLength (count n) 0)) := by
  let factor := 268435456
  have hBound := ((Cslib.PolynomiallyBounded.const 2).mul
    (hCount.add (Cslib.PolynomiallyBounded.const 1))).pow factor
  apply hBound.mono_of_le
  intro n
  calc
    2 ^ (Cslib.Code.JustesenFamily.codeLength (count n) 0)
       ≤ 2 ^ (factor * ((count n).log2 + 1)) :=
      Nat.pow_le_pow_right (by decide) (justesenLength_le_natLog (count n))
    _ = (2 ^ ((count n).log2 + 1)) ^ factor := by rw [Nat.mul_comm factor, Nat.pow_mul]
    _ ≤ (2 * (count n + 1)) ^ factor :=
      Nat.pow_le_pow_left (Nat.two_pow_log2_succ_le (count n)) factor

/-- Prefixing a fixed deterministic preparation preserves the selected trace and all
completed outcomes, with the sum of the phase clocks and a common head bound. -/
private theorem prepareThenRun {m : ℕ} {S P Q : Type}
    (prepare : CountingAuxPDA m Bool Bool P) (run : CountingAuxPDA m Bool Bool Q)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (ready : AuxPDA.Cfg m Bool Bool P input)
    (firstClock secondClock radius : ℕ) (before : List ℕ)
    (hDet : ∀ c : AuxPDA.Cfg m Bool Bool P input, (prepare.actions c).length ≤ 1)
    (hPrep : prepare.HaltsWithin firstClock (Sequential.start prepare cfg))
    (hReady : prepare.runBranch (Sequential.start prepare cfg) before = some ready)
    (hStop : ready.Halted)
    (hRun : run.HaltsWithin secondClock (Sequential.start run ready))
    (selected : AuxPDA.Cfg m Bool Bool Unit input → Bool)
    (hUnique : ∃! tr, ∃ out, run.runBranch (Sequential.start run ready) tr = some out ∧
      out.Halted ∧ selected (layerExitDataOnly out) = true)
    (hFirst : ∀ tr out, prepare.runBranch (Sequential.start prepare cfg) tr = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ))
    (hSecond : ∀ tr out, run.runBranch (Sequential.start run ready) tr = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let machine := prepare.seq run
    let start := Sequential.start machine cfg
    machine.HaltsWithin (firstClock + secondClock) start ∧
    (∃! tr, ∃ out, machine.runBranch start tr = some out ∧ out.Halted ∧
      selected (layerExitDataOnly out) = true) ∧
    (∀ trace out, machine.runBranch start trace = some out → out.Halted →
      ∃ tail result, run.runBranch (Sequential.start run ready) tail = some result ∧
        result.Halted ∧ out = Sequential.right result) ∧
    ∀ trace out, machine.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  intro machine start
  let first := Sequential.start prepare cfg
  have hEntry : start = Sequential.left run first :=
    Sequential.start_seq prepare run _
  have hFixed tr mid (hr : prepare.runBranch first tr = some mid) (hh : mid.Halted) :
      tr = before ∧ mid = ready := by
    have ht := runBranch_unique_of_actions_length_le_one prepare hDet hr hReady hh hStop
    rw [ht, hReady, Option.some.injEq] at hr
    exact ⟨ht, hr.symm⟩
  have hSplit trace out (hr : machine.runBranch start trace = some out) (hh : out.Halted) :
      ∃ tail result, trace = before ++ tail ∧
        run.runBranch (Sequential.start run ready) tail = some result ∧
        result.Halted ∧ out = Sequential.right result := by
    rw [hEntry] at hr
    obtain ⟨suffix, reached, hTrace, hTail, hHalt, hOut⟩ :=
      (Sequential.runBranch_eq_some_iff_halted_after_deterministic_first prepare run hDet
        hReady hStop out hh trace).mp hr
    exact ⟨suffix, reached, hTrace, hTail, hHalt, hOut.symm⟩
  obtain ⟨tail, ⟨last, hl, hend, hSelected⟩, hOnly⟩ := hUnique
  refine ⟨?_, ⟨before ++ tail, ⟨Sequential.right last, ?_, ?_, hSelected⟩, ?_⟩, ?_, ?_⟩
  · rw [hEntry]
    exact Sequential.haltsWithin_left_of_deterministic_first prepare run hDet hPrep
      hReady hStop hRun
  · rw [hEntry]
    exact Sequential.runBranch_append prepare run hReady hStop hl
  · exact Option.map_eq_none_iff.mpr hend
  · rintro trace ⟨out, hr, hh, hs⟩
    obtain ⟨suffix, reached, hTrace, hTail, hHalt, rfl⟩ := hSplit trace out hr hh
    exact hTrace.trans (congrArg (before ++ ·) (hOnly suffix ⟨reached, hTail, hHalt, hs⟩))
  · intro trace out hr hh
    obtain ⟨suffix, reached, _, hTail, hHalt, hOut⟩ := hSplit trace out hr hh
    exact ⟨suffix, reached, hTail, hHalt, hOut⟩
  · intro trace out hr
    rw [hEntry] at hr
    apply Sequential.runBranch_workTapePos prepare run first
      (P := fun pos => ∀ i, |pos i| ≤ (radius : ℤ)) hFirst ?_ hr
    intro setupTrace mid hp hh suffix reached hs
    rw [(hFixed setupTrace mid hp hh).2] at hs
    exact hSecond suffix reached hs

open AuxPDA AuxPDACompiler Cslib.Code.JustesenFamily Classical in
/-- Search the seeds in binary order. Stop at a min-isolating seed and publish the verdict.
A failed replay rejects and a selected tie is the only result that advances the search. -/
private theorem exists_compiledSeedSearch {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) (acceptOn : Bool) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let N (n : ℕ) := compiledGateCount mStack mState k n (s n) (t n)
    let C (a : A) := compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))
    ∃ (core capacity kCmd kReply aBank vBank : ℕ) (layout : ReplayVisitLayout core)
      (markerFactor : ℕ),
      let m := controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) kCmd kReply
      ∃ (Control : Type) (machine : CountingAuxPDA (layerExitTapeCount m aBank vBank)
        Bool Bool Control) (clock : ℕ → ℕ) (spaceFactor : ℕ),
        Finite Control ∧ Cslib.PolynomiallyBounded clock ∧
        ∀ a : A,
          let marker := layerSweepResetMarker markerFactor (n a)
          let marks := 2 * compiledRounds (t (n a)) + 3
          let flag := layerExitFlag m aBank vBank
          let cold := coldSeedControllerEntry (input := encA a) (capacity := capacity)
            kCmd kReply layout marker (coldSeedRequest (N (n a)))
          let start := Sequential.start machine (padLayerExit aBank vBank cold [false] marks 0)
          let result := decide ((C a).Eval
            (compiledOutputGate mStack mState k (n a) (s (n a)) (t (n a))))
          machine.HaltsWithin (clock (n a)) start ∧
          (∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
            layerExitSelected flag out = true) ∧
          (∀ trace out, machine.runBranch start trace = some out → out.Halted →
            (layerExitSelected flag out = true → out.tapes.output = [result == acceptOn]) ∧
            (layerExitSelected flag out = false → out.tapes.output ≠ [true])) ∧
          ∀ trace out, machine.runBranch start trace = some out →
            ∀ i, |out.tapes.workTapePos i| ≤ (spaceFactor * ((n a).log2 + 1) : ℕ) := by
  classical
  intro n s t N C
  let depth := depthConstant timeFactor timeDegree
  let cap (n : ℕ) := compiledLayerWeightBound (N n) depth
  obtain ⟨core, capacity, kCmd, kReply, aBank, vBank, layout, markerFactor, workspaceFactor,
    Sweep, sweep, sweepClock, sweepSpace, retry, hFinite, hClock, hSweep⟩ :=
    exists_compiledLayerSeedLoop (encA := encA) M eStack eState spaceWindow timeFactor timeDegree
      acceptOn
  let nested := core + 2 + 4 + capacity + 1 + 1
  let m := controllerTapeCount nested kCmd kReply
  let kWork := layerExitTapeCount m aBank vBank
  let flag := layerExitFlag m aBank vBank
  let body := retry.machine.seq sweep
  let guard : Option Bool → (Fin kWork → Option Bool) → Option Bool → Bool :=
    fun _ words _ => words flag == some false
  let machine := body.repeatWhile guard
  let attempts (n : ℕ) := 2 ^ codeLength (N n) 0
  let clock (n : ℕ) := attempts n * (retry.clock n + sweepClock n + 1) + 1
  let spaceFactor := retry.radiusFactor + sweepSpace
  let const := Cslib.PolynomiallyBounded.const
  have hN : Cslib.PolynomiallyBounded N :=
    compileAuxPDA_gateCount_polynomiallyBounded mStack mState k spaceWindow timeFactor timeDegree
  have hAttempts : Cslib.PolynomiallyBounded attempts :=
    compiledLayerSeedCount_polynomiallyBounded N hN
  have hBounded : Cslib.PolynomiallyBounded clock :=
    (hAttempts.mul ((retry.clock_poly.add hClock).add (const 1))).add (const 1)
  let _ : Finite Sweep := hFinite
  let _ : Finite retry.State := retry.finite
  refine ⟨core, capacity, kCmd, kReply, aBank, vBank, layout, markerFactor,
    Option (retry.State ⊕ Sweep), machine, clock, spaceFactor, inferInstance, hBounded, ?_⟩
  intro a marker marks _ cold start result
  let width := workspaceFactor * ((n a).log2 + 1)
  let L := (n a).log2 + 1
  let radius := spaceFactor * L
  let Seed := Fin (attempts (n a))
  let seed (i : Seed) := (Cslib.BitString.equivFin (codeLength (N (n a)) 0)).symm i
  let weight (i : Seed) := (C a).generatedGateWeight (seed i)
  let request (i : Seed) (lvl : ℕ) :=
    minimumLayerRequest (N (n a)) (List.ofFn (seed i)) lvl (minimumLayerTally (C a) (weight i) lvl)
  let good (i : Seed) := (C a).IsMinIsolating (weight i)
  let Base := AuxPDA.Cfg m Bool Bool Unit (encA a)
  let Raw := AuxPDA.Cfg kWork Bool Bool Unit (encA a)
  let Controlled := AuxPDA.Cfg kWork Bool Bool (retry.State ⊕ Sweep) (encA a)
  let tally := controllerRouteBlock nested kCmd kReply 4
  let completion (c : Base) (context : LayerSweepRequest) : Prop :=
    CompiledLayerControllerCompletion (capacity := capacity) (k := kCmd) (q := kReply)
      layout marker width c context
  let ready (cfg : Controlled) (i : Seed) :=
    ∃ (visited : ℕ) (context : LayerSweepRequest) (base : Base),
      visited ≤ marks ∧ SeedPacketFits (N (n a)) (cap (n a)) (marks + 1) context ∧
      layerExitDataOnly cfg = padLayerExit aBank vBank base [false] marks visited ∧
      completion base context ∧
      base.tapes.workTapes tally = tapeOfList (encLayerControllerTally (some none)) ∧
      nextSeedRequest context = request i 0
  obtain ⟨value, hValue⟩ :=
    compileAuxPDA_exists_minIsolating_seed M eStack eState (encA a) (s (n a)) (t (n a))
  let equiv := Cslib.BitString.equivFin (codeLength (N (n a)) 0)
  let best : Seed := equiv value
  have hBest : good best := by
    change (C a).IsMinIsolating ((C a).generatedGateWeight (equiv.symm (equiv value)))
    rw [equiv.symm_apply_apply]
    exact hValue
  let active (cfg : Controlled) (r : ℕ) :=
    ∃ (i : Seed), i ≤ best ∧ ready cfg i ∧ r = best.val + 1 - i.val
  let selected : Raw → Bool := layerExitSelected flag
  let done (out : Raw) : Prop := out.tapes.output = [result == acceptOn]
  have hBase (i : Seed) := compiledBaseLayer_minimumTally M eStack eState (encA a)
    (s (n a)) (t (n a)) (seed i)
  have hWord (i : Seed) : List.ofFn (seed i) =
      Cslib.BitString.lowBits (codeLength (N (n a)) 0) i.val :=
    (Cslib.BitString.lowBits_eq_ofFn_equivFin_symm _ i).symm
  have hReq (i : Seed) : request i 0 =
      ⟨N (n a), 0, 0, Cslib.BitString.lowBits (codeLength (N (n a)) 0) i.val, 1, 0⟩ := by
    unfold request minimumLayerRequest
    rw [(hBase i).1, hWord]
  have hTree (i : Seed) (level : ℕ) (g : LayerGate (C a) level) (p : ProofTree (C a) g.val) :
      p.weight (weight i) ≤ cap (n a) :=
    compiledProofTree_weight_le M eStack eState (encA a) _ timeFactor timeDegree (seed i) p
  have hFits (i : Seed) (level : ℕ) (hl : level ≤ marks) :
      SeedPacketFits (N (n a)) (cap (n a)) (marks + 1) (request i level) := by
    let ref := LayerTranscript.minimum (C a) level (weight i)
    obtain ⟨hc, hw⟩ := ref.tally_bounds (weight i) (cap (n a)) (hTree i level)
    refine ⟨le_rfl, hl.trans (Nat.le_succ _), Nat.zero_le _, ?_, hc,
      hw.trans (Nat.mul_le_mul_left _ (by omega))⟩
    unfold request minimumLayerRequest
    simpa only [List.length_ofFn] using (le_rfl : codeLength (N (n a)) 0 ≤ _)
  have hGuard (cfg : Controlled) (r : ℕ) (h : active cfg r) :
      Loop.test guard cfg = true ∧ 0 < r := by
    obtain ⟨i, hi, ⟨visited, context, base, _, _, he, _, _, _⟩, rfl⟩ := h
    have eq := congrArg (fun c => c.tapes.workTapeSymbols flag) he
    change cfg.tapes.workTapeSymbols flag = _ at eq
    rw [padLayerExit_flagSymbol] at eq
    have hFlag : cfg.tapes.workTapeSymbols flag = some false := eq
    refine ⟨?_, by have : i.val ≤ best.val := hi; omega⟩
    change (cfg.tapes.workTapeSymbols flag == some false) = true
    rw [hFlag]
    rfl
  have hSelected (cfg : Controlled) (h : Loop.test guard cfg = true) :
      selected (layerExitDataOnly cfg) = true := by
    have hv : cfg.tapes.workTapeSymbols flag = some false := beq_iff_eq.mp h
    change ((cfg.tapes.workTapeSymbols flag).isSome ||
      (cfg.tapes.workTapes flag 0 == some true)) = true
    simp only [hv, Option.isSome_some, Bool.true_or]
  let entry : Controlled :=
    ⟨(padLayerExit aBank vBank cold [false] marks 0).tapes.withState none, cold.stack⟩
  have hStart : start = Loop.check entry := by
    refine AuxPDA.Cfg.ext (Turing.Cfg.ext ?_ rfl rfl rfl rfl) rfl
    change some machine.q₀ = some none
    simp only [machine, repeatWhile_q₀]
  have hCold : ready entry (⟨0, Nat.two_pow_pos _⟩ : Seed) := by
    obtain ⟨hComplete, hTally⟩ := coldSeedControllerEntry_complete (input := encA a)
      (capacity := capacity) kCmd kReply layout marker (coldSeedRequest (N (n a))) width
    refine ⟨0, coldSeedRequest (N (n a)), cold, Nat.zero_le _, ?_, rfl, hComplete, hTally, ?_⟩
    · refine ⟨le_rfl, Nat.zero_le _, ?_, ?_, Nat.zero_le _, Nat.zero_le _⟩
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · simp [coldSeedRequest]
    · rw [hReq]
      simp [nextSeedRequest, coldSeedRequest]
  have hEntry : active entry (best.val + 1) :=
    ⟨⟨0, Nat.two_pow_pos _⟩, Nat.zero_le _, hCold, rfl⟩
  have hLoop := selectedCountdownLoop body guard selected done active
    (retry.clock (n a) + sweepClock (n a)) radius hGuard hSelected
  have hRun := hLoop (by
    intro cfg r h
    obtain ⟨i, hi, ⟨visited, context, base, hV, hPacket, he, hComplete, hTally, hContext⟩, rfl⟩ := h
    have hStartRound : Loop.enter body cfg =
        Sequential.start body (padLayerExit aBank vBank base [false] marks visited) :=
      congrArg (Sequential.start body) he
    rw [hStartRound]
    obtain ⟨hPrep, ⟨before, next, hReady, hRun⟩, hPrepHeads⟩ :=
      retry.run a visited context hV hPacket base hComplete hTally
    rw [hContext] at hReady
    let prepared := padLayerExit aBank vBank next [true] marks 0
    let mid : AuxPDA.Cfg kWork Bool Bool retry.State (encA a) :=
      ⟨prepared.tapes.withState none, prepared.stack⟩
    obtain ⟨hSweepTime, hUnique, hOutcome, hSweepHeads⟩ :=
      hSweep a (seed i) next hReady (hBase i).2
    obtain ⟨hTime, hUniq, hSplit, hSpace⟩ :=
      prepareThenRun retry.machine sweep (padLayerExit aBank vBank base [false] marks visited) mid
        (retry.clock (n a)) (sweepClock (n a)) radius before retry.deterministic hPrep hRun
        rfl hSweepTime selected hUnique
        (fun tr out hr j => (hPrepHeads tr out hr j).trans
          (Int.ofNat_le.mpr (Nat.mul_le_mul_right L (Nat.le_add_right _ _))))
        (fun tr out hr j => (hSweepHeads tr out hr j).trans
          (Int.ofNat_le.mpr (Nat.mul_le_mul_right L (Nat.le_add_left _ _))))
    refine ⟨hTime, hUniq, ?_, hSpace⟩
    intro tr out hr hh
    obtain ⟨after, last, hAfter, hHalt, rfl⟩ := hSplit tr out hr hh
    obtain ⟨hDone, hReject⟩ := hOutcome after last hAfter hHalt
    refine ⟨?_, hReject⟩
    intro hTag
    rcases hDone hTag with ⟨lvl, hLvl, hTie, old, hout, hOld, hTagTape⟩ | ⟨_, hBit, hFlag, _⟩
    · have hNot : ¬ good i := by
        intro hg
        exact hTie fun g => hg g.val
      have hLt : i.val < best.val := by
        have hle : i.val ≤ best.val := hi
        by_contra h
        have he : i = best := Fin.ext (by omega)
        exact hNot (he.symm ▸ hBest)
      have hNext : i.val + 1 < attempts (n a) := (Nat.succ_le_of_lt hLt).trans_lt best.isLt
      let j : Seed := ⟨i.val + 1, hNext⟩
      have hw := congrArg (fun c => c.tapes.workTapeSymbols flag) hout
      change last.tapes.workTapeSymbols flag = _ at hw
      rw [padLayerExit_flagSymbol] at hw
      have hGo : Loop.test guard (Sequential.right (First := retry.State) last) = true := by
        change (last.tapes.workTapeSymbols flag == some false) = true
        rw [show last.tapes.workTapeSymbols flag = some false from hw]
        rfl
      rw [ite_eq_left hGo]
      have hUpdate : nextSeedRequest (request i lvl) = request j 0 := by
        rw [hReq]
        exact nextSeedRequest_increment_of_lt (request i lvl) rfl (hWord i) hNext
      refine ⟨best.val + 1 - j.val, ?_, j, ?_,
        ⟨lvl, request i lvl, old, hLvl, hFits i lvl hLvl, hout, hOld, hTagTape, hUpdate⟩, rfl⟩
      · change best.val + 1 - (i.val + 1) < best.val + 1 - i.val
        omega
      · exact Nat.succ_le_of_lt hLt
    · have hStop : Loop.test guard (Sequential.right (First := retry.State) last) = false := by
        change (last.tapes.workTapeSymbols flag == some false) = false
        rw [hFlag]
        rfl
      rw [ite_eq_right (by simp [hStop])]
      exact hBit) entry (best.val + 1) hEntry
  rw [hStart]
  obtain ⟨hTime, hUnique, hResult, hHeads⟩ := hRun
  refine ⟨hTime.mono ?_, hUnique, hResult, hHeads⟩
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt best.isLt)) _

private def replaceWorkWord {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (slot : Fin m) (word : List Bool) :=
  { cfg with tapes := { cfg.tapes with
    workTapes := Function.update cfg.tapes.workTapes slot (tapeOfList word) } }

private theorem replaceWorkWord_embed {m n : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (e : Fin m ↪ Fin n)
    (cells : Fin n → ℤ → Option Bool) (heads : Fin n → ℤ)
    (slot : Fin m) (word : List Bool) :
    (replaceWorkWord cfg slot word).embedTapes e cells heads =
      replaceWorkWord (cfg.embedTapes e cells heads) (e slot) word := by
  exact AuxPDA.Cfg.ext
    (Cfg.ext rfl rfl (embed_workTapes_replace e cfg.tapes (replaceWorkWord cfg slot word).tapes
      cells heads slot (tapeOfList word) rfl) rfl rfl) rfl

private theorem replaceWorkWord_embed_outside {m n : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (e : Fin m ↪ Fin n)
    (cells : Fin n → ℤ → Option Bool) (heads : Fin n → ℤ)
    (slot : Fin n) (word : List Bool) (hSlot : slot ∉ Set.range e) :
    cfg.embedTapes e (Function.update cells slot (tapeOfList word)) heads =
      replaceWorkWord (cfg.embedTapes e cells heads) slot word := by
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl) rfl
  change (embed e cfg.tapes (Function.update cells slot (tapeOfList word)) heads).workTapes i =
    Function.update (embed e cfg.tapes cells heads).workTapes slot (tapeOfList word) i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    have ho : e j ≠ slot := fun h => hSlot ⟨j, h⟩
    rw [embed_workTapes_embed, Function.update_of_ne ho, embed_workTapes_embed]
  · rw [embed_workTapes_of_notMem_range _ _ _ _ hi]
    by_cases hj : i = slot
    · rw [hj, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj,
        embed_workTapes_of_notMem_range _ _ _ _ hi]

private theorem compiledLayerControllerEntry_replaceContext {core capacity : ℕ}
    (k q : ℕ) (layout : ReplayVisitLayout core) (marker : List Bool)
    (old next : LayerSweepRequest) :
    let n := core + 2 + 4 + capacity + 1 + 1
    compiledLayerControllerEntry (input := input) (capacity := capacity) k q layout marker
      ⟨next, none⟩ =
      replaceWorkWord (compiledLayerControllerEntry (capacity := capacity) k q layout marker
        ⟨old, none⟩) (controllerExtraBlock n k q 0) (encLayerSweepRequest next) := by
  intro n
  let pad := controllerSweepPad n k q
  let tape := controllerExtraBlock n k q 0
  let word (r : LayerSweepRequest) :=
    tapeOfList ∘ controllerOuterWord (n := n) (k := k) (q := q) ⟨r, none⟩
  let base := appendLayerTallyTape (layerSweepLoadEntry (input := input)
    (capacity := capacity) layout (fun _ => [])) marker
  have hOutside : tape ∉ Set.range pad := controllerSweepPad_notMem (by
    change n ≤ n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0
    omega)
  have hw : word next =
      Function.update (word old) tape (tapeOfList (encLayerSweepRequest next)) := by
    funext i
    change tapeOfList (if i.val = n + 2 then _ else if
      i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) then _ else []) = _
    by_cases hi : i = tape
    · subst i
      have hn : tape.val ≠ n + 2 := by
        change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0 ≠ n + 2
        omega
      have hv : tape.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) := rfl
      rw [Function.update_self, ite_eq_right hn, ite_eq_left hv]
    · rw [Function.update_of_ne hi]
      have hn : i.val ≠ n + 8 + (k + 1 + 1) + (q + 1 + 1) := fun h => hi (Fin.ext h)
      change tapeOfList (if i.val = n + 2 then _ else if
        i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) then encLayerSweepRequest next else []) =
        tapeOfList (if i.val = n + 2 then _ else if
          i.val = n + 8 + (k + 1 + 1) + (q + 1 + 1) then encLayerSweepRequest old else [])
      rw [ite_eq_right hn, ite_eq_right hn]
  change base.embedTapes pad (word next) _ = _
  rw [hw]
  exact replaceWorkWord_embed_outside base pad _ _ tape _ hOutside

private theorem replaceWorkWord_comm {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) {i j : Fin m} (hi : i ≠ j)
    (first second : List Bool) :
    replaceWorkWord (replaceWorkWord cfg i first) j second =
      replaceWorkWord (replaceWorkWord cfg j second) i first := by
  exact AuxPDA.Cfg.ext (Cfg.ext rfl rfl (Function.update_comm hi _ _ _) rfl rfl) rfl

private theorem appendLayerTallyTape_replaceWord {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (old next : List Bool) :
    appendLayerTallyTape cfg next =
      replaceWorkWord (appendLayerTallyTape cfg old) (Fin.last m) next := by
  refine AuxPDA.Cfg.ext (Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl) rfl
  change (appendLayerTallyTape cfg next).tapes.workTapes i =
    Function.update (appendLayerTallyTape cfg old).tapes.workTapes (Fin.last m) (tapeOfList next) i
  cases i using Fin.lastCases with
  | last =>
    rw [Function.update_self]
    exact (appendLayerTallyTape_last cfg next).1
  | cast i =>
    change (appendLayerTallyTape cfg next).tapes.workTapes (layerAppendEmbedding m i) =
      Function.update (appendLayerTallyTape cfg old).tapes.workTapes (Fin.last m) (tapeOfList next)
        (layerAppendEmbedding m i)
    have hOff : layerAppendEmbedding m i ≠ Fin.last m := Fin.castSucc_ne_last i
    rw [Function.update_of_ne hOff]
    exact (embed_workTapes_embed (layerAppendEmbedding m) cfg.tapes _ _ i).trans
      (embed_workTapes_embed (layerAppendEmbedding m) cfg.tapes _ _ i).symm

private theorem compiledLayerControllerEntry_replaceMarker {core capacity : ℕ}
    (k q : ℕ) (layout : ReplayVisitLayout core) (old next : List Bool)
    (regs : LayerControllerRegisters) :
    let n := core + 2 + 4 + capacity + 1 + 1
    compiledLayerControllerEntry (input := input) (capacity := capacity) k q layout next regs =
      replaceWorkWord (compiledLayerControllerEntry (capacity := capacity) k q layout old regs)
        (controllerSweepPad n k q (Fin.last (core + 2 + 4 + capacity + 1))) next := by
  intro n
  let base := layerSweepLoadEntry (input := input) (capacity := capacity) layout (fun _ => [])
  let e := controllerSweepPad n k q
  let words := tapeOfList ∘ controllerOuterWord (n := n) (k := k) (q := q) regs
  let heads := controllerOuterHead (n := n) (k := k) (q := q)
  change (appendLayerTallyTape base next).embedTapes e words heads =
    replaceWorkWord ((appendLayerTallyTape base old).embedTapes e words heads) _ next
  rw [appendLayerTallyTape_replaceWord base old next]
  exact replaceWorkWord_embed _ e words heads _ _

private theorem padLayerExit_replaceBaseWord {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (tape : Fin m) (word flag : List Bool)
    (marks level : ℕ) :
    padLayerExit a b (replaceWorkWord cfg tape word) flag marks level =
      replaceWorkWord (padLayerExit a b cfg flag marks level)
        (layerExitBasePad m a b tape) word := by
  let adv := layerExitAdvancePad m a b
  let pad := layerAdvancePad m a
  let cells := layerExitScratchCells m a b flag marks
  let heads := layerExitScratchHeads m a b level
  have hi : padLayerAdvance a (replaceWorkWord cfg tape word) =
      replaceWorkWord (padLayerAdvance a cfg) (pad tape) word :=
    replaceWorkWord_embed _ _ _ _ _ _
  change (padLayerAdvance a (replaceWorkWord cfg tape word)).embedTapes adv cells heads = _
  rw [hi]
  exact replaceWorkWord_embed _ adv cells heads _ _

private theorem padLayerExit_replaceMarkerWord {m : ℕ} {S : Type} (a b : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (marks₁ marks₂ level : ℕ) :
    padLayerExit a b cfg word marks₂ level =
      replaceWorkWord (padLayerExit a b cfg word marks₁ level)
        (layerExitMarker m a b) (List.replicate marks₂ true) := by
  let e := layerExitAdvancePad m a b
  let marker := layerExitMarker m a b
  let flag := layerExitFlag m a b
  let base := padLayerAdvance a cfg
  let words (marks : ℕ) (i : Fin (layerExitTapeCount m a b)) :=
    if i = flag then tapeOfList word
    else if i = marker then tapeOfList (List.replicate marks true)
    else fun _ => none
  have he : words marks₂ = Function.update (words marks₁) marker
      (tapeOfList (List.replicate marks₂ true)) := by
    funext i
    by_cases hi : i = marker
    · subst i
      simp [words, marker, flag, (layerExitFlag_ne_marker m a b).symm]
    · rw [Function.update_of_ne hi]
      unfold words
      rw [ite_eq_right hi, ite_eq_right hi]
  change base.embedTapes e (words marks₂) _ = _
  rw [he]
  exact replaceWorkWord_embed_outside _ _ _ _ _ _ (layerExitMarker_outside m a b)

private def seedBootContextTape (n k q a b : ℕ) :
    Fin (layerExitTapeCount (controllerTapeCount n k q) a b) :=
  layerExitBasePad (controllerTapeCount n k q) a b (controllerExtraBlock n k q 0)

private def seedBootSweepTape (core capacity k q a b : ℕ) :
    Fin (layerExitTapeCount (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) a b) :=
  let n := core + 2 + 4 + capacity + 1 + 1
  layerExitBasePad (controllerTapeCount n k q) a b
    (controllerSweepPad n k q (Fin.last (core + 2 + 4 + capacity + 1)))

private theorem seedBootContextTape_ne_sweepTape (core capacity k q a b : ℕ) :
    seedBootContextTape (core + 2 + 4 + capacity + 1 + 1) k q a b ≠
      seedBootSweepTape core capacity k q a b := by
  intro he
  let n := core + 2 + 4 + capacity + 1 + 1
  have h := (layerExitBasePad (controllerTapeCount n k q) a b).injective he
  have hv := congrArg Fin.val h
  change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0 = core + 2 + 4 + capacity + 1 at hv
  omega

private theorem seedBootLayerMarker_ne_base (n k q a b : ℕ)
    (slot : Fin (controllerTapeCount n k q)) :
    layerExitMarker (controllerTapeCount n k q) a b ≠
      layerExitBasePad (controllerTapeCount n k q) a b slot := fun h =>
  layerExitMarker_outside (controllerTapeCount n k q) a b
    ⟨layerAdvancePad (controllerTapeCount n k q) a slot, h.symm⟩

private theorem replaceWorkWord_same {m : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (slot : Fin m) (old next : List Bool) :
    replaceWorkWord (replaceWorkWord cfg slot old) slot next = replaceWorkWord cfg slot next := by
  unfold replaceWorkWord
  rw [Function.update_idem]

private theorem coldSeedControllerEntry_replace_fields {core capacity : ℕ} (k q : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (old next : LayerSweepRequest) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let reset := controllerSweepPad n k q (Fin.last (core + 2 + 4 + capacity + 1))
    let ctx := controllerExtraBlock n k q 0
    coldSeedControllerEntry (input := input) (capacity := capacity) k q layout marker next =
      replaceWorkWord
        (replaceWorkWord (coldSeedControllerEntry (capacity := capacity) k q layout [] old)
          ctx (encLayerSweepRequest next)) reset marker := by
  intro n reset ctx
  let tally := controllerRouteBlock n k q 4
  let tag := encLayerControllerTally (some none)
  have hReset : reset ≠ tally := by
    intro he
    have hv := congrArg Fin.val he
    change core + 2 + 4 + capacity + 1 = n + 4 at hv
    omega
  have hCtx : ctx ≠ tally := by
    intro he
    have hv := congrArg Fin.val he
    change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0 = n + 4 at hv
    omega
  let entry (marker : List Bool) (r : LayerSweepRequest) :=
    compiledLayerControllerEntry (input := input) (capacity := capacity) k q layout marker ⟨r, none⟩
  have hMarker : entry marker next = replaceWorkWord (entry [] next) reset marker :=
    compiledLayerControllerEntry_replaceMarker k q layout [] marker ⟨next, none⟩
  have hContext : entry [] next = replaceWorkWord (entry [] old) ctx (encLayerSweepRequest next) :=
    compiledLayerControllerEntry_replaceContext k q layout [] old next
  change replaceWorkWord (entry marker next) tally tag = _
  rw [hMarker, hContext, replaceWorkWord_comm _ hReset, replaceWorkWord_comm _ hCtx]
  rfl

private noncomputable def emptyColdSeedEntry {core capacity : ℕ} (k q a b : ℕ)
    (layout : ReplayVisitLayout core) :
    AuxPDA.Cfg (layerExitTapeCount (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q) a b)
      Bool Bool Unit input :=
  replaceWorkWord (padLayerExit a b
    (coldSeedControllerEntry (input := input) (capacity := capacity)
      k q layout [] ⟨0, 0, 0, [], 0, 0⟩) [false] 0 0)
    (seedBootContextTape (core + 2 + 4 + capacity + 1 + 1) k q a b) []

private theorem emptyColdSeedEntry_fill {core capacity : ℕ} (k q a b : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (request : LayerSweepRequest)
    (marks : ℕ) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let ctx := seedBootContextTape n k q a b
    let reset := seedBootSweepTape core capacity k q a b
    let progress := layerExitMarker (controllerTapeCount n k q) a b
    let empty := emptyColdSeedEntry (input := input) (capacity := capacity) k q a b layout
    padLayerExit a b (coldSeedControllerEntry (capacity := capacity) k q layout marker request)
      [false] marks 0 =
      replaceWorkWord (replaceWorkWord (replaceWorkWord empty ctx (encLayerSweepRequest request))
        reset marker) progress (List.replicate marks true) := by
  intro n ctx reset progress empty
  let first := padLayerExit a b
    (coldSeedControllerEntry (input := input) (capacity := capacity) k q layout []
      ⟨0, 0, 0, [], 0, 0⟩) [false] 0 0
  rw [padLayerExit_replaceMarkerWord a b _ [false] 0 marks 0]
  have hh := coldSeedControllerEntry_replace_fields (input := input) (capacity := capacity)
    k q layout marker ⟨0, 0, 0, [], 0, 0⟩ request
  rw [hh, padLayerExit_replaceBaseWord, padLayerExit_replaceBaseWord]
  change replaceWorkWord (replaceWorkWord (replaceWorkWord first ctx (encLayerSweepRequest request))
      reset marker) progress (List.replicate marks true) =
    replaceWorkWord
      (replaceWorkWord
        (replaceWorkWord (replaceWorkWord first ctx []) ctx (encLayerSweepRequest request))
        reset marker) progress (List.replicate marks true)
  rw [replaceWorkWord_same]

private theorem emptyColdSeedEntry_ready {core capacity : ℕ} (k q a b : ℕ)
    (layout : ReplayVisitLayout core) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let m := controllerTapeCount n k q
    let ctx := seedBootContextTape n k q a b
    let reset := seedBootSweepTape core capacity k q a b
    let progress := layerExitMarker m a b
    let empty := emptyColdSeedEntry (input := input) (capacity := capacity) k q a b layout
    empty.tapes.inputPos = 0 ∧
    ∀ i ∈ [ctx, reset, progress],
      empty.tapes.workTapes i = tapeOfList [] ∧ empty.tapes.workTapePos i = 0 := by
  intro n m ctx reset progress empty
  refine ⟨rfl, ?_⟩
  let r : LayerSweepRequest := ⟨0, 0, 0, [], 0, 0⟩
  let before := coldSeedControllerEntry (input := input) (capacity := capacity) k q layout [] r
  let base := padLayerExit a b before [false] 0 0
  let e := layerExitBasePad m a b
  let req := controllerExtraBlock n k q 0
  let sweep := controllerSweepPad n k q (Fin.last (core + 2 + 4 + capacity + 1))
  let tally := controllerRouteBlock n k q 4
  have hView := viewTapes_padLayerExit_base a b before [false] 0 0
  have hWord (j : Fin m) : base.tapes.workTapes (e j) = before.tapes.workTapes j :=
    congrArg (fun c => c.tapes.workTapes j) hView
  have hPos (j : Fin m) : base.tapes.workTapePos (e j) = before.tapes.workTapePos j :=
    congrArg (fun c => c.tapes.workTapePos j) hView
  have hReq : before.tapes.workTapePos req = 0 := by
    let rc := compiledLayerControllerEntry (input := input) (capacity := capacity)
      k q layout [] ⟨r, none⟩
    change rc.tapes.workTapePos req = 0
    have ready := compiledLayerControllerEntry_ready (input := input) (capacity := capacity)
      k q layout [] ⟨r, none⟩ 0
    apply ready.origin_at req
    · change n ≤ n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0
      omega
    · change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0 ≠ n + 8 + (k + 1)
      omega
    · change n + 8 + (k + 1 + 1) + (q + 1 + 1) + 0 ≠ n + 8 + (k + 1 + 1) + (q + 1)
      omega
  have hSweep :
      before.tapes.workTapes sweep = tapeOfList [] ∧ before.tapes.workTapePos sweep = 0 := by
    let rc := compiledLayerControllerEntry (input := input) (capacity := capacity)
      k q layout [] ⟨r, none⟩
    let inner := layerSweepLoadEntry (input := input) (capacity := capacity) layout (fun _ => [])
    let nested := appendLayerTallyTape inner []
    have hOff : sweep ≠ tally := by
      intro he
      have hv := congrArg Fin.val he
      change core + 2 + 4 + capacity + 1 = n + 4 at hv
      omega
    have hEq := appendLayerTallyTape_last inner []
    have hW : rc.tapes.workTapes sweep = tapeOfList [] :=
      (embed_workTapes_embed (controllerSweepPad n k q) nested.tapes _ _
        (Fin.last (core + 2 + 4 + capacity + 1))).trans hEq.1
    have hP : before.tapes.workTapePos sweep = 0 :=
      (embed_workTapePos_embed (controllerSweepPad n k q) nested.tapes
        (tapeOfList ∘ controllerOuterWord ⟨r, none⟩) controllerOuterHead
        (Fin.last (core + 2 + 4 + capacity + 1))).trans hEq.2
    refine ⟨?_, hP⟩
    change Function.update rc.tapes.workTapes tally _ sweep = _
    rw [Function.update_of_ne hOff]
    exact hW
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨Function.update_self .., (hPos req).trans hReq⟩
  · have hn := (seedBootContextTape_ne_sweepTape core capacity k q a b).symm
    change Function.update base.tapes.workTapes ctx (tapeOfList []) reset = _ ∧
      base.tapes.workTapePos reset = 0
    rw [Function.update_of_ne hn]
    exact ⟨(hWord sweep).trans hSweep.1, (hPos sweep).trans hSweep.2⟩
  · have hn : progress ≠ ctx := seedBootLayerMarker_ne_base n k q a b req
    change Function.update base.tapes.workTapes ctx (tapeOfList []) progress = _ ∧
      base.tapes.workTapePos progress = 0
    rw [Function.update_of_ne hn]
    exact padLayerExit_marker a b before [false] 0 0

private abbrev TapeWords {m : ℕ} {T : Type} (cfg : AuxPDA.Cfg m Bool Bool T input) :=
  ∀ i, ∃ word, cfg.tapes.workTapes i = tapeOfList word

private theorem TapeWords.embedTapes {m n : ℕ} {T : Type}
    {cfg : AuxPDA.Cfg m Bool Bool T input} (h : TapeWords cfg)
    (e : Fin m ↪ Fin n) (words : Fin n → List Bool) (heads : Fin n → ℤ) :
    TapeWords (cfg.embedTapes e (tapeOfList ∘ words) heads) := by
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    obtain ⟨word, hw⟩ := h j
    exact ⟨word, (embed_workTapes_embed e cfg.tapes _ _ j).trans hw⟩
  · exact ⟨words i, embed_workTapes_of_notMem_range e cfg.tapes _ _ hi⟩

private theorem initialCfg_tapeWords {core capacity : ℕ}
    (layout : ReplayVisitLayout core) (r : LayerSweepRequest) :
    TapeWords (r.initialCfg (input := input) (capacity := capacity) (S := Unit) layout) := by
  have hCore : TapeWords (initialReplayCfg (input := input) (S := Unit) layout r.limit r.seed) := by
    intro i
    exact ⟨_, rfl⟩
  have hScan : TapeWords
      (initialNativeLayerScan (input := input) (capacity := capacity) (S := Unit) layout
        r.limit r.level r.target r.seed) :=
    hCore.embedTapes _ _ _
  exact hScan.embedTapes _ _ _

private theorem coldSeedControllerEntry_tapeWords {core capacity : ℕ} (k q : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (r : LayerSweepRequest) :
    TapeWords (coldSeedControllerEntry (input := input) (capacity := capacity) k q
      layout marker r) := by
  let n := core + 2 + 4 + capacity + 1 + 1
  let data : LayerSweepRequest := ⟨0, 0, 0, [], 0, 0⟩
  have hLoad : TapeWords (layerSweepLoadEntry (input := input) (capacity := capacity)
      layout (fun _ => [])) := by
    intro i
    unfold layerSweepLoadEntry LayerSweepRequest.loadingCfg
    change ∃ word, (if h : ∃ j, layerSweepEntryDestination layout capacity j = i ∧ 0 ≤ j.val
      then tapeOfList [] else (data.initialCfg layout).tapes.workTapes i) = tapeOfList word
    split
    · exact ⟨[], rfl⟩
    · exact initialCfg_tapeWords layout data i
  have hNested : TapeWords (appendLayerTallyTape
      (layerSweepLoadEntry (input := input) (capacity := capacity) layout (fun _ => [])) marker) :=
    hLoad.embedTapes _ _ _
  have hBase : TapeWords (compiledLayerControllerEntry (input := input)
      (capacity := capacity) k q layout marker ⟨r, none⟩) :=
    hNested.embedTapes _ _ _
  intro i
  unfold coldSeedControllerEntry
  let base := compiledLayerControllerEntry (input := input) (capacity := capacity)
    k q layout marker ⟨r, none⟩
  change ∃ word, Function.update base.tapes.workTapes (controllerRouteBlock n k q 4)
    (tapeOfList (encLayerControllerTally (some none))) i = tapeOfList word
  by_cases hi : i = controllerRouteBlock n k q 4
  · subst i
    exact ⟨_, Function.update_self ..⟩
  · rw [Function.update_of_ne hi]
    exact hBase i

private theorem paddedColdSeedEntry_tapeWords {core capacity : ℕ} (k q a b : ℕ)
    (layout : ReplayVisitLayout core) (marker : List Bool) (r : LayerSweepRequest) (marks : ℕ) :
    TapeWords (padLayerExit a b
      (coldSeedControllerEntry (input := input) (capacity := capacity) k q layout marker r)
        [false] marks 0) := by
  have h := coldSeedControllerEntry_tapeWords (input := input) (capacity := capacity) k q
    layout marker r
  let m := controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) k q
  have hAdvance : TapeWords (padLayerAdvance a
      (coldSeedControllerEntry (input := input) (capacity := capacity) k q layout marker r)) := by
    simpa only [padLayerAdvance, Function.comp_def, tapeOfList_nil] using
      h.embedTapes (layerAdvancePad m a) (fun _ => [])
        (fun i => if i = layerAdvanceQuery m a (Fin.last (a + 1)) then 1 else 0)
  let words i :=
    if i = layerExitFlag m a b then [false]
    else if i = layerExitMarker m a b then List.replicate marks true
    else []
  intro i
  let cfg := padLayerAdvance a
    (coldSeedControllerEntry (input := input) (capacity := capacity) k q layout marker r)
  let e := layerExitAdvancePad m a b
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    obtain ⟨word, hw⟩ := hAdvance j
    exact ⟨word, (embed_workTapes_embed e cfg.tapes _ _ j).trans hw⟩
  · refine ⟨words i, (embed_workTapes_of_notMem_range e cfg.tapes _ _ hi).trans ?_⟩
    change (if i = layerExitFlag m a b then tapeOfList [false]
      else if i = layerExitMarker m a b then tapeOfList (List.replicate marks true)
      else fun _ => none) = tapeOfList (words i)
    by_cases hFlag : i = layerExitFlag m a b
    · simp only [words, ite_eq_left hFlag]
    · simp only [words, ite_eq_right hFlag]
      split <;> simp [tapeOfList_nil]

private abbrev bootScratchPad (m scratch : ℕ) : Fin m ↪ Fin (m + scratch) :=
  Fin.castLEEmb (Nat.le_add_right _ _)

private def bootScratchCfg {m : ℕ} {S : Type} (scratch : ℕ)
    (cfg : AuxPDA.Cfg m Bool Bool S input) :=
  cfg.embedTapes (bootScratchPad m scratch) (fun _ _ => none) (fun _ => 0)

private structure BootStage {m : ℕ} {State : Type}
    (phase : CountingAuxPDA m Bool Bool State) (source target : AuxPDA.Cfg m Bool Bool Unit input)
    (clock radius : ℕ) : Prop where
  time : phase.HaltsWithin clock (Sequential.start phase source)
  exactRun : ∃ trace, phase.runBranch (Sequential.start phase source) trace =
    some ⟨target.tapes.withState none, target.stack⟩
  heads : ∀ trace out, phase.runBranch (Sequential.start phase source) trace = some out →
    ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)

private def blankBootCfg (m : ℕ) : AuxPDA.Cfg m Bool Bool Unit input :=
  ⟨⟨none, 0, fun _ _ => none, fun _ => 0, []⟩, []⟩

private theorem emptyColdSeedEntry_tapeWords {core capacity : ℕ} (k q a b : ℕ)
    (layout : ReplayVisitLayout core) :
    TapeWords (emptyColdSeedEntry (input := input) (capacity := capacity) k q a b layout) := by
  let n := core + 2 + 4 + capacity + 1 + 1
  let ctx := seedBootContextTape n k q a b
  let dummy : LayerSweepRequest := ⟨0, 0, 0, [], 0, 0⟩
  let base := padLayerExit a b
    (coldSeedControllerEntry (input := input) (capacity := capacity) k q layout [] dummy)
    [false] 0 0
  have hWords := paddedColdSeedEntry_tapeWords (input := input) (capacity := capacity)
    k q a b layout [] dummy 0
  intro i
  change ∃ w, Function.update base.tapes.workTapes ctx (tapeOfList []) i = tapeOfList w
  by_cases hi : i = ctx
  · exact ⟨[], hi.symm ▸ Function.update_self ..⟩
  · rw [Function.update_of_ne hi]
    exact hWords i

/-- Install the input-independent part of the cold workspace using a finite deterministic
schedule. The three input-dependent words can then be written into their blank destinations. -/
private theorem exists_coldFixedStage {core capacity : ℕ} (k q a b scratch : ℕ)
    (layout : ReplayVisitLayout core) :
    let n := core + 2 + 4 + capacity + 1 + 1
    let m := layerExitTapeCount (controllerTapeCount n k q) a b
    ∃ (S : Type) (machine : CountingAuxPDA (m + scratch) Bool Bool S) (clock : ℕ),
      Finite S ∧
      (∀ {w : List Bool} (cfg : AuxPDA.Cfg _ Bool Bool S w), (machine.actions cfg).length ≤ 1) ∧
      ∀ w : List Bool, BootStage machine (blankBootCfg (input := w) (m + scratch))
        (bootScratchCfg scratch (emptyColdSeedEntry (capacity := capacity) k q a b layout))
          clock clock := by
  classical
  intro n m
  let ref := emptyColdSeedEntry (input := []) (capacity := capacity) k q a b layout
  have hWords : TapeWords ref := emptyColdSeedEntry_tapeWords k q a b layout
  let words (j : Fin m) := (hWords j).choose
  let heads := ref.tapes.workTapePos
  let tm := initializeFixedWorkTapes words heads
  let pad := bootScratchPad m scratch
  let whole := tm.extendTapes pad
  let machine := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic whole)
  let width := ∑ i, (words i).length
  let steps := ∑ i, (heads i - (width : ℤ)).natAbs
  let clock := width + steps + 1
  refine ⟨layerMachineState machine, machine, clock, inferInstance,
    fun _ => ofDeterministic_actions_length_le_one whole _, ?_⟩
  intro w
  let cfg := blankBootCfg (input := w) (m + scratch)
  let empty := emptyColdSeedEntry (input := w) (capacity := capacity) k q a b layout
  let dst := bootScratchCfg scratch empty
  let base := blankBootCfg (input := w) m
  have hRun := runsBetween_initializeFixedWorkTapes words heads base.tapes rfl
    (fun _ _ => rfl) (fun _ => rfl)
  let model : Cfg m Bool Unit w :=
    { base.tapes with
      state := none
      workTapes := fun j => tapeOfList (words j)
      workTapePos := heads }
  have target : model = empty.tapes := by
    refine Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl
    exact (hWords i).choose_spec.symm
  change RunsBetween tm base.tapes model clock (m * (width + steps + 2)) at hRun
  rw [target] at hRun
  have hView : viewCfg pad cfg.tapes = base.tapes := rfl
  rw [← hView] at hRun
  have hWide := hRun.extendTapes pad (c := cfg.tapes)
  have hExact : RunsBetween whole cfg.tapes dst.tapes clock
      (m * (width + steps + 2) + (m + scratch - m)) := hWide
  obtain ⟨hTime, ⟨before, hr, _⟩⟩ := deterministicAux_runBetween whole cfg dst.tapes hExact
  refine ⟨hTime, ⟨before, hr⟩, ?_⟩
  intro trace out hOut i
  have hb := abs_workTapePos_le_of_length_le hOut (r := 0) (fun j => by rfl)
    (hTime.length_le hOut) i
  simpa only [Nat.zero_add] using hb

/-- Run a work-word writer on a selected destination and blank scratch tapes. The enclosing
configuration keeps its stack, output, input position, and all other work tapes. -/
private theorem placeWordWriter {m k : ℕ} {S Q : Type}
    (writer : CountingAuxPDA (k + 1) Bool Bool Q) (e : Fin (k + 1) ↪ Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool S input) (word : List Bool) (clock radius : ℕ)
    (hInput : cfg.tapes.inputPos = 0)
    (hBlank : ∀ j, cfg.tapes.workTapes (e j) = tapeOfList [])
    (hZero : ∀ j, cfg.tapes.workTapePos (e j) = 0)
    (hHeads : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let start : AuxPDA.Cfg (k + 1) Bool Bool Q input :=
      ⟨wordsCfgAt input 0 (some writer.q₀) (fun _ => []) cfg.tapes.output, cfg.stack⟩
    let stop : AuxPDA.Cfg (k + 1) Bool Bool Q input :=
      ⟨wordsCfgAt input 0 none (Function.update (fun _ => []) (Fin.last k) word)
        cfg.tapes.output, cfg.stack⟩
    writer.HaltsWithin clock start →
    (∃ trace, writer.runBranch start trace = some stop) →
    (∀ trace out, writer.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    let phase := writer.extendTapes e
    let entry := Sequential.start phase cfg
    let target := { cfg.tapes.withState (none : Option Q) with
      workTapes := Function.update cfg.tapes.workTapes (e (Fin.last k)) (tapeOfList word) }
    phase.HaltsWithin clock entry ∧
    (∃ trace, phase.runBranch entry trace = some ⟨target, cfg.stack⟩) ∧
    ∀ trace out, phase.runBranch entry trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  intro start stop hTime hExact hHead phase entry target
  have hView : entry.viewTapes e = start := by
    refine AuxPDA.Cfg.ext (Cfg.ext rfl hInput (funext hBlank) (funext hZero) rfl) rfl
  have hLift : phase.HaltsWithin clock entry := HaltsWithin.extendTapes_view (hView.symm ▸ hTime)
  refine ⟨hLift, ?_, ?_⟩
  · obtain ⟨trace, hRun⟩ := hExact
    refine ⟨trace, ?_⟩
    change (writer.extendTapes e).runBranch entry trace = _
    rw [runBranch_extendTapes_view, hView, hRun, Option.map_some]
    apply congrArg some
    have hW (i : Fin m) :
        (embed e stop.tapes cfg.tapes.workTapes cfg.tapes.workTapePos).workTapes i =
          target.workTapes i := by
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [embed_workTapes_embed]
        change tapeOfList (Function.update (fun _ => []) (Fin.last k) word j) =
          Function.update cfg.tapes.workTapes (e (Fin.last k)) (tapeOfList word) (e j)
        by_cases hj : j = Fin.last k
        · rw [hj, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne (e.injective.ne hj), hBlank]
      · rw [embed_workTapes_of_notMem_range _ _ _ _ hi]
        exact (Function.update_of_ne (fun h => hi ⟨Fin.last k, h.symm⟩) _ _).symm
    have hP (i : Fin m) :
        (embed e stop.tapes cfg.tapes.workTapes cfg.tapes.workTapePos).workTapePos i =
          target.workTapePos i := by
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        rw [embed_workTapePos_embed]
        exact (hZero j).symm
      · exact embed_workTapePos_of_notMem_range _ _ _ _ hi
    exact AuxPDA.Cfg.ext
      (Cfg.ext rfl hInput.symm (funext hW) (funext hP) rfl) rfl
  · intro trace out hr
    exact abs_workTapePos_le_extendTapes writer e entry radius hHeads
      (fun tr done h => hHead tr done (hView ▸ h)) hr

private def bootWriterTape {m scratch k : ℕ} (dest : Fin m) (hk : k ≤ scratch) :
    Fin (k + 1) → Fin (m + scratch) :=
  Fin.lastCases (bootScratchPad m scratch dest)
    (fun j => ⟨m + j.val, Nat.add_lt_add_left (j.isLt.trans_le hk) m⟩)

private def bootWriterPad {m scratch k : ℕ} (dest : Fin m) (hk : k ≤ scratch) :
    Fin (k + 1) ↪ Fin (m + scratch) :=
  ⟨bootWriterTape dest hk, by
    intro i j he
    have hv := congrArg Fin.val he
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [bootWriterTape, Fin.lastCases_last, Fin.lastCases_castSucc] at hv
        change dest.val = m + j.val at hv
        exact (Nat.ne_of_lt (dest.isLt.trans_le (Nat.le_add_right _ _)) hv).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [bootWriterTape, Fin.lastCases_last, Fin.lastCases_castSucc] at hv
        change m + i.val = dest.val at hv
        exact (Nat.ne_of_lt (dest.isLt.trans_le (Nat.le_add_right _ _)) hv.symm).elim
      | cast j =>
        simp only [bootWriterTape, Fin.lastCases_castSucc] at hv
        change m + i.val = m + j.val at hv
        exact congrArg Fin.castSucc (Fin.ext (Nat.add_left_cancel hv))⟩

private theorem bootWriterStage {m k scratch : ℕ} {Q : Type}
    (writer : CountingAuxPDA (k + 1) Bool Bool Q) (dest : Fin m) (hk : k ≤ scratch)
    (cfg : AuxPDA.Cfg m Bool Bool Unit input) (word : List Bool) (clock radius : ℕ)
    (hInput : cfg.tapes.inputPos = 0)
    (hBlank : cfg.tapes.workTapes dest = tapeOfList [])
    (hZero : cfg.tapes.workTapePos dest = 0)
    (hHeads : ∀ i, |cfg.tapes.workTapePos i| ≤ (radius : ℤ)) :
    let start : AuxPDA.Cfg (k + 1) Bool Bool Q input :=
      ⟨wordsCfgAt input 0 (some writer.q₀) (fun _ => []) cfg.tapes.output, cfg.stack⟩
    let stop : AuxPDA.Cfg (k + 1) Bool Bool Q input :=
      ⟨wordsCfgAt input 0 none (Function.update (fun _ => []) (Fin.last k) word)
        cfg.tapes.output, cfg.stack⟩
    writer.HaltsWithin clock start →
    (∃ trace, writer.runBranch start trace = some stop) →
    (∀ trace out, writer.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    BootStage (writer.extendTapes (bootWriterPad dest hk)) (bootScratchCfg scratch cfg)
      (bootScratchCfg scratch (replaceWorkWord cfg dest word)) clock radius := by
  intro start stop hTime hRun hPrefix
  let pad := bootScratchPad m scratch
  let wide := bootScratchCfg scratch cfg
  let e := bootWriterPad dest hk
  have hLast : e (Fin.last k) = pad dest := by
    change bootWriterTape dest hk (Fin.last k) = _
    rw [bootWriterTape, Fin.lastCases_last]
  have hOutside (j : Fin k) : e j.castSucc ∉ Set.range pad := by
    rintro ⟨i, he⟩
    have hv := congrArg Fin.val he
    change _ = (bootWriterTape dest hk j.castSucc).val at hv
    simp only [bootWriterTape, Fin.lastCases_castSucc] at hv
    change i.val = m + j.val at hv
    have hi := i.isLt
    omega
  have hB (j : Fin (k + 1)) : wide.tapes.workTapes (e j) = tapeOfList [] := by
    cases j using Fin.lastCases with
    | last =>
      rw [hLast]
      exact (embed_workTapes_embed pad cfg.tapes _ _ dest).trans hBlank
    | cast j =>
      rw [show wide.tapes.workTapes (e j.castSucc) = (fun _ => none) from
        embed_workTapes_of_notMem_range pad cfg.tapes _ _ (hOutside j)]
      exact tapeOfList_nil.symm
  have hZ (j : Fin (k + 1)) : wide.tapes.workTapePos (e j) = 0 := by
    cases j using Fin.lastCases with
    | last =>
      rw [hLast]
      exact (embed_workTapePos_embed pad cfg.tapes _ _ dest).trans hZero
    | cast j =>
      exact embed_workTapePos_of_notMem_range pad cfg.tapes _ _ (hOutside j)
  have hW := embedTapes_headRadius cfg pad (fun _ _ => none) (fun _ => 0)
    radius hHeads (fun _ _ => by simp)
  obtain ⟨hClock, ⟨trace, hExact⟩, hSpace⟩ := placeWordWriter writer e wide word clock radius
    hInput hB hZ hW hTime hRun hPrefix
  refine ⟨hClock, ⟨trace, ?_⟩, hSpace⟩
  have h := congrArg (fun c => c.tapes.withState (none : Option Q))
    (replaceWorkWord_embed cfg pad (fun _ _ => none) (fun _ => 0) dest word)
  have hAnswer := congrArg (fun tapes => some (⟨tapes, cfg.stack⟩ :
    AuxPDA.Cfg (m + scratch) Bool Bool Q input)) h
  rw [hLast] at hExact
  exact hExact.trans hAnswer.symm

private theorem BootStage.seq {m : ℕ} {P Q : Type}
    {prepare : CountingAuxPDA m Bool Bool P} {run : CountingAuxPDA m Bool Bool Q}
    {source mid target : AuxPDA.Cfg m Bool Bool Unit input}
    {firstClock secondClock radius : ℕ}
    (hPrep : BootStage prepare source mid firstClock radius)
    (hRun : BootStage run mid target secondClock radius)
    (hDet : ∀ cfg : AuxPDA.Cfg m Bool Bool P input, (prepare.actions cfg).length ≤ 1) :
    BootStage (prepare.seq run) source target (firstClock + secondClock) radius := by
  let start := Sequential.start prepare source
  let ready : AuxPDA.Cfg m Bool Bool P input := ⟨mid.tapes.withState none, mid.stack⟩
  obtain ⟨before, hb⟩ := hPrep.exactRun
  obtain ⟨after, ha⟩ := hRun.exactRun
  have hStart : Sequential.start (prepare.seq run) source = Sequential.left run start :=
    Sequential.start_seq prepare run _
  have hUniq tr out (hr : prepare.runBranch start tr = some out) (hh : out.Halted) :
      out = ready := by
    have ht := runBranch_unique_of_actions_length_le_one prepare hDet hr hb hh
      (show ready.Halted from rfl)
    rw [ht, hb, Option.some.injEq] at hr
    exact hr.symm
  refine ⟨?_, ⟨before ++ after, ?_⟩, ?_⟩
  · rw [hStart]
    exact Sequential.haltsWithin_left_of_deterministic_first prepare run hDet hPrep.time
      hb rfl hRun.time
  · rw [hStart]
    exact Sequential.runBranch_append prepare run hb rfl ha
  · intro trace out hr
    rw [hStart] at hr
    apply Sequential.runBranch_workTapePos prepare run start
      (P := fun pos => ∀ i, |pos i| ≤ (radius : ℤ)) hPrep.heads ?_ hr
    intro tr middle hr hh ts reached hs
    rw [hUniq tr middle hr hh] at hs
    exact hRun.heads ts reached hs

private theorem BootStage.monoRadius {m : ℕ} {S : Type}
    {phase : CountingAuxPDA m Bool Bool S}
    {source target : AuxPDA.Cfg m Bool Bool Unit input} {clock radius bound : ℕ}
    (h : BootStage phase source target clock radius) (hl : radius ≤ bound) :
    BootStage phase source target clock bound :=
  ⟨h.time, h.exactRun, fun tr out hr i => (h.heads tr out hr i).trans (Int.ofNat_le.mpr hl)⟩

private theorem BootStage.targetHeads {m scratch : ℕ} {Q : Type}
    {phase : CountingAuxPDA (m + scratch) Bool Bool Q}
    {source : AuxPDA.Cfg (m + scratch) Bool Bool Unit input}
    {target : AuxPDA.Cfg m Bool Bool Unit input} {clock radius : ℕ}
    (h : BootStage phase source (bootScratchCfg scratch target) clock radius) :
    ∀ i, |target.tapes.workTapePos i| ≤ (radius : ℤ) := by
  obtain ⟨trace, hr⟩ := h.exactRun
  intro i
  let e := bootScratchPad m scratch
  have hOut := h.heads trace _ hr (e i)
  change |(embed e target.tapes (fun _ _ => none) (fun _ => 0)).workTapePos (e i)| ≤ _ at hOut
  rwa [embed_workTapePos_embed] at hOut

open AuxPDACompiler in
private theorem exists_compiledSeedBoot {A : Type} (encA : A ↪ List Bool)
    {core capacity : ℕ} (kCmd kReply aBank vBank : ℕ) (layout : ReplayVisitLayout core)
    (markerFactor k mStack mState spaceWindow timeFactor timeDegree : ℕ) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let N (a : A) := compiledGateCount mStack mState k (n a) (s (n a)) (t (n a))
    let m := layerExitTapeCount
      (controllerTapeCount (core + 2 + 4 + capacity + 1 + 1) kCmd kReply) aBank vBank
    ∃ (scratch : ℕ) (State : Type) (boot : CountingAuxPDA (m + scratch) Bool Bool State)
      (clock : ℕ → ℕ) (spaceFactor : ℕ), Finite State ∧ Cslib.PolynomiallyBounded clock ∧
      (∀ {w : List Bool} (cfg : AuxPDA.Cfg _ Bool Bool State w), (boot.actions cfg).length ≤ 1) ∧
      ∀ a : A,
        let marker := layerSweepResetMarker markerFactor (n a)
        let marks := 2 * compiledRounds (t (n a)) + 3
        let cold := coldSeedControllerEntry (input := encA a) (capacity := capacity)
          kCmd kReply layout marker (coldSeedRequest (N a))
        let ready := padLayerExit aBank vBank cold [false] marks 0
        BootStage boot (blankBootCfg (m + scratch)) (bootScratchCfg scratch ready)
          (clock (n a)) (spaceFactor * ((n a).log2 + 1)) := by
  intro n s t N m
  let nested := core + 2 + 4 + capacity + 1 + 1
  let ctx := seedBootContextTape nested kCmd kReply aBank vBank
  let reset := seedBootSweepTape core capacity kCmd kReply aBank vBank
  let progress := layerExitMarker (controllerTapeCount nested kCmd kReply) aBank vBank
  have hMarks : ComputableInSpace
      (fun a => List.replicate (2 * compiledRounds (t (n a)) + 3) true)
      encA encBits (fun a => (n a).log2) :=
    (compiledLayerMarks_inSpace encA timeFactor timeDegree).1.weaken
      (.of_le_linear 1 1 fun _ => by simp [n])
  obtain ⟨c, C, initC, clockC, spaceC, hFinC, hPolyC, hDetC, hC⟩ :=
    exists_logspaceWordWriter (Stack := Bool)
      (coldSeedRequest_inSpace encA k mStack mState spaceWindow timeFactor timeDegree)
  obtain ⟨r, R, initR, clockR, spaceR, hFinR, hPolyR, hDetR, hR⟩ :=
    exists_logspaceWordWriter (Stack := Bool) (layerSweepResetMarker_inSpace encA markerFactor)
  obtain ⟨p, P, initP, clockP, spaceP, hFinP, hPolyP, hDetP, hP⟩ :=
    exists_logspaceWordWriter (Stack := Bool) hMarks
  let scratch := c + r + p
  have hc : c ≤ scratch := by dsimp only [scratch]; omega
  have hr : r ≤ scratch := by dsimp only [scratch]; omega
  have hp : p ≤ scratch := by dsimp only [scratch]; omega
  obtain ⟨F, fixed, fixedClock, hFinF, hDetF, hF⟩ :=
    exists_coldFixedStage (capacity := capacity) kCmd kReply aBank vBank scratch layout
  let setContext := initC.extendTapes (bootWriterPad (scratch := scratch) ctx hc)
  let setReset := initR.extendTapes (bootWriterPad (scratch := scratch) reset hr)
  let setProgress := initP.extendTapes (bootWriterPad (scratch := scratch) progress hp)
  let boot := ((fixed.seq setContext).seq setReset).seq setProgress
  let clock (n : ℕ) := fixedClock + clockC n + clockR n + clockP n
  let spaceFactor := fixedClock + spaceC + spaceR + spaceP
  have hClock : Cslib.PolynomiallyBounded clock :=
    (((Cslib.PolynomiallyBounded.const fixedClock).add hPolyC).add hPolyR).add hPolyP
  have hDC {w : List Bool} := extendTapes_actions_length_le_one (input := w) initC
    (bootWriterPad (scratch := scratch) ctx hc) hDetC
  have hDR {w : List Bool} := extendTapes_actions_length_le_one (input := w) initR
    (bootWriterPad (scratch := scratch) reset hr) hDetR
  have hDP {w : List Bool} := extendTapes_actions_length_le_one (input := w) initP
    (bootWriterPad (scratch := scratch) progress hp) hDetP
  have hFirst {w : List Bool} := seq_actions_length_le_one fixed setContext (hDetF (w := w)) hDC
  have hSecond {w : List Bool} :=
    seq_actions_length_le_one (fixed.seq setContext) setReset (hFirst (w := w)) hDR
  have hDet {w : List Bool} :=
    seq_actions_length_le_one ((fixed.seq setContext).seq setReset) setProgress
      (hSecond (w := w)) hDP
  let _ : Finite F := hFinF
  let _ : Finite C := hFinC
  let _ : Finite R := hFinR
  let _ : Finite P := hFinP
  refine ⟨scratch, layerMachineState boot, boot, clock, spaceFactor, inferInstance, hClock,
    hDet, ?_⟩
  intro a marker marks cold ready
  let L := (n a).log2 + 1
  let radius := spaceFactor * L
  let entry := emptyColdSeedEntry (input := encA a) (capacity := capacity)
    kCmd kReply aBank vBank layout
  let packet := encLayerSweepRequest (coldSeedRequest (N a))
  let filledC := replaceWorkWord entry ctx packet
  let filledR := replaceWorkWord filledC reset marker
  let filledP := replaceWorkWord filledR progress (List.replicate marks true)
  have hL : 1 ≤ L := Nat.succ_pos _
  have hFixed : fixedClock ≤ radius := by
    have h1 : fixedClock ≤ fixedClock * L := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left fixedClock hL
    refine h1.trans (Nat.mul_le_mul_right L ?_)
    dsimp only [spaceFactor]
    omega
  have hSpaceC : spaceC * L ≤ radius := Nat.mul_le_mul_right L (by dsimp only [spaceFactor]; omega)
  have hSpaceR : spaceR * L ≤ radius := Nat.mul_le_mul_right L (by dsimp only [spaceFactor]; omega)
  have hSpaceP : spaceP * L ≤ radius := Nat.mul_le_mul_right L (by dsimp only [spaceFactor]; omega)
  have hGeometry := (emptyColdSeedEntry_ready (input := encA a) (capacity := capacity)
    kCmd kReply aBank vBank layout)
  obtain ⟨hInput, hBlank⟩ := hGeometry
  change ∀ i ∈ [ctx, reset, progress],
    entry.tapes.workTapes i = tapeOfList [] ∧ entry.tapes.workTapePos i = 0 at hBlank
  have hCtx := hBlank ctx List.mem_cons_self
  have hReset := hBlank reset (List.mem_cons_of_mem _ List.mem_cons_self)
  have hProgress := hBlank progress (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self))
  have hRC : reset ≠ ctx :=
    (seedBootContextTape_ne_sweepTape core capacity kCmd kReply aBank vBank).symm
  have hPC : progress ≠ ctx := seedBootLayerMarker_ne_base nested kCmd kReply aBank vBank _
  have hPR : progress ≠ reset := seedBootLayerMarker_ne_base nested kCmd kReply aBank vBank _
  have hStatic := (hF (encA a)).monoRadius hFixed
  have hHeads : ∀ i, |entry.tapes.workTapePos i| ≤ (radius : ℤ) := hStatic.targetHeads
  obtain ⟨tC, eC, sC⟩ := hC a entry.stack entry.tapes.output
  obtain ⟨tR, eR, sR⟩ := hR a filledC.stack filledC.tapes.output
  obtain ⟨tP, eP, sP⟩ := hP a filledR.stack filledR.tapes.output
  have hContext : BootStage setContext (bootScratchCfg scratch entry)
      (bootScratchCfg scratch filledC) (clockC (n a)) radius :=
    bootWriterStage initC ctx hc entry packet (clockC (n a)) radius hInput hCtx.1 hCtx.2 hHeads
      tC eC (fun tr out hRun i => (sC tr out hRun i).trans (Int.ofNat_le.mpr hSpaceC))
  have hResetBlank : filledC.tapes.workTapes reset = tapeOfList [] :=
    (Function.update_of_ne hRC _ _).trans hReset.1
  have hResetStage : BootStage setReset (bootScratchCfg scratch filledC)
      (bootScratchCfg scratch filledR) (clockR (n a)) radius :=
    bootWriterStage initR reset hr filledC marker (clockR (n a)) radius hInput hResetBlank
      hReset.2 hHeads tR eR
      (fun tr out hRun i => (sR tr out hRun i).trans (Int.ofNat_le.mpr hSpaceR))
  have hProgressBlank : filledR.tapes.workTapes progress = tapeOfList [] :=
    (Function.update_of_ne hPR _ _).trans ((Function.update_of_ne hPC _ _).trans hProgress.1)
  have hProgressStage : BootStage setProgress (bootScratchCfg scratch filledR)
      (bootScratchCfg scratch filledP) (clockP (n a)) radius :=
    bootWriterStage initP progress hp filledR (List.replicate marks true) (clockP (n a)) radius
      hInput hProgressBlank hProgress.2 hHeads tP eP
      (fun tr out hRun i => (sP tr out hRun i).trans (Int.ofNat_le.mpr hSpaceP))
  have hTarget : ready = filledP :=
    emptyColdSeedEntry_fill (capacity := capacity) kCmd kReply aBank vBank layout marker
      (coldSeedRequest (N a)) marks
  rw [hTarget]
  exact ((hStatic.seq hContext hDetF).seq hResetStage hFirst).seq hProgressStage hSecond

/-- A unique marked completed trace and a sound output convention determine the accepting
count. All other occurrences may finish, but none of them can accept. -/
private theorem acceptCount_of_selectedVerdict {m : ℕ} {S : Type}
    (machine : CountingAuxPDA m Bool Bool S) (start : AuxPDA.Cfg m Bool Bool S input)
    (clock : ℕ) (accepts : Bool) (selected : AuxPDA.Cfg m Bool Bool S input → Bool)
    (hTime : machine.HaltsWithin clock start)
    (hSelected : ∃! trace, ∃ out, machine.runBranch start trace = some out ∧ out.Halted ∧
      selected out = true)
    (hEnd : ∀ trace out, machine.runBranch start trace = some out → out.Halted →
      (selected out = true → out.tapes.output = [accepts]) ∧
      (selected out = false → out.tapes.output ≠ [true])) :
    machine.acceptCount clock start = if accepts then 1 else 0 := by
  obtain ⟨chosen, ⟨out, hRun, hStop, hChosen⟩, hUnique⟩ := hSelected
  let accepted := (machine.branches clock start).filter fun t =>
    (machine.runBranch start t).any fun cfg => cfg.tapes.output == [true]
  change accepted.card = _
  have hMem (tr : List ℕ) : tr ∈ accepted ↔ tr = chosen ∧ accepts = true := by
    change _ ∈ Finset.filter _ _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hp⟩
      obtain ⟨_, result, hr, hh⟩ := (machine.mem_branches_iff start clock tr).mp hm
      have hb : result.tapes.output = [true] := by simpa [hr] using hp
      have hPick : selected result = true := by
        cases hs : selected result with
        | true => rfl
        | false => exact ((hEnd tr result hr hh).2 hs hb).elim
      have he := (hEnd tr result hr hh).1 hPick
      exact ⟨hUnique tr ⟨result, hr, hh, hPick⟩, List.cons.inj (he.symm.trans hb) |>.1⟩
    · rintro ⟨he, hb⟩
      subst tr
      have hMem := (machine.mem_branches_iff start clock chosen).mpr
        ⟨hTime.length_le hRun, out, hRun, hStop⟩
      have hBit := (hEnd chosen out hRun hStop).1 hChosen
      exact ⟨hMem, by simp [hRun, hBit, hb]⟩
  cases hb : accepts with
  | false =>
    have hEmpty : accepted = ∅ := by
      ext tr
      simp [hMem, hb]
    rw [hEmpty, Finset.card_empty]
    rfl
  | true =>
    have hSingle : accepted = {chosen} := by
      ext tr
      simp [hMem, hb]
    rw [hSingle, Finset.card_singleton]
    rfl

/-- An absolute prefix bound yields the required visited-cell bound on ordinary computation
paths. The input head and the auxiliary stack do not enter this space measure. -/
private theorem runsInSpace_of_headRadius {m : ℕ} {S : Type}
    (machine : CountingAuxPDA m Bool Bool S) (radius : ℕ)
    (hHeads : ∀ trace out, machine.runBranch (machine.toAuxPDA.initCfg input) trace =
      some out → ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) :
    machine.toAuxPDA.RunsInSpace input (m * (2 * radius + 1)) := by
  intro p
  apply machine.space_le_of_runBranch_headRadius p.toRunPath (fun _ => 0) radius
  intro trace out hr i
  rw [p.head_eq] at hr
  simpa only [sub_zero] using hHeads trace out hr i

private theorem layerExitSelected_embedTapes {m n : ℕ} {S : Type}
    (cfg : AuxPDA.Cfg m Bool Bool S input) (e : Fin m ↪ Fin n)
    (words : Fin n → ℤ → Option Bool) (heads : Fin n → ℤ) (flag : Fin m) :
    layerExitSelected (e flag) (cfg.embedTapes e words heads) = layerExitSelected flag cfg := by
  have hw := embed_workTapes_embed e cfg.tapes words heads flag
  have hp := embed_workTapePos_embed e cfg.tapes words heads flag
  unfold layerExitSelected Cfg.workTapeSymbols
  change (((embed e cfg.tapes words heads).workTapes (e flag)
      ((embed e cfg.tapes words heads).workTapePos (e flag))).isSome ||
    ((embed e cfg.tapes words heads).workTapes (e flag) 0 == some true)) = _
  rw [hw, hp]

private theorem extendSeedSearch {m : ℕ} {S T : Type}
    (search : CountingAuxPDA m Bool Bool S) (scratch : ℕ) (flag : Fin m)
    (cfg : AuxPDA.Cfg m Bool Bool T input)
    (clock radius : ℕ) (verdict : Bool) :
    let start := Sequential.start search cfg
    search.HaltsWithin clock start →
    (∃! trace, ∃ out, search.runBranch start trace = some out ∧ out.Halted ∧
      layerExitSelected flag out = true) →
    (∀ trace out, search.runBranch start trace = some out → out.Halted →
      (layerExitSelected flag out = true → out.tapes.output = [verdict]) ∧
      (layerExitSelected flag out = false → out.tapes.output ≠ [true])) →
    (∀ trace out, search.runBranch start trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ)) →
    let pad := bootScratchPad m scratch
    let phase := search.extendTapes pad
    let entry := Sequential.start phase (bootScratchCfg scratch cfg)
    phase.HaltsWithin clock entry ∧
    (∃! trace, ∃ out, phase.runBranch entry trace = some out ∧ out.Halted ∧
      layerExitSelected (pad flag) out = true) ∧
    (∀ trace out, phase.runBranch entry trace = some out → out.Halted →
      (layerExitSelected (pad flag) out = true → out.tapes.output = [verdict]) ∧
      (layerExitSelected (pad flag) out = false → out.tapes.output ≠ [true])) ∧
    ∀ trace out, phase.runBranch entry trace = some out →
      ∀ i, |out.tapes.workTapePos i| ≤ (radius : ℤ) := by
  intro start hTime hOnly hVerdict hHeads pad phase entry
  have hView : entry.viewTapes pad = start := by
    have h := viewCfg_embed pad cfg.tapes (fun _ _ => none) (fun _ => 0)
    exact AuxPDA.Cfg.ext (congrArg (fun c => c.withState (some search.q₀)) h) rfl
  let lift (c : AuxPDA.Cfg m Bool Bool S input) :=
    c.embedTapes pad entry.tapes.workTapes entry.tapes.workTapePos
  have hReplay trace : phase.runBranch entry trace = (search.runBranch start trace).map lift := by
    change (search.extendTapes pad).runBranch entry trace = _
    rw [runBranch_extendTapes_view, hView]
  have hIff (trace : List ℕ) :
      (∃ out, phase.runBranch entry trace = some out ∧ out.Halted ∧
        layerExitSelected (pad flag) out = true) ↔
      (∃ out, search.runBranch start trace = some out ∧ out.Halted ∧
        layerExitSelected flag out = true) := by
    rw [hReplay]
    constructor
    · rintro ⟨out, hr, hh, hs⟩
      obtain ⟨raw, hRun, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact ⟨raw, hRun, hh, (layerExitSelected_embedTapes ..).symm.trans hs⟩
    · rintro ⟨raw, hRun, hh, hs⟩
      exact ⟨lift raw, Option.map_eq_some_iff.mpr ⟨raw, hRun, rfl⟩, hh,
        (layerExitSelected_embedTapes ..).trans hs⟩
  refine ⟨HaltsWithin.extendTapes_view (hView.symm ▸ hTime), ?_, ?_, ?_⟩
  · simpa only [hIff] using hOnly
  · intro trace out hr hh
    rw [hReplay] at hr
    obtain ⟨raw, hRun, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [layerExitSelected_embedTapes]
    exact hVerdict trace raw hRun hh
  · intro trace out hr
    have hEntryHeads : ∀ i, |entry.tapes.workTapePos i| ≤ (radius : ℤ) :=
      embedTapes_headRadius cfg pad (fun _ _ => none) (fun _ => 0) radius
        (hHeads [] start rfl) (fun _ _ => by simp)
    exact abs_workTapePos_le_extendTapes search pad entry radius hEntryHeads
      (fun tr out hi => hHeads tr out (hView ▸ hi)) hr

private def seedInputStart (m : ℕ) : AuxPDA.Cfg m Bool Bool Unit input :=
  let cfg := blankBootCfg (input := input) m
  { cfg with tapes := { cfg.tapes with inputPos := 1 } }

private def moveSeedInputToOrigin (m : ℕ) : MultiTapeTM m Bool Unit :=
  MultiTapeTM.ofTr () fun _ _ _ => ⟨-1, fun _ => (none, 0), none, none⟩

private theorem seedInputOriginStage (m : ℕ) :
    let tm := moveSeedInputToOrigin m
    let phase := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic tm)
    BootStage phase (seedInputStart (input := input) m) (blankBootCfg m) 1 1 := by
  intro tm phase
  let source := seedInputStart (input := input) m
  let target := blankBootCfg (input := input) m
  have hRun : RunsBetween tm source.tapes target.tapes 1 (m * 2) := by
    apply RunsBetween.of_runFrom
    rw [runFrom_one, step_of_state rfl]
    simp only [tm, moveSeedInputToOrigin, tr_ofTr]
    refine Cfg.ext rfl ?_ ?_ ?_ ?_
    · simp [Action.apply_inputPos, moveInputPos, source, seedInputStart, target, blankBootCfg,
        Cfg.withState]
    · funext i j
      rfl
    · funext i
      rfl
    · rfl
  obtain ⟨hTime, ⟨trace, hr, _⟩⟩ := deterministicAux_runBetween tm source target.tapes hRun
  refine ⟨hTime, ⟨trace, hr⟩, ?_⟩
  intro tr out hOut i
  exact abs_workTapePos_le_of_length_le hOut (r := 0) (fun _ => by rfl)
    (hTime.length_le hOut) i

open AuxPDA AuxPDACompiler Classical in
/-- Compile a binary auxiliary pushdown machine into an unambiguous evaluator of its
normal-form circuit. The chosen polarity governs the bit emitted by the selected trace. -/
private theorem exists_nativeCompiledCount {A : Type} {encA : A ↪ List Bool}
    {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (spaceWindow timeFactor timeDegree : ℕ) (acceptOn : Bool) :
    let n (a : A) := (encA a).length
    let s (n : ℕ) := spaceWindow * (n.log2 + 1)
    let t (n : ℕ) := timeFactor * (n + 1) ^ timeDegree
    let verdict (a : A) :=
      decide ((compileAuxPDA M eStack eState (encA a) (s (n a)) (t (n a))).Eval
        (compiledOutputGate mStack mState k (n a) (s (n a)) (t (n a)))) == acceptOn
    ∃ (m : ℕ) (Control : Type) (machine : CountingAuxPDA m Bool Bool Control)
      (clock : ℕ → ℕ) (spaceFactor : ℕ), Finite Control ∧ Cslib.PolynomiallyBounded clock ∧
      machine.CountsInTimeAndSpace encA (fun a => if verdict a then 1 else 0)
        (fun a => spaceFactor * ((n a).log2 + 1)) (fun a => clock (n a)) := by
  classical
  intro n s t verdict
  obtain ⟨core, capacity, kCmd, kReply, aBank, vBank, layout, markerFactor,
    Control, search, searchClock, searchRadius, hFin, hPoly, hSearch⟩ :=
    exists_compiledSeedSearch (encA := encA) M eStack eState spaceWindow timeFactor timeDegree
      acceptOn
  let nested := core + 2 + 4 + capacity + 1 + 1
  let tapes := controllerTapeCount nested kCmd kReply
  let m := layerExitTapeCount tapes aBank vBank
  let flag := layerExitFlag tapes aBank vBank
  obtain ⟨scratch, Boot, boot, bootClock, bootRadius, hBootFin, hBootPoly, hBootDet, hBoot⟩ :=
    exists_compiledSeedBoot (capacity := capacity) encA kCmd kReply aBank vBank layout
      markerFactor k mStack mState spaceWindow timeFactor timeDegree
  let pad := bootScratchPad m scratch
  let run := search.extendTapes pad
  let move := moveSeedInputToOrigin (m + scratch)
  let moveAux := ofMultiTapeCTM (StackSym := Bool) (MultiTapeCTM.ofDeterministic move)
  let prepare := moveAux.seq boot
  let machine := prepare.seq run
  let clock (n : ℕ) := (1 + bootClock n) + searchClock n
  let radiusFactor := bootRadius + searchRadius + 1
  let spaceFactor := (m + scratch) * (2 * radiusFactor + 1)
  let _ : Finite Control := hFin
  let _ : Finite Boot := hBootFin
  refine ⟨m + scratch, (Unit ⊕ Boot) ⊕ Control, machine, clock, spaceFactor,
    inferInstance, ((Cslib.PolynomiallyBounded.const 1).add hBootPoly).add hPoly, ?_⟩
  intro a
  let L := (n a).log2 + 1
  let span := radiusFactor * L
  let N := compiledGateCount mStack mState k (n a) (s (n a)) (t (n a))
  let marker := layerSweepResetMarker markerFactor (n a)
  let marks := 2 * compiledRounds (t (n a)) + 3
  let cold := coldSeedControllerEntry (input := encA a) (capacity := capacity)
    kCmd kReply layout marker (coldSeedRequest N)
  let start := padLayerExit aBank vBank cold [false] marks 0
  let ready := bootScratchCfg scratch start
  let booted : AuxPDA.Cfg (m + scratch) Bool Bool (Unit ⊕ Boot) (encA a) :=
    ⟨ready.tapes.withState none, ready.stack⟩
  have hBootLe : bootRadius * L ≤ span :=
    Nat.mul_le_mul_right L (by dsimp only [radiusFactor]; omega)
  have hSearchLe : searchRadius * L ≤ span :=
    Nat.mul_le_mul_right L (by dsimp only [radiusFactor]; omega)
  have hMoveLe : 1 ≤ span := by
    have h : 1 ≤ radiusFactor := by dsimp only [radiusFactor]; omega
    exact (Nat.mul_le_mul h (show 1 ≤ L from Nat.succ_pos _))
  have hPhase := (seedInputOriginStage (input := encA a) (m + scratch)).monoRadius hMoveLe
  have hMoveDet : ∀ c : AuxPDA.Cfg (m + scratch) Bool Bool Unit (encA a),
      (moveAux.actions c).length ≤ 1 := ofDeterministic_actions_length_le_one move
  have hPrepared := hPhase.seq ((hBoot a).monoRadius hBootLe) hMoveDet
  have hDet := seq_actions_length_le_one moveAux boot hMoveDet (hBootDet (w := encA a))
  obtain ⟨before, hExact⟩ := hPrepared.exactRun
  obtain ⟨hTime, hUnique, hEnd, hSpan⟩ := hSearch a
  obtain ⟨hRun, hOnly, hVerdict, hPrefix⟩ :=
    extendSeedSearch search scratch flag start (searchClock (n a)) span (verdict a)
      hTime hUnique hEnd (fun tr out hr i => (hSpan tr out hr i).trans (Int.ofNat_le.mpr hSearchLe))
  obtain ⟨hClock, hChosen, hSplit, hHead⟩ :=
    prepareThenRun prepare run (seedInputStart (m + scratch)) booted
      (1 + bootClock (n a)) (searchClock (n a)) span before hDet hPrepared.time hExact rfl
      hRun (layerExitSelected (pad flag)) hOnly hPrepared.heads hPrefix
  have hFinal trace out
      (hr : machine.runBranch (machine.toAuxPDA.initCfg (encA a)) trace = some out)
      (hh : out.Halted) :
      (layerExitSelected (pad flag) out = true → out.tapes.output = [verdict a]) ∧
      (layerExitSelected (pad flag) out = false → out.tapes.output ≠ [true]) := by
    obtain ⟨rest, last, hRest, hStop, rfl⟩ := hSplit trace out hr hh
    exact hVerdict rest last hRest hStop
  refine ⟨?_, hClock, (acceptCount_of_selectedVerdict machine
    (machine.toAuxPDA.initCfg (encA a)) (clock (n a)) (verdict a)
      (layerExitSelected (pad flag)) hClock hChosen hFinal).symm⟩
  have hBound := runsInSpace_of_headRadius machine span hHead
  change machine.toAuxPDA.RunsInSpace (encA a) (spaceFactor * L)
  dsimp only [spaceFactor]
  rw [Nat.mul_assoc]
  refine hBound.mono (Nat.mul_le_mul_left _ ?_)
  change 2 * (radiusFactor * L) + 1 ≤ (2 * radiusFactor + 1) * L
  calc
    2 * (radiusFactor * L) + 1 ≤ 2 * (radiusFactor * L) + L :=
      Nat.add_le_add_left (Nat.succ_pos _) _
    _ = (2 * radiusFactor + 1) * L := by
      rw [Nat.add_mul (2 * radiusFactor) 1 L, Nat.mul_assoc 2 radiusFactor L, Nat.one_mul]

open Cslib.Complexity AuxPDA AuxPDACompiler Classical in
private theorem logCFL_unique_polarity {A : Type} {encA : A ↪ List Bool}
    {language : Set A} (hL : language ∈ LogCFL encA) (polarity : Bool) :
    {a | decide (a ∈ language) = polarity} ∈ UAuxPDA encA := by
  classical
  obtain ⟨k, StackSym, State, hFinStack, hFinState, M, work, time, hPoly, hDecide⟩ := hL
  let _ : Finite StackSym := hFinStack
  let _ : Finite State := hFinState
  cases nonempty_fintype StackSym
  cases nonempty_fintype State
  let eStack := Fintype.equivFin StackSym
  let eState := Fintype.equivFin State
  obtain ⟨factor, degree, hBound⟩ := hPoly.exists_le
  obtain ⟨m, Control, machine, clock, spaceFactor, hFin, hClock, hCount⟩ :=
    exists_nativeCompiledCount (encA := encA) M eStack eState work factor degree polarity
  let f (a : A) : ℕ := if decide (a ∈ language) = polarity then 1 else 0
  refine ⟨m, Bool, Control, inferInstance, hFin, machine, spaceFactor,
    fun a => clock (encA a).length, f, PolyBounded.of_polynomiallyBounded _ hClock, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨hSpace, hTime, hAccept⟩ := hDecide a
    have he := compileAuxPDA_eval_iff M eStack eState (encA a) hSpace (hTime.mono (hBound a))
    obtain ⟨hs, ht, hf⟩ := hCount a
    refine ⟨hs, ht, ?_⟩
    rw [← hf]
    have hEval := propext (hAccept.trans he.symm)
    unfold f
    rw [hEval]
    simp only [beq_iff_eq]
  · intro a
    dsimp only [f]
    split <;> decide
  · intro a
    change decide (a ∈ language) = polarity ↔ 0 < f a
    unfold f
    by_cases hp : decide (a ∈ language) = polarity <;> simp [hp]

end SeedSearch

end LayerContinuation

end CompiledControllerTapeLayout

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

namespace Cslib.Complexity

open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

/-- Logarithmic-workspace, polynomial-time auxiliary pushdown automata can be made
unambiguous [Pavan and Vinodchandran, ECCC TR26-340, Section 2][PavanVinodchandran2026LogCFL].
The construction compiles to uniform, normal-form semi-unbounded circuits, uses
AND-level weights to min-isolate their proof trees, and implements seed search with
one counting auxiliary pushdown automaton per language. `LogCFL` uses Sudborough's AuxPDA
characterization, with the logspace-reducibility equivalence tracked in #7920.
The work-tape bound excludes the stack. `UAuxPDA` counts accepting traces of transition occurrences
and requires polynomial-time halting on every branch. -/
public theorem LogCFL_eq_UAuxPDA {A : Type} (enc : A ↪ List Bool) :
    LogCFL enc = UAuxPDA enc := by
  classical
  refine Set.Subset.antisymm (fun language h => ?_) UAuxPDA_subset_LogCFL
  have he : {a | decide (a ∈ language) = true} = language := by
    ext a
    simp
  exact he ▸ logCFL_unique_polarity h true

/-- The unambiguous auxiliary pushdown characterization of LogCFL also holds for
complemented languages. This is a corollary of the evaluator implementing Section 2 of
[PavanVinodchandran2026LogCFL]. The selected trace publishes the opposite polarity, and
all other traces reject. `LogCFL` uses Sudborough's AuxPDA characterization with the stack
uncharged. The logspace-reducibility equivalence is tracked in #7920. The `UAuxPDA` condition
counts accepting traces of transition occurrences and requires polynomial-time halting on every
branch. -/
public theorem LogCFL_eq_coUAuxPDA {A : Type} (enc : A ↪ List Bool) :
    LogCFL enc = coUAuxPDA enc := by
  classical
  have hCompl (language : Set A) (h : language ∈ LogCFL enc) : languageᶜ ∈ UAuxPDA enc := by
    have he : {a | decide (a ∈ language) = false} = languageᶜ := by
      ext a
      simp
    exact he ▸ logCFL_unique_polarity h false
  refine Set.Subset.antisymm (fun language h => hCompl language h) (fun language h => ?_)
  have hp : languageᶜ ∈ LogCFL enc := UAuxPDA_subset_LogCFL h
  exact UAuxPDA_subset_LogCFL (compl_compl language ▸ hCompl languageᶜ hp)

end Cslib.Complexity
