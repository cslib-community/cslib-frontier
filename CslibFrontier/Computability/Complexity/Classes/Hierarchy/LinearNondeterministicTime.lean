/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
import CslibFrontier.Computability.Complexity.Classes.Time.BoundedExists
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.LogStar
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ChoiceTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.OutputSummary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FixedWidth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp linear-time nondeterministic hierarchy via transcript lazy diagonalization

Proves the tight nondeterministic linear-time hierarchy
`NTIME encBits id ⊊ NTIME encBits (fun n => n * g n)` for every monotone, unbounded function
`g : ℕ → ℕ` computable from binary to unary in polynomial time, and instantiates the `log*`-gap
corollary `NTIME encBits id ⊊ NTIME encBits (fun n => n * (Nat.logStar n + 1))` required by
Paul–Pippenger–Szemerédi–Trotter (FOCS 1983) [PaulPippengerSzemerediTrotter1983] (following
[Cook1973], [SeiferasFischerMeyer1978], and [Zak1983]).

Standard deterministic universal simulation (`O(T log T)`) cannot stay inside `O(n · log* n)` when
simulating an `O(n)`-time verifier. Instead, below the lazy-diagonal horizon, the nondeterministic
verifier guesses both the simulated verifier's certificate `v` and its step-by-step transition-index
transcript `τ` of length `≤ T`, and checks `τ` in `O(|raw| + D · |τ| + (T + 1) · poly(D))` time
with **zero `log T` factor** via three linear-time streaming checks:

1. **Control, table, and output check (`checkCtrl`):** a single
   `ComputableInO.streamFold_pair_final` pass over `τ` verifying initial state, canonical
   first-match transition lookup `d.table.find?`, binary symbol range `{none, some 0, some 1}`,
   tape-count arity, `OutputSummary` acceptance `[eBit true]`, and halting.
2. **Input-tape check (`checkInTape`):** `ComputableInO.streamFold` extracts the flat 4-bit stream
   of `(expectedRead, inputMove)` operations, stripped of framing by a 2-state transducer and
   verified by a native 1-work-tape machine (`OneWorkTape.Seg`) that copies the input word onto
   cells `1 .. |raw|` and tracks the left sentinel with a 1-bit control flag in `O(|raw| + |τ|)`
   time.
3. **Work-tape checks (`checkAllWorkTapes`):** `ComputableInO.iterate` loops over
   `j = 0 .. d.tapes - 1`; each round extracts the flat 6-bit stream of
   `(expectedRead, writeAct, headMove)` ops via `ComputableInO.streamFold` and replays it directly
   on a native 1-work-tape machine in `O(|τ|)` time.

With fourth-root scaling `f m = ⌊(g (m - 1)) ^ (1/4)⌋ + 1` (computed in unary via filtering
`List.range (g (m - 1) + 1)`) and short-description guard `(|code| + 1) ^ K ≤ f |w|`, total
nondeterministic verification time on length `n` is `O(n · f(n + 1)^4) = O(n · g n)`.

## Main results

* `Cslib.Complexity.NTIME_id_ssubset_NTIME_of_unbounded`:
  `NTIME encBits id ⊂ NTIME encBits (fun n => n * g n)` for any monotone, unbounded `g` computable
  from binary to unary in polynomial time.
* `Cslib.Complexity.NTIME_id_ssubset_NTIME_mul_logStar`:
  `NTIME encBits id ⊂ NTIME encBits (fun n => n * (Nat.logStar n + 1))`.

## References

* [S. A. Cook, *A hierarchy for nondeterministic time complexity*][Cook1973]
* [W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter, *On determinism versus
  non-determinism and related problems*, FOCS 1983][PaulPippengerSzemerediTrotter1983]
* [J. I. Seiferas, M. J. Fischer, A. R. Meyer, *Separating nondeterministic time complexity
  classes*][SeiferasFischerMeyer1978]
* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.OneWorkTape _root_.Turing.MultiTapeNTM.ChoiceTable
open _root_.Turing.MultiTapeTM.Encodings Filter

namespace LinearNTIME

/-! ### Part 1: Frame-stripping transducer and linear 1-work-tape replay checkers -/

/-- 2-state transducer converting `encList encA xs` into `xs.flatMap encA` in linear time. -/
private def stripFramesT : Transducer Bool Bool where
  q₀ := false
  step q b := if q then (false, [b]) else (b, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma stripFramesT_run_frame_append (w rest : List Bool) :
    stripFramesT.run false (delimit w ++ rest) = w ++ stripFramesT.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [delimit, List.cons_append, stripFramesT]
    exact congrArg (b :: ·) ih

private lemma stripFramesT_run_encList {α : Type} (encA : α ↪ List Bool) (xs : List α) :
    stripFramesT.run false (encList encA xs) = xs.flatMap (fun a => encA a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [encList_cons, List.flatMap_cons]
    rw [stripFramesT_run_frame_append, ih]

private lemma stripFrames_inO {α : Type} (encA : α ↪ List Bool) :
    ComputableInO (fun xs : List α => xs.flatMap (fun a => encA a)) (encList encA) encBits
      (fun xs => (encList encA xs).length) (fun xs => (encList encA xs).length) :=
  (ComputableInDegree.of_transducer stripFramesT fun xs =>
    (stripFramesT_run_encList encA xs).symm).inO_one

/-- Fixed-width flat list encoding `xs ↦ xs.flatMap encA`, injective whenever every codeword has
constant positive length `w`. -/
private def encFlatList {α : Type} (encA : α ↪ List Bool) (w : ℕ) (hw : 0 < w)
    (hlen : ∀ a, (encA a).length = w) : List α ↪ List Bool :=
  ⟨fun xs => xs.flatMap fun a => encA a,
    List.flatMap_injective_of_forall_length_eq hw hlen encA.injective⟩

private lemma length_encFlatList {α : Type} (encA : α ↪ List Bool) (w : ℕ) (hw : 0 < w)
    (hlen : ∀ a, (encA a).length = w) (xs : List α) :
    (encFlatList encA w hw hlen xs).length = w * xs.length :=
  (List.length_flatMap_of_forall_length_eq fun a _ => hlen a).trans (Nat.mul_comm _ _)

/-! #### Linear-time frame-length cap checker (6-state 1-work-tape TM) -/

private def checkMaxFrameLenAux (cap : ℕ) : Bool → ℕ → List Bool → Bool
  | _, _, [] => true
  | false, cur, true :: rest =>
    if cur < cap then checkMaxFrameLenAux cap true (cur + 1) rest else false
  | false, _, false :: rest => checkMaxFrameLenAux cap false 0 rest
  | true, cur, _ :: rest => checkMaxFrameLenAux cap false cur rest

private def checkMaxFrameLen (cap : ℕ) (raw : List Bool) : Bool :=
  checkMaxFrameLenAux cap false 0 raw

private theorem checkMaxFrameLenAux_frame_append (cap : ℕ) (w rest : List Bool) :
    checkMaxFrameLenAux cap false 0 (delimit w ++ rest) =
      (decide (w.length ≤ cap) && checkMaxFrameLenAux cap false 0 rest) := by
  suffices h : ∀ (cur : ℕ) (u : List Bool), cur ≤ cap →
      checkMaxFrameLenAux cap false cur (delimit u ++ rest) =
        (decide (cur + u.length ≤ cap) && checkMaxFrameLenAux cap false 0 rest) by
    simpa only [zero_add] using h 0 w (Nat.zero_le cap)
  intro cur u
  induction u generalizing cur with
  | nil =>
    intro hcur
    simp only [delimit_nil, List.singleton_append, checkMaxFrameLenAux, List.length_nil, add_zero,
      hcur, decide_true, Bool.true_and]
  | cons b u ih =>
    intro hcur
    simp only [delimit_cons, List.cons_append, checkMaxFrameLenAux, List.length_cons]
    by_cases hlt : cur < cap
    · rw [ite_eq_left hlt]
      simpa only [show cur + 1 + u.length = cur + (u.length + 1) by omega] using
        ih (cur + 1) (by omega)
    · rw [ite_eq_right hlt]
      have hnot : ¬ cur + (u.length + 1) ≤ cap := by omega
      simp [hnot]

private theorem checkMaxFrameLen_encList_iff {α : Type} (enc : α ↪ List Bool) (cap : ℕ)
    (l : List α) :
    checkMaxFrameLen cap (encList enc l) = true ↔ ∀ a ∈ l, (enc a).length ≤ cap := by
  induction l with
  | nil => simp [checkMaxFrameLen, checkMaxFrameLenAux]
  | cons a l ih =>
    rw [checkMaxFrameLen, encList_cons, checkMaxFrameLenAux_frame_append, Bool.and_eq_true,
      decide_eq_true_eq]
    change (enc a).length ≤ cap ∧ checkMaxFrameLen cap (encList enc l) = true ↔ _
    rw [ih]
    simp

private inductive CheckFrameState
  | capEven | capOdd | rewindCap | scanEven | scanOdd | rewindFrame
  deriving DecidableEq

private instance : Finite CheckFrameState :=
  Finite.of_injective
    (fun s : CheckFrameState => match s with
      | .capEven => (0 : Fin 6)
      | .capOdd => 1
      | .rewindCap => 2
      | .scanEven => 3
      | .scanOdd => 4
      | .rewindFrame => 5)
    (fun a b h => by cases a <;> cases b <;> first | rfl | (simp at h))

private def checkFrameAction : CheckFrameState → Option Bool → Option Bool →
    Action 1 Bool CheckFrameState
  | .capEven, some true, _ => ⟨1, fun _ => (some (some true), 1), none, some .capOdd⟩
  | .capEven, _, _ => ⟨1, fun _ => (none, -1), none, some .rewindCap⟩
  | .capOdd, _, _ => ⟨1, fun _ => (none, 0), none, some .capEven⟩
  | .rewindCap, _, some _ => ⟨0, fun _ => (none, -1), none, some .rewindCap⟩
  | .rewindCap, _, none => ⟨0, fun _ => (none, 1), none, some .scanEven⟩
  | .scanEven, none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
  | .scanEven, some true, some _ => ⟨1, fun _ => (none, 1), none, some .scanOdd⟩
  | .scanEven, some true, none => ⟨0, fun _ => (none, 0), some false, none⟩
  | .scanEven, some false, _ => ⟨1, fun _ => (none, -1), none, some .rewindFrame⟩
  | .scanOdd, none, _ => ⟨0, fun _ => (none, 0), some true, none⟩
  | .scanOdd, some _, _ => ⟨1, fun _ => (none, 0), none, some .scanEven⟩
  | .rewindFrame, _, some _ => ⟨0, fun _ => (none, -1), none, some .rewindFrame⟩
  | .rewindFrame, _, none => ⟨0, fun _ => (none, 1), none, some .scanEven⟩

private def checkFrameTM : MultiTapeTM 1 Bool CheckFrameState :=
  MultiTapeTM.ofTr .capEven fun s i ws => checkFrameAction s i (ws 0)

private lemma checkFrameTM_tr (s : CheckFrameState) (i y : Option Bool) :
    checkFrameTM.tr s i (fun _ => y) = checkFrameAction s i y := by
  rw [checkFrameTM, MultiTapeTM.tr_ofTr]

private def capTape (cap : ℕ) : ℤ → Option Bool :=
  fun z => if 0 ≤ z ∧ z < cap then some true else none

private lemma seg_copyCap (cap : ℕ) (raw : List Bool) :
    let w := delimit (encUnary cap) ++ raw
    ∀ m ≤ cap,
      Seg checkFrameTM (cells cap)
        (cfgAt w (some .capEven) (1 + 2 * m) (capTape m) (m : ℤ) [])
        (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) [])
        (2 * (cap - m)) := by
  intro w m hm
  induction d : cap - m generalizing m with
  | zero =>
    have hmeq : m = cap := by omega
    subst hmeq
    exact Seg.refl (cfgAt_mem_cells (by omega) (by omega))
  | succ d ih =>
    have hm_lt : m < cap := by omega
    have hw_len : w.length = 2 * cap + 1 + raw.length := by enc_len [w]
    have hin1 : inputAt w (min (1 + 2 * m) (w.length + 1)) = some true := by
      rw [Nat.min_eq_left (by omega)]
      simp only [w, inputAt, show 1 + 2 * m ≠ 0 by omega, ↓reduceIte,
        show 1 + 2 * m - 1 = 2 * m by omega]
      exact (getElem?_delimit_append (encUnary cap) raw (i := m)
        (by simp [encUnary_apply, hm_lt])).1
    have hin2 : inputAt w (min (1 + 2 * m + 1) (w.length + 1)) = some true := by
      rw [Nat.min_eq_left (by omega)]
      simp only [w, inputAt, show 1 + 2 * m + 1 ≠ 0 by omega, ↓reduceIte,
        show 1 + 2 * m + 1 - 1 = 2 * m + 1 by omega]
      have h2 := (getElem?_delimit_append (encUnary cap) raw (i := m)
        (by simp [encUnary_apply, hm_lt])).2
      simpa [encUnary_apply] using h2
    have hupd : Function.update (capTape m) (m : ℤ) (some true) = capTape (m + 1) := by
      funext z
      simp only [Function.update_apply, capTape]
      split_ifs <;> first | rfl | omega
    have hstep1 : checkFrameTM.step
        (cfgAt w (some .capEven) (1 + 2 * m) (capTape m) (m : ℤ) []) =
        cfgAt w (some .capOdd) (1 + 2 * m + 1) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin1]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
      rw [hupd, Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      exact cfgAt_congr rfl (by push_cast; rfl)
    have hstep2 : checkFrameTM.step
        (cfgAt w (some .capOdd) (1 + 2 * m + 1) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) []) =
        cfgAt w (some .capEven) (1 + 2 * (m + 1)) (capTape (m + 1)) ((m + 1 : ℕ) : ℤ) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin2]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_zero, add_zero]
      rw [Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      exact cfgAt_congr (by omega) rfl
    have h1 := Seg.single (S := cells cap) (cfgAt_mem_cells (by omega) (by omega)) hstep1
      (cfgAt_mem_cells (by omega) (by omega))
    have h2 := Seg.single (S := cells cap) (cfgAt_mem_cells (by omega) (by omega)) hstep2
      (cfgAt_mem_cells (by omega) (by omega))
    exact ((h1.trans h2).trans (ih (m + 1) (by omega) (by omega))).mono (by omega)

private lemma seg_rewind (cap : ℕ) (raw : List Bool) (st : CheckFrameState)
    (hst : st = .rewindCap ∨ st = .rewindFrame) (p : ℕ) :
    let w := delimit (encUnary cap) ++ raw
    ∀ k ≤ cap,
      Seg checkFrameTM (cells cap)
        (cfgAt w (some st) p (capTape cap) ((k : ℤ) - 1) [])
        (cfgAt w (some .scanEven) p (capTape cap) 0 [])
        (k + 1) := by
  intro w k hk
  induction k with
  | zero =>
    have hcell : capTape cap ((0 : ℤ) - 1) = none := by simp [capTape]
    have hstep : checkFrameTM.step (cfgAt w (some st) p (capTape cap) ((0 : ℤ) - 1) []) =
        cfgAt w (some .scanEven) p (capTape cap) 0 [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hcell]
      rcases hst with rfl | rfl <;>
        · simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) (by omega)
    exact Seg.single (cfgAt_mem_cells (by omega) (by omega)) hstep
      (cfgAt_mem_cells (by omega) (by omega))
  | succ k ih =>
    have hcell : capTape cap (((k + 1 : ℕ) : ℤ) - 1) = some true := by
      simp only [capTape]
      rw [ite_eq_left (by omega)]
    have hstep : checkFrameTM.step (cfgAt w (some st) p (capTape cap) (((k + 1 : ℕ) : ℤ) - 1) []) =
        cfgAt w (some st) p (capTape cap) ((k : ℤ) - 1) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hcell]
      rcases hst with rfl | rfl <;>
        · simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) (by push_cast; omega)
    exact ((Seg.single (S := cells cap) (cfgAt_mem_cells (by omega) (by omega)) hstep
      (cfgAt_mem_cells (by omega) (by omega))).trans (ih (by omega))).mono (by omega)

private lemma seg_step {cap : ℕ} {w : List Bool} {s₁ s₂ : Option CheckFrameState} {p₁ p₂ : ℕ}
    {t₁ t₂ : ℤ → Option Bool} {h₁ h₂ : ℤ} {o₁ o₂ : List Bool}
    (hstep : checkFrameTM.step (cfgAt w s₁ p₁ t₁ h₁ o₁) = cfgAt w s₂ p₂ t₂ h₂ o₂)
    (hh₁ : -1 ≤ h₁ ∧ h₁ ≤ cap) (hh₂ : -1 ≤ h₂ ∧ h₂ ≤ cap) :
    Seg checkFrameTM (cells cap) (cfgAt w s₁ p₁ t₁ h₁ o₁) (cfgAt w s₂ p₂ t₂ h₂ o₂) 1 :=
  Seg.single (cfgAt_mem_cells hh₁.1 hh₁.2) hstep (cfgAt_mem_cells hh₂.1 hh₂.2)

private lemma seg_scan (cap : ℕ) (raw : List Bool) :
    let w := delimit (encUnary cap) ++ raw
    ∀ (rest : List Bool) (inBit : Bool) (cur : ℕ),
      cur ≤ cap →
      raw.drop (raw.length - rest.length) = rest →
      rest.length ≤ raw.length →
      ∃ (p' : ℕ) (h' : ℤ), -1 ≤ h' ∧ h' ≤ cap ∧
        Seg checkFrameTM (cells cap)
          (cfgAt w (some (if inBit then .scanOdd else .scanEven))
            (2 * cap + 2 + (raw.length - rest.length)) (capTape cap) (cur : ℤ) [])
          (cfgAt w none p' (capTape cap) h'
            [checkMaxFrameLenAux cap inBit cur rest])
          (2 * rest.length + cur + 2) := by
  intro w rest
  have hw_len : w.length = 2 * cap + 1 + raw.length := by enc_len [w]
  induction rest with
  | nil =>
    intro inBit cur hcur _ _
    have hin : inputAt w (min (2 * cap + 2 + (raw.length - 0)) (w.length + 1)) = none := by
      rw [Nat.sub_zero, Nat.min_eq_left (by omega)]
      simp only [inputAt, show 2 * cap + 2 + raw.length ≠ 0 by omega, ↓reduceIte,
        show 2 * cap + 2 + raw.length - 1 = w.length by omega, List.getElem?_eq_none le_rfl]
    refine ⟨2 * cap + 2 + raw.length, cur, by omega, by omega,
      (seg_step ?_ (by omega) (by omega)).mono (by omega)⟩
    simp only [List.length_nil, checkMaxFrameLenAux]
    rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
    cases inBit <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, checkFrameAction, List.nil_append,
          Option.toList_some, SignType.coe_zero, add_zero]
        rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
        exact cfgAt_congr (by omega) rfl
  | cons b rest ih =>
    intro inBit cur hcur hdrop hlen
    simp only [List.length_cons] at hdrop hlen ⊢
    set pos := 2 * cap + 2 + (raw.length - (rest.length + 1))
    have hpos_lt : pos ≤ w.length := by omega
    have hpos_next : pos + 1 = 2 * cap + 2 + (raw.length - rest.length) := by omega
    have hin : inputAt w (min pos (w.length + 1)) = some b := by
      rw [Nat.min_eq_left (by omega)]
      simp only [w, inputAt, show pos ≠ 0 by omega, ↓reduceIte]
      have hidx : pos - 1 = (delimit (encUnary cap)).length + (raw.length - (rest.length + 1)) := by
        enc_len
      rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have hget : raw[raw.length - (rest.length + 1)]? =
          (raw.drop (raw.length - (rest.length + 1)))[0]? := by simp [List.getElem?_drop]
      rw [hget, hdrop]
      rfl
    have hdrop_next : raw.drop (raw.length - rest.length) = rest := by
      rw [show raw.length - rest.length = raw.length - (rest.length + 1) + 1 by omega,
        ← List.tail_drop, hdrop]
      rfl
    cases inBit
    · cases b
      · have hstep : checkFrameTM.step (cfgAt w (some .scanEven) pos (capTape cap) (cur : ℤ) []) =
            cfgAt w (some .rewindFrame) (pos + 1) (capTape cap) ((cur : ℤ) - 1) [] := by
          rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
          simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
          rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
          exact cfgAt_congr rfl (by omega)
        have hrew := seg_rewind cap raw .rewindFrame (Or.inr rfl) (pos + 1) cur hcur
        obtain ⟨p', h', h1, h2, hrest⟩ := ih false 0 (Nat.zero_le cap) hdrop_next (by omega)
        rw [← hpos_next] at hrest
        exact ⟨p', h', h1, h2, by
          simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux] using
            ((seg_step hstep (by omega) (by omega)).trans (hrew.trans hrest)).mono (by omega)⟩
      · by_cases hlt : cur < cap
        · have hcell : capTape cap (cur : ℤ) = some true := by
            simp only [capTape]
            rw [ite_eq_left (by omega)]
          have hstep : checkFrameTM.step (cfgAt w (some .scanEven) pos (capTape cap) (cur : ℤ) []) =
              cfgAt w (some .scanOdd) (pos + 1) (capTape cap) ((cur + 1 : ℕ) : ℤ) [] := by
            rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin, hcell]
            simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_one]
            rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
            exact cfgAt_congr rfl (by push_cast; omega)
          obtain ⟨p', h', h1, h2, hrest⟩ := ih true (cur + 1) (by omega) hdrop_next (by omega)
          rw [← hpos_next] at hrest
          exact ⟨p', h', h1, h2, by
            simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux, hlt] using
              ((seg_step hstep (by omega) (by omega)).trans hrest).mono (by omega)⟩
        · have hcell : capTape cap (cur : ℤ) = none := by
            simp only [capTape]
            rw [ite_eq_right (by omega)]
          refine ⟨pos, cur, by omega, by omega, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux, hlt]
          refine (seg_step (cap := cap) ?_ (by omega) (by omega)).mono (by omega)
          rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin, hcell]
          simp only [checkFrameAction, List.nil_append, Option.toList_some, SignType.coe_zero,
            add_zero]
          rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
          exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    · have hstep : checkFrameTM.step (cfgAt w (some .scanOdd) pos (capTape cap) (cur : ℤ) []) =
          cfgAt w (some .scanEven) (pos + 1) (capTape cap) (cur : ℤ) [] := by
        rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hin]
        simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_zero,
          add_zero]
        rw [Nat.min_eq_left (by omega), moveInputPosNat_one hpos_lt]
      obtain ⟨p', h', h1, h2, hrest⟩ := ih false cur hcur hdrop_next (by omega)
      rw [← hpos_next] at hrest
      exact ⟨p', h', h1, h2, by
        simpa only [Bool.false_eq_true, ↓reduceIte, checkMaxFrameLenAux] using
          ((seg_step hstep (by omega) (by omega)).trans hrest).mono (by omega)⟩

private theorem checkMaxFrameLen_inO :
    ComputableInO (fun p : ℕ × List Bool => checkMaxFrameLen p.1 p.2)
      (encProd encUnary encBits) encBool
      (fun p => (encProd encUnary encBits p).length)
      (fun p => (encProd encUnary encBits p).length) := by
  have hcomp : ComputableInTimeAndSpace (fun p : ℕ × List Bool => checkMaxFrameLen p.1 p.2)
      (encProd encUnary encBits) encBool
      (fun p => 4 * p.1 + 2 * p.2.length + 6) (fun p => p.1 + 2) := by
    refine ⟨1, CheckFrameState, inferInstance, checkFrameTM, fun ⟨cap, raw⟩ => ?_⟩
    set w := delimit (encUnary cap) ++ raw
    have hw_len : w.length = 2 * cap + 1 + raw.length := by enc_len [w]
    have hinit : checkFrameTM.initCfg w = cfgAt w (some .capEven) 1 (capTape 0) 0 [] := by
      refine Cfg.ext rfl (Fin.ext (by simp [Cfg.init, cfgAt]))
        (funext fun i => funext fun z => by simp [Cfg.init, cfgAt, capTape])
        (funext fun i => by simp [Cfg.init, cfgAt]) rfl
    have hcopy := seg_copyCap cap raw 0 (Nat.zero_le cap)
    have hclose_in : inputAt w (min (1 + 2 * cap) (w.length + 1)) = some false := by
      rw [Nat.min_eq_left (by omega)]
      simp only [w, inputAt, show 1 + 2 * cap ≠ 0 by omega, ↓reduceIte,
        show 1 + 2 * cap - 1 = 2 * cap by omega]
      simpa only [encUnary_apply, List.length_replicate] using
        getElem?_delimit_append_length (encUnary cap) raw
    have hclose : checkFrameTM.step
        (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) []) =
        cfgAt w (some .rewindCap) (2 * cap + 2) (capTape cap) ((cap : ℤ) - 1) [] := by
      rw [step_cfgAt (f := checkFrameAction) checkFrameTM_tr, hclose_in]
      simp only [checkFrameAction, List.append_nil, Option.toList_none, SignType.coe_neg_one]
      rw [Nat.min_eq_left (by omega), moveInputPosNat_one (by omega)]
      exact cfgAt_congr (by omega) (by omega)
    have hrew := seg_rewind cap raw .rewindCap (Or.inl rfl) (2 * cap + 2) cap le_rfl
    obtain ⟨p', h', -, -, hscan⟩ := seg_scan cap raw raw false 0 (Nat.zero_le cap)
      (by simp) le_rfl
    simp only [Nat.sub_self, add_zero, Bool.false_eq_true, ↓reduceIte] at hscan
    have htotal : Seg checkFrameTM (cells cap) (checkFrameTM.initCfg w)
        (cfgAt w none p' (capTape cap) h' [checkMaxFrameLen cap raw])
        (4 * cap + 2 * raw.length + 6) := by
      rw [hinit]
      have h1 : Seg checkFrameTM (cells cap)
          (cfgAt w (some .capEven) 1 (capTape 0) 0 [])
          (cfgAt w (some .capEven) (1 + 2 * cap) (capTape cap) (cap : ℤ) []) (2 * cap) := by
        simpa only [Nat.mul_zero, add_zero, Nat.sub_zero, Nat.cast_zero] using hcopy
      have h2 := Seg.single (S := cells cap) (cfgAt_mem_cells (by omega) (by omega)) hclose
        (cfgAt_mem_cells (by omega) (by omega))
      exact ((h1.trans h2).trans (hrew.trans hscan)).mono (by omega)
    obtain ⟨m, hm, hrun, hcells⟩ := htotal
    have hhalt : (checkFrameTM.runFrom (checkFrameTM.initCfg w) m).Halted := by
      rw [hrun]
      rfl
    change checkFrameTM.ComputesInTimeAndSpace w [checkMaxFrameLen cap raw]
      (4 * cap + 2 * raw.length + 6) (cap + 2)
    refine ⟨⟨m, hhalt, by rw [hrun]; rfl⟩, runsInTime_of_halted ?_,
      runsInSpace_of_halted hhalt ?_⟩
    · rw [runFrom_eq_of_halt _ _ hm hhalt]
      exact hhalt
    · simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      refine (spaceUsedByTape_le_card _ hcells).trans_eq ?_
      simp only [cells, Int.card_Icc]
      omega
  exact ComputableInO.of_bounds hcomp 8 (fun _ => by enc_len) (fun _ => by enc_len)
    (fun _ => by enc_len)

private lemma min_moveInputPosNat_one {n pos : ℕ} (hle : pos ≤ n) :
    min (moveInputPosNat n (min pos (n + 1)) 1) (n + 1) = min (pos + 1) (n + 1) := by
  rw [Nat.min_eq_left (by omega : pos ≤ n + 1), moveInputPosNat_one hle]

/-- Fixed 2-bit encoding of `Option Bool`. -/
private def encOptBool : Option Bool → List Bool
  | none => [false, false]
  | some b => [true, b]

/-- Fixed 2-bit encoding of `Option (Option Bool)` (no-write, write-blank, write-0, write-1). -/
private def encOptOptBool : Option (Option Bool) → List Bool
  | none => [false, false]
  | some none => [false, true]
  | some (some false) => [true, false]
  | some (some true) => [true, true]

/-- Fixed 2-bit encoding of `SignType`. -/
private def encSign2 : SignType → List Bool
  | .zero => [false, false]
  | .pos => [true, false]
  | .neg => [true, true]

private def decodeWrt2 (b0 b1 : Bool) : Option (Option Bool) :=
  match b0, b1 with
  | false, false => none
  | false, true => some none
  | true, false => some (some false)
  | true, true => some (some true)

private def decodeMov2 (b0 b1 : Bool) : SignType :=
  if !b0 then .zero else if !b1 then .pos else .neg

private lemma encOptBool_inj : Function.Injective encOptBool := by
  intro a b h
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> simp_all [encOptBool]

private lemma encOptOptBool_inj : Function.Injective encOptOptBool := by
  intro a b h
  rcases a with _ | (_ | (_ | _)) <;> rcases b with _ | (_ | (_ | _)) <;>
    simp_all [encOptOptBool]

private lemma encSign2_inj : Function.Injective encSign2 := by
  intro a b h; cases a <;> cases b <;> simp_all [encSign2]

/-- One step's action on a single work tape. -/
private structure WorkOp where
  exp : Option Bool
  wrt : Option (Option Bool)
  mov : SignType
  deriving DecidableEq

private def encWorkOpFun (op : WorkOp) : List Bool :=
  encOptBool op.exp ++ encOptOptBool op.wrt ++ encSign2 op.mov

private lemma encWorkOpFun_len (op : WorkOp) : (encWorkOpFun op).length = 6 := by
  rcases op with ⟨e, w, m⟩
  rcases e with _ | (_ | _) <;> rcases w with _ | (_ | (_ | _)) <;> cases m <;> rfl

private lemma encWorkOpFun_inj : Function.Injective encWorkOpFun := by
  rintro ⟨e1, w1, m1⟩ ⟨e2, w2, m2⟩ h
  have h1 : encOptBool e1 = encOptBool e2 := by
    have := congrArg (List.take 2) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      simp_all [encWorkOpFun, encOptBool]
  have h2 : encOptOptBool w1 = encOptOptBool w2 := by
    have := congrArg (fun l => (l.drop 2).take 2) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      rcases w1 with _ | (_ | (_ | _)) <;> rcases w2 with _ | (_ | (_ | _)) <;>
      simp_all [encWorkOpFun, encOptBool, encOptOptBool]
  have h3 : encSign2 m1 = encSign2 m2 := by
    have := congrArg (List.drop 4) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      rcases w1 with _ | (_ | (_ | _)) <;> rcases w2 with _ | (_ | (_ | _)) <;>
      cases m1 <;> cases m2 <;>
      simp_all [encWorkOpFun, encOptBool, encOptOptBool, encSign2]
  rw [encOptBool_inj h1, encOptOptBool_inj h2, encSign2_inj h3]

private def encWorkOp : WorkOp ↪ List Bool := ⟨encWorkOpFun, encWorkOpFun_inj⟩

private lemma length_encList_encWorkOp (ops : List WorkOp) :
    (encList encWorkOp ops).length = 13 * ops.length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [encList_cons, List.length_append, length_delimit, List.length_cons, ih]
    have h6 : (encWorkOp op).length = 6 := encWorkOpFun_len op
    omega

/-- Pure reference semantics for checking a sequence of `WorkOp`s on a single work tape. -/
private def simWorkTape : List WorkOp → (ℤ → Option Bool) → ℤ → Bool
  | [], _, _ => true
  | op :: rest, tape, h =>
    if tape h = op.exp then
      let tape' := match op.wrt with
        | none => tape
        | some v => Function.update tape h v
      simWorkTape rest tape' (h + (op.mov : ℤ))
    else false

/-! #### 1-work-tape TM verifying a flat 6-bit `WorkOp` stream in `O(|ops|)` time -/

private inductive WorkState
  | readExp0
  | readExp1 (isSome : Bool)
  | readWrt0
  | readWrt1 (b0 : Bool)
  | readMov0 (wrt : Option (Option Bool))
  | readMov1 (wrt : Option (Option Bool)) (b0 : Bool)
  deriving DecidableEq

private instance : Finite WorkState := by
  let g : WorkState → Unit ⊕ Bool ⊕ Unit ⊕ Bool ⊕ Option (Option Bool) ⊕
      (Option (Option Bool) × Bool) := fun
    | .readExp0 => .inl ()
    | .readExp1 b => .inr (.inl b)
    | .readWrt0 => .inr (.inr (.inl ()))
    | .readWrt1 b => .inr (.inr (.inr (.inl b)))
    | .readMov0 w => .inr (.inr (.inr (.inr (.inl w))))
    | .readMov1 w b => .inr (.inr (.inr (.inr (.inr (w, b)))))
  exact Finite.of_injective g fun a b h => by
    cases a <;> cases b <;> simp_all [g]

private def workAct (st : WorkState) (inp work : Option Bool) : Action 1 Bool WorkState :=
  match st, inp with
  | .readExp0, none => ⟨0, fun _ => (none, 0), some true, none⟩
  | .readExp0, some false =>
    if work = none then ⟨1, fun _ => (none, 0), none, some (.readExp1 false)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readExp0, some true => ⟨1, fun _ => (none, 0), none, some (.readExp1 true)⟩
  | .readExp1 false, some _ => ⟨1, fun _ => (none, 0), none, some .readWrt0⟩
  | .readExp1 true, some e1 =>
    if work = some e1 then ⟨1, fun _ => (none, 0), none, some .readWrt0⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readWrt0, some w0 => ⟨1, fun _ => (none, 0), none, some (.readWrt1 w0)⟩
  | .readWrt1 w0, some w1 =>
    ⟨1, fun _ => (none, 0), none, some (.readMov0 (decodeWrt2 w0 w1))⟩
  | .readMov0 wrt, some m0 => ⟨1, fun _ => (none, 0), none, some (.readMov1 wrt m0)⟩
  | .readMov1 wrt m0, some m1 =>
    ⟨1, fun _ => (wrt, decodeMov2 m0 m1), none, some .readExp0⟩
  | _, none => ⟨0, fun _ => (none, 0), some false, none⟩

private def workTapeCheckTM : MultiTapeTM 1 Bool WorkState :=
  MultiTapeTM.ofTr .readExp0 fun st inp w => workAct st inp (w 0)

private lemma workTapeCheckTM_tr (st : WorkState) (inp work : Option Bool) :
    workTapeCheckTM.tr st inp (fun _ => work) = workAct st inp work :=
  tr_ofTr ..

private lemma inputAt_of_drop {w rest : List Bool} {pos : ℕ} {b : Bool}
    (hpos : 1 ≤ pos) (hdrop : w.drop (pos - 1) = b :: rest) :
    inputAt w (min pos (w.length + 1)) = some b ∧ pos ≤ w.length ∧
      w.drop pos = rest := by
  have hlt : pos - 1 < w.length := by
    by_contra h
    rw [List.drop_eq_nil_of_le (by omega)] at hdrop
    simp at hdrop
  have hmin : min pos (w.length + 1) = pos := Nat.min_eq_left (by omega)
  refine ⟨?_, by omega, ?_⟩
  · rw [hmin, inputAt, ite_eq_right (by omega)]
    have hget : w[pos - 1]? = (w.drop (pos - 1))[0]? := by simp [List.getElem?_drop]
    rw [hget, hdrop]; rfl
  · have : w.drop pos = (w.drop (pos - 1)).tail := by
      rw [List.tail_drop, show pos - 1 + 1 = pos by omega]
    rw [this, hdrop]; rfl

private lemma inputAt_of_drop_nil {w : List Bool} {pos : ℕ} (hpos : 1 ≤ pos)
    (hdrop : w.drop (pos - 1) = []) :
    inputAt w (min pos (w.length + 1)) = none := by
  have hge : w.length ≤ pos - 1 := List.drop_eq_nil_iff.mp hdrop
  rw [Nat.min_eq_right (by omega), inputAt, ite_eq_right (by omega),
    show w.length + 1 - 1 = w.length by omega, List.getElem?_eq_none le_rfl]

/-- Shared two-bit expected-symbol mismatch rejection for `workTapeCheckTM` and `inTapeCheckTM`. -/
private lemma seg_readExp_mismatch {Q : Type} {M : MultiTapeTM 1 Bool Q}
    {act : Q → Option Bool → Option Bool → Action 1 Bool Q}
    (htr : ∀ s i y, M.tr s i (fun _ => y) = act s i y)
    {w : List Bool} {S : Finset ℤ} {pos : ℕ} {tape : ℤ → Option Bool} {h : ℤ}
    {s0 s1 : Q} {exp : Option Bool} {e0 e1 : Bool}
    (hmem : h ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0) (hle0 : pos ≤ w.length)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hmatch : tape h ≠ exp)
    (hact0_none : exp = none →
      act s0 (some false) (tape h) = ⟨0, fun _ => (none, 0), some false, none⟩)
    (hact0_some : act s0 (some true) (tape h) = ⟨1, fun _ => (none, 0), none, some s1⟩)
    (hact1_some : ∀ b, exp = some b →
      act s1 (some b) (tape h) = ⟨0, fun _ => (none, 0), some false, none⟩) :
    ∃ p' : ℕ, Seg M S
      (cfgAt w (some s0) pos tape h [])
      (cfgAt w none p' tape h [false]) 2 := by
  rcases exp with _ | b
  · simp only [encOptBool, List.cons.injEq, and_true] at he_eq
    obtain ⟨rfl, rfl⟩ := he_eq
    have hst0 : M.step (cfgAt w (some s0) pos tape h []) = cfgAt w none pos tape h [false] := by
      rw [step_cfgAt htr, hin0, hact0_none rfl]
      simp only [SignType.coe_zero, add_zero, List.nil_append, Option.toList_some]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    exact ⟨pos, (Seg.single hmem hst0 hmem).mono (by omega)⟩
  · simp only [encOptBool, List.cons.injEq, and_true] at he_eq
    obtain ⟨rfl, rfl⟩ := he_eq
    have hst0 : M.step (cfgAt w (some s0) pos tape h []) =
        cfgAt w (some s1) (pos + 1) tape h [] := by
      rw [step_cfgAt htr, hin0, hact0_some]
      simp only [SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr (min_moveInputPosNat_one hle0) rfl
    have hst1 : M.step (cfgAt w (some s1) (pos + 1) tape h []) =
        cfgAt w none (pos + 1) tape h [false] := by
      rw [step_cfgAt htr, hin1, hact1_some b rfl]
      simp only [SignType.coe_zero, add_zero, List.nil_append, Option.toList_some]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    exact ⟨pos + 1, (Seg.single hmem hst0 hmem).trans (Seg.single hmem hst1 hmem)⟩

private lemma seg_workTapeCheck_readExp_match {w : List Bool} {S : Finset ℤ} {pos : ℕ}
    {tape : ℤ → Option Bool} {h : ℤ} {exp : Option Bool} {e0 e1 : Bool}
    (hmem : h ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0) (hle0 : pos ≤ w.length)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1) (hle1 : pos + 1 ≤ w.length)
    (hmatch : tape h = exp) :
    Seg workTapeCheckTM S
      (cfgAt w (some .readExp0) pos tape h [])
      (cfgAt w (some .readWrt0) (pos + 2) tape h []) 2 := by
  have hst0 : workTapeCheckTM.step (cfgAt w (some .readExp0) pos tape h []) =
      cfgAt w (some (.readExp1 e0)) (pos + 1) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin0]
    cases exp <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
      obtain ⟨rfl, rfl⟩ := he_eq <;>
      simp only [workAct, hmatch, ↓reduceIte, SignType.coe_zero, add_zero, List.append_nil,
        Option.toList_none] <;>
      exact cfgAt_congr (min_moveInputPosNat_one hle0) rfl
  have hst1 : workTapeCheckTM.step
      (cfgAt w (some (.readExp1 e0)) (pos + 1) tape h []) =
      cfgAt w (some .readWrt0) (pos + 2) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin1]
    cases exp <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
      obtain ⟨rfl, rfl⟩ := he_eq <;>
      simp only [workAct, hmatch, ↓reduceIte, SignType.coe_zero, add_zero, List.append_nil,
        Option.toList_none] <;>
      exact cfgAt_congr (min_moveInputPosNat_one hle1) rfl
  exact (Seg.single hmem hst0 hmem).trans (Seg.single hmem hst1 hmem)

private lemma seg_workTapeCheck_readExp_mismatch {w : List Bool} {S : Finset ℤ} {pos : ℕ}
    {tape : ℤ → Option Bool} {h : ℤ} {exp : Option Bool} {e0 e1 : Bool}
    (hmem : h ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0) (hle0 : pos ≤ w.length)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hmatch : tape h ≠ exp) :
    ∃ p' : ℕ, Seg workTapeCheckTM S
      (cfgAt w (some .readExp0) pos tape h [])
      (cfgAt w none p' tape h [false]) 2 :=
  seg_readExp_mismatch workTapeCheckTM_tr (s1 := .readExp1 true) hmem he_eq hin0 hle0 hin1 hmatch
    (fun h0 => by subst h0; simp [workAct, hmatch])
    rfl
    (fun b hb => by subst hb; simp [workAct, hmatch])

private lemma seg_workTapeCheck_writeMove {w : List Bool} {S : Finset ℤ} {pos : ℕ}
    {tape : ℤ → Option Bool} {h : ℤ} {wrt : Option (Option Bool)} {mov : SignType}
    {w0 w1 m0 m1 : Bool}
    (hmem_h : h ∈ S) (hmem_h1 : h + (mov : ℤ) ∈ S)
    (hin2 : inputAt w (min (pos + 2) (w.length + 1)) = some w0) (hle2 : pos + 2 ≤ w.length)
    (hin3 : inputAt w (min (pos + 3) (w.length + 1)) = some w1) (hle3 : pos + 3 ≤ w.length)
    (hin4 : inputAt w (min (pos + 4) (w.length + 1)) = some m0) (hle4 : pos + 4 ≤ w.length)
    (hin5 : inputAt w (min (pos + 5) (w.length + 1)) = some m1) (hle5 : pos + 5 ≤ w.length)
    (hdw : decodeWrt2 w0 w1 = wrt) (hdm : decodeMov2 m0 m1 = mov) :
    let tape1 : ℤ → Option Bool := match wrt with
      | none => tape
      | some v => Function.update tape h v
    Seg workTapeCheckTM S
      (cfgAt w (some .readWrt0) (pos + 2) tape h [])
      (cfgAt w (some .readExp0) (pos + 6) tape1 (h + (mov : ℤ)) []) 4 := by
  intro tape1
  have hs2 : workTapeCheckTM.step (cfgAt w (some .readWrt0) (pos + 2) tape h []) =
      cfgAt w (some (.readWrt1 w0)) (pos + 3) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin2]
    simp only [workAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    exact cfgAt_congr (min_moveInputPosNat_one hle2) rfl
  have hs3 : workTapeCheckTM.step (cfgAt w (some (.readWrt1 w0)) (pos + 3) tape h []) =
      cfgAt w (some (.readMov0 wrt)) (pos + 4) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin3]
    simp only [workAct, hdw, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    exact cfgAt_congr (min_moveInputPosNat_one hle3) rfl
  have hs4 : workTapeCheckTM.step (cfgAt w (some (.readMov0 wrt)) (pos + 4) tape h []) =
      cfgAt w (some (.readMov1 wrt m0)) (pos + 5) tape h [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin4]
    simp only [workAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
    exact cfgAt_congr (min_moveInputPosNat_one hle4) rfl
  have hs5 : workTapeCheckTM.step (cfgAt w (some (.readMov1 wrt m0)) (pos + 5) tape h []) =
      cfgAt w (some .readExp0) (pos + 6) tape1 (h + (mov : ℤ)) [] := by
    rw [step_cfgAt workTapeCheckTM_tr, hin5]
    simp only [workAct, hdm, List.append_nil, Option.toList_none]
    cases wrt <;> exact cfgAt_congr (min_moveInputPosNat_one hle5) rfl
  exact (((Seg.single hmem_h hs2 hmem_h).trans (Seg.single hmem_h hs3 hmem_h)).trans
    (Seg.single hmem_h hs4 hmem_h)).trans (Seg.single hmem_h hs5 hmem_h1)

private lemma seg_workTapeCheck (w : List Bool) :
    ∀ (ops : List WorkOp) (pos : ℕ) (tape : ℤ → Option Bool) (h : ℤ),
      1 ≤ pos →
      w.drop (pos - 1) = ops.flatMap (fun op => encWorkOp op) →
      ∃ (p' : ℕ) (tape' : ℤ → Option Bool) (h' : ℤ),
        Seg workTapeCheckTM (Finset.Icc (h - ops.length) (h + ops.length))
          (cfgAt w (some .readExp0) pos tape h [])
          (cfgAt w none p' tape' h' [simWorkTape ops tape h])
          (6 * ops.length + 1) := by
  intro ops
  induction ops with
  | nil =>
    intro pos tape h hpos hdrop
    have hin := inputAt_of_drop_nil hpos (by simpa using hdrop)
    refine ⟨pos, tape, h, ?_⟩
    have hstep : workTapeCheckTM.step (cfgAt w (some .readExp0) pos tape h []) =
        cfgAt w none pos tape h [true] := by
      rw [step_cfgAt workTapeCheckTM_tr, hin]
      simp only [workAct, SignType.coe_zero, add_zero, List.nil_append, Option.toList_some]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    have hmem : (cfgAt w (some WorkState.readExp0) pos tape h []).workTapePos 0 ∈
        Finset.Icc (h - (0 : ℕ)) (h + (0 : ℕ)) := by simp
    exact Seg.single hmem hstep (by simp)
  | cons op rest ih =>
    intro pos tape h hpos hdrop
    simp only [List.flatMap_cons, List.length_cons] at hdrop ⊢
    rcases op with ⟨exp, wrt, mov⟩
    set S : Finset ℤ := Finset.Icc (h - (rest.length + 1 : ℕ)) (h + (rest.length + 1 : ℕ))
    have hmem_h : h ∈ S := by
      simp only [S, Finset.mem_Icc]
      omega
    obtain ⟨e0, e1, he_eq⟩ : ∃ e0 e1, encOptBool exp = [e0, e1] := by
      rcases exp with _ | (_ | _) <;> exact ⟨_, _, rfl⟩
    obtain ⟨w0, w1, hw_eq⟩ : ∃ w0 w1, encOptOptBool wrt = [w0, w1] := by
      rcases wrt with _ | (_ | (_ | _)) <;> exact ⟨_, _, rfl⟩
    obtain ⟨m0, m1, hm_eq⟩ : ∃ m0 m1, encSign2 mov = [m0, m1] := by
      cases mov <;> exact ⟨_, _, rfl⟩
    have hflat : encWorkOp ⟨exp, wrt, mov⟩ ++ rest.flatMap (fun op => encWorkOp op) =
        e0 :: e1 :: w0 :: w1 :: m0 :: m1 :: rest.flatMap (fun op => encWorkOp op) := by
      simp only [encWorkOp, Function.Embedding.coeFn_mk, encWorkOpFun, he_eq, hw_eq, hm_eq]
      rfl
    rw [hflat] at hdrop
    obtain ⟨hin0, hle0, hd1⟩ := inputAt_of_drop (pos := pos) hpos hdrop
    obtain ⟨hin1, hle1, hd2⟩ := inputAt_of_drop (pos := pos + 1) (by omega) (by simpa using hd1)
    obtain ⟨hin2, hle2, hd3⟩ := inputAt_of_drop (pos := pos + 2) (by omega) (by simpa using hd2)
    obtain ⟨hin3, hle3, hd4⟩ := inputAt_of_drop (pos := pos + 3) (by omega) (by simpa using hd3)
    obtain ⟨hin4, hle4, hd5⟩ := inputAt_of_drop (pos := pos + 4) (by omega) (by simpa using hd4)
    obtain ⟨hin5, hle5, hd6⟩ := inputAt_of_drop (pos := pos + 5) (by omega) (by simpa using hd5)
    have hdw : decodeWrt2 w0 w1 = wrt := by
      rcases wrt with _ | (_ | (_ | _)) <;>
        (simp only [encOptOptBool, List.cons.injEq, and_true] at hw_eq
         obtain ⟨rfl, rfl⟩ := hw_eq
         rfl)
    have hdm : decodeMov2 m0 m1 = mov := by
      cases mov <;>
        (simp only [encSign2, List.cons.injEq, and_true] at hm_eq
         obtain ⟨rfl, rfl⟩ := hm_eq
         rfl)
    have hmov_abs : |(mov : ℤ)| ≤ 1 := by cases mov <;> decide
    by_cases hmatch : tape h = exp
    · have hs01 := seg_workTapeCheck_readExp_match hmem_h he_eq hin0 hle0 hin1 hle1 hmatch
      let tape1 : ℤ → Option Bool := match wrt with
        | none => tape
        | some v => Function.update tape h v
      let h1 : ℤ := h + (mov : ℤ)
      have hmem_h1 : h1 ∈ S := by
        simp only [S, Finset.mem_Icc, h1]
        have := abs_le.mp hmov_abs
        omega
      have hs25 := seg_workTapeCheck_writeMove (tape := tape) hmem_h hmem_h1 hin2 hle2 hin3 hle3
        hin4 hle4 hin5 hle5 hdw hdm
      have hseg6 : Seg workTapeCheckTM S (cfgAt w (some .readExp0) pos tape h [])
          (cfgAt w (some .readExp0) (pos + 6) tape1 h1 []) 6 := by
        cases wrt <;> exact hs01.trans hs25
      obtain ⟨p', tape', h', hrec⟩ := ih (pos + 6) tape1 h1 (by omega) (by simpa using hd6)
      have hsub : Finset.Icc (h1 - rest.length) (h1 + rest.length) ⊆ S := fun z hz => by
        simp only [Finset.mem_Icc, S, h1] at hz ⊢
        have := abs_le.mp hmov_abs
        omega
      have hrec' : Seg workTapeCheckTM S (cfgAt w (some .readExp0) (pos + 6) tape1 h1 [])
          (cfgAt w none p' tape' h' [simWorkTape rest tape1 h1]) (6 * rest.length + 1) := by
        obtain ⟨n, hn, hrun, hsp⟩ := hrec
        exact ⟨n, hn, hrun, fun j hj => hsub (hsp j hj)⟩
      refine ⟨p', tape', h', ?_⟩
      have hsim_step :
          simWorkTape (⟨exp, wrt, mov⟩ :: rest) tape h = simWorkTape rest tape1 h1 := by
        simp only [simWorkTape, hmatch, ↓reduceIte]
        cases wrt <;> rfl
      rw [hsim_step]
      exact (hseg6.trans hrec').mono
        (by omega : 6 + (6 * rest.length + 1) ≤ 6 * (rest.length + 1) + 1)
    · obtain ⟨p', hseg⟩ := seg_workTapeCheck_readExp_mismatch hmem_h he_eq hin0 hle0 hin1 hmatch
      refine ⟨p', tape, h, ?_⟩
      simpa only [simWorkTape, hmatch, ↓reduceIte] using hseg.mono (by omega)

private lemma simWorkTape_inO :
    ComputableInO (fun ops : List WorkOp => simWorkTape ops (fun _ => none) 0)
      (encList encWorkOp) encBool
      (fun ops => (encList encWorkOp ops).length) (fun ops => (encList encWorkOp ops).length) := by
  let encFlat : List WorkOp ↪ List Bool := encFlatList encWorkOp 6 (by decide) encWorkOpFun_len
  have hflat_len (ops : List WorkOp) : (encFlat ops).length = 6 * ops.length :=
    length_encFlatList encWorkOp 6 (by decide) encWorkOpFun_len ops
  have hrun : ComputableInTimeAndSpace
      (fun ops : List WorkOp => simWorkTape ops (fun _ => none) 0) encFlat encBool
      (fun ops => 6 * ops.length + 1) (fun ops => 2 * ops.length + 1) := by
    refine ⟨1, WorkState, inferInstance, workTapeCheckTM, fun ops => ?_⟩
    obtain ⟨p', tape', h', n, hn, hrun, hsp⟩ :=
      seg_workTapeCheck (encFlat ops) ops 1 (fun _ => none) 0 le_rfl rfl
    have hinit : workTapeCheckTM.initCfg (encFlat ops) =
        cfgAt (encFlat ops) (some .readExp0) 1 (fun _ => none) 0 [] := by
      refine Cfg.ext rfl (Fin.ext ?_) rfl rfl rfl
      simp [MultiTapeNTM.initCfg, Cfg.init, cfgAt]
    have hrun' : workTapeCheckTM.runFrom (workTapeCheckTM.initCfg (encFlat ops)) n =
        cfgAt (encFlat ops) none p' tape' h' [simWorkTape ops (fun _ => none) 0] := by
      rw [hinit]
      exact hrun
    have hhalt : (workTapeCheckTM.runFrom (workTapeCheckTM.initCfg (encFlat ops)) n).Halted := by
      rw [hrun']
      rfl
    change workTapeCheckTM.ComputesInTimeAndSpace (encFlat ops)
      [simWorkTape ops (fun _ => none) 0] (6 * ops.length + 1) (2 * ops.length + 1)
    refine ⟨⟨n, hhalt, by rw [hrun']; rfl⟩, runsInTime_of_halted ?_,
      runsInSpace_of_halted hhalt ?_⟩
    · rw [runFrom_eq_of_halt _ _ hn hhalt]
      exact hhalt
    · simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      refine (spaceUsedByTape_le_card _ (by
        intro j hj
        rw [hinit]
        simpa only [zero_sub, zero_add] using hsp j hj)).trans_eq ?_
      simp only [Int.card_Icc]
      omega
  have hflat_inO : ComputableInO (fun ops : List WorkOp => simWorkTape ops (fun _ => none) 0)
      encFlat encBool (fun ops => (encFlat ops).length) (fun ops => (encFlat ops).length) :=
    ComputableInO.of_bounds hrun 2 (fun ops => by rw [hflat_len]; omega)
      (fun ops => by rw [hflat_len]; omega)
      (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)
  have hconv : ComputableInO id (encList encWorkOp) encFlat
      (fun ops => (encList encWorkOp ops).length) (fun ops => (encList encWorkOp ops).length) :=
    (stripFrames_inO encWorkOp).of_enc_eq fun _ => rfl
  exact (hflat_inO.comp_linear hconv).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-! #### 1-work-tape TM verifying `(raw_inp, InOp stream)` in `O(|raw_inp| + |ops|)` time -/

/-- One step's action on the read-only input tape. -/
private structure InOp where
  exp : Option Bool
  mov : SignType
  deriving DecidableEq

private def encInOpFun (op : InOp) : List Bool :=
  encOptBool op.exp ++ encSign2 op.mov

private lemma encInOpFun_len (op : InOp) : (encInOpFun op).length = 4 := by
  rcases op with ⟨e, m⟩
  rcases e with _ | (_ | _) <;> cases m <;> rfl

private lemma encInOpFun_inj : Function.Injective encInOpFun := by
  rintro ⟨e1, m1⟩ ⟨e2, m2⟩ h
  have h1 : encOptBool e1 = encOptBool e2 := by
    have := congrArg (List.take 2) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      simp_all [encInOpFun, encOptBool]
  have h2 : encSign2 m1 = encSign2 m2 := by
    have := congrArg (List.drop 2) h
    rcases e1 with _ | (_ | _) <;> rcases e2 with _ | (_ | _) <;>
      cases m1 <;> cases m2 <;> simp_all [encInOpFun, encOptBool, encSign2]
  rw [encOptBool_inj h1, encSign2_inj h2]

private def encInOp : InOp ↪ List Bool := ⟨encInOpFun, encInOpFun_inj⟩

private lemma length_encList_encInOp (ops : List InOp) :
    (encList encInOp ops).length = 9 * ops.length := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [encList_cons, List.length_append, length_delimit, List.length_cons, ih]
    have h4 : (encInOp op).length = 4 := encInOpFun_len op
    omega

/-- Pure reference semantics for checking `InOp`s on binary input `raw`. -/
private def simInTape (raw : List Bool) : List InOp → ℕ → Bool
  | [], _ => true
  | op :: rest, p =>
    let sym : Option Bool := if p = 0 then none else raw[p - 1]?
    if sym = op.exp then
      let p' := match op.mov with
        | .zero => p
        | .neg => p - 1
        | .pos => if p = 0 ∨ sym.isSome then p + 1 else p
      simInTape raw rest p'
    else false

private def rawTape (raw : List Bool) (z : ℤ) : Option Bool :=
  if 1 ≤ z ∧ z ≤ raw.length then raw[(z - 1).toNat]? else none

private inductive InState
  | init
  | copyTag (nonEmpty : Bool)
  | copyBit
  | rewind
  | readExp0 (atLeft : Bool)
  | readExp1 (atLeft isSome : Bool)
  | readMov0 (atLeft : Bool)
  | readMov1 (atLeft b0 : Bool)
  | checkLeft
  deriving DecidableEq

private instance : Finite InState := by
  let g : InState → Unit ⊕ Bool ⊕ Unit ⊕ Unit ⊕ Bool ⊕ (Bool × Bool) ⊕ Bool ⊕
      (Bool × Bool) ⊕ Unit := fun
    | .init => .inl ()
    | .copyTag b => .inr (.inl b)
    | .copyBit => .inr (.inr (.inl ()))
    | .rewind => .inr (.inr (.inr (.inl ())))
    | .readExp0 a => .inr (.inr (.inr (.inr (.inl a))))
    | .readExp1 a s => .inr (.inr (.inr (.inr (.inr (.inl (a, s))))))
    | .readMov0 a => .inr (.inr (.inr (.inr (.inr (.inr (.inl a))))))
    | .readMov1 a b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b))))))))
    | .checkLeft => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))
  exact Finite.of_injective g fun a b h => by cases a <;> cases b <;> simp_all [g]

private def inAct (st : InState) (inp work : Option Bool) : Action 1 Bool InState :=
  match st, inp with
  | .init, _ => ⟨0, fun _ => (none, 1), none, some (.copyTag false)⟩
  | .copyTag _, some true => ⟨1, fun _ => (none, 0), none, some .copyBit⟩
  | .copyTag false, some false => ⟨1, fun _ => (none, 0), none, some (.readExp0 false)⟩
  | .copyTag true, some false => ⟨1, fun _ => (none, -1), none, some .rewind⟩
  | .copyBit, some b => ⟨1, fun _ => (some (some b), 1), none, some (.copyTag true)⟩
  | .rewind, _ =>
    if work.isSome then ⟨0, fun _ => (none, -1), none, some .rewind⟩
    else ⟨0, fun _ => (none, 1), none, some (.readExp0 false)⟩
  | .readExp0 _, none => ⟨0, fun _ => (none, 0), some true, none⟩
  | .readExp0 a, some false =>
    if work = none then ⟨1, fun _ => (none, 0), none, some (.readExp1 a false)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readExp0 a, some true => ⟨1, fun _ => (none, 0), none, some (.readExp1 a true)⟩
  | .readExp1 a false, some _ => ⟨1, fun _ => (none, 0), none, some (.readMov0 a)⟩
  | .readExp1 a true, some e1 =>
    if work = some e1 then ⟨1, fun _ => (none, 0), none, some (.readMov0 a)⟩
    else ⟨0, fun _ => (none, 0), some false, none⟩
  | .readMov0 a, some m0 => ⟨1, fun _ => (none, 0), none, some (.readMov1 a m0)⟩
  | .readMov1 a m0, some m1 =>
    match decodeMov2 m0 m1 with
    | .zero => ⟨1, fun _ => (none, 0), none, some (.readExp0 a)⟩
    | .pos =>
      if a || work.isSome then ⟨1, fun _ => (none, 1), none, some (.readExp0 false)⟩
      else ⟨1, fun _ => (none, 0), none, some (.readExp0 false)⟩
    | .neg =>
      if a then ⟨1, fun _ => (none, 0), none, some (.readExp0 true)⟩
      else ⟨1, fun _ => (none, -1), none, some .checkLeft⟩
  | .checkLeft, _ => ⟨0, fun _ => (none, 0), none, some (.readExp0 work.isNone)⟩
  | _, none => ⟨0, fun _ => (none, 0), some false, none⟩

private def inTapeCheckTM : MultiTapeTM 1 Bool InState :=
  MultiTapeTM.ofTr .init fun st inp w => inAct st inp (w 0)

private lemma inTapeCheckTM_tr (st : InState) (inp work : Option Bool) :
    inTapeCheckTM.tr st inp (fun _ => work) = inAct st inp work :=
  tr_ofTr ..

private lemma rawTape_update (pre : List Bool) (b : Bool) :
    Function.update (rawTape pre) (pre.length + 1 : ℕ) (some b) = rawTape (pre ++ [b]) := by
  funext z
  by_cases hz : z = (pre.length + 1 : ℕ)
  · subst hz
    have hcond : (1 : ℤ) ≤ ((pre.length + 1 : ℕ) : ℤ) ∧
        ((pre.length + 1 : ℕ) : ℤ) ≤ ((pre.length + 1 : ℕ) : ℤ) := by omega
    simp only [Function.update_self, rawTape, List.length_append, List.length_singleton,
      hcond, and_self, ↓reduceIte, show (((pre.length + 1 : ℕ) : ℤ) - 1).toNat = pre.length by
        omega,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
  · simp only [Function.update_of_ne hz, rawTape, List.length_append, List.length_singleton]
    by_cases h1 : 1 ≤ z ∧ z ≤ pre.length
    · have h2 : 1 ≤ z ∧ z ≤ (pre.length + 1 : ℕ) := by omega
      have hlt : (z - 1).toNat < pre.length := by omega
      simp only [h1, h2, List.getElem?_append_left hlt]
    · have h2 : ¬ (1 ≤ z ∧ z ≤ (pre.length + 1 : ℕ)) := by omega
      simp only [h1, h2, ↓reduceIte]

private lemma rawTape_eq_if (raw : List Bool) (p : ℕ) :
    rawTape raw (p : ℤ) = if p = 0 then none else raw[p - 1]? := by
  unfold rawTape
  by_cases hp0 : p = 0
  · subst hp0
    simp
  · by_cases hple : p ≤ raw.length
    · simp only [hp0, ↓reduceIte, show (1 : ℤ) ≤ (p : ℤ) ∧ (p : ℤ) ≤ raw.length by omega,
        and_self, show ((p : ℤ) - 1).toNat = p - 1 by omega]
    · have hge : raw.length ≤ p - 1 := by omega
      simp only [hp0, ↓reduceIte, show ¬ ((1 : ℤ) ≤ (p : ℤ) ∧ (p : ℤ) ≤ raw.length) by omega,
        List.getElem?_eq_none hge]

private lemma seg_inCopy_rewind (pre tail : List Bool) :
    let w := delimit pre ++ tail
    let S : Finset ℤ := Finset.Icc 0 (pre.length + 1 : ℕ)
    ∀ m ≤ pre.length,
      Seg inTapeCheckTM S
        (cfgAt w (some .rewind) (2 * pre.length + 2) (rawTape pre) (m : ℕ) [])
        (cfgAt w (some (.readExp0 false)) (2 * pre.length + 2) (rawTape pre) 1 []) (m + 1) := by
  intro w S m
  induction m with
  | zero =>
    intro _
    have h0 : rawTape pre 0 = none := by simp [rawTape]
    have hst : inTapeCheckTM.step
        (cfgAt w (some .rewind) (2 * pre.length + 2) (rawTape pre) 0 []) =
        cfgAt w (some (.readExp0 false)) (2 * pre.length + 2) (rawTape pre) 1 [] := by
      rw [step_cfgAt inTapeCheckTM_tr, h0]
      simp only [inAct, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        SignType.coe_one, zero_add, List.append_nil, Option.toList_none]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    exact Seg.single (by simp only [cfgAt_workTapePos, S, Finset.mem_Icc]; omega) hst
      (by simp only [cfgAt_workTapePos, S, Finset.mem_Icc]; omega)
  | succ m' ihm =>
    intro hm'
    have hsome : (rawTape pre (m' + 1 : ℕ)).isSome = true := by
      have hcond : (1 : ℤ) ≤ ((m' + 1 : ℕ) : ℤ) ∧ ((m' + 1 : ℕ) : ℤ) ≤ (pre.length : ℤ) := by
        omega
      simp only [rawTape, hcond, and_self, ↓reduceIte,
        show (((m' + 1 : ℕ) : ℤ) - 1).toNat = m' by omega,
        List.getElem?_eq_getElem (by omega : m' < pre.length), Option.isSome_some]
    have hst : inTapeCheckTM.step
        (cfgAt w (some .rewind) (2 * pre.length + 2) (rawTape pre) (m' + 1 : ℕ) []) =
        cfgAt w (some .rewind) (2 * pre.length + 2) (rawTape pre) (m' : ℕ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr]
      simp only [inAct, hsome, ↓reduceIte, SignType.coe_neg_one, List.append_nil,
        Option.toList_none]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) (by push_cast; omega)
    exact ((Seg.single (by simp only [cfgAt_workTapePos, S, Finset.mem_Icc]; omega) hst
      (by simp only [cfgAt_workTapePos, S, Finset.mem_Icc]; omega)).trans
      (ihm (by omega))).mono (by omega)

private lemma delimit_append_drop_eq (pre suf tail : List Bool) :
    (delimit (pre ++ suf) ++ tail).drop (2 * pre.length) = delimit suf ++ tail := by
  induction pre with
  | nil => rfl
  | cons a as ih =>
    rw [List.cons_append, delimit_cons, List.length_cons,
      show 2 * (as.length + 1) = 2 * as.length + 2 by omega]
    exact ih

private lemma seg_inCopy (raw tail : List Bool) :
    let w := delimit raw ++ tail
    let S : Finset ℤ := Finset.Icc 0 (raw.length + 1 : ℕ)
    ∀ (pre suf : List Bool), pre ++ suf = raw →
      Seg inTapeCheckTM S
        (cfgAt w (some (.copyTag (!pre.isEmpty))) (2 * pre.length + 1) (rawTape pre)
          (pre.length + 1 : ℕ) [])
        (cfgAt w (some (.readExp0 false)) (2 * raw.length + 2) (rawTape raw) 1 [])
        (2 * suf.length + raw.length + 2) := by
  intro w S pre suf
  induction suf generalizing pre with
  | nil =>
    intro hcat
    have hpre : pre = raw := by simpa using hcat
    subst hpre
    have hdrop_f : w.drop (2 * pre.length) = false :: tail := by
      simpa only [w, List.append_nil, delimit_nil, List.singleton_append] using
        delimit_append_drop_eq pre [] tail
    obtain ⟨hin, hle, _⟩ := inputAt_of_drop (pos := 2 * pre.length + 1) (by omega) hdrop_f
    have hstep_pos : min (moveInputPosNat w.length (min (2 * pre.length + 1) (w.length + 1)) 1)
        (w.length + 1) = min (2 * pre.length + 2) (w.length + 1) := by
      rw [Nat.min_eq_left (by omega : 2 * pre.length + 1 ≤ w.length + 1), moveInputPosNat_one hle]
    cases hne : pre.isEmpty with
    | true =>
      have hnil : pre = [] := List.isEmpty_iff.mp hne
      subst hnil
      simp only [List.length_nil, mul_zero, zero_add] at hin hstep_pos
      have hst : inTapeCheckTM.step (cfgAt w (some (.copyTag false)) 1 (rawTape []) 1 []) =
          cfgAt w (some (.readExp0 false)) 2 (rawTape []) 1 [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin]
        simp only [inAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
        exact cfgAt_congr hstep_pos rfl
      have hmem :
          (cfgAt w (some (InState.copyTag false)) 1 (rawTape []) 1 []).workTapePos 0 ∈ S := by
        simp [S]
      exact (Seg.single hmem hst (by simpa using hmem)).mono (by omega)
    | false =>
      have hst0 : inTapeCheckTM.step
          (cfgAt w (some (.copyTag true)) (2 * pre.length + 1) (rawTape pre)
            (pre.length + 1 : ℕ) []) =
          cfgAt w (some .rewind) (2 * pre.length + 2) (rawTape pre) (pre.length : ℕ) [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin]
        simp only [inAct, SignType.coe_neg_one, List.append_nil, Option.toList_none]
        exact cfgAt_congr hstep_pos (by push_cast; omega)
      have hseg := (Seg.single (by simp; omega) hst0 (by simp)).trans
        (seg_inCopy_rewind pre tail pre.length le_rfl)
      simpa only [hne, Bool.not_false, List.length_nil] using hseg.mono (by omega)
  | cons b suf ih =>
    intro hcat
    have hdrop : w.drop (2 * pre.length) = true :: b :: (delimit suf ++ tail) := by
      simpa only [w, hcat, delimit_cons, List.cons_append] using
        delimit_append_drop_eq pre (b :: suf) tail
    obtain ⟨hin0, hle0, hd1⟩ := inputAt_of_drop (pos := 2 * pre.length + 1) (by omega) hdrop
    obtain ⟨hin1, hle1, _⟩ :=
      inputAt_of_drop (pos := 2 * pre.length + 2) (by omega) (by simpa using hd1)
    have hpre_lt : pre.length + 1 ≤ raw.length := by
      have := congrArg List.length hcat
      simp only [List.length_append, List.length_cons] at this
      omega
    have hst0 : inTapeCheckTM.step
        (cfgAt w (some (.copyTag (!pre.isEmpty))) (2 * pre.length + 1) (rawTape pre)
          (pre.length + 1 : ℕ) []) =
        cfgAt w (some .copyBit) (2 * pre.length + 2) (rawTape pre) (pre.length + 1 : ℕ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin0]
      simp only [inAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr (min_moveInputPosNat_one hle0) rfl
    have hst1 : inTapeCheckTM.step
        (cfgAt w (some .copyBit) (2 * pre.length + 2) (rawTape pre) (pre.length + 1 : ℕ) []) =
        cfgAt w (some (.copyTag true)) (2 * (pre ++ [b]).length + 1)
          (rawTape (pre ++ [b])) ((pre ++ [b]).length + 1 : ℕ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin1]
      simp only [inAct, SignType.coe_one, List.append_nil, Option.toList_none, rawTape_update]
      refine cfgAt_congr ?_ (by simp)
      rw [min_moveInputPosNat_one hle1]
      simp only [List.length_append, List.length_singleton]
      ring_nf
    have hne' : (!(pre ++ [b]).isEmpty) = true := by simp
    have hrec := ih (pre ++ [b]) (by simpa [List.append_assoc] using hcat)
    rw [show (!(pre ++ [b]).isEmpty) = true from hne'] at hrec
    have hseg := ((Seg.single (by simp [S]; omega) hst0 (by simp [S]; omega)).trans
      (Seg.single (by simp [S]; omega) hst1 (by simp [S]; omega))).trans hrec
    exact hseg.mono (by simp only [List.length_cons]; omega)

private lemma seg_inReplay_readExp_match {raw w : List Bool} {S : Finset ℤ} {pos p : ℕ}
    {exp : Option Bool} {e0 e1 : Bool}
    (hmem : (p : ℤ) ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0) (hle0 : pos ≤ w.length)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1) (hle1 : pos + 1 ≤ w.length)
    (hmatch : rawTape raw (p : ℤ) = exp) :
    Seg inTapeCheckTM S
      (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (rawTape raw) (p : ℤ) [])
      (cfgAt w (some (.readMov0 (decide (p = 0)))) (pos + 2) (rawTape raw) (p : ℤ) []) 2 := by
  have hst0 : inTapeCheckTM.step
      (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (rawTape raw) (p : ℤ) []) =
      cfgAt w (some (.readExp1 (decide (p = 0)) e0)) (pos + 1) (rawTape raw) (p : ℤ) [] := by
    rw [step_cfgAt inTapeCheckTM_tr, hin0]
    cases exp <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
      obtain ⟨rfl, rfl⟩ := he_eq <;>
      simp only [inAct, hmatch, ↓reduceIte, SignType.coe_zero, add_zero, List.append_nil,
        Option.toList_none] <;>
      exact cfgAt_congr (min_moveInputPosNat_one hle0) rfl
  have hst1 : inTapeCheckTM.step
      (cfgAt w (some (.readExp1 (decide (p = 0)) e0)) (pos + 1) (rawTape raw) (p : ℤ) []) =
      cfgAt w (some (.readMov0 (decide (p = 0)))) (pos + 2) (rawTape raw) (p : ℤ) [] := by
    rw [step_cfgAt inTapeCheckTM_tr, hin1]
    cases exp <;> simp only [encOptBool, List.cons.injEq, and_true] at he_eq <;>
      obtain ⟨rfl, rfl⟩ := he_eq <;>
      simp only [inAct, hmatch, ↓reduceIte, SignType.coe_zero, add_zero, List.append_nil,
        Option.toList_none] <;>
      exact cfgAt_congr (min_moveInputPosNat_one hle1) rfl
  exact (Seg.single hmem hst0 hmem).trans (Seg.single hmem hst1 hmem)

private lemma seg_inReplay_readExp_mismatch {raw w : List Bool} {S : Finset ℤ} {pos p : ℕ}
    {exp : Option Bool} {e0 e1 : Bool}
    (hmem : (p : ℤ) ∈ S) (he_eq : encOptBool exp = [e0, e1])
    (hin0 : inputAt w (min pos (w.length + 1)) = some e0) (hle0 : pos ≤ w.length)
    (hin1 : inputAt w (min (pos + 1) (w.length + 1)) = some e1)
    (hmatch : rawTape raw (p : ℤ) ≠ exp) :
    ∃ p' : ℕ, Seg inTapeCheckTM S
      (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (rawTape raw) (p : ℤ) [])
      (cfgAt w none p' (rawTape raw) (p : ℤ) [false]) 2 :=
  seg_readExp_mismatch inTapeCheckTM_tr (s1 := .readExp1 (decide (p = 0)) true)
    hmem he_eq hin0 hle0 hin1 hmatch
    (fun h0 => by subst h0; simp [inAct, hmatch])
    rfl
    (fun b hb => by subst hb; simp [inAct, hmatch])

private lemma seg_inReplay_move_pos {raw w : List Bool} {pos p : ℕ} {m0 m1 : Bool}
    (hp : p ≤ raw.length + 1) (hin3 : inputAt w (min (pos + 3) (w.length + 1)) = some m1)
    (hle3 : pos + 3 ≤ w.length) (hdm : decodeMov2 m0 m1 = SignType.pos) :
    let S : Finset ℤ := Finset.Icc 0 (raw.length + 1 : ℕ)
    let p1 : ℕ := if p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome then p + 1 else p
    p1 ≤ raw.length + 1 ∧
    Seg inTapeCheckTM S
      (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (rawTape raw) (p : ℤ) [])
      (cfgAt w (some (.readExp0 (decide (p1 = 0)))) (pos + 4) (rawTape raw) (p1 : ℤ) []) 2 := by
  intro S p1
  have hstep_pos : min (moveInputPosNat w.length (min (pos + 3) (w.length + 1)) 1) (w.length + 1) =
      min (pos + 4) (w.length + 1) := by
    rw [Nat.min_eq_left (by omega : pos + 3 ≤ w.length + 1), moveInputPosNat_one hle3]
  have hmem_p : (p : ℤ) ∈ S := by
    simp only [S, Finset.mem_Icc]
    omega
  have hp1_le : p1 ≤ raw.length + 1 := by
    dsimp only [p1]
    by_cases h0 : p = 0
    · simp [h0]
    · by_cases hs : (raw[p - 1]?).isSome
      · simp only [h0, hs, ↓reduceIte, or_true]
        rw [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff, not_le] at hs
        omega
      · simp [h0, hs, hp]
  have hmem_p1 : (p1 : ℤ) ∈ S := by
    simp only [S, Finset.mem_Icc]
    omega
  refine ⟨hp1_le, ?_⟩
  have hcond : (decide (p = 0) || (rawTape raw (p : ℤ)).isSome) =
      decide (p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome) := by
    rw [rawTape_eq_if]
    by_cases h0 : p = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_or, ↓reduceIte, false_or]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
  by_cases hc : p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome
  · have hp1_eq : p1 = p + 1 := by simp [p1, hc]
    have hst : inTapeCheckTM.step
        (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (rawTape raw) (p : ℤ) []) =
        cfgAt w (some (.readExp0 false)) (pos + 4) (rawTape raw) (p1 : ℤ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin3]
      simp only [inAct, hdm, hcond, hc, decide_true, ↓reduceIte, SignType.coe_one,
        List.append_nil, Option.toList_none]
      exact cfgAt_congr hstep_pos (by rw [hp1_eq]; push_cast; rfl)
    have hdec : decide (p1 = 0) = false := by
      rw [hp1_eq]
      simp
    rw [hdec]
    exact (Seg.single hmem_p hst hmem_p1).mono (by omega)
  · have hp1_eq : p1 = p := by simp [p1, hc]
    have hp_ne : p ≠ 0 := fun h => hc (Or.inl h)
    have hst : inTapeCheckTM.step
        (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (rawTape raw) (p : ℤ) []) =
        cfgAt w (some (.readExp0 false)) (pos + 4) (rawTape raw) (p1 : ℤ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin3]
      simp only [inAct, hdm, hcond, hc, decide_false, Bool.false_eq_true, ↓reduceIte,
        SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr hstep_pos (by rw [hp1_eq])
    have hdec : decide (p1 = 0) = false := by
      rw [hp1_eq]
      simp [hp_ne]
    rw [hdec]
    exact (Seg.single hmem_p hst hmem_p1).mono (by omega)

private def nextInPos (raw : List Bool) (p : ℕ) : SignType → ℕ
  | .zero => p
  | .neg => p - 1
  | .pos => if p = 0 ∨ (if p = 0 then none else raw[p - 1]?).isSome then p + 1 else p

private lemma seg_inReplay_move {raw w : List Bool} {pos p : ℕ} {mov : SignType} {m0 m1 : Bool}
    (hp : p ≤ raw.length + 1) (hin3 : inputAt w (min (pos + 3) (w.length + 1)) = some m1)
    (hle3 : pos + 3 ≤ w.length) (hdm : decodeMov2 m0 m1 = mov) :
    let S : Finset ℤ := Finset.Icc 0 (raw.length + 1 : ℕ)
    let p1 : ℕ := nextInPos raw p mov
    p1 ≤ raw.length + 1 ∧
    Seg inTapeCheckTM S
      (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (rawTape raw) (p : ℤ) [])
      (cfgAt w (some (.readExp0 (decide (p1 = 0)))) (pos + 4) (rawTape raw) (p1 : ℤ) []) 2 := by
  intro S p1
  have hstep_pos : min (moveInputPosNat w.length (min (pos + 3) (w.length + 1)) 1) (w.length + 1) =
      min (pos + 4) (w.length + 1) := by
    rw [Nat.min_eq_left (by omega : pos + 3 ≤ w.length + 1), moveInputPosNat_one hle3]
  have hmem_p : (p : ℤ) ∈ S := by
    simp only [S, Finset.mem_Icc]
    omega
  cases mov with
  | zero =>
    refine ⟨hp, ?_⟩
    have hst : inTapeCheckTM.step
        (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (rawTape raw) (p : ℤ) []) =
        cfgAt w (some (.readExp0 (decide (p = 0)))) (pos + 4) (rawTape raw) (p : ℤ) [] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin3]
      simp only [inAct, hdm, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
      exact cfgAt_congr hstep_pos rfl
    exact (Seg.single hmem_p hst hmem_p).mono (by omega)
  | pos =>
    exact seg_inReplay_move_pos hp hin3 hle3 hdm
  | neg =>
    have hp1_le : p1 ≤ raw.length + 1 := by
      dsimp only [p1, nextInPos]
      omega
    have hmem_p1 : (p1 : ℤ) ∈ S := by
      simp only [S, Finset.mem_Icc]
      omega
    refine ⟨hp1_le, ?_⟩
    by_cases hp0 : p = 0
    · subst hp0
      have hst : inTapeCheckTM.step
          (cfgAt w (some (.readMov1 (decide (0 = 0)) m0)) (pos + 3) (rawTape raw) 0 []) =
          cfgAt w (some (.readExp0 true)) (pos + 4) (rawTape raw) 0 [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin3]
        simp only [inAct, hdm, decide_true, ↓reduceIte, SignType.coe_zero, add_zero,
          List.append_nil, Option.toList_none]
        exact cfgAt_congr hstep_pos rfl
      exact (Seg.single hmem_p hst hmem_p).mono (by omega)
    · have hstA : inTapeCheckTM.step
          (cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (rawTape raw) (p : ℤ) []) =
          cfgAt w (some .checkLeft) (pos + 4) (rawTape raw) (p1 : ℤ) [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin3]
        simp only [inAct, hdm, hp0, decide_false, Bool.false_eq_true, ↓reduceIte,
          SignType.coe_neg_one, List.append_nil, Option.toList_none]
        exact cfgAt_congr hstep_pos (by dsimp only [p1, nextInPos]; omega)
      have hisNone : (rawTape raw (p1 : ℤ)).isNone = decide (p1 = 0) := by
        by_cases h1 : p1 = 0
        · rw [h1]
          simp [rawTape]
        · have hp1_eq : p1 = p - 1 := rfl
          have hcond : (1 : ℤ) ≤ (p1 : ℤ) ∧ (p1 : ℤ) ≤ (raw.length : ℤ) := by omega
          have hsome : rawTape raw (p1 : ℤ) = some (raw[p1 - 1]'(by omega)) := by
            simp only [rawTape, hcond, and_self, ↓reduceIte,
              show ((p1 : ℤ) - 1).toNat = p1 - 1 by omega,
              List.getElem?_eq_getElem (by omega : p1 - 1 < raw.length)]
          simp [hsome, h1]
      have hstB : inTapeCheckTM.step
          (cfgAt w (some .checkLeft) (pos + 4) (rawTape raw) (p1 : ℤ) []) =
          cfgAt w (some (.readExp0 (decide (p1 = 0)))) (pos + 4) (rawTape raw) (p1 : ℤ) [] := by
        rw [step_cfgAt inTapeCheckTM_tr]
        simp only [inAct, hisNone, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
        rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
        exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
      exact (Seg.single hmem_p hstA hmem_p1).trans (Seg.single hmem_p1 hstB hmem_p1)

private lemma seg_inReplay (raw : List Bool) (w : List Bool) :
    let S : Finset ℤ := Finset.Icc 0 (raw.length + 1 : ℕ)
    ∀ (ops : List InOp) (pos p : ℕ),
      1 ≤ pos → p ≤ raw.length + 1 →
      w.drop (pos - 1) = ops.flatMap (fun op => encInOp op) →
      ∃ (p' : ℕ) (h' : ℤ),
        Seg inTapeCheckTM S
          (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (rawTape raw) (p : ℤ) [])
          (cfgAt w none p' (rawTape raw) h' [simInTape raw ops p])
          (5 * ops.length + 1) := by
  intro S ops
  induction ops with
  | nil =>
    intro pos p hpos hp hdrop
    have hin := inputAt_of_drop_nil hpos (by simpa using hdrop)
    refine ⟨pos, p, ?_⟩
    have hst : inTapeCheckTM.step
        (cfgAt w (some (.readExp0 (decide (p = 0)))) pos (rawTape raw) (p : ℤ) []) =
        cfgAt w none pos (rawTape raw) (p : ℤ) [true] := by
      rw [step_cfgAt inTapeCheckTM_tr, hin]
      simp only [inAct, SignType.coe_zero, add_zero, List.nil_append, Option.toList_some]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    exact Seg.single (by simp [S]; omega) hst (by simp [S]; omega)
  | cons op rest ih =>
    intro pos p hpos hp hdrop
    simp only [List.flatMap_cons, List.length_cons] at hdrop ⊢
    rcases op with ⟨exp, mov⟩
    obtain ⟨e0, e1, he_eq⟩ : ∃ e0 e1, encOptBool exp = [e0, e1] := by
      rcases exp with _ | (_ | _) <;> exact ⟨_, _, rfl⟩
    obtain ⟨m0, m1, hm_eq⟩ : ∃ m0 m1, encSign2 mov = [m0, m1] := by
      cases mov <;> exact ⟨_, _, rfl⟩
    have hflat : encInOp ⟨exp, mov⟩ ++ rest.flatMap (fun op => encInOp op) =
        e0 :: e1 :: m0 :: m1 :: rest.flatMap (fun op => encInOp op) := by
      simp only [encInOp, Function.Embedding.coeFn_mk, encInOpFun, he_eq, hm_eq]
      rfl
    rw [hflat] at hdrop
    obtain ⟨hin0, hle0, hd1⟩ := inputAt_of_drop (pos := pos) hpos hdrop
    obtain ⟨hin1, hle1, hd2⟩ := inputAt_of_drop (pos := pos + 1) (by omega) (by simpa using hd1)
    obtain ⟨hin2, hle2, hd3⟩ := inputAt_of_drop (pos := pos + 2) (by omega) (by simpa using hd2)
    obtain ⟨hin3, hle3, hd4⟩ := inputAt_of_drop (pos := pos + 3) (by omega) (by simpa using hd3)
    have hdm : decodeMov2 m0 m1 = mov := by
      cases mov <;>
        (simp only [encSign2, List.cons.injEq, and_true] at hm_eq
         obtain ⟨rfl, rfl⟩ := hm_eq
         rfl)
    have hmem_p : (p : ℤ) ∈ S := by
      simp only [S, Finset.mem_Icc]
      omega
    by_cases hmatch : (if p = 0 then none else raw[p - 1]?) = exp
    · have hmatch' : rawTape raw (p : ℤ) = exp := (rawTape_eq_if raw p).trans hmatch
      have hs01 := seg_inReplay_readExp_match hmem_p he_eq hin0 hle0 hin1 hle1 hmatch'
      have hs2 : inTapeCheckTM.step
          (cfgAt w (some (.readMov0 (decide (p = 0)))) (pos + 2) (rawTape raw) (p : ℤ) []) =
          cfgAt w (some (.readMov1 (decide (p = 0)) m0)) (pos + 3) (rawTape raw) (p : ℤ) [] := by
        rw [step_cfgAt inTapeCheckTM_tr, hin2]
        simp only [inAct, SignType.coe_zero, add_zero, List.append_nil, Option.toList_none]
        exact cfgAt_congr (by
          rw [Nat.min_eq_left (by omega : pos + 2 ≤ w.length + 1), moveInputPosNat_one hle2]) rfl
      obtain ⟨hp1_le, hs3⟩ := seg_inReplay_move hp hin3 hle3 hdm
      obtain ⟨p', h', hrec⟩ :=
        ih (pos + 4) (nextInPos raw p mov) (by omega) hp1_le (by simpa using hd4)
      refine ⟨p', h', ?_⟩
      have htot := (((hs01.trans (Seg.single hmem_p hs2 hmem_p)).trans hs3).trans hrec).mono
        (by omega : 2 + 1 + 2 + (5 * rest.length + 1) ≤ 5 * (rest.length + 1) + 1)
      have hsim_step : simInTape raw (⟨exp, mov⟩ :: rest) p =
          simInTape raw rest (nextInPos raw p mov) := by
        simp only [simInTape, hmatch, ↓reduceIte]
        cases mov <;> simp only [nextInPos, hmatch]
      rw [hsim_step]
      exact htot
    · have hmatch' : rawTape raw (p : ℤ) ≠ exp := by rwa [rawTape_eq_if]
      obtain ⟨p', hseg⟩ := seg_inReplay_readExp_mismatch hmem_p he_eq hin0 hle0 hin1 hmatch'
      refine ⟨p', p, ?_⟩
      simpa only [simInTape, hmatch, ↓reduceIte] using hseg.mono (by omega)

private lemma simInTape_inO :
    ComputableInO (fun p : List Bool × List InOp => simInTape p.1 p.2 1)
      (encProd encBits (encList encInOp)) encBool
      (fun p => (encProd encBits (encList encInOp) p).length)
      (fun p => (encProd encBits (encList encInOp) p).length) := by
  let encFlatIn : List InOp ↪ List Bool := encFlatList encInOp 4 (by decide) encInOpFun_len
  have hflat_len (ops : List InOp) : (encFlatIn ops).length = 4 * ops.length :=
    length_encFlatList encInOp 4 (by decide) encInOpFun_len ops
  have hrun : ComputableInTimeAndSpace
      (fun p : List Bool × List InOp => simInTape p.1 p.2 1)
      (encProd encBits encFlatIn) encBool
      (fun p => 3 * p.1.length + 5 * p.2.length + 5)
      (fun p => p.1.length + 2) := by
    refine ⟨1, InState, inferInstance, inTapeCheckTM, fun ⟨raw, ops⟩ => ?_⟩
    set w := encProd encBits encFlatIn (raw, ops)
    set S : Finset ℤ := Finset.Icc 0 (raw.length + 1 : ℕ)
    have hw_eq : w = delimit raw ++ ops.flatMap (fun op => encInOp op) := rfl
    have hinit : inTapeCheckTM.initCfg w = cfgAt w (some .init) 1 (rawTape []) 0 [] := by
      refine Cfg.ext rfl (Fin.ext ?_) (funext fun _ => funext fun z => ?_) rfl rfl
      · simp [MultiTapeNTM.initCfg, Cfg.init, cfgAt]
      · simp [MultiTapeNTM.initCfg, Cfg.init, cfgAt, rawTape]
    have hs0 : inTapeCheckTM.step (cfgAt w (some .init) 1 (rawTape []) 0 []) =
        cfgAt w (some (.copyTag false)) 1 (rawTape []) 1 [] := by
      rw [step_cfgAt inTapeCheckTM_tr]
      simp only [inAct, SignType.coe_one, zero_add, List.append_nil, Option.toList_none]
      rw [moveInputPosNat_zero (Nat.min_le_right _ _)]
      exact cfgAt_congr (Nat.min_eq_left (Nat.min_le_right _ _)) rfl
    have hcopy := seg_inCopy raw (ops.flatMap (fun op => encInOp op)) [] raw rfl
    simp only [List.isEmpty_nil, Bool.not_true, List.length_nil, mul_zero, zero_add] at hcopy
    have hdrop_ops : w.drop (2 * raw.length + 2 - 1) = ops.flatMap (fun op => encInOp op) := by
      rw [hw_eq, show 2 * raw.length + 2 - 1 = (delimit raw).length by rw [length_delimit]; omega,
        List.drop_append_of_le_length le_rfl, List.drop_of_length_le le_rfl, List.nil_append]
    obtain ⟨p', h', hrep⟩ := seg_inReplay raw w ops (2 * raw.length + 2) 1 (by omega)
      (by omega) hdrop_ops
    simp only [Nat.one_ne_zero, decide_false, Nat.cast_one] at hrep
    have hall := ((Seg.single (S := S)
      (by simp only [cfgAt_workTapePos, S, Finset.mem_Icc]; omega) hs0
      (by simp only [cfgAt_workTapePos, S, Finset.mem_Icc]; omega)).trans hcopy).trans hrep
    obtain ⟨n, hn, hrun_eq, hsp⟩ := hall
    have hrun' : inTapeCheckTM.runFrom (inTapeCheckTM.initCfg w) n =
        cfgAt w none p' (rawTape raw) h' [simInTape raw ops 1] := by
      rw [hinit]
      exact hrun_eq
    have hhalt : (inTapeCheckTM.runFrom (inTapeCheckTM.initCfg w) n).Halted := by
      rw [hrun']
      rfl
    change inTapeCheckTM.ComputesInTimeAndSpace w [simInTape raw ops 1]
      (3 * raw.length + 5 * ops.length + 5) (raw.length + 2)
    refine ⟨⟨n, hhalt, by rw [hrun']; rfl⟩, runsInTime_of_halted ?_,
      runsInSpace_of_halted hhalt ?_⟩
    · rw [runFrom_eq_of_halt _ _ (by omega : n ≤ 3 * raw.length + 5 * ops.length + 5) hhalt]
      exact hhalt
    · simp only [MultiTapeNTM.RunPath.space, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      refine (spaceUsedByTape_le_card _ (by intro j hj; rw [hinit]; exact hsp j hj)).trans_eq ?_
      simp only [S, Int.card_Icc]
      omega
  have hflat_inO : ComputableInO (fun p : List Bool × List InOp => simInTape p.1 p.2 1)
      (encProd encBits encFlatIn) encBool
      (fun p => (encProd encBits encFlatIn p).length)
      (fun p => (encProd encBits encFlatIn p).length) :=
    ComputableInO.of_bounds hrun 8
      (fun p => by simp only [length_encProd, encBits_apply, hflat_len]; omega)
      (fun p => by simp only [length_encProd, encBits_apply, hflat_len]; omega)
      (fun _ => by simp only [encBool_apply, List.length_singleton]; omega)
  have hconv : ComputableInO id (encProd encBits (encList encInOp)) (encProd encBits encFlatIn)
      (fun p => (encProd encBits (encList encInOp) p).length)
      (fun p => (encProd encBits (encList encInOp) p).length) :=
    (((ComputableInO.fst encBits (encList encInOp)).prod
      (((stripFrames_inO encInOp).of_enc_eq (encC := encFlatIn) fun _ => rfl).comp_linear
        (ComputableInO.snd encBits (encList encInOp)))).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun _ => rfl
  exact (hflat_inO.comp_linear hconv).mono 2 (fun _ => by omega) (fun _ => by omega)

/-! ### Part 2: Transcript verification (`validTranscript`) and universal equivalence -/

private def isBitSym : Option ℕ → Bool
  | none => true
  | some 0 => true
  | some 1 => true
  | some _ => false

private def optNatToBit : Option ℕ → Option Bool
  | none => none
  | some 0 => some false
  | some _ => some true

private def isBitTapeAct (a : Option (Option ℕ) × SignType) : Bool :=
  match a.1 with
  | none => true
  | some o => isBitSym o

private def optOptNatToBit (w : Option (Option ℕ)) : Option (Option Bool) :=
  w.map optNatToBit

private lemma optNatToBit_map_eBit {o : Option ℕ} (h : isBitSym o = true) :
    (optNatToBit o).map eBit = o := by
  rcases o with _ | (_ | (_ | n))
  · rfl
  · rfl
  · rfl
  · simp [isBitSym] at h

private lemma isBitSym_map_eBit (b : Option Bool) : isBitSym (b.map eBit) = true := by
  rcases b with _ | (_ | _) <;> rfl

private lemma optNatToBit_map_eBit_left (b : Option Bool) : optNatToBit (b.map eBit) = b := by
  rcases b with _ | (_ | _) <;> rfl

private lemma computableInPolyTime_isBitSym : ComputableInPolyTime isBitSym eSym encBool := by
  have h : ComputableInPolyTime
      (fun o : Option ℕ => o.elim true (fun n => decide (n ≤ 1))) eSym encBool := by
    refine ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.snd eSym encUnary)
        (ComputableInPolyTime.const 1))
  exact h.of_enc_eq fun o => by
    rcases o with _ | (_ | (_ | n)) <;> simp [isBitSym]

private lemma computableInPolyTime_optNatToBit :
    ComputableInPolyTime optNatToBit eSym (encOption encBool) := by
  have h : ComputableInPolyTime
      (fun o : Option ℕ => o.elim (none : Option Bool) (fun n => some (!decide (n ≤ 0))))
      eSym (encOption encBool) := by
    refine ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.optionSome encBool).comp
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.unary_le' (ComputableInPolyTime.snd eSym encUnary)
            (ComputableInPolyTime.const 0))))
  exact h.of_enc_eq fun o => by
    rcases o with _ | (_ | n) <;> simp [optNatToBit]

private lemma computableInPolyTime_isBitTapeAct :
    ComputableInPolyTime isBitTapeAct eTA encBool := by
  have h : ComputableInPolyTime
      (fun a : Option (Option ℕ) × SignType => a.1.elim true isBitSym) eTA encBool :=
    ComputableInPolyTime.optionElimWithInput (ComputableInPolyTime.fst (encOption eSym) encSign)
      (ComputableInPolyTime.const true)
      (computableInPolyTime_isBitSym.comp (ComputableInPolyTime.snd eTA eSym))
  exact h.of_enc_eq fun a => by
    cases ha : a.1 <;> simp [isBitTapeAct, ha]

private lemma computableInPolyTime_optOptNatToBit :
    ComputableInPolyTime optOptNatToBit (encOption eSym) (encOption (encOption encBool)) := by
  have h : ComputableInPolyTime
      (fun w : Option (Option ℕ) => w.elim (none : Option (Option Bool))
        (fun o => some (optNatToBit o))) (encOption eSym) (encOption (encOption encBool)) :=
    ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const none)
      ((ComputableInPolyTime.optionSome (encOption encBool)).comp
        (computableInPolyTime_optNatToBit.comp
          (ComputableInPolyTime.snd (encOption eSym) eSym)))
  exact h.of_enc_eq fun w => by cases w <;> rfl

/-- Control/table/output state threaded through `ComputableInO.streamFold_pair_final`. -/
private structure CtrlState where
  desc : Desc
  state : Option ℕ
  track : OutputSummary
  ok : Bool

noncomputable section

private enc_structure encCtrlState : CtrlState where
  desc : eDesc,
  state : eSym,
  track : (encFinite OutputSummary),
  ok : encBool

end

private def ctrlMatchFirst (d : Desc) (entry : Key × Act) : Bool :=
  match d.table.find? (fun e => decide (e.1 = entry.1)) with
  | none => false
  | some e => decide (e.1 = entry.1 ∧ e.2.inputTape = entry.2.inputTape ∧
      e.2.workTapes = entry.2.workTapes ∧ e.2.output = entry.2.output ∧ e.2.state = entry.2.state)

private def ctrlOkStep (s : CtrlState) (entry : Key × Act) : Bool :=
  decide (s.state = some entry.1.state) &&
  ctrlMatchFirst s.desc entry &&
  decide (entry.1.work.length = s.desc.tapes) &&
  decide (entry.2.workTapes.length = s.desc.tapes) &&
  isBitSym entry.1.input &&
  entry.1.work.all isBitSym &&
  entry.2.workTapes.all isBitTapeAct &&
  isBitSym entry.2.output

private def ctrlStep (p : CtrlState × List Bool) : CtrlState :=
  let s := p.1
  let d := s.desc
  let idx := ofBits p.2
  if !s.ok then s
  else if !(idx < d.table.length) then { s with ok := false }
  else
    let entry := d.table.getD idx default
    if ctrlOkStep s entry then
      { s with state := entry.2.state, track := s.track.append (optNatToBit entry.2.output) }
    else
      { s with ok := false }

private def checkCtrl (d : Desc) (τ : List (List Bool)) : Bool :=
  let fin := τ.foldl (fun s f => ctrlStep (s, f)) ⟨d, some d.q₀, .empty, true⟩
  fin.ok && fin.state.isNone && decide (fin.track = .accept)

private def inOpOfFrame (d : Desc) (f : List Bool) : InOp :=
  let entry := d.table.getD (ofBits f) default
  ⟨optNatToBit entry.1.input, entry.2.inputTape⟩

private def workOpOfFrame (d : Desc) (j : ℕ) (f : List Bool) : WorkOp :=
  let entry := d.table.getD (ofBits f) default
  let ta := entry.2.workTapes.getD j (none, 0)
  ⟨optNatToBit (entry.1.work.getD j none), optOptNatToBit ta.1, ta.2⟩

private def checkInTape (d : Desc) (raw : List Bool) (τ : List (List Bool)) : Bool :=
  simInTape raw (τ.map (inOpOfFrame d)) 1

private def checkWorkTapeAt (d : Desc) (j : ℕ) (τ : List (List Bool)) : Bool :=
  simWorkTape (τ.map (workOpOfFrame d j)) (fun _ => none) 0

private def workLoopStep (s : Desc × List (List Bool) × ℕ × Bool) :
    Desc × List (List Bool) × ℕ × Bool :=
  (s.1, s.2.1, s.2.2.1 + 1, if s.2.2.2 then checkWorkTapeAt s.1 s.2.2.1 s.2.1 else false)

private def checkAllWorkTapes (d : Desc) (τ : List (List Bool)) : Bool :=
  (workLoopStep^[d.tapes] (d, τ, 0, true)).2.2.2

private lemma workLoopStep_iterate (d : Desc) (τ : List (List Bool)) (m : ℕ) :
    workLoopStep^[m] (d, τ, 0, true) =
      (d, τ, m, (List.range m).all fun j => checkWorkTapeAt d j τ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, workLoopStep, List.range_succ, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true]
    cases (List.range m).all fun j => checkWorkTapeAt d j τ <;> simp

private lemma checkAllWorkTapes_eq_true_iff (d : Desc) (τ : List (List Bool)) :
    checkAllWorkTapes d τ = true ↔ ∀ j < d.tapes, checkWorkTapeAt d j τ = true := by
  rw [checkAllWorkTapes, workLoopStep_iterate]
  simp only [List.all_eq_true, List.mem_range]

/-- Full linear-time transcript verifier: checks frame-length cap, transcript length `≤ T`,
control/table/output consistency, input-tape replay, and all `d.tapes` work-tape replays. -/
private def validTranscript (d : Desc) (raw : List Bool) (T : ℕ) (rawτ : List Bool) : Bool :=
  let τ := frames rawτ
  if !checkMaxFrameLen ((eDesc d).length + 1) (encList encBits τ) then false
  else if !(τ.length ≤ T) then false
  else if !checkCtrl d τ then false
  else if !checkInTape d raw τ then false
  else checkAllWorkTapes d τ

/-! #### Equivalence between `validTranscript` and `Universal.simulate` -/

private lemma stepOut_halted_iterate (d : Desc) (x : List ℕ) (r : ℕ) (p : SCfg × List ℕ)
    (hp : p.1.state = none) :
    (stepOut d x)^[r] p = p := by
  induction r with
  | zero => rfl
  | succ r ihr =>
    rw [Function.iterate_succ_apply]
    have h1 : stepOut d x p = p := by
      rcases p with ⟨⟨st, ip, wt⟩, out⟩
      dsimp only at hp
      subst hp
      simp only [stepOut, Universal.step, Option.toList_none, List.append_nil]
    rw [h1, ihr]

private lemma applyTapes_length (ts : List Tape) (as : List (Option (Option ℕ) × SignType)) :
    (applyTapes ts as).length = ts.length := by
  induction ts generalizing as with
  | nil => rfl
  | cons t ts iht =>
    cases as with
    | nil => rfl
    | cons a as => simp [applyTapes, iht]

private lemma applyTapes_getD (ts : List Tape) (as : List (Option (Option ℕ) × SignType)) (i : ℕ)
    (hi : i < ts.length) (hia : i < as.length) :
    (applyTapes ts as).getD i .blank = (ts.getD i .blank).apply (as.getD i (none, 0)) := by
  induction ts generalizing as i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons t ts iht =>
    cases as with
    | nil => exact absurd hia (Nat.not_lt_zero _)
    | cons a as =>
      cases i with
      | zero => rfl
      | succ i' =>
        simpa [applyTapes] using iht as i' (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hia)

private lemma ctrlStep_foldl_ok_false (zs : List (List Bool)) (s : CtrlState) (hs : s.ok = false) :
    (zs.foldl (fun s f => ctrlStep (s, f)) s).ok = false := by
  induction zs generalizing s with
  | nil => exact hs
  | cons g zs ih =>
    simp only [List.foldl_cons]
    exact ih _ (by simp [ctrlStep, hs])

private lemma ctrlStep_ok_spec {st : CtrlState} {f : List Bool} {d : Desc}
    (hdesc : st.desc = d) (hok : st.ok = true) (hok1 : (ctrlStep (st, f)).ok = true) :
    let entry := d.table.getD (ofBits f) default
    ofBits f < d.table.length ∧
    st.state = some entry.1.state ∧
    d.table.find? (fun e => decide (e.1 = entry.1)) = some entry ∧
    entry.1.work.length = d.tapes ∧ entry.2.workTapes.length = d.tapes ∧
    isBitSym entry.1.input = true ∧
    (∀ s ∈ entry.1.work, isBitSym s = true) ∧
    (∀ a ∈ entry.2.workTapes, isBitTapeAct a = true) ∧
    isBitSym entry.2.output = true ∧
    ctrlStep (st, f) =
      { st with
        state := entry.2.state, track := st.track.append (optNatToBit entry.2.output) } := by
  intro entry
  have hidx_lt : ofBits f < d.table.length := by
    by_contra hlt
    simp only [ctrlStep, hdesc, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hlt, decide_false, Bool.not_false] at hok1
  have hcond : ctrlOkStep st entry = true := by
    simp only [ctrlStep, hdesc, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hidx_lt, decide_true] at hok1
    by_contra hc
    have hcf : ctrlOkStep st (d.table.getD (ofBits f) default) = false := Bool.eq_false_iff.mpr hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hok1
  have hcs : ctrlStep (st, f) =
      { st with
        state := entry.2.state, track := st.track.append (optNatToBit entry.2.output) } := by
    simp only [ctrlStep, hdesc, hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hidx_lt, decide_true]
    have hct : ctrlOkStep st (d.table.getD (ofBits f) default) = true := hcond
    simp only [hct, ↓reduceIte]
    rfl
  simp only [ctrlOkStep, hdesc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
  obtain ⟨⟨⟨⟨⟨⟨⟨hs_eq, hmf⟩, hkw⟩, haw⟩, hki⟩, hkwb⟩, hawb⟩, hao⟩ := hcond
  have hfind : d.table.find? (fun e => decide (e.1 = entry.1)) = some entry := by
    simp only [ctrlMatchFirst] at hmf
    cases hf : d.table.find? (fun e => decide (e.1 = entry.1)) with
    | none => rw [hf] at hmf; exact Bool.noConfusion hmf
    | some e =>
      rw [hf] at hmf
      simp only [decide_eq_true_eq] at hmf
      obtain ⟨he1, he2, he3, he4, he5⟩ := hmf
      have he2_eq : e.2 = entry.2 := by
        cases h_e2 : e.2
        cases h_a2 : entry.2
        rw [h_e2, h_a2] at he2 he3 he4 he5
        dsimp only at he2 he3 he4 he5
        rw [he2, he3, he4, he5]
      exact congrArg some (Prod.ext he1 he2_eq)
  exact ⟨hidx_lt, hs_eq, hfind, hkw, haw, hki, hkwb, hawb, hao, hcs⟩

private lemma simulate_step_workTapes {d : Desc} {raw : List Bool} {sc : SCfg} {act : Act}
    {workTapes : Fin d.tapes → ℤ → Option Bool}
    (hwt_len : sc.workTapes.length = d.tapes) (haw_len : act.workTapes.length = d.tapes)
    (haw_bit : ∀ a ∈ act.workTapes, isBitTapeAct a = true)
    (hcells : ∀ (j : Fin d.tapes) (z : ℤ),
      (sc.workTapes.getD j.val .blank).cellAt z = (workTapes j z).map eBit) (j : Fin d.tapes) :
    let sc' := act.apply (raw.map eBit) sc
    let workTapes' : Fin d.tapes → ℤ → Option Bool := fun i =>
      match optOptNatToBit (act.workTapes.getD i.val (none, 0)).1 with
      | none => workTapes i
      | some v => Function.update (workTapes i) (sc.workTapes.getD i.val .blank).head v
    (∀ z : ℤ, (sc'.workTapes.getD j.val .blank).cellAt z = (workTapes' j z).map eBit) ∧
    (sc'.workTapes.getD j.val .blank).head =
      (sc.workTapes.getD j.val .blank).head + ((act.workTapes.getD j.val (none, 0)).2 : ℤ) := by
  intro sc' workTapes'
  have happly_getD : sc'.workTapes.getD j.val .blank =
      (sc.workTapes.getD j.val .blank).apply (act.workTapes.getD j.val (none, 0)) :=
    applyTapes_getD sc.workTapes act.workTapes j.val (by omega) (by omega)
  refine ⟨fun z => ?_, ?_⟩
  · simp only [happly_getD, Tape.apply, Tape.cellAt_move, workTapes']
    have hab : isBitTapeAct (act.workTapes.getD j.val (none, 0)) = true := by
      rw [← List.getElem_eq_getD (h := by omega) (none, 0)]
      exact haw_bit _ (List.getElem_mem (by omega))
    cases hw : (act.workTapes.getD j.val (none, 0)).1 with
    | none =>
      simp only [Option.elim_none, optOptNatToBit, Option.map_none]
      exact hcells j z
    | some sym =>
      have hsb : isBitSym sym = true := by
        simp only [isBitTapeAct, hw] at hab
        exact hab
      simp only [Option.elim_some, optOptNatToBit, Option.map_some, Tape.cellAt_write,
        Function.update_apply]
      split_ifs with hz
      · exact (optNatToBit_map_eBit hsb).symm
      · exact hcells j z
  · simp only [happly_getD, Tape.apply, Tape.head_move]
    cases (act.workTapes.getD j.val (none, 0)).1 <;> simp [Tape.write]

private lemma simulate_step_of_validTranscript_step {d : Desc} {raw f : List Bool}
    {ys : List (List Bool)} {st : CtrlState} {sc : SCfg} {out : List Bool}
    {workTapes : Fin d.tapes → ℤ → Option Bool}
    (hdesc : st.desc = d) (hok : st.ok = true) (hst : sc.state = st.state)
    (hout : OutputSummary.ofList out = st.track) (hwt_len : sc.workTapes.length = d.tapes)
    (hcells : ∀ (j : Fin d.tapes) (z : ℤ),
      (sc.workTapes.getD j.val .blank).cellAt z = (workTapes j z).map eBit)
    (hok1 : (ctrlStep (st, f)).ok = true)
    (hin_s : simInTape raw ((f :: ys).map (inOpOfFrame d)) sc.inputPos = true)
    (hwork_s : ∀ j : Fin d.tapes, simWorkTape ((f :: ys).map (workOpOfFrame d j.val))
      (workTapes j) (sc.workTapes.getD j.val .blank).head = true) :
    let act := (d.table.getD (ofBits f) default).2
    let sc' := act.apply (raw.map eBit) sc
    let out' := out ++ (optNatToBit act.output).toList
    let workTapes' : Fin d.tapes → ℤ → Option Bool := fun j =>
      match optOptNatToBit (act.workTapes.getD j.val (none, 0)).1 with
      | none => workTapes j
      | some v => Function.update (workTapes j) (sc.workTapes.getD j.val .blank).head v
    stepOut d (raw.map eBit) (sc, out.map eBit) = (sc', out'.map eBit) ∧
    (ctrlStep (st, f)).desc = d ∧
    sc'.state = (ctrlStep (st, f)).state ∧
    OutputSummary.ofList out' = (ctrlStep (st, f)).track ∧
    sc'.workTapes.length = d.tapes ∧
    (∀ (j : Fin d.tapes) (z : ℤ),
      (sc'.workTapes.getD j.val .blank).cellAt z = (workTapes' j z).map eBit) ∧
    simInTape raw (ys.map (inOpOfFrame d)) sc'.inputPos = true ∧
    (∀ j : Fin d.tapes, simWorkTape (ys.map (workOpOfFrame d j.val))
      (workTapes' j) (sc'.workTapes.getD j.val .blank).head = true) := by
  intro act sc' out' workTapes'
  obtain ⟨_, hst_eq, hfind, hkw_len, haw_len, hki_bit, hkw_bit, haw_bit, hao_bit, hcs_eq⟩ :=
    ctrlStep_ok_spec hdesc hok hok1
  set entry := d.table.getD (ofBits f) default
  change entry.1.work.length = d.tapes at hkw_len
  change act.workTapes.length = d.tapes at haw_len
  change ∀ a ∈ act.workTapes, isBitTapeAct a = true at haw_bit
  simp only [List.map_cons, simInTape, inOpOfFrame] at hin_s
  have hin_match : (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?) =
      optNatToBit entry.1.input := by
    by_contra hne
    change (if (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?) =
      optNatToBit entry.1.input then _ else false) = true at hin_s
    simp only [hne, ↓reduceIte] at hin_s
    exact Bool.noConfusion hin_s
  change (if (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?) =
    optNatToBit entry.1.input then _ else false) = true at hin_s
  simp only [hin_match, ↓reduceIte] at hin_s
  have hin_sym_eq : inputSymbol (raw.map eBit) sc.inputPos = entry.1.input := by
    have h1 : inputSymbol (raw.map eBit) sc.inputPos =
        (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?).map eBit := by
      unfold inputSymbol
      split_ifs with hp0
      · rfl
      · rw [List.head?_drop, List.getElem?_map]
    rw [h1, hin_match, optNatToBit_map_eBit hki_bit]
  have hwork_step (j : Fin d.tapes) :
      workTapes j (sc.workTapes.getD j.val .blank).head =
        optNatToBit (entry.1.work.getD j.val none) ∧
      simWorkTape (ys.map (workOpOfFrame d j.val)) (workTapes' j)
        ((sc.workTapes.getD j.val .blank).head + ((act.workTapes.getD j.val (none, 0)).2 : ℤ)) =
        true := by
    have hwj := hwork_s j
    simp only [List.map_cons, simWorkTape, workOpOfFrame] at hwj
    split_ifs at hwj with hm
    · exact ⟨hm, hwj⟩
  have hreads_eq : sc.workTapes.map Tape.read = entry.1.work := by
    refine List.ext_getElem (by simp [hwt_len, hkw_len]) fun j h₁ h₂ => ?_
    have hj : j < d.tapes := by
      simp only [List.length_map, hwt_len] at h₁
      exact h₁
    have hget : sc.workTapes[j]'(by omega) = sc.workTapes.getD j .blank :=
      List.getElem_eq_getD (h := by omega) Tape.blank
    simp only [List.getElem_map, hget, Tape.read_eq, hcells ⟨j, hj⟩, (hwork_step ⟨j, hj⟩).1]
    rw [← List.getElem_eq_getD (h := h₂) none,
      optNatToBit_map_eBit (hkw_bit _ (List.getElem_mem h₂))]
  have hstep_sc : Universal.step d (raw.map eBit) sc = (sc', act.output) := by
    simp only [Universal.step, hst, hst_eq, SCfg.key, hin_sym_eq, hreads_eq, hfind, sc', act]
    rfl
  have hpos_next : sc'.inputPos = match act.inputTape with
      | .zero => sc.inputPos
      | .neg => sc.inputPos - 1
      | .pos => if sc.inputPos = 0 ∨
          (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?).isSome
          then sc.inputPos + 1 else sc.inputPos := by
    simp only [sc', Act.apply, moveInput]
    cases act.inputTape with
    | zero | neg => rfl
    | pos =>
      have his : (inputSymbol (raw.map eBit) sc.inputPos).isSome =
          (if sc.inputPos = 0 then none else raw[sc.inputPos - 1]?).isSome := by
        rw [hin_sym_eq, ← optNatToBit_map_eBit hki_bit, Option.isSome_map, hin_match]
      rw [his]
  have hwt (j : Fin d.tapes) :=
    simulate_step_workTapes (raw := raw) hwt_len haw_len haw_bit hcells j
  have hout_map : out.map eBit ++ act.output.toList = out'.map eBit := by
    simp only [out', List.map_append]
    congr 1
    have h1 := optNatToBit_map_eBit hao_bit
    cases h2 : optNatToBit act.output with
    | none =>
      rw [h2] at h1
      rw [← h1]
      rfl
    | some b =>
      rw [h2] at h1
      rw [← h1]
      rfl
  refine ⟨by simp only [stepOut, hstep_sc, hout_map], by rw [hcs_eq]; exact hdesc,
    by rw [hcs_eq]; rfl, by rw [hcs_eq, ← hout]; exact OutputSummary.ofList_append out _,
    by simp only [sc', Act.apply, applyTapes_length, hwt_len],
    fun j => (hwt j).1,
    by rw [hpos_next]; simpa only [hin_match] using hin_s,
    fun j => by rw [(hwt j).2]; exact (hwork_step j).2⟩

/-- Soundness of `validTranscript`: any accepted transcript certifies that `Universal.simulate`
reaches `([eBit true], true)` within `T` steps. -/
private lemma simulate_eq_accept_of_validTranscript {d : Desc} {raw rawτ : List Bool} {T : ℕ}
    (hv : validTranscript d raw T rawτ = true) :
    simulate d (raw.map eBit) T = ([eBit true], true) := by
  unfold validTranscript at hv
  dsimp only at hv
  set τ := frames rawτ
  have ⟨hlen, hctrl, hin, hwork⟩ : τ.length ≤ T ∧ checkCtrl d τ = true ∧
      checkInTape d raw τ = true ∧ ∀ j < d.tapes, checkWorkTapeAt d j τ = true := by
    split_ifs at hv with h1 h2 h3 h4
    refine ⟨of_decide_eq_true (by simpa using h2), by simpa using h3, by simpa using h4,
      (checkAllWorkTapes_eq_true_iff d τ).mp hv⟩
  have hloop : ∀ (ys : List (List Bool)) (st : CtrlState) (sc : SCfg) (out : List Bool)
      (workTapes : Fin d.tapes → ℤ → Option Bool),
      st.desc = d → st.ok = true → sc.state = st.state → OutputSummary.ofList out = st.track →
      sc.workTapes.length = d.tapes →
      (∀ (j : Fin d.tapes) (z : ℤ),
        (sc.workTapes.getD j.val .blank).cellAt z = (workTapes j z).map eBit) →
      (ys.foldl (fun s f => ctrlStep (s, f)) st).ok = true →
      simInTape raw (ys.map (inOpOfFrame d)) sc.inputPos = true →
      (∀ j : Fin d.tapes, simWorkTape (ys.map (workOpOfFrame d j.val))
        (workTapes j) (sc.workTapes.getD j.val .blank).head = true) →
      let res := (stepOut d (raw.map eBit))^[ys.length] (sc, out.map eBit)
      let fin := ys.foldl (fun s f => ctrlStep (s, f)) st
      res.1.state = fin.state ∧
      ∃ out' : List Bool, res.2 = out'.map eBit ∧ OutputSummary.ofList out' = fin.track := by
    intro ys
    induction ys with
    | nil => intro st sc out _ _ _ hst hout _ _ _ _ _; exact ⟨hst, out, rfl, hout⟩
    | cons f ys ih =>
      intro st sc out workTapes hdesc hok hst hout hwt_len hcells hfold hin_s hwork_s
      have hok1 : (ctrlStep (st, f)).ok = true := by
        by_contra hc
        rw [List.foldl_cons, ctrlStep_foldl_ok_false ys _ (Bool.eq_false_iff.mpr hc)] at hfold
        exact Bool.noConfusion hfold
      obtain ⟨hso, hdesc', hst', hout', hwt', hcells', hin', hwork'⟩ :=
        simulate_step_of_validTranscript_step hdesc hok hst hout hwt_len hcells hok1 hin_s hwork_s
      simp only [List.length_cons, Function.iterate_succ_apply, List.foldl_cons, hso]
      exact ih _ _ _ _ hdesc' hok1 hst' hout' hwt' hcells'
        (by simpa only [List.foldl_cons] using hfold) hin' hwork'
  simp only [checkCtrl, Bool.and_eq_true, decide_eq_true_eq] at hctrl
  obtain ⟨⟨hok_fin, hnone_fin⟩, hacc_fin⟩ := hctrl
  have hinit_getD (j : Fin d.tapes) : (init d).workTapes.getD j.val .blank = ⟨0, [], []⟩ := by
    simp only [init]
    rw [← List.getElem_eq_getD (h := by simp [j.isLt]) Tape.blank, List.getElem_replicate]
  obtain ⟨hstate_m, out', hout'_eq, htr_eq⟩ :=
    hloop τ ⟨d, some d.q₀, .empty, true⟩ (init d) [] (fun _ _ => none)
      rfl rfl rfl rfl (by simp [init])
      (fun j z => by rw [hinit_getD j]; simp only [Tape.cellAt]; split_ifs <;> rfl)
      hok_fin hin (fun j => by rw [hinit_getD j]; exact hwork j.val j.isLt)
  have hout'_true : out' = [true] :=
    OutputSummary.ofList_eq_accept_iff.mp (htr_eq.trans hacc_fin)
  have hst_none : ((stepOut d (raw.map eBit))^[τ.length] (init d, [])).1.state = none :=
    hstate_m.trans (Option.isNone_iff_eq_none.mp hnone_fin)
  unfold simulate
  rw [show T = (T - τ.length) + τ.length by omega, Function.iterate_add_apply,
    stepOut_halted_iterate _ _ _ _ hst_none]
  simp only [List.map_nil] at hout'_eq
  simp only [hout'_eq, hout'_true, hst_none, Option.isNone_none, List.map_cons, List.map_nil]

private lemma desc_table_props {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {e : Key × Act}
    (he : e ∈ (desc eS eBit tm).table) :
    e.1.work.length = (desc eS eBit tm).tapes ∧ e.2.workTapes.length = (desc eS eBit tm).tapes ∧
    isBitSym e.1.input = true ∧
    (∀ s ∈ e.1.work, isBitSym s = true) ∧
    (∀ a ∈ e.2.workTapes, isBitTapeAct a = true) ∧
    isBitSym e.2.output = true ∧
    (desc eS eBit tm).table.find? (fun x => decide (x.1 = e.1)) = some e := by
  simp only [desc, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at he
  obtain ⟨⟨q, inp, wrk⟩, rfl⟩ := he
  refine ⟨by simp [desc, key], by simp [desc, Act.ofAction], isBitSym_map_eBit inp,
    fun s hs => ?_, fun a ha => ?_, isBitSym_map_eBit _, ?_⟩
  · simp only [key, List.mem_ofFn, Function.comp_apply] at hs
    obtain ⟨j, rfl⟩ := hs
    exact isBitSym_map_eBit _
  · simp only [Act.ofAction, Action.map, List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    cases (tm.tr q inp wrk).workTapes j |>.1 with
    | none => rfl
    | some o => exact isBitSym_map_eBit o
  · exact find?_desc eS eBit tm q inp wrk

private lemma ctrlStep_prefix_of_runFrom {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {raw : List Bool} {m : ℕ}
    {τ : List (List Bool)} (hτ_len : τ.length = m)
    (hτ_entry : ∀ (t : ℕ) (ht : t < m),
      let cfg := tm.runFrom (tm.initCfg raw) t
      ∃ q : State, cfg.state = some q ∧
        (desc eS eBit tm).table.getD (ofBits (τ[t]'(by omega))) default =
          (key (eS q) (cfg.inputSymbol.map eBit) (Option.map eBit ∘ cfg.workTapeSymbols),
           Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map eS eBit)) ∧
        ofBits (τ[t]'(by omega)) < (desc eS eBit tm).table.length) :
    ∀ t ≤ m,
      (τ.take t).foldl (fun s f => ctrlStep (s, f))
          ⟨desc eS eBit tm, some (desc eS eBit tm).q₀, .empty, true⟩ =
        ⟨desc eS eBit tm, (tm.runFrom (tm.initCfg raw) t).state.map eS,
          OutputSummary.ofList (tm.runFrom (tm.initCfg raw) t).output, true⟩ := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t iht =>
    intro htm
    have hlt_len : t < τ.length := by omega
    rw [List.take_succ_eq_append_getElem hlt_len, List.foldl_append, List.foldl_cons,
      List.foldl_nil, iht (by omega)]
    obtain ⟨q, hq, hent, hidx_lt⟩ := hτ_entry t (by omega)
    set entry := (desc eS eBit tm).table.getD (ofBits (τ[t]'hlt_len)) default
    have hmem : entry ∈ (desc eS eBit tm).table := by
      rw [show entry = (desc eS eBit tm).table[ofBits (τ[t]'hlt_len)]'hidx_lt from
        (List.getElem_eq_getD (h := hidx_lt) default).symm]
      exact List.getElem_mem hidx_lt
    obtain ⟨hkw, haw, hki, hkwb, hawb, hao, hfind⟩ := desc_table_props eS tm hmem
    have hnext_cfg : tm.runFrom (tm.initCfg raw) (t + 1) =
        (tm.tr q (tm.runFrom (tm.initCfg raw) t).inputSymbol
          (tm.runFrom (tm.initCfg raw) t).workTapeSymbols).apply
          (tm.runFrom (tm.initCfg raw) t) := by
      rw [runFrom_succ, step_of_state hq]
    have hst_m : (tm.runFrom (tm.initCfg raw) t).state.map eS = some entry.1.state := by
      rw [hq, hent]; rfl
    have hcond : ctrlOkStep ⟨desc eS eBit tm, (tm.runFrom (tm.initCfg raw) t).state.map eS,
        OutputSummary.ofList (tm.runFrom (tm.initCfg raw) t).output, true⟩ entry = true := by
      simp only [ctrlOkStep, ctrlMatchFirst, hst_m, hfind, hkw, haw, hki,
        List.all_eq_true.mpr hkwb, List.all_eq_true.mpr hawb, hao,
        Bool.and_true, decide_true, and_self]
    simp only [ctrlStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hidx_lt, decide_true]
    change (if ctrlOkStep _ entry then _ else _) = _
    simp only [hcond, ↓reduceIte]
    have hst_next : entry.2.state = (tm.runFrom (tm.initCfg raw) (t + 1)).state.map eS := by
      rw [hent, hnext_cfg]; rfl
    have hout_next : (OutputSummary.ofList (tm.runFrom (tm.initCfg raw) t).output).append
        (optNatToBit entry.2.output) =
        OutputSummary.ofList (tm.runFrom (tm.initCfg raw) (t + 1)).output := by
      rw [hent, hnext_cfg]
      change (OutputSummary.ofList _).append
        (optNatToBit ((tm.tr q _ _).output.map eBit)) = OutputSummary.ofList (_ ++ _)
      rw [optNatToBit_map_eBit_left, ← OutputSummary.ofList_append]
    rw [hst_next, hout_next]

private lemma simInTape_of_runFrom {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {raw : List Bool} {m : ℕ}
    {τ : List (List Bool)} (hτ_len : τ.length = m)
    (hτ_entry : ∀ (t : ℕ) (ht : t < m),
      let cfg := tm.runFrom (tm.initCfg raw) t
      ∃ q : State, cfg.state = some q ∧
        (desc eS eBit tm).table.getD (ofBits (τ[t]'(by omega))) default =
          (key (eS q) (cfg.inputSymbol.map eBit) (Option.map eBit ∘ cfg.workTapeSymbols),
           Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map eS eBit))) :
    ∀ r ≤ m, simInTape raw ((τ.drop (m - r)).map (inOpOfFrame (desc eS eBit tm)))
      (tm.runFrom (tm.initCfg raw) (m - r)).inputPos.val = true := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [Nat.sub_zero, List.drop_of_length_le (by omega)]
    rfl
  | succ r ihr =>
    intro hr
    have ht_lt : m - (r + 1) < τ.length := by omega
    rw [List.drop_eq_getElem_cons ht_lt, List.map_cons, simInTape, inOpOfFrame]
    set cfg := tm.runFrom (tm.initCfg raw) (m - (r + 1))
    obtain ⟨q, hq, hent⟩ := hτ_entry (m - (r + 1)) (by omega)
    rw [hent]
    have hsym_eq : (if cfg.inputPos.val = 0 then none else raw[cfg.inputPos.val - 1]?) =
        cfg.inputSymbol := by
      rw [Cfg.inputSymbol_eq_inputAt, inputAt]
    rw [hsym_eq]
    change (if cfg.inputSymbol = optNatToBit (cfg.inputSymbol.map eBit) then _ else false) = true
    rw [optNatToBit_map_eBit_left]
    simp only [↓reduceIte, Act.ofAction, Action.map]
    have hnext_pos : (match (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape with
        | .zero => cfg.inputPos.val
        | .neg => cfg.inputPos.val - 1
        | .pos => if cfg.inputPos.val = 0 ∨ cfg.inputSymbol.isSome
            then cfg.inputPos.val + 1 else cfg.inputPos.val) =
        (tm.runFrom (tm.initCfg raw) (m - r)).inputPos.val := by
      have hstep : tm.runFrom (tm.initCfg raw) (m - r) =
          (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
        rw [show m - r = m - (r + 1) + 1 by omega, runFrom_succ, step_of_state hq]
      rw [hstep, Action.apply_inputPos, val_moveInputPos_eq_moveInputPosNat]
      have hlt_p : cfg.inputPos.val < raw.length + 2 := cfg.inputPos.isLt
      cases (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape with
      | zero => simp [moveInputPosNat]; omega
      | neg => simp [moveInputPosNat]; omega
      | pos =>
        rw [← hsym_eq]
        have hpos1 : (SignType.pos : ℤ) = 1 := rfl
        by_cases h0 : cfg.inputPos.val = 0
        · simp only [moveInputPosNat, hpos1, h0, true_or, ↓reduceIte]
          omega
        · by_cases hlt' : cfg.inputPos.val ≤ raw.length
          · have hsome : (raw[cfg.inputPos.val - 1]?).isSome = true := by
              rw [Option.isSome_iff_ne_none, ne_eq, List.getElem?_eq_none_iff]; omega
            simp only [moveInputPosNat, hpos1, h0, hsome, or_true, ↓reduceIte]
            omega
          · have hnone : (raw[cfg.inputPos.val - 1]?).isSome = false := by
              rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, List.getElem?_eq_none_iff]
              omega
            simp only [moveInputPosNat, hpos1, h0, hnone,
              Bool.false_eq_true, or_self, ↓reduceIte]
            omega
    rw [hnext_pos, show m - (r + 1) + 1 = m - r by omega]
    exact ihr (by omega)

private lemma simWorkTape_of_runFrom {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {raw : List Bool} {m : ℕ}
    {τ : List (List Bool)} (hτ_len : τ.length = m)
    (hτ_entry : ∀ (t : ℕ) (ht : t < m),
      let cfg := tm.runFrom (tm.initCfg raw) t
      ∃ q : State, cfg.state = some q ∧
        (desc eS eBit tm).table.getD (ofBits (τ[t]'(by omega))) default =
          (key (eS q) (cfg.inputSymbol.map eBit) (Option.map eBit ∘ cfg.workTapeSymbols),
           Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map eS eBit)))
    (jFin : Fin k) :
    ∀ r ≤ m, simWorkTape ((τ.drop (m - r)).map (workOpOfFrame (desc eS eBit tm) jFin.val))
      ((tm.runFrom (tm.initCfg raw) (m - r)).workTapes jFin)
      ((tm.runFrom (tm.initCfg raw) (m - r)).workTapePos jFin) = true := by
  intro r
  induction r with
  | zero =>
    intro _
    rw [Nat.sub_zero, List.drop_of_length_le (by omega)]
    rfl
  | succ r ihr =>
    intro hr
    have ht_lt : m - (r + 1) < τ.length := by omega
    rw [List.drop_eq_getElem_cons ht_lt, List.map_cons, simWorkTape, workOpOfFrame]
    set cfg := tm.runFrom (tm.initCfg raw) (m - (r + 1))
    obtain ⟨q, hq, hent⟩ := hτ_entry (m - (r + 1)) (by omega)
    change (desc eS eBit tm).table.getD (ofBits (τ[m - (r + 1)]'ht_lt)) default =
      (key (eS q) (cfg.inputSymbol.map eBit) (Option.map eBit ∘ cfg.workTapeSymbols),
       Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map eS eBit)) at hent
    rw [hent]
    have hgetK : (key (eS q) (cfg.inputSymbol.map eBit)
        (Option.map eBit ∘ cfg.workTapeSymbols)).work.getD jFin.val none =
        (cfg.workTapeSymbols jFin).map eBit := by
      simp only [key]
      rw [← List.getElem_eq_getD (h := by simp [jFin.isLt]) none, List.getElem_ofFn]
      rfl
    have hgetA : (Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map
          eS eBit)).workTapes.getD jFin.val (none, 0) =
        (((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes jFin).1.map (Option.map eBit),
         ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes jFin).2) := by
      simp only [Act.ofAction, Action.map]
      rw [← List.getElem_eq_getD (h := by simp [jFin.isLt]) (none, 0), List.getElem_ofFn]
    simp only [hgetK, hgetA, optNatToBit_map_eBit_left]
    change (if cfg.workTapes jFin (cfg.workTapePos jFin) = cfg.workTapeSymbols jFin
      then _ else false) = true
    simp only [Cfg.workTapeSymbols, ↓reduceIte]
    have hstep : tm.runFrom (tm.initCfg raw) (m - r) =
        (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg := by
      rw [show m - r = m - (r + 1) + 1 by omega, runFrom_succ, step_of_state hq]
    have hrec := ihr (by omega)
    rw [show m - (r + 1) + 1 = m - r by omega]
    rw [hstep, Action.apply_workTapes, Action.apply_workTapePos] at hrec
    cases hw : ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes jFin).1 with
    | none => simpa only [hw, optOptNatToBit, Option.map_none] using hrec
    | some sym =>
      simpa only [hw, optOptNatToBit, Option.map_some, optNatToBit_map_eBit_left] using hrec

private lemma exists_desc_step_idx {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {raw : List Bool} {t : ℕ}
    (hst_some : ((stepOut (desc eS eBit tm) (raw.map eBit))^[t]
      (init (desc eS eBit tm), [])).1.state.isSome = true) :
    ∃ idx : ℕ, ∃ hlt : idx < (desc eS eBit tm).table.length,
      let cfg := tm.runFrom (tm.initCfg raw) t
      ∃ q : State, cfg.state = some q ∧
        (desc eS eBit tm).table[idx]'hlt = (key (eS q) (cfg.inputSymbol.map eBit)
          (Option.map eBit ∘ cfg.workTapeSymbols),
          Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map eS eBit)) := by
  have hcfg := (toCfg_iterate eS eBit tm raw t).1
  have hst_eq := congrArg Cfg.state hcfg
  simp only [Cfg.map_state, SCfg.toCfg] at hst_eq
  rw [← hst_eq, Option.isSome_map] at hst_some
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hst_some
  have hmem : (key (eS q) ((tm.runFrom (tm.initCfg raw) t).inputSymbol.map eBit)
      (Option.map eBit ∘ (tm.runFrom (tm.initCfg raw) t).workTapeSymbols),
      Act.ofAction ((tm.tr q (tm.runFrom (tm.initCfg raw) t).inputSymbol
        (tm.runFrom (tm.initCfg raw) t).workTapeSymbols).map eS eBit)) ∈
      (desc eS eBit tm).table :=
    List.mem_map.mpr ⟨(q, (tm.runFrom (tm.initCfg raw) t).inputSymbol,
      (tm.runFrom (tm.initCfg raw) t).workTapeSymbols), Finset.mem_toList.mpr (Finset.mem_univ _),
      rfl⟩
  obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hmem
  exact ⟨idx, hlt, q, hq, heq⟩

private lemma checkMaxFrameLen_encList_nat (d : Desc) {τ : List ℕ}
    (hτ_lt : ∀ idx ∈ τ, idx < d.table.length) :
    checkMaxFrameLen ((eDesc d).length + 1) (encList encBits (τ.map encNat)) = true := by
  rw [checkMaxFrameLen_encList_iff]
  intro w hw
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw
  have hsz : (encNat idx).length ≤ d.table.length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hτ_lt idx hidx).le
  have htbl : d.table.length ≤ (eDesc d).length := by
    have h1 := length_le_length_encList (encProd eKey eAct) d.table
    simp only [eDesc_apply, length_encProd]
    omega
  simpa only [encBits_apply] using hsz.trans (htbl.trans (Nat.le_succ _))

/-- Completeness of `validTranscript` for `d = desc eS eBit tm`: whenever
`simulate d (raw.map eBit) T = ([eBit true], true)`, there exists a short transcript `τ : List ℕ`
(`τ.length ≤ T`, every entry `< d.table.length`) accepted by
`validTranscript d raw T (encList encNat τ)`. -/
private lemma exists_validTranscript_of_simulate {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {raw : List Bool} {T : ℕ}
    (hsim : simulate (desc eS eBit tm) (raw.map eBit) T = ([eBit true], true)) :
    ∃ τ : List ℕ, τ.length ≤ T ∧ (∀ idx ∈ τ, idx < (desc eS eBit tm).table.length) ∧
      validTranscript (desc eS eBit tm) raw T (encList encNat τ) = true := by
  have hhalted_T : ((stepOut (desc eS eBit tm) (raw.map eBit))^[T]
      (init (desc eS eBit tm), [])).1.state = none :=
    Option.isNone_iff_eq_none.mp (congrArg Prod.snd hsim)
  have hex_halt : ∃ m, ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).1.state = none := ⟨T, hhalted_T⟩
  classical
  let m := Nat.find hex_halt
  have hm_le : m ≤ T := Nat.find_min' hex_halt hhalted_T
  have hm_halt : ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).1.state = none := Nat.find_spec hex_halt
  have hout_m : ((stepOut (desc eS eBit tm) (raw.map eBit))^[m]
      (init (desc eS eBit tm), [])).2 = [eBit true] := by
    have h1 : (stepOut (desc eS eBit tm) (raw.map eBit))^[T] (init (desc eS eBit tm), []) =
        (stepOut (desc eS eBit tm) (raw.map eBit))^[m] (init (desc eS eBit tm), []) := by
      rw [show T = (T - m) + m by omega, Function.iterate_add_apply,
        stepOut_halted_iterate _ _ _ _ hm_halt]
    unfold simulate at hsim
    rw [h1] at hsim
    exact congrArg Prod.fst hsim
  have hstep_idx (t : ℕ) (ht : t < m) :=
    exists_desc_step_idx eS tm (raw := raw)
      (Option.isSome_iff_ne_none.mpr (Nat.find_min hex_halt ht))
  let τ : List ℕ := List.ofFn fun i : Fin m => (hstep_idx i.val i.isLt).choose
  have hτ_len : τ.length = m := List.length_ofFn
  have hτ_lt : ∀ idx ∈ τ, idx < (desc eS eBit tm).table.length := by
    intro idx hidx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hidx
    exact (hstep_idx i.val i.isLt).choose_spec.choose
  refine ⟨τ, by omega, hτ_lt, ?_⟩
  rw [validTranscript]
  have hframes : frames (encList encNat τ) = τ.map encNat := frames_encList encNat τ
  have hmax := checkMaxFrameLen_encList_nat (desc eS eBit tm) hτ_lt
  have hτ_map_len : (τ.map encNat).length = m := by simp [hτ_len]
  simp only [hframes, hmax, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hτ_map_len, hm_le,
    decide_true]
  have hτ_entry (t : ℕ) (ht : t < m) :
      let cfg := tm.runFrom (tm.initCfg raw) t
      ∃ q : State, cfg.state = some q ∧
        (desc eS eBit tm).table.getD (ofBits ((τ.map encNat)[t]'(by omega))) default =
          (key (eS q) (cfg.inputSymbol.map eBit) (Option.map eBit ∘ cfg.workTapeSymbols),
           Act.ofAction ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).map eS eBit)) ∧
        ofBits ((τ.map encNat)[t]'(by omega)) < (desc eS eBit tm).table.length := by
    obtain ⟨hlt, q, hq, heq⟩ := (hstep_idx t ht).choose_spec
    have hbit : ofBits ((τ.map encNat)[t]'(by omega)) = (hstep_idx t ht).choose := by
      simp only [List.getElem_map, τ, List.getElem_ofFn]
      exact Decoder.nat.decode_enc _
    exact ⟨q, hq, by rw [hbit, ← List.getElem_eq_getD (h := hlt) default, heq], hbit.symm ▸ hlt⟩
  have hctrl_ok : checkCtrl (desc eS eBit tm) (τ.map encNat) = true := by
    unfold checkCtrl
    have hfin := ctrlStep_prefix_of_runFrom eS tm hτ_map_len hτ_entry m le_rfl
    rw [← hτ_map_len, List.take_length] at hfin
    rw [hfin]
    have hcfg_m := (toCfg_iterate eS eBit tm raw m).1
    have hst_m : (tm.runFrom (tm.initCfg raw) m).state = none := by
      have h := congrArg Cfg.state hcfg_m
      simp only [Cfg.map_state, SCfg.toCfg, hm_halt] at h
      exact Option.map_eq_none_iff.mp h
    have hout_tm : (tm.runFrom (tm.initCfg raw) m).output = [true] := by
      have h := congrArg Cfg.output hcfg_m
      simp only [Cfg.map_output, SCfg.toCfg, hout_m] at h
      exact List.map_injective_iff.mpr eBit.injective (by simpa using h)
    simp only [hτ_map_len, hst_m, hout_tm, OutputSummary.ofList, Option.map_none,
      Option.isNone_none, Bool.true_and, decide_true, List.cons_ne_nil, ↓reduceIte]
  have hin_ok : checkInTape (desc eS eBit tm) raw (τ.map encNat) = true := by
    unfold checkInTape
    have h := simInTape_of_runFrom eS tm hτ_map_len
      (fun t ht => by obtain ⟨q, hq, he, _⟩ := hτ_entry t ht; exact ⟨q, hq, he⟩) m le_rfl
    simpa only [Nat.sub_self, List.drop_zero, runFrom, Function.iterate_zero_apply,
      MultiTapeNTM.initCfg, Cfg.init, Fin.val_one] using h
  have hwork_ok : checkAllWorkTapes (desc eS eBit tm) (τ.map encNat) = true := by
    rw [checkAllWorkTapes_eq_true_iff]
    intro j hj
    unfold checkWorkTapeAt
    have h := simWorkTape_of_runFrom eS tm hτ_map_len
      (fun t ht => by obtain ⟨q, hq, he, _⟩ := hτ_entry t ht; exact ⟨q, hq, he⟩) ⟨j, hj⟩ m le_rfl
    simpa only [Nat.sub_self, List.drop_zero, runFrom, Function.iterate_zero_apply,
      MultiTapeNTM.initCfg, Cfg.init] using h
  simp only [hctrl_ok, hin_ok, hwork_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-! #### `ComputableInO` certificate for `validTranscript` -/

private lemma length_encProd_eSym_le_eDesc (d : Desc) (st : Option ℕ)
    (hmem : st = some d.q₀ ∨ ∃ e ∈ d.table, st = e.2.state) :
    (eSym st).length ≤ (eDesc d).length + 2 := by
  rcases hmem with rfl | ⟨e, he, rfl⟩
  · simp only [eDesc_apply, length_encProd, encOption_some, List.length_cons]
    omega
  · have h1 := SizedListEncoding.length_elem_le (encA := encProd eKey eAct)
      (encL := encList (encProd eKey eAct)) d.table e he
    simp only [eDesc_apply, length_encProd, eAct_apply] at h1 ⊢
    omega

private lemma computableInPolyTime_ctrlMatchFirst :
    ComputableInPolyTime (fun q : Desc × (Key × Act) => ctrlMatchFirst q.1 q.2)
      (encProd eDesc (encProd eKey eAct)) encBool := by
  let eQ := encProd eDesc (encProd eKey eAct)
  have htbl : ComputableInPolyTime (fun q : Desc × (Key × Act) => q.1.table)
      eQ (encList (encProd eKey eAct)) := by
    have : ComputableInPolyTime Desc.table eDesc (encList (encProd eKey eAct)) := by fun_prop
    exact this.comp (ComputableInPolyTime.fst eDesc (encProd eKey eAct))
  have hkey : ComputableInPolyTime (fun q : Desc × (Key × Act) => q.2.1) eQ eKey :=
    (ComputableInPolyTime.snd eDesc (encProd eKey eAct)).fst'
  have hact : ComputableInPolyTime (fun q : Desc × (Key × Act) => q.2.2) eQ eAct :=
    (ComputableInPolyTime.snd eDesc (encProd eKey eAct)).snd'
  have hfind : ComputableInPolyTime
      (fun q : Desc × (Key × Act) => q.1.table.find? fun e => decide (e.1 = q.2.1))
      eQ (encOption (encProd eKey eAct)) :=
    ComputableInPolyTime.findWithInput htbl (by
      have h1 : ComputableInPolyTime (fun p : (Desc × (Key × Act)) × (Key × Act) => p.2.1)
          (encProd eQ (encProd eKey eAct)) eKey := by fun_prop
      have h2 := hkey.comp (ComputableInPolyTime.fst eQ (encProd eKey eAct))
      exact ComputableInPolyTime.decide_eq' h1 h2)
  have hbody : ComputableInPolyTime
      (fun r : (Desc × (Key × Act)) × (Key × Act) =>
        decide (r.2.1 = r.1.2.1) &&
        decide (r.2.2.inputTape = r.1.2.2.inputTape) &&
        decide (r.2.2.workTapes = r.1.2.2.workTapes) &&
        decide (r.2.2.output = r.1.2.2.output) &&
        decide (r.2.2.state = r.1.2.2.state))
      (encProd eQ (encProd eKey eAct)) encBool := by
    have hq1 := ComputableInPolyTime.fst eQ (encProd eKey eAct)
    have hq2 := ComputableInPolyTime.snd eQ (encProd eKey eAct)
    have hai : ComputableInPolyTime Act.inputTape eAct encSign := by fun_prop
    have haw : ComputableInPolyTime Act.workTapes eAct (encList eTA) := by fun_prop
    have hao : ComputableInPolyTime Act.output eAct eSym := by fun_prop
    have has : ComputableInPolyTime Act.state eAct eSym := by fun_prop
    have h1 := ComputableInPolyTime.decide_eq' hq2.fst' (hkey.comp hq1)
    have h2 := ComputableInPolyTime.decide_eq' (hai.comp hq2.snd') (hai.comp (hact.comp hq1))
    have h3 := ComputableInPolyTime.decide_eq' (haw.comp hq2.snd') (haw.comp (hact.comp hq1))
    have h4 := ComputableInPolyTime.decide_eq' (hao.comp hq2.snd') (hao.comp (hact.comp hq1))
    have h5 := ComputableInPolyTime.decide_eq' (has.comp hq2.snd') (has.comp (hact.comp hq1))
    exact (((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5
  refine (ComputableInPolyTime.optionElimWithInput
    (body := fun (q : Desc × (Key × Act)) (e : Key × Act) =>
      decide (e.1 = q.2.1) &&
      decide (e.2.inputTape = q.2.2.inputTape) &&
      decide (e.2.workTapes = q.2.2.workTapes) &&
      decide (e.2.output = q.2.2.output) &&
      decide (e.2.state = q.2.2.state))
    hfind (ComputableInPolyTime.const false) hbody).of_enc_eq fun q => ?_
  dsimp only [ctrlMatchFirst]
  cases q.1.table.find? (fun e => decide (e.1 = q.2.1)) with
  | none => rfl
  | some e =>
    simp only [Option.elim_some]
    apply congrArg encBool
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private lemma computableInPolyTime_ctrlOkStep :
    ComputableInPolyTime (fun q : CtrlState × (Key × Act) => ctrlOkStep q.1 q.2)
      (encProd encCtrlState (encProd eKey eAct)) encBool := by
  let eQ := encProd encCtrlState (encProd eKey eAct)
  have hs := ComputableInPolyTime.fst encCtrlState (encProd eKey eAct)
  have he := ComputableInPolyTime.snd encCtrlState (encProd eKey eAct)
  have hd := encCtrlState_desc_polyTime hs
  have hst := encCtrlState_state_polyTime hs
  have htapes : ComputableInPolyTime (fun q : CtrlState × (Key × Act) => q.1.desc.tapes)
      eQ encUnary := by
    have : ComputableInPolyTime Desc.tapes eDesc encUnary := by fun_prop
    exact this.comp hd
  have hks : ComputableInPolyTime (fun q : CtrlState × (Key × Act) => q.2.1.state) eQ encUnary := by
    have : ComputableInPolyTime Key.state eKey encUnary := by fun_prop
    exact this.comp he.fst'
  have hki : ComputableInPolyTime (fun q : CtrlState × (Key × Act) => q.2.1.input) eQ eSym := by
    have : ComputableInPolyTime Key.input eKey eSym := by fun_prop
    exact this.comp he.fst'
  have hkw : ComputableInPolyTime (fun q : CtrlState × (Key × Act) => q.2.1.work)
      eQ (encList eSym) := by
    have : ComputableInPolyTime Key.work eKey (encList eSym) := by fun_prop
    exact this.comp he.fst'
  have haw : ComputableInPolyTime (fun q : CtrlState × (Key × Act) => q.2.2.workTapes)
      eQ (encList eTA) := by
    have : ComputableInPolyTime Act.workTapes eAct (encList eTA) := by fun_prop
    exact this.comp he.snd'
  have hao : ComputableInPolyTime (fun q : CtrlState × (Key × Act) => q.2.2.output) eQ eSym := by
    have : ComputableInPolyTime Act.output eAct eSym := by fun_prop
    exact this.comp he.snd'
  have h1 := ComputableInPolyTime.decide_eq' hst
    ((ComputableInPolyTime.optionSome encUnary).comp hks)
  have h2 := computableInPolyTime_ctrlMatchFirst.comp (hd.prod he)
  have h3 := ComputableInPolyTime.decide_eq' ((ComputableInPolyTime.length eSym).comp hkw) htapes
  have h4 := ComputableInPolyTime.decide_eq' ((ComputableInPolyTime.length eTA).comp haw) htapes
  have h5 := computableInPolyTime_isBitSym.comp hki
  have h6 := ComputableInPolyTime.allWithInput (test := fun _ s => isBitSym s) hkw
    (computableInPolyTime_isBitSym.comp (ComputableInPolyTime.snd eQ eSym))
  have h7 := ComputableInPolyTime.allWithInput (test := fun _ a => isBitTapeAct a) haw
    (computableInPolyTime_isBitTapeAct.comp (ComputableInPolyTime.snd eQ eTA))
  have h8 := computableInPolyTime_isBitSym.comp hao
  exact ((((((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5).bool_and' h6).bool_and'
    h7).bool_and' h8

private lemma computableInPolyTime_ctrlStep :
    ComputableInPolyTime ctrlStep (encProd encCtrlState encBits) encCtrlState := by
  let eIn := encProd encCtrlState encBits
  have hfst := ComputableInPolyTime.fst encCtrlState encBits
  have hf := ComputableInPolyTime.snd encCtrlState encBits
  have hd := encCtrlState_desc_polyTime hfst
  have hst := encCtrlState_state_polyTime hfst
  have htr := encCtrlState_track_polyTime hfst
  have hok := encCtrlState_ok_polyTime hfst
  have hidx : ComputableInPolyTime (fun p : CtrlState × List Bool => ofBits p.2) eIn encNat :=
    Decoder.nat.computableInPolyTime.comp hf
  have htbl : ComputableInPolyTime (fun p : CtrlState × List Bool => p.1.desc.table)
      eIn (encList (encProd eKey eAct)) := by
    have : ComputableInPolyTime Desc.table eDesc (encList (encProd eKey eAct)) := by fun_prop
    exact this.comp hd
  have htblLen : ComputableInPolyTime (fun p : CtrlState × List Bool => p.1.desc.table.length)
      eIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (encProd eKey eAct)).comp htbl)
  have hlt := ComputableInPolyTime.binary_lt' hidx htblLen
  have hentry : ComputableInPolyTime
      (fun p : CtrlState × List Bool => p.1.desc.table.getD (ofBits p.2) default)
      eIn (encProd eKey eAct) :=
    ComputableInPolyTime.listGetD_binary default htbl hidx
  have hao : ComputableInPolyTime (fun p : CtrlState × List Bool =>
      (p.1.desc.table.getD (ofBits p.2) default).2.output) eIn eSym := by
    have : ComputableInPolyTime Act.output eAct eSym := by fun_prop
    exact this.comp hentry.snd'
  have has : ComputableInPolyTime (fun p : CtrlState × List Bool =>
      (p.1.desc.table.getD (ofBits p.2) default).2.state) eIn eSym := by
    have : ComputableInPolyTime Act.state eAct eSym := by fun_prop
    exact this.comp hentry.snd'
  have hokStep := computableInPolyTime_ctrlOkStep.comp (hfst.prod hentry)
  have htrNext : ComputableInPolyTime
      (fun p : CtrlState × List Bool =>
        p.1.track.append (optNatToBit (p.1.desc.table.getD (ofBits p.2) default).2.output))
      eIn (encFinite OutputSummary) :=
    (ComputableInPolyTime.of_finite (encIn := encProd (encFinite OutputSummary) (encOption encBool))
      (encOut := encFinite OutputSummary) (fun q => q.1.append q.2)).comp
      (htr.prod (computableInPolyTime_optNatToBit.comp hao))
  have hmkGood := encCtrlState_mk_polyTime hd has htrNext hok
  have hmkBad := encCtrlState_mk_polyTime hd hst htr (ComputableInPolyTime.const false)
  have hstep3 := (ComputableInPolyTime.bool_not.comp hok).ite hfst
    ((ComputableInPolyTime.bool_not.comp hlt).ite hmkBad (hokStep.ite hmkGood hmkBad))
  exact hstep3.of_enc_eq fun p => by simp only [ctrlStep, Function.comp_apply]

private lemma ctrlStep_foldl_inv (ys : List (List Bool)) (s : CtrlState) :
    let r := ys.foldl (fun s f => ctrlStep (s, f)) s
    r.desc = s.desc ∧ (r.state = s.state ∨ ∃ e ∈ s.desc.table, r.state = e.2.state) := by
  induction ys generalizing s with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons f ys ih =>
    simp only [List.foldl_cons]
    obtain ⟨hd1, hst1⟩ := ih (ctrlStep (s, f))
    have hstep : (ctrlStep (s, f)).desc = s.desc ∧
        ((ctrlStep (s, f)).state = s.state ∨
          ∃ e ∈ s.desc.table, (ctrlStep (s, f)).state = e.2.state) := by
      dsimp only [ctrlStep]
      split_ifs with h1 h2 h3
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · have hlt : ofBits f < s.desc.table.length := by simpa using h2
        refine ⟨rfl, Or.inr ⟨s.desc.table.getD (ofBits f) default, ?_, rfl⟩⟩
        rw [← List.getElem_eq_getD (h := hlt) default]; exact List.getElem_mem hlt
      · exact ⟨rfl, Or.inl rfl⟩
    refine ⟨hd1.trans hstep.1, ?_⟩
    rcases hst1 with h | ⟨e, he, h⟩
    · rcases hstep.2 with hs | ⟨e, he, hs⟩
      · exact Or.inl (h.trans hs)
      · exact Or.inr ⟨e, he, h.trans hs⟩
    · exact Or.inr ⟨e, hstep.1 ▸ he, h⟩

private lemma ctrlState_stream_len_le {C_tr : ℕ} (hC_tr : C_tr = Nat.card OutputSummary + 8)
    (q : CtrlState × List (List Bool)) (j : ℕ) :
    (encCtrlState (streamState q.1 ctrlStep q.2 j)).length ≤
      8 * (encCtrlState q.1).length + 8 * (eDesc q.1.desc).length + listMax List.length q.2 +
        4 * C_tr + 16 := by
  obtain ⟨hd, hst⟩ := ctrlStep_foldl_inv (q.2.take j) q.1
  set s := streamState q.1 ctrlStep q.2 j
  change s.desc = q.1.desc at hd
  change s.state = q.1.state ∨ ∃ e ∈ q.1.desc.table, s.state = e.2.state at hst
  have hst_len :
      (eSym s.state).length ≤ (encCtrlState q.1).length + (eDesc q.1.desc).length + 2 := by
    rcases hst with heq | ⟨e, he, heq⟩
    · rw [heq]; exact (encCtrlState_state_length_le q.1).trans (by omega)
    · have h1 := length_encProd_eSym_le_eDesc q.1.desc s.state (Or.inr ⟨e, he, heq⟩)
      omega
  have htr_len : (encFinite OutputSummary s.track).length < C_tr :=
    (length_encFinite_lt s.track).trans (by rw [hC_tr]; omega)
  have hlen_s : (encCtrlState s).length =
      2 * (eDesc q.1.desc).length + 1 + (2 * (eSym s.state).length + 1 +
        (2 * (encFinite OutputSummary s.track).length + 1 + 1)) := by
    simp only [encCtrlState_apply, encCtrlStateFields, length_encProd, hd,
      encBool_apply, List.length_singleton]
  omega

private lemma checkCtrl_inO :
    ∃ d₁ : ℕ, ComputableInO (fun p : Desc × List (List Bool) => checkCtrl p.1 p.2)
      (encProd eDesc (encList encBits)) encBool
      (fun p => (encProd eDesc (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₁)
      (fun p => (encProd eDesc (encList encBits) p).length +
        ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₁) := by
  obtain ⟨C_tr, hC_tr⟩ : ∃ c : ℕ, c = Nat.card OutputSummary + 8 := ⟨_, rfl⟩
  let lMax (q : CtrlState × List (List Bool)) : ℕ :=
    8 * (encCtrlState q.1).length + 8 * (eDesc q.1.desc).length +
      listMax List.length q.2 + 4 * C_tr + 16
  obtain ⟨d, hfold⟩ := ComputableInO.streamFold_pair_final (finish := id)
    computableInPolyTime_ctrlStep (ComputableInPolyTime.of_eq fun _ => rfl) (lMax := lMax)
    (fun q j _ => ctrlState_stream_len_le hC_tr q j)
    (fun q j hj => by
      have h1 : q.2[j].length ≤ listMax List.length q.2 :=
        le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encBits_apply, lMax]
      omega)
  let mkInit (p : Desc × List (List Bool)) : CtrlState × List (List Bool) :=
    (⟨p.1, some p.1.q₀, .empty, true⟩, p.2)
  have hinit : ComputableInO mkInit (encProd eDesc (encList encBits))
      (encProd encCtrlState (encList encBits))
      (fun p => (encProd eDesc (encList encBits) p).length)
      (fun p => (encProd eDesc (encList encBits) p).length) := by
    have hd := ComputableInO.fst eDesc (encList encBits)
    have hτ := ComputableInO.snd eDesc (encList encBits)
    have hq0 : ComputableInO (fun p : Desc × List (List Bool) => some p.1.q₀)
        (encProd eDesc (encList encBits)) eSym
        (fun p => (encProd eDesc (encList encBits) p).length)
        (fun p => (encProd eDesc (encList encBits) p).length) :=
      (((ComputableInDegree.optionSome (enc₁ := encUnary) (enc := eSym)).inO_one.comp_linear
        ((ComputableInO.of_linear
          (by degree : ComputableInDegree Desc.q₀ eDesc encUnary 1 1)).comp_linear
          hd)).mono 4 (fun _ => by omega) (fun _ => by omega))
    have hcs : ComputableInO
        (fun p : Desc × List (List Bool) => (⟨p.1, some p.1.q₀, .empty, true⟩ : CtrlState))
        (encProd eDesc (encList encBits)) encCtrlState
        (fun p => (encProd eDesc (encList encBits) p).length)
        (fun p => (encProd eDesc (encList encBits) p).length) :=
      (encCtrlState_mk_inO hd hq0
        (ComputableInO.const (encMid := encFinite OutputSummary) OutputSummary.empty)
        (ComputableInO.const (encMid := encBool) true)).mono 8
        (fun _ => by omega) (fun _ => by omega)
    exact (hcs.prod hτ).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hfin_check : ComputableInO
      (fun s : CtrlState => s.ok && s.state.isNone && decide (s.track = .accept))
      encCtrlState encBool (fun s => (encCtrlState s).length)
      (fun s => (encCtrlState s).length) := by
    have hnone := (ComputableInDegree.isSome encUnary).inO_one.not'.comp_linear
      encCtrlState_state_inO
    have hacc :=
      (ComputableInDegree.of_finite (encIn := encFinite OutputSummary) (encMid := encBool)
        fun t => decide (t = .accept)).inO_one.comp_linear encCtrlState_track_inO
    exact (((encCtrlState_ok_inO.and' hnone).and' hacc).mono 8
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq
      fun s => by simp only [Function.comp_apply]; cases s.state <;> rfl
  obtain ⟨M, hM⟩ : ∃ m : ℕ, m = 128 + 32 * C_tr := ⟨_, rfl⟩
  have hctrl_scale {N X : ℕ} :
      (M ^ d + 16 * C_tr + 64) * (N + X + 1) =
        M ^ d * N + M ^ d * X + M ^ d + (16 * C_tr + 64) * N +
          (16 * C_tr + 64) * X + (16 * C_tr + 64) ∧
      10 * N ≤ (16 * C_tr + 64) * N :=
    ⟨by ring, Nat.mul_le_mul_right N (by omega)⟩
  refine ⟨d, (hfin_check.comp_linear (hfold.comp hinit)).mono (M ^ d + 16 * C_tr + 64)
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := (encProd eDesc (encList encBits) p).length
    have hcs_len : (encCtrlState (mkInit p).1).length ≤ 4 * (eDesc p.1).length + 2 * C_tr + 8 := by
      have htr : (encFinite OutputSummary OutputSummary.empty).length < C_tr :=
        (length_encFinite_lt _).trans (by rw [hC_tr]; omega)
      have hq0 : (eSym (some p.1.q₀)).length ≤ (eDesc p.1).length + 2 :=
        length_encProd_eSym_le_eDesc p.1 _ (Or.inl rfl)
      simp only [mkInit, encCtrlState_apply, encCtrlStateFields, length_encProd,
        encBool_apply, List.length_singleton]
      omega
    have hl : lMax (mkInit p) + 1 ≤ M * ((eDesc p.1).length + listMax List.length p.2 + 1) := by
      dsimp only [lMax, mkInit]
      rw [hM]
      nlinarith
    have hpow : (lMax (mkInit p) + 1) ^ d ≤
        M ^ d * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hl d
    have h1pow : 1 ≤ ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hMpow : 1 ≤ M ^ d := Nat.one_le_pow _ _ (by rw [hM]; omega)
  · have hmul := Nat.mul_le_mul_left (p.2.length + 1) hpow
    have heq : (p.2.length + 1) *
          (M ^ d * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d) =
        M ^ d * ((p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d) := by
      ring
    set X := (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d
    obtain ⟨hbig, h10N⟩ := hctrl_scale (N := N) (X := X)
    have hmk2 : (mkInit p).2 = p.2 := rfl
    rw [hmk2]
    omega
  · set X := ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d
    obtain ⟨hbig, h10N⟩ := hctrl_scale (N := N) (X := X)
    omega

private lemma streamEmit_const_singleton {α σ β : Type} (encB : β ↪ List Bool)
    (f : σ × α → β) (s : σ) (xs : List α) :
    encList encB (xs.map fun a => f (s, a)) =
      streamEmit Prod.fst (fun q => encList encB [f q]) s xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, encList_cons, streamEmit, encList_cons,
      show encList encB [] = [] from rfl, List.append_nil, ih]

/-- Shared `16 ^ d` scaling arithmetic for `checkInTape_inO` and `checkWorkTapeAt_inO`. -/
private lemma stream_lMax16_bounds {d L A len N M : ℕ}
    (hl : L + 1 ≤ 16 * A) (hA : 1 ≤ A) :
    (len + 1) * (L + 1) ^ d ≤ 16 ^ d * ((len + 1) * A ^ d) ∧
    (L + 1) ^ d ≤ 16 ^ d * ((len + 1) * A ^ d) ∧
    len ≤ (len + 1) * A ^ d ∧
    1 ≤ 16 ^ d ∧
    (16 ^ d + M) * (N + (len + 1) * A ^ d + 1) =
      16 ^ d * N + 16 ^ d * ((len + 1) * A ^ d) + 16 ^ d +
        M * N + M * ((len + 1) * A ^ d) + M := by
  have hpow : (L + 1) ^ d ≤ 16 ^ d * A ^ d := (Nat.pow_le_pow_left hl d).trans_eq (mul_pow _ _ _)
  have hmul : (len + 1) * (L + 1) ^ d ≤ 16 ^ d * ((len + 1) * A ^ d) :=
    (Nat.mul_le_mul_left (len + 1) hpow).trans_eq (by ring)
  exact ⟨hmul, (Nat.le_mul_of_pos_left _ (Nat.succ_pos len)).trans hmul,
    (Nat.le_succ len).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hA)),
    Nat.one_le_pow d 16 (by decide), by ring⟩

private lemma checkInTape_inO :
    ∃ d₂ : ℕ, ComputableInO (fun p : (Desc × List Bool) × List (List Bool) =>
        checkInTape p.1.1 p.1.2 p.2)
      (encProd (encProd eDesc encBits) (encList encBits)) encBool
      (fun p => (encProd (encProd eDesc encBits) (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1.1).length + listMax List.length p.2 + 1) ^ d₂)
      (fun p => (encProd (encProd eDesc encBits) (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1.1).length + listMax List.length p.2 + 1) ^ d₂) := by
  have hemit : ComputableInPolyTime
      (fun q : Desc × List Bool => [inOpOfFrame q.1 q.2])
      (encProd eDesc encBits) (encList encInOp) := by
    have hd := ComputableInPolyTime.fst eDesc encBits
    have hf := ComputableInPolyTime.snd eDesc encBits
    have htbl : ComputableInPolyTime (fun q : Desc × List Bool => q.1.table)
        (encProd eDesc encBits) (encList (encProd eKey eAct)) := by
      have : ComputableInPolyTime Desc.table eDesc (encList (encProd eKey eAct)) := by fun_prop
      exact this.comp hd
    have hent := ComputableInPolyTime.listGetD_binary (encA := encProd eKey eAct)
      (encL := encList (encProd eKey eAct)) default htbl
      (Decoder.nat.computableInPolyTime.comp hf)
    have hki : ComputableInPolyTime (fun q : Desc × List Bool =>
        (q.1.table.getD (ofBits q.2) default).1.input) (encProd eDesc encBits) eSym := by
      have : ComputableInPolyTime Key.input eKey eSym := by fun_prop
      exact this.comp hent.fst'
    have hai : ComputableInPolyTime (fun q : Desc × List Bool =>
        (q.1.table.getD (ofBits q.2) default).2.inputTape) (encProd eDesc encBits) encSign := by
      have : ComputableInPolyTime Act.inputTape eAct encSign := by fun_prop
      exact this.comp hent.snd'
    have hop : ComputableInPolyTime (fun q : Desc × List Bool => inOpOfFrame q.1 q.2)
        (encProd eDesc encBits) encInOp :=
      (ComputableInPolyTime.of_finite (encIn := encProd (encOption encBool) encSign)
        (encOut := encInOp) fun r => ⟨r.1, r.2⟩).comp
        ((computableInPolyTime_optNatToBit.comp hki).prod hai)
    exact (ComputableInPolyTime.cons encInOp).comp (hop.prod (ComputableInPolyTime.const []))
  let lMax (q : Desc × List (List Bool)) : ℕ := (eDesc q.1).length + listMax List.length q.2 + 9
  obtain ⟨d, hextr⟩ := ComputableInO.streamFold
    (encA := encBits) (encS := eDesc) (encB := encInOp) (encIn := encProd eDesc (encList encBits))
    Prod.fst Prod.snd (fun _ => rfl)
    (next := Prod.fst) (emit := fun q => [inOpOfFrame q.1 q.2])
    (g := fun q => q.2.map (inOpOfFrame q.1))
    (ComputableInPolyTime.fst eDesc encBits) hemit
    (fun q => streamEmit_const_singleton encInOp (fun r => inOpOfFrame r.1 r.2) q.1 q.2)
    (lMax := lMax) (B := fun q => q.2.length) 1
    (fun q j _ => by simp only [streamState, List.foldl_fixed, lMax]; omega)
    (fun q j hj => by
      have h1 : q.2[j].length ≤ listMax List.length q.2 :=
        le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encBits_apply, lMax]
      omega)
    ⟨9, fun q => by
      dsimp only
      rw [length_encList_encInOp, List.length_map]
      omega⟩
  let eIn := encProd (encProd eDesc encBits) (encList encBits)
  have hd := (ComputableInO.fst (encProd eDesc encBits) (encList encBits)).fst'
  have hraw := (ComputableInO.fst (encProd eDesc encBits) (encList encBits)).snd'
  have hτ := ComputableInO.snd (encProd eDesc encBits) (encList encBits)
  have hops := hextr.comp ((hd.prod hτ).mono (T' := fun p => (eIn p).length)
    (S' := fun p => (eIn p).length) 4 (fun _ => by dsimp only [eIn]; omega)
    (fun _ => by dsimp only [eIn]; omega))
  have hpair := hraw.prod hops
  have hfull := simInTape_inO.comp_linear hpair
  refine ⟨d, (hfull.of_enc_eq fun _ => rfl).mono (16 ^ d + 64) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    obtain ⟨hmul, hpow_le, hp2_le, h16, hbig⟩ := stream_lMax16_bounds (d := d)
      (L := lMax (p.1.1, p.2)) (A := (eDesc p.1.1).length + listMax List.length p.2 + 1)
      (len := p.2.length) (N := (encProd (encProd eDesc encBits) (encList encBits) p).length)
      (M := 64) (by dsimp only [lMax]; omega) (Nat.succ_pos _)
    dsimp only [eIn] at hbig ⊢
  · have hlen_p : (encProd eDesc (encList encBits) (p.1.1, p.2)).length ≤
        2 * (encProd (encProd eDesc encBits) (encList encBits) p).length := by enc_len
    omega
  · omega

private lemma computableInPolyTime_workSymAct :
    ComputableInPolyTime
      (fun q : (Desc × ℕ) × List Bool =>
        ((q.1.1.table.getD (ofBits q.2) default).1.work.getD q.1.2 none,
         (q.1.1.table.getD (ofBits q.2) default).2.workTapes.getD q.1.2 (none, (0 : SignType))))
      (encProd (encProd eDesc encUnary) encBits) (encProd eSym eTA) := by
  let eQ := encProd (encProd eDesc encUnary) encBits
  have hd := (ComputableInPolyTime.fst (encProd eDesc encUnary) encBits).fst'
  have hj := (ComputableInPolyTime.fst (encProd eDesc encUnary) encBits).snd'
  have hf := ComputableInPolyTime.snd (encProd eDesc encUnary) encBits
  have htbl : ComputableInPolyTime (fun q : (Desc × ℕ) × List Bool => q.1.1.table)
      eQ (encList (encProd eKey eAct)) := by
    have : ComputableInPolyTime Desc.table eDesc (encList (encProd eKey eAct)) := by fun_prop
    exact this.comp hd
  have hent := ComputableInPolyTime.listGetD_binary (encA := encProd eKey eAct)
    (encL := encList (encProd eKey eAct)) default htbl
    (Decoder.nat.computableInPolyTime.comp hf)
  have hkw : ComputableInPolyTime (fun q : (Desc × ℕ) × List Bool =>
      (q.1.1.table.getD (ofBits q.2) default).1.work) eQ (encList eSym) := by
    have : ComputableInPolyTime Key.work eKey (encList eSym) := by fun_prop
    exact this.comp hent.fst'
  have haw : ComputableInPolyTime (fun q : (Desc × ℕ) × List Bool =>
      (q.1.1.table.getD (ofBits q.2) default).2.workTapes) eQ (encList eTA) := by
    have : ComputableInPolyTime Act.workTapes eAct (encList eTA) := by fun_prop
    exact this.comp hent.snd'
  exact (ComputableInPolyTime.listGetDWithInput hkw hj none).prod
    (ComputableInPolyTime.listGetDWithInput haw hj (none, (0 : SignType)))

private lemma computableInPolyTime_encWorkOp :
    ComputableInPolyTime
      (fun r : Option ℕ × (Option (Option ℕ) × SignType) =>
        [(⟨optNatToBit r.1, optOptNatToBit r.2.1, r.2.2⟩ : WorkOp)])
      (encProd eSym eTA) (encList encWorkOp) := by
  have h1 := computableInPolyTime_optNatToBit.comp (ComputableInPolyTime.fst eSym eTA)
  have h2 := computableInPolyTime_optOptNatToBit.comp (ComputableInPolyTime.snd eSym eTA).fst'
  have h3 := (ComputableInPolyTime.snd eSym eTA).snd'
  have he1 : ComputableInPolyTime encOptBool (encOption encBool) encBits :=
    ComputableInPolyTime.of_finite encOptBool
  have he2 : ComputableInPolyTime encOptOptBool (encOption (encOption encBool)) encBits :=
    ComputableInPolyTime.of_finite encOptOptBool
  have he3 : ComputableInPolyTime encSign2 encSign encBits :=
    ComputableInPolyTime.of_finite encSign2
  have hopBits := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend (he1.comp h1) (he2.comp h2)) (he3.comp h3)
  have hop : ComputableInPolyTime
      (fun r : Option ℕ × (Option (Option ℕ) × SignType) =>
        (⟨optNatToBit r.1, optOptNatToBit r.2.1, r.2.2⟩ : WorkOp))
      (encProd eSym eTA) encWorkOp :=
    hopBits.of_enc_eq fun r => by
      simp only [encWorkOp, Function.Embedding.coeFn_mk, encWorkOpFun, Function.comp_apply,
        encBits_apply]
  exact (ComputableInPolyTime.cons encWorkOp).comp (hop.prod (ComputableInPolyTime.const []))

private lemma computableInPolyTime_workOpOfFrame :
    ComputableInPolyTime (fun q : (Desc × ℕ) × List Bool => [workOpOfFrame q.1.1 q.1.2 q.2])
      (encProd (encProd eDesc encUnary) encBits) (encList encWorkOp) :=
  (computableInPolyTime_encWorkOp.comp computableInPolyTime_workSymAct).of_enc_eq fun _ => rfl

private lemma checkWorkTapeAt_inO :
    ∃ d₃ : ℕ, ComputableInO (fun p : (Desc × ℕ) × List (List Bool) =>
        checkWorkTapeAt p.1.1 p.1.2 p.2)
      (encProd (encProd eDesc encUnary) (encList encBits)) encBool
      (fun p => (encProd (encProd eDesc encUnary) (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1.1).length + p.1.2 + listMax List.length p.2 + 1) ^ d₃)
      (fun p => (encProd (encProd eDesc encUnary) (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1.1).length + p.1.2 + listMax List.length p.2 + 1) ^ d₃) := by
  let lMax (q : (Desc × ℕ) × List (List Bool)) : ℕ :=
    2 * (eDesc q.1.1).length + q.1.2 + listMax List.length q.2 + 14
  obtain ⟨d, hextr⟩ := ComputableInO.streamFold
    (encA := encBits) (encS := encProd eDesc encUnary) (encB := encWorkOp)
    (encIn := encProd (encProd eDesc encUnary) (encList encBits))
    Prod.fst Prod.snd (fun _ => rfl)
    (next := Prod.fst) (emit := fun q => [workOpOfFrame q.1.1 q.1.2 q.2])
    (g := fun q => q.2.map (workOpOfFrame q.1.1 q.1.2))
    (ComputableInPolyTime.fst (encProd eDesc encUnary) encBits) computableInPolyTime_workOpOfFrame
    (fun q => streamEmit_const_singleton encWorkOp (fun r => workOpOfFrame r.1.1 r.1.2 r.2) q.1 q.2)
    (lMax := lMax) (B := fun q => q.2.length) 1
    (fun q j _ => by
      simp only [streamState, List.foldl_fixed, lMax, length_encProd, encUnary_apply,
        List.length_replicate]; omega)
    (fun q j hj => by
      have h1 : q.2[j].length ≤ listMax List.length q.2 :=
        le_listMax (f := List.length) (List.getElem_mem hj)
      simp only [encBits_apply, lMax]
      omega)
    ⟨13, fun q => by
      dsimp only
      rw [length_encList_encWorkOp, List.length_map]
      omega⟩
  have hfull := simWorkTape_inO.comp_linear hextr
  refine ⟨d, (hfull.of_enc_eq fun _ => rfl).mono (16 ^ d + 16) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    clear hextr hfull
    obtain ⟨hmul, hpow_le, hp2_le, h16, hbig⟩ := stream_lMax16_bounds (d := d)
      (L := lMax p) (A := (eDesc p.1.1).length + p.1.2 + listMax List.length p.2 + 1)
      (len := p.2.length) (N := (encProd (encProd eDesc encUnary) (encList encBits) p).length)
      (M := 16) (by dsimp only [lMax]; omega) (Nat.succ_pos _)
    omega

private lemma workLoopStep_inO :
    ∃ d : ℕ, ComputableInO workLoopStep
      (encProd eDesc (encProd (encList encBits) (encProd encUnary encBool)))
      (encProd eDesc (encProd (encList encBits) (encProd encUnary encBool)))
      (fun s =>
        (encProd eDesc (encProd (encList encBits) (encProd encUnary encBool)) s).length +
          (s.2.1.length + 1) * ((eDesc s.1).length + s.2.2.1 + listMax List.length s.2.1 + 1) ^ d)
      (fun s =>
        (encProd eDesc (encProd (encList encBits) (encProd encUnary encBool)) s).length +
          (s.2.1.length + 1) *
            ((eDesc s.1).length + s.2.2.1 + listMax List.length s.2.1 + 1) ^ d) := by
  obtain ⟨d, hW⟩ := checkWorkTapeAt_inO
  let eB := encProd eDesc (encProd (encList encBits) (encProd encUnary encBool))
  have hs_d := ComputableInO.fst eDesc (encProd (encList encBits) (encProd encUnary encBool))
  have hs_snd := ComputableInO.snd eDesc (encProd (encList encBits) (encProd encUnary encBool))
  have hs_τ := hs_snd.fst'
  have hs_j := hs_snd.snd'.fst'
  have hs_ok := hs_snd.snd'.snd'
  have hj1 : ComputableInO (fun s : Desc × List (List Bool) × ℕ × Bool => s.2.2.1 + 1)
      eB encUnary (fun s => (eB s).length) (fun s => (eB s).length) :=
    ((ComputableInDegree.unary_succ.inO_one).comp_linear hs_j).mono 4
      (fun _ => by dsimp only [eB]; omega) (fun _ => by dsimp only [eB]; omega)
  have hchk := hW.comp (((hs_d.prod hs_j).prod hs_τ).mono (T' := fun s => (eB s).length)
    (S' := fun s => (eB s).length) 8 (fun _ => by dsimp only [eB]; omega)
    (fun _ => by dsimp only [eB]; omega))
  refine ⟨d, ((hs_d.prod (hs_τ.prod (hj1.prod
    (hs_ok.ite hchk (ComputableInO.const false))))).of_enc_eq fun _ => rfl).mono 16
    (fun s => ?_) (fun s => ?_)⟩
  all_goals
    have hlen_arg :
        (encProd (encProd eDesc encUnary) (encList encBits) ((s.1, s.2.2.1), s.2.1)).length ≤
        4 * (eB s).length := by
      simp only [eB, length_encProd]; omega
    have heB : (encProd eDesc (encProd (encList encBits) (encProd encUnary encBool)) s).length =
        (eB s).length := rfl
    simp only [heB]
    split_ifs <;> omega

private lemma checkAllWorkTapes_tapes_bin_inO :
    ComputableInO (fun p : Desc × List (List Bool) => p.1.tapes)
      (encProd eDesc (encList encBits)) encNat
      (fun p => ((eDesc p.1).length + 1) * ((encProd eDesc (encList encBits) p).length + 1))
      (fun p => (encProd eDesc (encList encBits) p).length) := by
  let eIn := encProd eDesc (encList encBits)
  have hn_unary : ComputableInO (fun p : Desc × List (List Bool) => p.1.tapes) eIn encUnary
      (fun p => (eIn p).length) (fun p => (eIn p).length) :=
    ((ComputableInO.of_linear
      (by degree : ComputableInDegree Desc.tapes eDesc encUnary 1 1)).comp_linear
      (ComputableInO.fst eDesc (encList encBits))).mono 4
      (fun _ => by dsimp only [eIn]; omega) (fun _ => by dsimp only [eIn]; omega)
  have hlen_nat : ComputableInO (fun p : Desc × List (List Bool) => p.1.tapes) eIn encNat
      (fun p => (eIn p).length) (fun p => (eIn p).length) :=
    ((ComputableInO.lengthNat.comp_linear
      ((ComputableInO.of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl).comp_linear
        hn_unary)).of_enc_eq fun p => by simp).mono 4
      (fun _ => by dsimp only [eIn]; omega) (fun _ => by dsimp only [eIn]; omega)
  exact hlen_nat.mono 2 (fun p => by
    have : (eIn p).length ≤ ((eDesc p.1).length + 1) * ((eIn p).length + 1) :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [eIn] at this ⊢
    omega) (fun _ => by dsimp only [eIn]; omega)

private lemma checkAllWorkTapes_inO :
    ∃ d₃ : ℕ, ComputableInO (fun p : Desc × List (List Bool) => checkAllWorkTapes p.1 p.2)
      (encProd eDesc (encList encBits)) encBool
      (fun p => ((eDesc p.1).length + 1) *
        ((encProd eDesc (encList encBits) p).length +
          (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₃))
      (fun p => (encProd eDesc (encList encBits) p).length +
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d₃) := by
  obtain ⟨d, hstep⟩ := workLoopStep_inO
  let eB := encProd eDesc (encProd (encList encBits) (encProd encUnary encBool))
  have hinit : ComputableInO
      (fun p : Desc × List (List Bool) => (p.1, p.2, 0, true)) (encProd eDesc (encList encBits)) eB
      (fun p => (encProd eDesc (encList encBits) p).length)
      (fun p => (encProd eDesc (encList encBits) p).length) :=
    ((ComputableInO.fst eDesc (encList encBits)).prod
      ((ComputableInO.snd eDesc (encList encBits)).prod
        ((ComputableInO.const (encMid := encUnary) 0).prod (ComputableInO.const true)))).mono 8
      (fun _ => by omega) (fun _ => by omega)
  have htapes_le (d' : Desc) : d'.tapes ≤ (eDesc d').length := by enc_len [eDesc_apply]
  let R (p : Desc × List (List Bool)) : ℕ :=
    8 * (encProd eDesc (encList encBits) p).length + 16 +
      2 ^ d * ((p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d)
  let B (p : Desc × List (List Bool)) : ℕ := 8 * (encProd eDesc (encList encBits) p).length + 16
  have hB_bound (p : Desc × List (List Bool)) (r : ℕ) (hr : r ≤ p.1.tapes) :
      (eB (workLoopStep^[r] (p.1, p.2, 0, true))).length ≤ B p := by
    rw [workLoopStep_iterate]
    have hrl : r ≤ (eDesc p.1).length := hr.trans (htapes_le p.1)
    enc_len [eB, B]
  have hRQ (p : Desc × List (List Bool)) (r : ℕ) (hr : r ≤ p.1.tapes) :
      (eB (workLoopStep^[r] (p.1, p.2, 0, true))).length +
        ((workLoopStep^[r] (p.1, p.2, 0, true)).2.1.length + 1) *
          ((eDesc (workLoopStep^[r] (p.1, p.2, 0, true)).1).length +
            (workLoopStep^[r] (p.1, p.2, 0, true)).2.2.1 +
            listMax List.length (workLoopStep^[r] (p.1, p.2, 0, true)).2.1 + 1) ^ d ≤ R p := by
    have hlenB := hB_bound p r hr
    rw [workLoopStep_iterate] at hlenB ⊢
    have hrl : r ≤ (eDesc p.1).length := hr.trans (htapes_le p.1)
    have hpow : ((eDesc p.1).length + r + listMax List.length p.2 + 1) ^ d ≤
        2 ^ d * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d :=
      (Nat.pow_le_pow_left (by omega) d).trans_eq (mul_pow _ _ _)
    have hmul : (p.2.length + 1) * ((eDesc p.1).length + r + listMax List.length p.2 + 1) ^ d ≤
        2 ^ d * ((p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d) :=
      (Nat.mul_le_mul_left (p.2.length + 1) hpow).trans_eq (by ring)
    dsimp only [R, B] at hlenB ⊢
    omega
  have hit := ComputableInO.iterate checkAllWorkTapes_tapes_bin_inO hinit hstep (R := R) (Q := R)
    (B := B) hRQ hRQ hB_bound
  have hproj :=
    (ComputableInO.snd eDesc (encProd (encList encBits) (encProd encUnary encBool))).snd'.snd'
  refine ⟨max d 2, ((hproj.comp_linear hit).of_enc_eq fun _ => rfl).mono (2 ^ d + 64)
    (fun p => ?_) (fun p => ?_)⟩
  all_goals
    have ht : p.1.tapes ≤ (eDesc p.1).length := htapes_le p.1
    have hnat : (encNat p.1.tapes).length ≤ (eDesc p.1).length :=
      (length_encNat_le_self p.1.tapes).trans ht
    have hsq : ((encNat p.1.tapes).length + 1) ^ 2 ≤
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ max d 2 :=
      ((Nat.pow_le_pow_left (by omega : (encNat p.1.tapes).length + 1 ≤
        (eDesc p.1).length + listMax List.length p.2 + 1) 2).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d 2))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.2.length))
    have hpowd : (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ d ≤
        (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ max d 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 2))
    set D := (eDesc p.1).length + 1
    set N := (encProd eDesc (encList encBits) p).length
    set X := (p.2.length + 1) * ((eDesc p.1).length + listMax List.length p.2 + 1) ^ max d 2
    have h1X : 1 ≤ X := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    have h1D : 1 ≤ D := Nat.succ_pos _
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hmul2d := Nat.mul_le_mul_left (2 ^ d) hpowd
  · have hR : R p + B p + ((encNat p.1.tapes).length + 1) ^ 2 ≤
        16 * N + (2 ^ d + 1) * X + 32 := by
      have hX1 : (2 ^ d + 1) * X = 2 ^ d * X + X := by ring
      dsimp only [R, B]
      omega
    have hmul := Nat.mul_le_mul (by omega : p.1.tapes + 1 ≤ D) hR
    have hND : D * (N + 1) ≤ D * N + D * X := by nlinarith
    have hsum : D * (16 * N + (2 ^ d + 1) * X + 32) =
        16 * (D * N) + (2 ^ d + 1) * (D * X) + 32 * D := by ring
    have h32D : 32 * D ≤ 32 * (D * X) := by nlinarith
    have hbig : (2 ^ d + 64) * (D * (N + X) + 1) =
        2 ^ d * (D * N) + 64 * (D * N) + (2 ^ d + 1) * (D * X) + 63 * (D * X) + (2 ^ d + 64) := by
      ring
    have hN_le_DN : N ≤ D * N := Nat.le_mul_of_pos_left N h1D
    omega
  · have hD_le_N : (eDesc p.1).length ≤ N := by enc_len [N]
    have hR : R p ≤ 8 * N + 16 + 2 ^ d * X := by
      dsimp only [R]
      omega
    have hbig : (2 ^ d + 64) * (N + X + 1) =
        2 ^ d * N + 64 * N + 2 ^ d * X + 64 * X + (2 ^ d + 64) := by ring
    dsimp only [B]
    omega

private lemma length_encList_frames_le (raw : List Bool) :
    (encList encBits (frames raw)).length ≤ 2 * raw.length + 2 := by
  induction raw using frames.induct with
  | case1 => simp
  | case2 w hw ih =>
    rw [frames_of_ne_nil hw, encList_cons, List.length_append, length_delimit, encBits_apply]
    have h1 := length_undelimit_add_dropDelimited_le w
    have h2 := length_dropDelimited_lt hw
    omega

private lemma validTranscript_core_bounds {d₁ d₂ d₃ : ℕ}
    (p : (Desc × List Bool) × (ℕ × List Bool))
    (hmaxW : listMax List.length (frames p.2.2) ≤ (eDesc p.1.1).length + 1)
    (hlen : (frames p.2.2).length ≤ p.2.1) :
    let d_tr := max (max d₁ d₂) (max d₃ 1) + 1
    let N := (encProd (encProd eDesc encBits) (encProd encNat encBits) p).length
    let D := (eDesc p.1.1).length + 1
    let X := (p.2.1 + 1) * D ^ d_tr
    (encProd eDesc (encList encBits) (p.1.1, frames p.2.2)).length ≤ 2 * D + 2 * p.2.2.length + 3 ∧
    D * (encProd eDesc (encList encBits) (p.1.1, frames p.2.2)).length ≤
      2 * (D * (p.2.2.length + 1)) + 4 * X ∧
    (encProd (encProd eDesc encBits) (encList encBits) ((p.1.1, p.1.2), frames p.2.2)).length ≤
      8 * N + 8 ∧
    ((frames p.2.2).length + 1) *
      ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₁ ≤ 2 ^ d_tr * X ∧
    ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₁ ≤ 2 ^ d_tr * X ∧
    ((frames p.2.2).length + 1) *
      ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₂ ≤ 2 ^ d_tr * X ∧
    ((frames p.2.2).length + 1) *
      ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₃ ≤ 2 ^ d_tr * X ∧
    D * (((frames p.2.2).length + 1) *
      ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₃) ≤ 2 ^ d_tr * X := by
  intro d_tr N D X
  have hD_le_N : (eDesc p.1.1).length ≤ N := by enc_len [N]
  have hraw_le_N : p.1.2.length ≤ N := by enc_len [N]
  have hrawτ_le_N : p.2.2.length ≤ N := by enc_len [N]
  have hτ_le_N := length_encList_frames_le p.2.2
  have hd1 : d₁ ≤ d_tr := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
  have hd2 : d₂ ≤ d_tr := Nat.le_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
  have hd3 : d₃ ≤ d_tr := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hd3s : d₃ + 1 ≤ d_tr := Nat.succ_le_succ ((le_max_left _ _).trans (le_max_right _ _))
  have hd_ge2 : 2 ≤ d_tr := Nat.succ_le_succ ((le_max_right _ _).trans (le_max_right _ _))
  have hbase : (eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1 ≤ 2 * D := by omega
  have hpow (e : ℕ) (he : e ≤ d_tr) :
      ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ e ≤ 2 ^ d_tr * D ^ d_tr :=
    ((Nat.pow_le_pow_left hbase e).trans
      (Nat.pow_le_pow_right (by omega) he)).trans_eq (mul_pow _ _ _)
  have hpow_mul (e : ℕ) (he : e ≤ d_tr) :
      ((frames p.2.2).length + 1) *
        ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ e ≤ 2 ^ d_tr * X :=
    (Nat.mul_le_mul (by omega : (frames p.2.2).length + 1 ≤ p.2.1 + 1) (hpow e he)).trans_eq
      (by dsimp only [X]; ring)
  have hdτ_len : (encProd eDesc (encList encBits) (p.1.1, frames p.2.2)).length ≤
      2 * D + 2 * p.2.2.length + 3 := by enc_len [D]
  have hdτ_mulD : D * (encProd eDesc (encList encBits) (p.1.1, frames p.2.2)).length ≤
      2 * (D * (p.2.2.length + 1)) + 4 * X := by
    have hD2 : D * D ≤ X := by
      calc D * D = D ^ 2 := (sq D).symm
        _ ≤ D ^ d_tr := Nat.pow_le_pow_right (Nat.succ_pos _) hd_ge2
        _ ≤ X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hD1 : D ≤ X := (Nat.le_self_pow (Nat.succ_ne_zero _) D).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hstep : D * (2 * D + 2 * p.2.2.length + 3) =
        2 * (D * D) + 2 * (D * (p.2.2.length + 1)) + D := by ring
    have := Nat.mul_le_mul_left D hdτ_len
    omega
  have hpow_mulD : D * (((frames p.2.2).length + 1) *
      ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₃) ≤ 2 ^ d_tr * X := by
    have h1' : ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₃ ≤
        2 ^ d₃ * D ^ d₃ :=
      (Nat.pow_le_pow_left hbase d₃).trans_eq (mul_pow _ _ _)
    have h2' : D * (2 ^ d₃ * D ^ d₃) ≤ 2 ^ d_tr * D ^ d_tr := by
      calc D * (2 ^ d₃ * D ^ d₃) = 2 ^ d₃ * D ^ (d₃ + 1) := by rw [pow_succ']; ring
        _ ≤ 2 ^ d_tr * D ^ d_tr :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd3)
            (Nat.pow_le_pow_right (Nat.succ_pos _) hd3s)
    calc D * (((frames p.2.2).length + 1) *
          ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₃)
        = ((frames p.2.2).length + 1) *
            (D * ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₃) := by ring
      _ ≤ (p.2.1 + 1) * (D * (2 ^ d₃ * D ^ d₃)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left D h1')
      _ ≤ (p.2.1 + 1) * (2 ^ d_tr * D ^ d_tr) := Nat.mul_le_mul_left _ h2'
      _ = 2 ^ d_tr * X := by dsimp only [X]; ring
  refine ⟨hdτ_len, hdτ_mulD, by enc_len, hpow_mul d₁ hd1,
    (hpow d₁ hd1).trans (by
      have hXeq : 2 ^ d_tr * X = (p.2.1 + 1) * (2 ^ d_tr * D ^ d_tr) := by
        dsimp only [X]
        ring
      rw [hXeq]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
    hpow_mul d₂ hd2, hpow_mul d₃ hd3, hpow_mulD⟩

/-- Full `ComputableInO` certificate for `validTranscript`: runs in time
`O(|raw| + (|eDesc d| + 1) * |rawτ| + (T + 1) * (|eDesc d| + 1) ^ d_tr)` with **no `log T` factor**
and zero dependence on dishonest frame lengths. -/
private lemma validTranscript_inO :
    ∃ d_tr : ℕ, 1 ≤ d_tr ∧
      ComputableInO (fun p : (Desc × List Bool) × (ℕ × List Bool) =>
          validTranscript p.1.1 p.1.2 p.2.1 p.2.2)
        (encProd (encProd eDesc encBits) (encProd encNat encBits)) encBool
        (fun p => (encProd (encProd eDesc encBits) (encProd encNat encBits) p).length +
          ((eDesc p.1.1).length + 1) * (p.2.2.length + 1) +
          (p.2.1 + 1) * ((eDesc p.1.1).length + 1) ^ d_tr)
        (fun p => (encProd (encProd eDesc encBits) (encProd encNat encBits) p).length +
          ((eDesc p.1.1).length + 1) * (p.2.2.length + 1) +
          (p.2.1 + 1) * ((eDesc p.1.1).length + 1) ^ d_tr) := by
  obtain ⟨d₁, hCtrl⟩ := checkCtrl_inO
  obtain ⟨d₂, hIn⟩ := checkInTape_inO
  obtain ⟨d₃, hWork⟩ := checkAllWorkTapes_inO
  let eIn := encProd (encProd eDesc encBits) (encProd encNat encBits)
  let L := fun p : (Desc × List Bool) × (ℕ × List Bool) => (eIn p).length
  have hfst : ComputableInO Prod.fst eIn (encProd eDesc encBits) L L :=
    ComputableInO.fst (encProd eDesc encBits) (encProd encNat encBits)
  have hsnd : ComputableInO Prod.snd eIn (encProd encNat encBits) L L :=
    ComputableInO.snd (encProd eDesc encBits) (encProd encNat encBits)
  have hτ : ComputableInO (fun p => frames p.2.2) eIn (encList encBits) L L :=
    (computableInDegree_frames.inO_one.comp_linear hsnd.snd').mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hcap : ComputableInO (fun p => (eDesc p.1.1).length + 1) eIn encUnary L L :=
    (ComputableInDegree.unary_succ.inO_one.comp_linear (ComputableInO.lengthUnary.comp_linear
      ((ComputableInO.of_eq (encIn := eDesc) (encMid := encBits) fun _ => rfl).comp_linear
        hfst.fst'))).mono 8 (fun _ => by omega) (fun _ => by omega)
  have hτBits : ComputableInO (fun p => encList encBits (frames p.2.2)) eIn encBits L L :=
    ((ComputableInO.of_eq (encIn := encList encBits) (encMid := encBits) fun _ => rfl).comp_linear
      hτ).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hmax := ((checkMaxFrameLen_inO.comp_linear (hcap.prod hτBits)).not').mono (T' := L) (S' := L)
    16 (fun _ => by omega) (fun _ => by omega)
  have hτlen := ((ComputableInO.listLengthBin encBits).comp_linear hτ).mono (T' := L) (S' := L) 2
    (fun _ => by omega) (fun _ => by omega)
  have hlen_le := (((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear
    (hτlen.prod hsnd.fst')).not').mono (T' := L) (S' := L) 8
    (fun _ => by omega) (fun _ => by omega)
  have hdτ := (hfst.fst'.prod hτ).mono (T' := L) (S' := L) 4
    (fun _ => by omega) (fun _ => by omega)
  have hdrawτ := (hfst.prod hτ).mono (T' := L) (S' := L) 4
    (fun _ => by omega) (fun _ => by omega)
  have hfull := hmax.ite (ComputableInO.const false)
    (hlen_le.ite (ComputableInO.const false)
      ((hCtrl.comp hdτ).not'.ite (ComputableInO.const false)
        ((hIn.comp hdrawτ).not'.ite (ComputableInO.const false) (hWork.comp hdτ))))
  let d_tr := max (max d₁ d₂) (max d₃ 1) + 1
  have hd_ge2 : 2 ≤ d_tr := Nat.succ_le_succ ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨d_tr, Nat.succ_pos _,
    (hfull.of_enc_eq fun _ => rfl).mono (8 ^ d_tr + 64) (fun p => ?_) (fun p => ?_)⟩
  all_goals
    set N := (eIn p).length
    have hN : (encProd (encProd eDesc encBits) (encProd encNat encBits) p).length = N := rfl
    set D := (eDesc p.1.1).length + 1 with hD_def
    set X := (p.2.1 + 1) * D ^ d_tr with hX_def
    have hd_tr_eq : max (max d₁ d₂) (max d₃ 1) + 1 = d_tr := rfl
    have hD_le_N : (eDesc p.1.1).length ≤ N := by enc_len [N, eIn]
    have hrawτ_le_N : p.2.2.length ≤ N := by enc_len [N, eIn]
    have h1X : 1 ≤ X := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
    have h8d : 1 ≤ 8 ^ d_tr := Nat.one_le_pow d_tr 8 (by decide)
    have h2d : 1 ≤ 2 ^ d_tr := Nat.one_le_two_pow
    have hbig : (8 ^ d_tr + 64) * (N + D * (p.2.2.length + 1) + X + 1) =
        (8 ^ d_tr + 64) * N + (8 ^ d_tr + 64) * (D * (p.2.2.length + 1)) +
          (8 ^ d_tr + 64) * X + (8 ^ d_tr + 64) := by ring
    have h32N : 32 * N ≤ (8 ^ d_tr + 64) * N :=
      Nat.mul_le_mul_right N (Nat.le_trans (by decide) (Nat.le_add_left 64 _))
    simp only [Function.comp_apply, L, ← hD_def]
    by_cases h1 : checkMaxFrameLen D (encList encBits (frames p.2.2)) = false
    · simp only [h1, Bool.not_false, ↓reduceIte]
      omega
    · have h1t := Bool.eq_true_of_not_eq_false h1
      simp only [h1t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmaxW : listMax List.length (frames p.2.2) ≤ D := listMax_le fun w hw => by
        simpa only [encBits_apply] using
          (checkMaxFrameLen_encList_iff encBits D (frames p.2.2)).mp h1t w hw
      by_cases h2 : ¬ (frames p.2.2).length ≤ p.2.1
      · simp only [h2, decide_false, Bool.not_false, ↓reduceIte]
        omega
      · have h2t : (frames p.2.2).length ≤ p.2.1 := not_not.mp h2
        simp only [h2t, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hdτ_len, hdτ_mulD, hdrawτ_len, hc1_b, hc1_s, hc2_b, hc3_b, hpow_mulD⟩ :=
          validTranscript_core_bounds (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) p hmaxW h2t
        simp only [hd_tr_eq, ← hD_def, ← hX_def, Prod.eta]
          at hdτ_mulD hdrawτ_len hc1_b hc1_s hc2_b hc3_b hpow_mulD
        have h8X : 8 * (2 ^ d_tr * X) ≤ (8 ^ d_tr + 64) * X := by
          have h8_le : 8 * 2 ^ d_tr ≤ 8 ^ d_tr := by
            calc 8 * 2 ^ d_tr = 2 ^ (d_tr + 3) := by rw [pow_add]; ring
              _ ≤ 2 ^ (3 * d_tr) := Nat.pow_le_pow_right (by decide) (by omega)
              _ = 8 ^ d_tr := by rw [pow_mul]; rfl
          exact (Nat.mul_assoc 8 _ X ▸ Nat.mul_le_mul_right X (by omega))
        have h4DP : 4 * (D * (p.2.2.length + 1)) ≤ (8 ^ d_tr + 64) * (D * (p.2.2.length + 1)) :=
          Nat.mul_le_mul_right _ (Nat.le_trans (by decide) (Nat.le_add_left 64 _))
        have h4X : 4 * X + 2 ^ d_tr * X + 2 ^ d_tr * X + 2 ^ d_tr * X ≤ (8 ^ d_tr + 64) * X := by
          have := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left X (Nat.two_pow_pos d_tr))
          omega
        by_cases h3 : checkCtrl p.1.1 (frames p.2.2) = false
        · simp only [h3, Bool.not_false, ↓reduceIte]
          omega
        · simp only [Bool.eq_true_of_not_eq_false h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : checkInTape p.1.1 p.1.2 (frames p.2.2) = false
          · simp only [h4, Bool.not_false, ↓reduceIte]
            omega
          · simp only [Bool.eq_true_of_not_eq_false h4, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte]
            have := Nat.mul_add D (encProd eDesc (encList encBits) (p.1.1, frames p.2.2)).length
              (((frames p.2.2).length + 1) *
                ((eDesc p.1.1).length + listMax List.length (frames p.2.2) + 1) ^ d₃)
            omega

/-! ### Part 3: Fourth-root scaling, linear lazy diagonal, and hierarchy theorem -/

/-- Fourth-root scaling `f g m = ⌊(g (m - 1)) ^ (1/4)⌋ + 1`. Evaluating at `m = n + 1` depends only
on `g n`, so `(f g (n + 1)) ^ 4 ≤ 16 * (g n + 1)` with zero smoothness assumption on `g`. -/
private def scaleF (g : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((List.range (g (m - 1) + 1)).filter fun r => decide (r ^ 4 ≤ g (m - 1))).length

private lemma scaleF_eq_sqrt_sqrt (g : ℕ → ℕ) (m : ℕ) :
    scaleF g m = Nat.sqrt (Nat.sqrt (g (m - 1))) + 1 := by
  unfold scaleF
  set a := g (m - 1)
  set k := Nat.sqrt (Nat.sqrt a)
  have hk_le : k ≤ a := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self a)
  have hiff (r : ℕ) : r ^ 4 ≤ a ↔ r ≤ k := by
    rw [show r ^ 4 = (r * r) * (r * r) by ring, ← Nat.le_sqrt, ← Nat.le_sqrt]
  have hfilt : (List.range (a + 1)).filter (fun r => decide (r ^ 4 ≤ a)) = List.range (k + 1) := by
    have hsplit : List.range (a + 1) = List.range (k + 1) ++
        (List.range (a - k)).map (fun i => k + 1 + i) := by
      refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
      simp only [List.getElem_range]
      by_cases hi : i < k + 1
      · rw [List.getElem_append_left (by simp [hi])]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range, List.length_range]
        omega
    rw [hsplit, List.filter_append]
    have hleft :
        (List.range (k + 1)).filter (fun r => decide (r ^ 4 ≤ a)) = List.range (k + 1) := by
      rw [List.filter_eq_self]
      intro r hr
      rw [List.mem_range] at hr
      rw [decide_eq_true_eq, hiff]
      omega
    have hright : ((List.range (a - k)).map (fun i => k + 1 + i)).filter
        (fun r => decide (r ^ 4 ≤ a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      rw [decide_eq_true_eq, hiff]
      omega
    rw [hleft, hright, List.append_nil]
  simp only [hfilt, List.length_range]

private lemma one_le_scaleF (g : ℕ → ℕ) (m : ℕ) : 1 ≤ scaleF g m := by
  rw [scaleF_eq_sqrt_sqrt]; exact Nat.succ_pos _

private lemma scaleF_mono {g : ℕ → ℕ} (hmono : Monotone g) : Monotone (scaleF g) := by
  intro a b hab
  rw [scaleF_eq_sqrt_sqrt, scaleF_eq_sqrt_sqrt]
  exact Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (hmono (Nat.sub_le_sub_right hab 1))))

private lemma scaleF_pow_four_le (g : ℕ → ℕ) (n : ℕ) :
    (scaleF g (n + 1)) ^ 4 ≤ 16 * (g n + 1) := by
  rw [scaleF_eq_sqrt_sqrt, Nat.add_sub_cancel]
  set k := Nat.sqrt (Nat.sqrt (g n))
  have hk4 : k ^ 4 ≤ g n := by
    have h1 : k * k ≤ Nat.sqrt (g n) := Nat.sqrt_le (Nat.sqrt (g n))
    have h2 : Nat.sqrt (g n) * Nat.sqrt (g n) ≤ g n := Nat.sqrt_le (g n)
    calc k ^ 4 = (k * k) * (k * k) := by ring
      _ ≤ Nat.sqrt (g n) * Nat.sqrt (g n) := Nat.mul_le_mul h1 h1
      _ ≤ g n := h2
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]; omega
  · have hle : k + 1 ≤ 2 * k := by omega
    calc (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left hle 4
      _ = 16 * k ^ 4 := by ring
      _ ≤ 16 * (g n + 1) := by omega

private lemma tendsto_scaleF_atTop {g : ℕ → ℕ} (htend : Tendsto g atTop atTop) :
    Tendsto (scaleF g) atTop atTop := by
  rw [tendsto_atTop_atTop] at htend ⊢
  intro b
  obtain ⟨N, hN⟩ := htend (b ^ 4)
  refine ⟨N + 1, fun m hm => ?_⟩
  rw [scaleF_eq_sqrt_sqrt]
  have h1 : b ^ 4 ≤ g (m - 1) := hN (m - 1) (by omega)
  have h2 : b * b ≤ Nat.sqrt (g (m - 1)) :=
    Nat.le_sqrt.mpr (by simpa only [show b ^ 4 = (b * b) * (b * b) by ring] using h1)
  have h3 : b ≤ Nat.sqrt (Nat.sqrt (g (m - 1))) := Nat.le_sqrt.mpr h2
  omega

private lemma computableInPolyTime_scaleF {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encNat encUnary) :
    ComputableInPolyTime (scaleF g) encNat encUnary := by
  have hgm : ComputableInPolyTime (fun m : ℕ => g (m - 1)) encNat encUnary :=
    hg.comp (by polytime)
  have hrng : ComputableInPolyTime (fun m : ℕ => List.range (g (m - 1) + 1))
      encNat (encList encUnary) := by
    polytime
  have hr4 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ^ 4 ≤ g (p.1 - 1)))
      (encProd encNat encUnary) encBool := by
    have hle : ComputableInPolyTime
        (fun p : ℕ × ℕ => decide ((p.2 * p.2) * (p.2 * p.2) ≤ g (p.1 - 1)))
        (encProd encNat encUnary) encBool := by
      have hgm1 : ComputableInPolyTime (fun p : ℕ × ℕ => g (p.1 - 1))
          (encProd encNat encUnary) encUnary :=
        hgm.comp (by polytime)
      polytime
    exact hle.of_enc_eq fun p => by
      congr 1; simp [show p.2 ^ 4 = (p.2 * p.2) * (p.2 * p.2) by ring]
  exact (ComputableInPolyTime.length encUnary).comp
    (ComputableInPolyTime.filterWithInput hrng hr4)

/-- Certificate length `L g m = m * scaleF g m` for the simulated linear-time verifier. -/
private def linCertLen (g : ℕ → ℕ) (m : ℕ) : ℕ := m * scaleF g m

/-- Step budget `β g m = (m + 1) * (scaleF g m) ^ 2` for the simulated linear-time verifier. -/
private def linBudget (g : ℕ → ℕ) (m : ℕ) : ℕ := (m + 1) * (scaleF g m) ^ 2

/-- Total witness length `W g m = 16 * (m + 1) * (scaleF g m) ^ 3` for the linear lazy diagonal. -/
private def linWitLen (g : ℕ → ℕ) (m : ℕ) : ℕ := 16 * (m + 1) * (scaleF g m) ^ 3

/-- Short-description predicate `(|code| + 1) ^ K_desc ≤ scaleF g |w|`. -/
private def shortDescG (g : ℕ → ℕ) (K_desc : ℕ) (w : List Bool) : Bool :=
  decide (((undelimit w).length + 1) ^ K_desc ≤ scaleF g w.length)

/-- Horizon `2 ^ (P + c_H)` of the interval starting at `P = 2 * |w| + 1`. -/
private def linHorizon (c_H P : ℕ) : ℕ := 2 ^ (P + c_H)

/-- Transcript-based lazy-diagonal verifier on `(x, w)`. -/
private def linLazyVerifier (g : ℕ → ℕ) (K_desc c_H : ℕ) (p : List Bool × List Bool) : Bool :=
  let w_desc := undelimit p.1
  let code := undelimit w_desc
  let P := 2 * w_desc.length + 1
  if !shortDescG g K_desc w_desc then false
  else if Nat.size (p.1.length + 1) ≤ linHorizon c_H P then
    let v := undelimit p.2
    let rawτ := undelimit (dropDelimited p.2)
    decide (v.length = linCertLen g (p.1.length + 1)) &&
      validTranscript (decodeDesc code) (delimit (p.1 ++ [false]) ++ v)
        (linBudget g (p.1.length + 1)) rawτ
  else if Nat.size p.1.length ≤ linHorizon c_H P then
    !(Cslib.BitString.enumList (linCertLen g P)).any fun v =>
      !Diagonal.verdict (universal (decodeDesc code, (delimit (delimit w_desc) ++ v).map eBit,
        linBudget g P))
  else false

/-- The explicit linear-time lazy diagonal language. -/
private def linLazyLanguage (g : ℕ → ℕ) (K_desc c_H : ℕ) : Set (List Bool) :=
  {x | ∃ w : List Bool, w.length = linWitLen g (x.length + 1) ∧
    linLazyVerifier g K_desc c_H (x, w) = true}

/-! #### Lower bound: `linLazyLanguage g K_desc c_H ∉ NTIME encBits id` -/

private lemma linBudget_ge_of_scaleF_big {g : ℕ → ℕ} {c₂ : ℕ} {y v : List Bool}
    (hbig : 2 * c₂ + 2 ≤ scaleF g y.length) (hv : v.length = linCertLen g y.length) :
    c₂ * ((encProd encBits encBits (y, v)).length + 1) ≤ linBudget g y.length := by
  have hlen : (encProd encBits encBits (y, v)).length + 1 =
      2 * y.length + 2 + y.length * scaleF g y.length := by
    simp only [length_encProd, encBits_apply, hv, linCertLen]; omega
  rw [hlen, linBudget]
  have h2 : 2 * y.length + 2 + y.length * scaleF g y.length ≤
      (y.length + 1) * (scaleF g y.length + 2) := by
    have : (y.length + 1) * (scaleF g y.length + 2) =
        y.length * scaleF g y.length + 2 * y.length + scaleF g y.length + 2 := by ring
    omega
  have h3 : c₂ * (scaleF g y.length + 2) ≤ (scaleF g y.length) ^ 2 := by
    calc c₂ * (scaleF g y.length + 2) ≤ c₂ * (2 * scaleF g y.length) :=
          Nat.mul_le_mul_left c₂ (by omega)
      _ = (2 * c₂) * scaleF g y.length := by ring
      _ ≤ scaleF g y.length * scaleF g y.length := Nat.mul_le_mul_right _ (by omega)
      _ = (scaleF g y.length) ^ 2 := (sq _).symm
  calc c₂ * (2 * y.length + 2 + y.length * scaleF g y.length)
      ≤ c₂ * ((y.length + 1) * (scaleF g y.length + 2)) := Nat.mul_le_mul_left c₂ h2
    _ = (y.length + 1) * (c₂ * (scaleF g y.length + 2)) := by ring
    _ ≤ (y.length + 1) * (scaleF g y.length) ^ 2 := Nat.mul_le_mul_left _ h3

private lemma linLazy_step_iff {g : ℕ → ℕ} {K_desc c_H k P m : ℕ}
    {State : Type} [Fintype State] (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State)
    {V : List Bool × List Bool → Bool}
    {w_desc : List Bool} {x : ℕ → List Bool}
    (hx_eq : ∀ r, x r = delimit w_desc ++ List.replicate (r - P) false)
    (hP : P = 2 * w_desc.length + 1) (hm : P ≤ m)
    (hf_big : 2 * (desc eS eBit tm).table.length.size + 1 ≤ scaleF g (m + 1))
    (hverif : ∀ w, linLazyVerifier g K_desc c_H (x m, w) =
      (decide ((undelimit w).length = linCertLen g (m + 1)) &&
        validTranscript (desc eS eBit tm) (delimit (x m ++ [false]) ++ undelimit w)
          (linBudget g (m + 1)) (undelimit (dropDelimited w))))
    (hsim_exact : ∀ v, v.length = linCertLen g (m + 1) →
      (!Diagonal.verdict (universal (desc eS eBit tm,
        (delimit (x (m + 1)) ++ v).map eBit, linBudget g (m + 1)))) = V (x (m + 1), v))
    (hsim_true : ∀ v, v.length = linCertLen g (m + 1) → V (x (m + 1), v) = true →
      simulate (desc eS eBit tm) ((delimit (x (m + 1)) ++ v).map eBit) (linBudget g (m + 1)) =
        ([eBit true], true))
    (hiff_next : x (m + 1) ∈ linLazyLanguage g K_desc c_H ↔
      ∃ v : List Bool, v.length = linCertLen g (m + 1) ∧ V (x (m + 1), v) = true) :
    x m ∈ linLazyLanguage g K_desc c_H ↔ x (m + 1) ∈ linLazyLanguage g K_desc c_H := by
  have hxlen (r : ℕ) (hr : P ≤ r) : (x r).length = r := by
    simp only [hx_eq, List.length_append, length_delimit, List.length_replicate]
    omega
  have hnext : x m ++ [false] = x (m + 1) := by
    simp only [hx_eq, List.append_assoc, ← List.replicate_succ',
      show m - P + 1 = m + 1 - P by omega]
  rw [hiff_next, linLazyLanguage, Set.mem_ofPred_eq, hxlen m hm]
  constructor
  · rintro ⟨w, -, hwv⟩
    rw [hverif w, hnext, Bool.and_eq_true, decide_eq_true_eq] at hwv
    obtain ⟨hv_len, htr⟩ := hwv
    refine ⟨undelimit w, hv_len, ?_⟩
    rw [← hsim_exact (undelimit w) hv_len]
    have huniv : universal (desc eS eBit tm,
        (delimit (x (m + 1)) ++ undelimit w).map eBit, linBudget g (m + 1)) =
        ([eBit true], true) := by
      simpa only [universal] using simulate_eq_accept_of_validTranscript htr
    rw [huniv]
    rfl
  · rintro ⟨v, hv_len, hVv⟩
    obtain ⟨τ, hτ_le, hτ_lt, hvalid⟩ :=
      exists_validTranscript_of_simulate eS tm (raw := delimit (x (m + 1)) ++ v)
        (T := linBudget g (m + 1)) (hsim_true v hv_len hVv)
    set rawτ := encList encNat τ
    have hrawτ_len :
        rawτ.length ≤ linBudget g (m + 1) * (2 * (desc eS eBit tm).table.length.size + 1) := by
      have h1 := length_encList_le encNat τ (b := (desc eS eBit tm).table.length.size)
        fun idx hidx => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size (hτ_lt idx hidx).le
      exact h1.trans (Nat.mul_le_mul_right _ hτ_le)
    have hpack_le : (delimit v ++ delimit rawτ).length ≤ linWitLen g (m + 1) := by
      have hrawτ_le2 : rawτ.length ≤ (m + 2) * (scaleF g (m + 1)) ^ 3 :=
        (hrawτ_len.trans (Nat.mul_le_mul_left _ hf_big)).trans_eq (by
          unfold linBudget
          ring)
      have hv_le2 : v.length ≤ (m + 2) * (scaleF g (m + 1)) ^ 3 := by
        rw [hv_len, linCertLen]
        calc (m + 1) * scaleF g (m + 1)
            ≤ (m + 2) * (scaleF g (m + 1) * (scaleF g (m + 1)) ^ 2) :=
              Nat.mul_le_mul (by omega)
                (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (one_le_scaleF g _)))
          _ = (m + 2) * (scaleF g (m + 1)) ^ 3 := by ring
      simp only [List.length_append, length_delimit]
      have h16 : 1 ≤ (m + 2) * (scaleF g (m + 1)) ^ 3 :=
        Nat.mul_pos (by omega) (Nat.pow_pos (one_le_scaleF g _))
      have hW_eq' : linWitLen g (m + 1) = 16 * ((m + 2) * (scaleF g (m + 1)) ^ 3) := by
        unfold linWitLen
        ring
      omega
    let w := delimit v ++ delimit rawτ ++
      List.replicate (linWitLen g (m + 1) - (delimit v ++ delimit rawτ).length) false
    have hw_len : w.length = linWitLen g (m + 1) := by
      dsimp only [w]
      rw [List.length_append, List.length_replicate]
      omega
    refine ⟨w, hw_len, ?_⟩
    rw [hverif w, hnext, Bool.and_eq_true, decide_eq_true_eq]
    have hunf_w : undelimit w = v := by
      simp only [w, List.append_assoc, undelimit_delimit_append]
    have hdrp_w : undelimit (dropDelimited w) = rawτ := by
      simp only [w, List.append_assoc, dropDelimited_delimit_append, undelimit_delimit_append]
    rw [hunf_w, hdrp_w]
    exact ⟨hv_len, hvalid⟩

private lemma linLazy_horizon_iff {g : ℕ → ℕ} {K_desc c_H P : ℕ} {d : Desc}
    {V : List Bool × List Bool → Bool} {w_desc xU : List Bool}
    (hverif : ∀ w, linLazyVerifier g K_desc c_H (xU, w) =
      !(Cslib.BitString.enumList (linCertLen g P)).any fun v =>
        !Diagonal.verdict
          (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P)))
    (hsim_exact : ∀ v, v.length = linCertLen g P →
      (!Diagonal.verdict
        (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P))) =
        V (delimit w_desc, v))
    (hiff_P : delimit w_desc ∈ linLazyLanguage g K_desc c_H ↔
      ∃ v : List Bool, v.length = linCertLen g P ∧ V (delimit w_desc, v) = true) :
    xU ∈ linLazyLanguage g K_desc c_H ↔ delimit w_desc ∉ linLazyLanguage g K_desc c_H := by
  rw [hiff_P, linLazyLanguage, Set.mem_ofPred_eq]
  simp only [hverif, Bool.not_eq_true', List.any_eq_false, Cslib.BitString.mem_enumList,
    not_exists, not_and, Bool.not_eq_true]
  have hV_match (v : List Bool) (hv : v.length = linCertLen g P) :
      (¬ Diagonal.verdict
        (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P)) = false) ↔
        V (delimit w_desc, v) = false := by
    have h1 := hsim_exact v hv
    cases hV : V (delimit w_desc, v) <;> cases hD : Diagonal.verdict
      (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P)) <;> simp_all
  constructor
  · rintro ⟨_, _, hall⟩ v hv
    exact (hV_match v hv).mp (hall v hv)
  · intro hall
    exact ⟨List.replicate _ false, List.length_replicate .., fun v hv =>
      (hV_match v hv).mpr (hall v hv)⟩

private lemma linLazyVerifier_on_chain {g : ℕ → ℕ} {K_desc c_H M m : ℕ} {d : Desc}
    (hshort : shortDescG g K_desc (delimit (eDesc d) ++ List.replicate M true) = true)
    (hm : 2 * (delimit (eDesc d) ++ List.replicate M true).length + 1 ≤ m) (w : List Bool) :
    let w_desc := delimit (eDesc d) ++ List.replicate M true
    let P := 2 * w_desc.length + 1
    let E := linHorizon c_H P
    let xm := delimit w_desc ++ List.replicate (m - P) false
    linLazyVerifier g K_desc c_H (xm, w) =
      if Nat.size (m + 1) ≤ E then
        decide ((undelimit w).length = linCertLen g (m + 1)) &&
          validTranscript d (delimit (xm ++ [false]) ++ undelimit w)
            (linBudget g (m + 1)) (undelimit (dropDelimited w))
      else if Nat.size m ≤ E then
        !(Cslib.BitString.enumList (linCertLen g P)).any fun v =>
          !Diagonal.verdict
            (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P))
      else false := by
  intro w_desc P E xm
  change shortDescG g K_desc w_desc = true at hshort
  change P ≤ m at hm
  have hlen : xm.length = m := by
    simp only [xm, List.length_append, length_delimit, List.length_replicate]
    omega
  have hu : undelimit xm = w_desc := undelimit_delimit_append _ _
  have hc : undelimit w_desc = eDesc d := undelimit_delimit_append _ _
  simp only [linLazyVerifier, hu, hc, hshort, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hlen, decodeDesc_eDesc]
  rfl

private lemma iff_of_step_chain {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ m, a ≤ m → m < b → (P m ↔ P (m + 1))) : P a ↔ P b := by
  have h (j : ℕ) (hj : j ≤ b - a) : P (b - j) ↔ P b := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega), show b - j = b - (j + 1) + 1 by omega,
        ← hstep (b - (j + 1)) (by omega) (by omega)]
  simpa only [Nat.sub_sub_self hab] using h (b - a) le_rfl

private lemma linLazyLanguage_notMem_NTIME_id {g : ℕ → ℕ}
    (htend : Tendsto g atTop atTop) (K_desc c_H : ℕ) :
    linLazyLanguage g K_desc c_H ∉ NTIME encBits id := by
  intro hD
  obtain ⟨V, c, hV, hmem⟩ := exists_verifier_of_mem_NTIME hD
  obtain ⟨c₂, ⟨k, State, hfin, tm, htm⟩, -⟩ := hV
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  set d := desc eS eBit tm with hd_def
  set code := eDesc d with hcode
  obtain ⟨M₁, hM₁⟩ := (tendsto_atTop_atTop.mp (tendsto_scaleF_atTop htend))
    (2 * c + 2 * c₂ + 2 * d.table.length.size + (code.length + 1) ^ K_desc + 16)
  set M := max M₁ 4
  have hf_big (m : ℕ) (hm : M ≤ m) :
      2 * c + 2 * c₂ + 2 * d.table.length.size + (code.length + 1) ^ K_desc + 16 ≤ scaleF g m :=
    hM₁ m ((le_max_left _ _).trans hm)
  have hL_ge (m : ℕ) (hm : M ≤ m) : c * m + c ≤ linCertLen g m := by
    have h1 := hf_big m hm
    calc c * m + c ≤ c * m + c * m := Nat.add_le_add_left (Nat.le_mul_of_pos_right c (by omega)) _
      _ = m * (2 * c) := by ring
      _ ≤ m * scaleF g m := Nat.mul_le_mul_left m (by omega)
  have hsim_exact (y v : List Bool) (hy : M ≤ y.length) (hv : v.length = linCertLen g y.length) :
      simulate d ((delimit y ++ v).map eBit) (linBudget g y.length) =
        ([eBit (V (y, v))], true) := by
    have h1 := hf_big y.length hy
    obtain ⟨hhalt, hout⟩ := (htm (y, v)).runFrom_of_le (linBudget_ge_of_scaleF_big (by omega) hv)
    simp only [encProd_apply, encBits_apply, encBool_apply] at hhalt hout
    rw [hd_def, simulate_desc, hout]
    simp only [List.map_cons, List.map_nil, Cfg.Halted] at hhalt ⊢
    rw [hhalt]
    rfl
  have hverd_exact (y v : List Bool) (hy : M ≤ y.length) (hv : v.length = linCertLen g y.length) :
      (!Diagonal.verdict (universal (d, (delimit y ++ v).map eBit, linBudget g y.length))) =
        V (y, v) := by
    rw [show universal (d, (delimit y ++ v).map eBit, linBudget g y.length) =
        ([eBit (V (y, v))], true) from hsim_exact y v hy hv]
    cases V (y, v) <;> simp [Diagonal.verdict, eBit]
  have hiff_V (y : List Bool) (hy : M ≤ y.length) :
      y ∈ linLazyLanguage g K_desc c_H ↔
        ∃ v : List Bool, v.length = linCertLen g y.length ∧ V (y, v) = true :=
    hmem y (linCertLen g y.length) (by simpa only [encBits_apply, id_eq] using hL_ge y.length hy)
  set w_desc := delimit code ++ List.replicate M true
  set P := 2 * w_desc.length + 1
  set E := linHorizon c_H P
  set x : ℕ → List Bool := fun m => delimit w_desc ++ List.replicate (m - P) false
  have hwlen : w_desc.length = 2 * code.length + 1 + M := by simp [w_desc]
  have hxlen (m : ℕ) (hm : P ≤ m) : (x m).length = m := by
    simp only [x, List.length_append, length_delimit, List.length_replicate]
    omega
  have hshort : shortDescG g K_desc w_desc = true := by
    rw [shortDescG, decide_eq_true_eq, undelimit_delimit_append]
    have := hf_big w_desc.length (by omega)
    omega
  have hPE : P + 1 < 2 ^ E :=
    lt_of_le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right P c_H))) Nat.lt_two_pow_self
  set U := 2 ^ E - 1
  have hverifier (m : ℕ) (hm : P ≤ m) (w : List Bool) :=
    linLazyVerifier_on_chain (g := g) (K_desc := K_desc) (c_H := c_H) (d := d) hshort hm w
  have hstep (m : ℕ) (hm : P ≤ m) (hmU : m < U) :
      x m ∈ linLazyLanguage g K_desc c_H ↔ x (m + 1) ∈ linLazyLanguage g K_desc c_H := by
    have hsize : Nat.size (m + 1) ≤ E := Nat.size_le.mpr (by omega)
    have hm1_len : (x (m + 1)).length = m + 1 := hxlen (m + 1) (by omega)
    refine linLazy_step_iff eS tm (fun _ => rfl) rfl hm
      (by have := hf_big (m + 1) (by omega); dsimp only [d] at this; omega)
      (fun w => by
        dsimp only [E, P, w_desc, code] at hsize
        simpa only [hsize, ↓reduceIte, d, x, w_desc, code, P] using hverifier m hm w)
      (fun v hv => by
        simpa only [hm1_len] using hverd_exact (x (m + 1)) v (by omega) (hm1_len.symm ▸ hv))
      (fun v hv hVv => by
        simpa only [hm1_len, hVv] using hsim_exact (x (m + 1)) v (by omega) (hm1_len.symm ▸ hv))
      (by simpa only [hm1_len] using hiff_V (x (m + 1)) (by omega))
  have hend : x U ∈ linLazyLanguage g K_desc c_H ↔ x P ∉ linLazyLanguage g K_desc c_H := by
    have hsize₁ : ¬ Nat.size (U + 1) ≤ E := by
      rw [Nat.size_le, show U + 1 = 2 ^ E by omega]
      exact lt_irrefl _
    have hsize₂ : Nat.size U ≤ E := Nat.size_le.mpr (by omega)
    have hbase : x P = delimit w_desc := by simp [x]
    have hPlen : (delimit w_desc).length = P := by rw [← hbase, hxlen P le_rfl]
    rw [hbase]
    refine linLazy_horizon_iff
      (fun w => by
        dsimp only [E, P, w_desc, code] at hsize₁ hsize₂
        simpa only [hsize₁, hsize₂, ↓reduceIte, x, w_desc, code, P] using hverifier U (by omega) w)
      (fun v hv => by
        simpa only [hPlen] using hverd_exact (delimit w_desc) v (by omega) (hPlen.symm ▸ hv))
      (by simpa only [hPlen] using hiff_V (delimit w_desc) (by omega))
  exact iff_not_self ((iff_of_step_chain (by omega : P ≤ U) hstep).trans hend)

/-! #### Upper bound: `linLazyLanguage g K_desc c_H ∈ NTIME encBits (fun n => n * g n)` -/

/-- Log-log horizon test in linear time `O(|x|)` without materializing `2 ^ (P + c_H)`. -/
private lemma horizonTest_inO (c_H shift : ℕ) :
    ComputableInO (fun x : List Bool =>
        decide (Nat.size (x.length + shift) ≤ linHorizon c_H (2 * (undelimit x).length + 1)))
      encBits encBool (fun x => x.length) (fun x => x.length) := by
  have hlen := ComputableInO.lengthNat
  have hulen : ComputableInO (fun x : List Bool => (undelimit x).length) encBits encNat
      (fun x => x.length) (fun x => x.length) :=
    (ComputableInO.lengthNat.comp_linear
      (ComputableInO.of_linear (.of_undelimit fun _ => rfl))).mono 4
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  have htest_pt : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (Nat.size (Nat.size (p.1 + shift) - 1) ≤ 2 * p.2 + 1 + c_H))
      (encProd encNat encNat) encBool := by
    have h1 := ComputableInPolyTime.fst encNat encNat
    have h2 := ComputableInPolyTime.snd encNat encNat
    have hs1 : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.size (p.1 + shift))
        (encProd encNat encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.binary_size.comp
          (ComputableInPolyTime.binary_add' h1 (ComputableInPolyTime.const shift)))
    have hs2 : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.size (Nat.size (p.1 + shift) - 1))
        (encProd encNat encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.binary_size.comp
          (ComputableInPolyTime.binary_sub' hs1 (ComputableInPolyTime.const 1)))
    have hr : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * p.2 + 1 + c_H)
        (encProd encNat encNat) encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) h2)
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const c_H)
    exact ComputableInPolyTime.binary_le' hs2 hr
  have hres := (htest_pt.natPair_inO.comp (hlen.prod hulen)).of_enc_eq (encC := encBool)
    (g := fun x : List Bool =>
      decide (Nat.size (x.length + shift) ≤ linHorizon c_H (2 * (undelimit x).length + 1)))
      fun x => by
    simp only [Function.comp_apply, encBool_apply, List.cons.injEq, and_true, linHorizon]
    refine decide_eq_decide.mpr ?_
    conv_rhs => rw [Nat.size_le]
    have := Nat.two_pow_pos (2 * (undelimit x).length + 1 + c_H)
    omega
  refine hres.mono 8 (fun x => ?_) (fun x => ?_) <;>
    · have := length_undelimit_le x
      omega

/-- Exponential-time brute-force certificate enumeration at the horizon `x.length = 2 ^ H P - 1`. -/
private lemma linHorizonAny_inO {g : ℕ → ℕ}
    (hf_pt : ComputableInPolyTime (scaleF g) encNat encUnary) :
    ∃ K_bf : ℕ, ComputableInO (fun w : List Bool =>
        (Cslib.BitString.enumList (linCertLen g (2 * w.length + 1))).any fun v =>
          !Diagonal.verdict (universal (decodeDesc (undelimit w),
            (delimit (delimit w) ++ v).map eBit, linBudget g (2 * w.length + 1))))
      encBits encBool
      (fun w => 2 ^ (K_bf * (w.length + linCertLen g (2 * w.length + 1))))
      (fun w => 2 ^ (K_bf * (w.length + linCertLen g (2 * w.length + 1)))) := by
  have hbf_test : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        !Diagonal.verdict (universal (decodeDesc (undelimit q.1),
          (delimit (delimit q.1) ++ q.2).map eBit, linBudget g (2 * q.1.length + 1))))
      (encProd encBits encBits) encBool := by
    let eQ := encProd encBits encBits
    have hw := ComputableInPolyTime.fst encBits encBits
    have hv := ComputableInPolyTime.snd encBits encBits
    have hdesc : ComputableInPolyTime (fun q : List Bool × List Bool => decodeDesc (undelimit q.1))
        eQ eDesc :=
      computableInPolyTime_decodeDesc.comp (ComputableInPolyTime.undelimit.comp hw)
    have hword :
        ComputableInPolyTime (fun q : List Bool × List Bool => delimit (delimit q.1) ++ q.2)
          eQ encBits :=
      ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.delimit.comp (ComputableInPolyTime.delimit.comp hw)) hv
    have hsym : ComputableInPolyTime
        (fun q : List Bool × List Bool => (delimit (delimit q.1) ++ q.2).map eBit)
        eQ (encList encUnary) :=
      computableInPolyTime_map_eBit.comp hword
    have hP_un : ComputableInPolyTime (fun q : List Bool × List Bool => 2 * q.1.length + 1)
        eQ encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.length_bits.comp hw))
        (ComputableInPolyTime.const 1)
    have hfP : ComputableInPolyTime (fun q : List Bool × List Bool => scaleF g (2 * q.1.length + 1))
        eQ encUnary :=
      hf_pt.comp (ComputableInPolyTime.unary_to_binary.comp hP_un)
    have hbud_un : ComputableInPolyTime
        (fun q : List Bool × List Bool => linBudget g (2 * q.1.length + 1)) eQ encUnary :=
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' hP_un (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_mul' hfP hfP)).of_enc_eq fun q => by
        congr 1; unfold linBudget; ring
    have hU := computableInPolyTime_universal.comp (hdesc.prod (hsym.prod hbud_un))
    have hverd : ComputableInPolyTime (fun r : List ℕ × Bool => !Diagonal.verdict r)
        eOut encBool :=
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.snd (encList encUnary) encBool)
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst (encList encUnary) encBool)
          (ComputableInPolyTime.const [eBit true]))).of_enc_eq fun r => by
        simp only [Diagonal.verdict, Bool.not_not]
    exact hverd.comp hU
  have hℓ_bf : ComputableInPolyTime
      (fun w : List Bool => linCertLen g (2 * w.length + 1)) encBits encUnary := by
    have hP_un : ComputableInPolyTime (fun w : List Bool => 2 * w.length + 1) encBits encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          ComputableInPolyTime.length_bits)
        (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.unary_mul' hP_un
      (hf_pt.comp (ComputableInPolyTime.unary_to_binary.comp hP_un))
  obtain ⟨Tbf, Sbf, hTbf, hSbf, hbfO⟩ := hbf_test.exists_computableInO
  exact exists_computableInO_any_enumList hbfO hTbf hSbf hℓ_bf

private lemma undelimit_comp_inO {α : Type} {eA : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInO f eA encBits (fun a => (eA a).length) (fun a => (eA a).length)) :
    ComputableInO (fun a => undelimit (f a)) eA encBits
      (fun a => (eA a).length) (fun a => (eA a).length) :=
  ((ComputableInO.of_linear (.of_undelimit fun _ => rfl)).comp_linear hf).mono 2
    (fun _ => by omega) (fun _ => by omega)

private lemma fst_length_poly_inO {f : ℕ → ℕ} (hf : ComputableInPolyTime f encNat encNat) :
    ComputableInO (fun p : List Bool × List Bool => f p.1.length)
      (encProd encBits encBits) encNat
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
  (hf.nat_inO.comp (ComputableInO.lengthNat.comp_linear (ComputableInO.fst encBits encBits))).mono 4
    (fun p => by simp only [Function.comp_apply, length_encProd, encBits_apply]; omega)
    (fun p => by simp only [Function.comp_apply, length_encProd, encBits_apply]; omega)

private lemma linLazyBelow_inO {g : ℕ → ℕ}
    (hf_bin : ComputableInPolyTime (scaleF g) encNat encNat)
    {d_tr dd : ℕ}
    (hVT : ComputableInO (fun p : (Desc × List Bool) × (ℕ × List Bool) =>
        validTranscript p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd eDesc encBits) (encProd encNat encBits)) encBool
      (fun p => (encProd (encProd eDesc encBits) (encProd encNat encBits) p).length +
        ((eDesc p.1.1).length + 1) * (p.2.2.length + 1) +
        (p.2.1 + 1) * ((eDesc p.1.1).length + 1) ^ d_tr)
      (fun p => (encProd (encProd eDesc encBits) (encProd encNat encBits) p).length +
        ((eDesc p.1.1).length + 1) * (p.2.2.length + 1) +
        (p.2.1 + 1) * ((eDesc p.1.1).length + 1) ^ d_tr))
    (hdec_inO : ComputableInO decodeDesc encBits eDesc
      (fun w => (w.length + 1) ^ dd) (fun w => (w.length + 1) ^ dd)) :
    ComputableInO (fun p : List Bool × List Bool =>
        decide ((undelimit p.2).length = linCertLen g (p.1.length + 1)) &&
          validTranscript (decodeDesc (undelimit (undelimit p.1)))
            (delimit (p.1 ++ [false]) ++ undelimit p.2)
            (linBudget g (p.1.length + 1)) (undelimit (dropDelimited p.2)))
      (encProd encBits encBits) encBool
      (fun p =>
        let eP := encProd encBits encBits
        let code := undelimit (undelimit p.1)
        let rawInp := delimit (p.1 ++ [false]) ++ undelimit p.2
        let rawτ := undelimit (dropDelimited p.2)
        (eP p).length + (eP p).length +
          (((eP p).length + ((code.length + 1) ^ dd + (eP p).length) +
              ((eP p).length + (eP p).length)) +
            ((encProd (encProd eDesc encBits) (encProd encNat encBits)
                ((decodeDesc code, rawInp), linBudget g (p.1.length + 1), rawτ)).length +
              ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1) +
              (linBudget g (p.1.length + 1) + 1) * ((eDesc (decodeDesc code)).length + 1) ^ d_tr)))
      (fun p =>
        let eP := encProd encBits encBits
        let code := undelimit (undelimit p.1)
        let rawInp := delimit (p.1 ++ [false]) ++ undelimit p.2
        let rawτ := undelimit (dropDelimited p.2)
        (eP p).length + (eP p).length +
          (((eP p).length + ((code.length + 1) ^ dd + (eP p).length) +
              ((eP p).length + (eP p).length)) +
            ((encProd (encProd eDesc encBits) (encProd encNat encBits)
                ((decodeDesc code, rawInp), linBudget g (p.1.length + 1), rawτ)).length +
              ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1) +
              (linBudget g (p.1.length + 1) + 1) *
                ((eDesc (decodeDesc code)).length + 1) ^ d_tr))) := by
  have hx := ComputableInO.fst encBits encBits
  have hw := ComputableInO.snd encBits encBits
  have hdrp : ComputableInO dropDelimited encBits encBits List.length List.length :=
    ComputableInO.of_linear (.of_dropDelimited fun _ => rfl)
  have hw_desc := undelimit_comp_inO hx
  have hcode_inO := undelimit_comp_inO hw_desc
  have hv_inO := undelimit_comp_inO hw
  have hrawτ_inO := undelimit_comp_inO ((hdrp.comp_linear hw).mono
    (T' := fun p => (encProd encBits encBits p).length)
    (S' := fun p => (encProd encBits encBits p).length) 2 (fun _ => by omega) (fun _ => by omega))
  have hL_nat_pt : ComputableInPolyTime (fun n : ℕ => linCertLen g (n + 1)) encNat encNat := by
    have hf1 : ComputableInPolyTime (fun n : ℕ => scaleF g (n + 1)) encNat encNat :=
      hf_bin.comp (by polytime)
    unfold linCertLen
    polytime
  have hβ_nat_pt : ComputableInPolyTime (fun n : ℕ => linBudget g (n + 1)) encNat encNat := by
    have hf1 : ComputableInPolyTime (fun n : ℕ => scaleF g (n + 1)) encNat encNat :=
      hf_bin.comp (by polytime)
    have hsq : ComputableInPolyTime
        (fun n : ℕ => (n + 1 + 1) * (scaleF g (n + 1) * scaleF g (n + 1)))
        encNat encNat := by polytime
    exact hsq.of_enc_eq fun n => congrArg encNat (by dsimp only [linBudget]; ring)
  have hLl := fst_length_poly_inO hL_nat_pt
  have heqNat : ComputableInO (fun q : ℕ × ℕ => decide (q.1 = q.2))
      (encProd encNat encNat) encBool
      (fun q => (encProd encNat encNat q).length) (fun q => (encProd encNat encNat q).length) := by
    have h2 := (ComputableInO.of_linear ComputableInDegree.natLe).comp_linear
      (((ComputableInO.snd encNat encNat).prod (ComputableInO.fst encNat encNat)).mono
        (T' := fun q => (encProd encNat encNat q).length)
        (S' := fun q => (encProd encNat encNat q).length) 2 (fun _ => by omega) (fun _ => by omega))
    exact (((ComputableInO.of_linear ComputableInDegree.natLe).and' h2).of_enc_eq fun q => by
      simp only [encBool_apply, List.cons.injEq, and_true]
      by_cases h : q.1 = q.2
      · simp [h]
      · rcases lt_or_gt_of_ne h with hlt | hlt <;> simp [h, not_le.mpr hlt]).mono 4
          (fun _ => by omega) (fun _ => by omega)
  have hv_len_eq :=
    (heqNat.comp_linear ((ComputableInO.lengthNat.comp_linear hv_inO).prod hLl)).mono
    (T' := fun p => (encProd encBits encBits p).length)
    (S' := fun p => (encProd encBits encBits p).length) 4 (fun _ => by omega) (fun _ => by omega)
  have hx0 := (hx.bitsAppend' (ComputableInO.const [false])).mono
    (T' := fun p => (encProd encBits encBits p).length)
    (S' := fun p => (encProd encBits encBits p).length) 4
    (fun _ => by enc_len) (fun _ => by enc_len)
  have hrawInp_inO := ((ComputableInO.delimit' hx0).mono
    (T' := fun p => (encProd encBits encBits p).length)
    (S' := fun p => (encProd encBits encBits p).length) 4
    (fun _ => by enc_len) (fun _ => by enc_len)).bitsAppend' hv_inO
    |>.mono (T' := fun p => (encProd encBits encBits p).length)
      (S' := fun p => (encProd encBits encBits p).length) 4
      (fun _ => by enc_len) (fun _ => by enc_len)
  have hβ_inO := fst_length_poly_inO hβ_nat_pt
  have hdec := hdec_inO.comp hcode_inO
  have hbelow := hv_len_eq.and' (hVT.comp ((hdec.prod hrawInp_inO).prod (hβ_inO.prod hrawτ_inO)))
  refine hbelow.mono 1 (fun _ => ?_) (fun _ => ?_)
  all_goals
    dsimp only [Function.comp_apply]
    omega

private lemma linLazyVerifier_inO {g : ℕ → ℕ} (K_desc c_H : ℕ)
    (hf_bin : ComputableInPolyTime (scaleF g) encNat encNat)
    {d_tr dd K_bf : ℕ}
    (hVT : ComputableInO (fun p : (Desc × List Bool) × (ℕ × List Bool) =>
        validTranscript p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd eDesc encBits) (encProd encNat encBits)) encBool
      (fun p => (encProd (encProd eDesc encBits) (encProd encNat encBits) p).length +
        ((eDesc p.1.1).length + 1) * (p.2.2.length + 1) +
        (p.2.1 + 1) * ((eDesc p.1.1).length + 1) ^ d_tr)
      (fun p => (encProd (encProd eDesc encBits) (encProd encNat encBits) p).length +
        ((eDesc p.1.1).length + 1) * (p.2.2.length + 1) +
        (p.2.1 + 1) * ((eDesc p.1.1).length + 1) ^ d_tr))
    (hdec_inO : ComputableInO decodeDesc encBits eDesc
      (fun w => (w.length + 1) ^ dd) (fun w => (w.length + 1) ^ dd))
    (hAny : ComputableInO (fun w : List Bool =>
        (Cslib.BitString.enumList (linCertLen g (2 * w.length + 1))).any fun v =>
          !Diagonal.verdict (universal (decodeDesc (undelimit w),
            (delimit (delimit w) ++ v).map eBit, linBudget g (2 * w.length + 1))))
      encBits encBool
      (fun w => 2 ^ (K_bf * (w.length + linCertLen g (2 * w.length + 1))))
      (fun w => 2 ^ (K_bf * (w.length + linCertLen g (2 * w.length + 1))))) :
    ComputableInO (linLazyVerifier g K_desc c_H) (encProd encBits encBits) encBool
      (fun p =>
        let eP := encProd encBits encBits
        let w_desc := undelimit p.1
        let code := undelimit w_desc
        let P := 2 * w_desc.length + 1
        let rawInp := delimit (p.1 ++ [false]) ++ undelimit p.2
        let rawτ := undelimit (dropDelimited p.2)
        (eP p).length +
          if !shortDescG g K_desc w_desc then (eP p).length
          else (eP p).length +
            if decide (Nat.size (p.1.length + 1) ≤ linHorizon c_H P) then
              (eP p).length + (eP p).length +
                (((eP p).length + ((code.length + 1) ^ dd + (eP p).length) +
                    ((eP p).length + (eP p).length)) +
                  ((encProd (encProd eDesc encBits) (encProd encNat encBits)
                      ((decodeDesc code, rawInp), linBudget g (p.1.length + 1), rawτ)).length +
                    ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1) +
                    (linBudget g (p.1.length + 1) + 1) *
                      ((eDesc (decodeDesc code)).length + 1) ^ d_tr))
            else (eP p).length +
              if decide (Nat.size p.1.length ≤ linHorizon c_H P) then
                2 ^ (K_bf * (w_desc.length + linCertLen g P)) + (eP p).length
              else (eP p).length)
      (fun p =>
        let eP := encProd encBits encBits
        let w_desc := undelimit p.1
        let code := undelimit w_desc
        let P := 2 * w_desc.length + 1
        let rawInp := delimit (p.1 ++ [false]) ++ undelimit p.2
        let rawτ := undelimit (dropDelimited p.2)
        (eP p).length +
          if !shortDescG g K_desc w_desc then (eP p).length
          else (eP p).length +
            if decide (Nat.size (p.1.length + 1) ≤ linHorizon c_H P) then
              (eP p).length + (eP p).length +
                (((eP p).length + ((code.length + 1) ^ dd + (eP p).length) +
                    ((eP p).length + (eP p).length)) +
                  ((encProd (encProd eDesc encBits) (encProd encNat encBits)
                      ((decodeDesc code, rawInp), linBudget g (p.1.length + 1), rawτ)).length +
                    ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1) +
                    (linBudget g (p.1.length + 1) + 1) *
                      ((eDesc (decodeDesc code)).length + 1) ^ d_tr))
            else (eP p).length +
              if decide (Nat.size p.1.length ≤ linHorizon c_H P) then
                2 ^ (K_bf * (w_desc.length + linCertLen g P)) + (eP p).length
              else (eP p).length) := by
  let eP := encProd encBits encBits
  have hx := ComputableInO.fst encBits encBits
  have hw_desc := undelimit_comp_inO hx
  have hcode_inO := undelimit_comp_inO hw_desc
  have hshort_pt : ComputableInPolyTime
      (fun q : ℕ × ℕ => !decide ((q.1 + 1) ^ K_desc ≤ scaleF g q.2))
      (encProd encNat encNat) encBool := by
    have hf2 : ComputableInPolyTime (fun q : ℕ × ℕ => scaleF g q.2)
        (encProd encNat encNat) encNat := hf_bin.comp (by polytime)
    polytime
  have hshort_inO' : ComputableInO (fun p : List Bool × List Bool =>
      !shortDescG g K_desc (undelimit p.1)) eP encBool
      (fun p => (eP p).length) (fun p => (eP p).length) := by
    have hcl := ComputableInO.lengthNat.comp_linear hcode_inO
    have hwl := ComputableInO.lengthNat.comp_linear hw_desc
    refine ((hshort_pt.natPair_inO.comp (hcl.prod hwl)).of_enc_eq fun _ => rfl).mono 8
      (fun p => ?_) (fun p => ?_) <;>
    · have := length_undelimit_le p.1
      have := length_undelimit_le (undelimit p.1)
      have : p.1.length ≤ (encProd encBits encBits p).length := by
        simp only [length_encProd, encBits_apply]; omega
      simp only [Function.comp_apply, eP]
      omega
  have hhor1 := ((horizonTest_inO c_H 1).comp_linear hx).mono (T' := fun p => (eP p).length)
    (S' := fun p => (eP p).length) 4 (fun _ => by dsimp only [eP]; omega)
    (fun _ => by dsimp only [eP]; omega)
  have hhor0 := (((horizonTest_inO c_H 0).of_enc_eq (encC := encBool)
    (g := fun x : List Bool =>
      decide (Nat.size x.length ≤ linHorizon c_H (2 * (undelimit x).length + 1)))
    fun x => by simp only [add_zero]).comp_linear hx).mono (T' := fun p => (eP p).length)
    (S' := fun p => (eP p).length) 4 (fun _ => by dsimp only [eP]; omega)
    (fun _ => by dsimp only [eP]; omega)
  have hbelow := linLazyBelow_inO hf_bin hVT hdec_inO
  have hverif := (hshort_inO'.ite (ComputableInO.const false)
    (hhor1.ite hbelow (hhor0.ite (hAny.comp hw_desc).not' (ComputableInO.const false)))).of_enc_eq
    (encC := encBool) (g := linLazyVerifier g K_desc c_H) fun p => by
      simp only [linLazyVerifier, Function.comp_apply]
      by_cases hs : shortDescG g K_desc (undelimit p.1) = true
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : Nat.size (p.1.length + 1) ≤ linHorizon c_H (2 * (undelimit p.1).length + 1)
        · simp [h1]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : Nat.size p.1.length ≤ linHorizon c_H (2 * (undelimit p.1).length + 1)
            <;> simp [h2]
      · simp [Bool.eq_false_iff.mpr hs]
  exact hverif.mono 1
    (fun _ => by simp only [Function.comp_apply, eP]; split_ifs <;> omega)
    (fun _ => by simp only [Function.comp_apply, eP]; split_ifs <;> omega)

private lemma linLazy_total_bound {g : ℕ → ℕ} (hmono : Monotone g) {N₀_g C_core : ℕ}
    (hN₀_g : ∀ n, N₀_g ≤ n → 1 ≤ g n) (n : ℕ) :
    C_core * ((n + 2) * (scaleF g (n + 1)) ^ 4) ≤
      (C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2) + 1024) * (n * g n) +
        (C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2) + 1024) := by
  have hng1 : (n + 2) * (scaleF g (n + 1)) ^ 4 ≤ 16 * ((n + 2) * (g n + 1)) :=
    (Nat.mul_le_mul_left (n + 2) (scaleF_pow_four_le g n)).trans_eq (by ring)
  have hng2 : (n + 2) * (g n + 1) ≤ (2 * N₀_g + 8) * (g N₀_g + 2) * (n * g n + 1) := by
    by_cases hn : N₀_g ≤ n
    · have hgn : 1 ≤ g n := hN₀_g n hn
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have hgn0 : g 0 ≤ g N₀_g := hmono (Nat.zero_le N₀_g)
        have h1 : 2 * (g 0 + 1) ≤ (2 * N₀_g + 8) * (g N₀_g + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [hn0]; nlinarith
      · have h3 : (n + 2) * (g n + 1) ≤ 6 * (n * g n) := by
          calc (n + 2) * (g n + 1) ≤ (3 * n) * (2 * g n) := Nat.mul_le_mul (by omega) (by omega)
            _ = 6 * (n * g n) := by ring
        have h4 : 6 ≤ (2 * N₀_g + 8) * (g N₀_g + 2) := by
          have := Nat.mul_le_mul (show 6 ≤ 2 * N₀_g + 8 by omega) (show 1 ≤ g N₀_g + 2 by omega)
          omega
        exact h3.trans ((Nat.mul_le_mul_right (n * g n) h4).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    · have hgn : g n ≤ g N₀_g := hmono (by omega)
      have h1 : (n + 2) * (g n + 1) ≤ (2 * N₀_g + 8) * (g N₀_g + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hng3 : C_core * ((n + 2) * (scaleF g (n + 1)) ^ 4) ≤
      (C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2)) * (n * g n + 1) := by
    calc C_core * ((n + 2) * (scaleF g (n + 1)) ^ 4)
        ≤ C_core * (16 * ((2 * N₀_g + 8) * (g N₀_g + 2) * (n * g n + 1))) :=
          Nat.mul_le_mul_left C_core (hng1.trans (Nat.mul_le_mul_left 16 hng2))
      _ ≤ C_core * (32 * ((2 * N₀_g + 8) * (g N₀_g + 2) * (n * g n + 1))) :=
          Nat.mul_le_mul_left C_core (Nat.mul_le_mul_right _ (by decide))
      _ = (C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2)) * (n * g n + 1) := by ring
  have hmul := hng3.trans (Nat.mul_le_mul_right (n * g n + 1) (Nat.le_add_right _ 1024))
  rwa [Nat.mul_add, Nat.mul_one] at hmul

private lemma linLazy_belowHorizon_bounds {g : ℕ → ℕ} {dd ed d_tr ce K_desc : ℕ}
    {x w code : List Bool}
    (hd_tr1 : 1 ≤ d_tr) (hK : max dd (ed * d_tr) + 2 ≤ K_desc)
    (hce : (eDesc (decodeDesc code)).length ≤ ce * (code.length + 1) ^ ed)
    (hcode_pow : (code.length + 1) ^ K_desc ≤ scaleF g (x.length + 1))
    (hw_len : w.length = linWitLen g (x.length + 1)) :
    let n := x.length
    let F := scaleF g (n + 1)
    let rawInp := delimit (x ++ [false]) ++ undelimit w
    let rawτ := undelimit (dropDelimited w)
    (code.length + 1) ^ dd ≤ F ∧
    ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1) ≤
      17 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) ∧
    (linBudget g (n + 1) + 1) * ((eDesc (decodeDesc code)).length + 1) ^ d_tr ≤
      2 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) ∧
    (encProd (encProd eDesc encBits) (encProd encNat encBits)
      ((decodeDesc code, rawInp), linBudget g (n + 1), rawτ)).length ≤
      4 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) + 128 * ((n + 2) * F ^ 4) := by
  intro n F rawInp rawτ
  have hF1 : 1 ≤ F := one_le_scaleF g (n + 1)
  have hF_le (k : ℕ) (hk : k ≤ 4) : F ^ k ≤ F ^ 4 := Nat.pow_le_pow_right hF1 hk
  have hF3_le_F4 : (n + 2) * F ^ 3 ≤ (n + 2) * F ^ 4 :=
    Nat.mul_le_mul_left _ (hF_le 3 (by decide))
  have hF2_le_F4 : (n + 2) * F ^ 2 ≤ (n + 2) * F ^ 4 :=
    Nat.mul_le_mul_left _ (hF_le 2 (by decide))
  have h1_le_F4 : 1 ≤ (n + 2) * F ^ 4 := Nat.mul_pos (by omega) (Nat.pow_pos hF1)
  have hn_le_F4 : n ≤ (n + 2) * F ^ 4 :=
    (by omega : n ≤ n + 2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hF1))
  have hF_le4 : F ≤ (n + 2) * F ^ 4 :=
    (show F ≤ F ^ 4 by simpa only [pow_one] using hF_le 1 (by decide)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hdd : (code.length + 1) ^ dd ≤ F :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans hcode_pow
  have hD1_le : (eDesc (decodeDesc code)).length + 1 ≤ (ce + 1) * (code.length + 1) ^ ed := by
    have : 1 ≤ (code.length + 1) ^ ed := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hD_pow : ((eDesc (decodeDesc code)).length + 1) ^ d_tr ≤ (ce + 1) ^ d_tr * F := by
    calc ((eDesc (decodeDesc code)).length + 1) ^ d_tr
        ≤ ((ce + 1) * (code.length + 1) ^ ed) ^ d_tr := Nat.pow_le_pow_left hD1_le d_tr
      _ = (ce + 1) ^ d_tr * ((code.length + 1) ^ (ed * d_tr)) := by rw [mul_pow, ← pow_mul]
      _ ≤ (ce + 1) ^ d_tr * ((code.length + 1) ^ K_desc) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      _ ≤ (ce + 1) ^ d_tr * F := Nat.mul_le_mul_left _ hcode_pow
  have hD_lin : (eDesc (decodeDesc code)).length + 1 ≤ (ce + 1) ^ d_tr * F :=
    (Nat.le_self_pow (by omega : d_tr ≠ 0) _).trans hD_pow
  have hrawτ_le : rawτ.length ≤ w.length :=
    (length_undelimit_le (dropDelimited w)).trans (length_dropDelimited_le w)
  have hv_le : (undelimit w).length ≤ w.length := length_undelimit_le w
  have hW_assoc : w.length = 16 * ((n + 2) * F ^ 3) := by
    simpa only [linWitLen, mul_assoc] using hw_len
  have hD_mul_rawτ : ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1) ≤
      17 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) := by
    have h1 : rawτ.length + 1 ≤ 17 * ((n + 2) * F ^ 3) := by
      have : 1 ≤ (n + 2) * F ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos hF1); omega
    calc ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1)
        ≤ ((ce + 1) ^ d_tr * F) * (17 * ((n + 2) * F ^ 3)) := Nat.mul_le_mul hD_lin h1
      _ = 17 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) := by ring
  have hβ_mul_D : (linBudget g (n + 1) + 1) * ((eDesc (decodeDesc code)).length + 1) ^ d_tr ≤
      2 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) := by
    have h1 : linBudget g (n + 1) + 1 ≤ 2 * ((n + 2) * F ^ 2) := by
      have : 1 ≤ (n + 2) * F ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hF1)
      have hbe : linBudget g (n + 1) = (n + 2) * F ^ 2 := rfl; omega
    calc (linBudget g (n + 1) + 1) * ((eDesc (decodeDesc code)).length + 1) ^ d_tr
        ≤ (2 * ((n + 2) * F ^ 2)) * ((ce + 1) ^ d_tr * F) := Nat.mul_le_mul h1 hD_pow
      _ = 2 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 3)) := by ring
      _ ≤ 2 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hF3_le_F4)
  have harg_len : (encProd (encProd eDesc encBits) (encProd encNat encBits)
      ((decodeDesc code, rawInp), linBudget g (n + 1), rawτ)).length ≤
      4 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) + 128 * ((n + 2) * F ^ 4) := by
    have hβ_sz : (encNat (linBudget g (n + 1))).length ≤ linBudget g (n + 1) := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hβ_le : linBudget g (n + 1) ≤ (n + 2) * F ^ 4 := by
      simpa only [linBudget] using hF2_le_F4
    have hD_le4 : (eDesc (decodeDesc code)).length ≤ (ce + 1) ^ d_tr * ((n + 2) * F ^ 4) :=
      (by omega : (eDesc (decodeDesc code)).length ≤ (ce + 1) ^ d_tr * F).trans
        (Nat.mul_le_mul_left _ hF_le4)
    simp only [rawInp, length_encProd, encBits_apply, List.length_append, length_delimit,
      List.length_singleton]
    omega
  exact ⟨hdd, hD_mul_rawτ, hβ_mul_D, harg_len⟩

private lemma linLazy_atHorizon_exp_le {g : ℕ → ℕ} {K_bf C_f d_f P₀ c_H n wlen : ℕ}
    (hcH : c_H = P₀ + 2)
    (hf_poly : ∀ m, scaleF g m ≤ C_f * (m + 1) ^ d_f)
    (hP₀ : ∀ b, P₀ ≤ b → K_bf * (b + b * (C_f * (b + 1) ^ d_f)) + 2 < 2 ^ b)
    (hhor1_c : ¬ Nat.size (n + 1) ≤ linHorizon c_H (2 * wlen + 1)) :
    2 ^ (K_bf * (wlen + linCertLen g (2 * wlen + 1))) ≤ n := by
  set P := 2 * wlen + 1
  have h2E_le : 2 ^ linHorizon c_H P ≤ n + 1 := by
    rw [Nat.size_le] at hhor1_c
    omega
  have h2Em1 : 2 ^ (linHorizon c_H P - 1) ≤ n := by
    have hpos : 1 ≤ linHorizon c_H P := Nat.one_le_two_pow
    have h2 : 2 * 2 ^ (linHorizon c_H P - 1) = 2 ^ linHorizon c_H P := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    have h1 : 1 ≤ 2 ^ (linHorizon c_H P - 1) := Nat.one_le_two_pow
    omega
  have hexp_lt : K_bf * (wlen + linCertLen g P) ≤ linHorizon c_H P - 1 := by
    have hbig := hP₀ (P + c_H) (by omega)
    have hL_le : linCertLen g P ≤ (P + c_H) * (C_f * (P + c_H + 1) ^ d_f) :=
      Nat.mul_le_mul (Nat.le_add_right P c_H) ((hf_poly P).trans
        (Nat.mul_le_mul_left C_f (Nat.pow_le_pow_left (by omega) d_f)))
    have hmul := Nat.mul_le_mul_left K_bf
      (by omega : wlen + linCertLen g P ≤ (P + c_H) + (P + c_H) * (C_f * (P + c_H + 1) ^ d_f))
    dsimp only [linHorizon]
    omega
  exact (Nat.pow_le_pow_right (by decide) hexp_lt).trans h2Em1

/-- Upper bound: for suitable constants `K_desc, c_H`, `linLazyLanguage g K_desc c_H` is in
`NTIME encBits (fun n => n * g n)`. -/
private lemma exists_linLazyLanguage_mem_NTIME {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encNat encUnary) (hmono : Monotone g)
    (htend : Tendsto g atTop atTop) :
    ∃ K_desc c_H : ℕ, linLazyLanguage g K_desc c_H ∈ NTIME encBits (fun n => n * g n) := by
  have hf_pt := computableInPolyTime_scaleF hg
  obtain ⟨d_tr, hd_tr1, hVT⟩ := validTranscript_inO
  obtain ⟨dd, ed, hdec_deg⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec_deg.2
  obtain ⟨K_bf, hAny⟩ := linHorizonAny_inO hf_pt
  obtain ⟨C_f, d_f, hC_f⟩ := hf_pt.polyBounded_length.exists_le
  have hf_poly (m : ℕ) : scaleF g m ≤ C_f * (m + 1) ^ d_f := by
    have h1 := hC_f m
    simp only [encUnary_apply, List.length_replicate, encNat_apply, Nat.size_eq_bits_len] at h1
    exact h1.trans (Nat.mul_le_mul_left C_f
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) 1) d_f))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow
      (f := fun P => K_bf * (P + P * (C_f * (P + 1) ^ d_f)) + 2) (by fun_prop))
  let c_H : ℕ := P₀ + 2
  let K_desc : ℕ := max dd (ed * d_tr) + 2
  refine ⟨K_desc, c_H, ?_⟩
  have hf_bin : ComputableInPolyTime (scaleF g) encNat encNat :=
    ComputableInPolyTime.unary_to_binary.comp hf_pt
  have hℓ_nat_pt : ComputableInPolyTime (fun n : ℕ => linWitLen g (n + 1)) encNat encNat := by
    have hf1 : ComputableInPolyTime (fun n : ℕ => scaleF g (n + 1)) encNat encNat :=
      hf_bin.comp (by polytime)
    have h1 : ComputableInPolyTime
        (fun n : ℕ =>
          (16 * (n + 1 + 1)) * (scaleF g (n + 1) * (scaleF g (n + 1) * scaleF g (n + 1))))
        encNat encNat := by polytime
    exact h1.of_enc_eq fun n => congrArg encNat (by dsimp only [linWitLen]; ring)
  have hℓ_unary : ComputableInO (fun x : List Bool => linWitLen g (x.length + 1)) encBits encUnary
      (fun x => x.length + linWitLen g (x.length + 1))
      (fun x => x.length + linWitLen g (x.length + 1)) := by
    refine (ComputableInO.natToUnary.comp
      (hℓ_nat_pt.nat_inO.comp ComputableInO.lengthNat)).mono 4 (fun _ => ?_) (fun _ => ?_)
    all_goals
      dsimp only [Function.comp_apply]
      omega
  have hverif_eq := linLazyVerifier_inO K_desc c_H hf_bin hVT hdec_deg.inO hAny
  obtain ⟨N₀_g, hN₀_g⟩ := eventually_atTop.mp (tendsto_atTop.mp htend 1)
  let C_core : ℕ := 256 * (ce + 2) ^ d_tr + 1024
  refine setOf_exists_mem_NTIME (C := C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2) + 1024)
    hℓ_unary hverif_eq fun x w hw_len => ?_
  refine (?_ : _ ≤ C_core * ((x.length + 2) * (scaleF g (x.length + 1)) ^ 4)).trans
    (linLazy_total_bound hmono hN₀_g x.length)
  clear hVT hdec_deg hAny hf_bin hℓ_nat_pt hℓ_unary hverif_eq
  set n := x.length with hn_def
  set F := scaleF g (n + 1) with hF_def
  have hF1 : 1 ≤ F := one_le_scaleF g (n + 1)
  have hF3_le_F4 : (n + 2) * F ^ 3 ≤ (n + 2) * F ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hF1 (by decide))
  have h1_le_F4 : 1 ≤ (n + 2) * F ^ 4 := Nat.mul_pos (by omega) (Nat.pow_pos hF1)
  have hn_le_F4 : n ≤ (n + 2) * F ^ 4 :=
    (by omega : n ≤ n + 2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hF1))
  have hF_le4 : F ≤ (n + 2) * F ^ 4 :=
    (show F ≤ F ^ 4 by simpa only [pow_one] using
      Nat.pow_le_pow_right hF1 (show 1 ≤ 4 by decide)).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hW_eq2 : linWitLen g (n + 1) = 16 * ((n + 2) * F ^ 3) := by
    dsimp only [linWitLen, F]
    ring
  have heP_len2 : (encProd encBits encBits (x, w)).length ≤ 36 * ((n + 2) * F ^ 3) := by
    have hF3 : 1 ≤ F ^ 3 := Nat.one_le_pow _ _ hF1
    have hW_eq : w.length = 16 * (n + 2) * F ^ 3 := hw_len
    simp only [length_encProd, encBits_apply, hW_eq]
    nlinarith
  have h512 : 512 * ((n + 2) * F ^ 4) ≤ C_core * ((n + 2) * F ^ 4) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _ |>.trans' (by omega))
  simp only [encBits_apply]
  by_cases hs : shortDescG g K_desc (undelimit x) = false
  · simp only [hs, Bool.not_false, ↓reduceIte]
    omega
  · have hst := Bool.eq_true_of_not_eq_false hs
    simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set w_desc := undelimit x with hw_desc_def
    set code := undelimit w_desc with hcode_def
    set P := 2 * w_desc.length + 1 with hP_def
    have hcode_pow : (code.length + 1) ^ K_desc ≤ F :=
      (show (code.length + 1) ^ K_desc ≤ scaleF g w_desc.length by
        simpa only [shortDescG, decide_eq_true_eq] using hst).trans
        (scaleF_mono hmono (Nat.le_succ_of_le (length_undelimit_le x)))
    by_cases hhor1_c : Nat.size (n + 1) ≤ linHorizon c_H P
    · simp only [hhor1_c, decide_true, ↓reduceIte]
      obtain ⟨hdd, hD_mul_rawτ, hβ_mul_D, harg_len⟩ := linLazy_belowHorizon_bounds hd_tr1
        (le_rfl : max dd (ed * d_tr) + 2 ≤ K_desc) (by simpa only [encBits_apply] using hce code)
        hcode_pow hw_len
      simp only [← hn_def, ← hF_def] at hdd hD_mul_rawτ hβ_mul_D harg_len
      have hC_big : (256 * (ce + 1) ^ d_tr + 1024) * ((n + 2) * F ^ 4) ≤
          C_core * ((n + 2) * F ^ 4) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right
          (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) d_tr)) 1024)
      have hexp : (256 * (ce + 1) ^ d_tr + 1024) * ((n + 2) * F ^ 4) =
          256 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) + 1024 * ((n + 2) * F ^ 4) := by ring
      omega
    · simp only [hhor1_c, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hhor0_c : Nat.size n ≤ linHorizon c_H P
      · simp only [hhor0_c, decide_true, ↓reduceIte]
        have hbf_le_n := hP_def ▸ linLazy_atHorizon_exp_le rfl hf_poly hP₀ hhor1_c
        omega
      · simp only [hhor0_c, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

end LinearNTIME

/-- **Sharp linear-time nondeterministic hierarchy:** for every monotone, unbounded function
`g : ℕ → ℕ` computable from binary to unary in polynomial time,
`NTIME encBits id ⊂ NTIME encBits (fun n => n * g n)`.

Note that `hg : ComputableInPolyTime g encNat encUnary` forces `g n ≤ poly(log n)` (since a binary
input of value `n` has bit-length `O(log n)` and the unary output has length `g n`); faster
unbounded `g` follow immediately by `NTIME_mono`. -/
theorem NTIME_id_ssubset_NTIME_of_unbounded {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encNat encUnary) (hmono : Monotone g)
    (htend : Tendsto g atTop atTop) :
    NTIME encBits id ⊂ NTIME encBits (fun n => n * g n) := by
  refine ⟨NTIME_mono_of_eventually_le ?_, fun hsub => ?_⟩
  · filter_upwards [tendsto_atTop.mp htend 1] with n hn
    simpa only [id_eq] using Nat.le_mul_of_pos_right n hn
  · obtain ⟨K_desc, c_H, hmem⟩ := LinearNTIME.exists_linLazyLanguage_mem_NTIME hg hmono htend
    exact LinearNTIME.linLazyLanguage_notMem_NTIME_id htend K_desc c_H (hsub hmem)

/-- **`log*`-gap linear nondeterministic time hierarchy** ([SeiferasFischerMeyer1978], [Zak1983],
as used by [PaulPippengerSzemerediTrotter1983]):
`NTIME encBits id ⊂ NTIME encBits (fun n => n * (Nat.logStar n + 1))`. -/
theorem NTIME_id_ssubset_NTIME_mul_logStar :
    NTIME encBits id ⊂ NTIME encBits (fun n => n * (Nat.logStar n + 1)) :=
  NTIME_id_ssubset_NTIME_of_unbounded
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.binary_logStar (.const 1))
    (fun _ _ h => Nat.add_le_add_right (Nat.logStar_mono h) 1)
    (by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨Nat.twoTower b, fun n hn =>
        (Nat.logStar_twoTower b ▸ Nat.logStar_mono hn).trans (Nat.le_succ _)⟩)

end Cslib.Complexity

