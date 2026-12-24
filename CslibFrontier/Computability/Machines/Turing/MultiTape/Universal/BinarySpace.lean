/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputHead
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace

/-!
# Unclocked binary-input physical universal space interpreter

One fixed finite-state binary multi-tape Turing machine directly interprets any program of the
form `delimit (eDesc d) ++ w` (and a conditional twin interprets
`doubled (delimit (eDesc d)) ++ z`, which equals
`encProd encBits encBits (delimit (eDesc d) ++ w, y)` when `z = encProd encBits encBits (w, y)`),
streaming `(simulate d (w.map eBit) j).1.map (· != 0)` at every live prefix `j` while visiting at
most `C * ((descLen d + 1) * (simSpace d (w.map eBit) j + 1))` physical work-tape cells.

Unlike `Turing.MultiTapeTM.Universal.exists_unclocked_space_interpreter`, which expects a unary
framed input list `eCursorInput (d, x)`, these interpreters keep the simulated input `w` raw on the
read-only input tape (zero multiplicative program-length overhead on `w`). The left blank of `w` is
detected by walking left by the unary prefix length `L` and returning, charging `O(descLen d)`
workspace independent of `w.length`.

## Main definitions

* `Turing.MultiTapeTM.Universal.RealizesBinarySpacePrefixes`: observable binary-output and
  physical-space prefix specification for a fixed interpreter running on a prefixed binary input.
* `Turing.MultiTapeTM.Universal.BinaryProbeState`, `Turing.MultiTapeTM.Universal.binaryProbe`:
  one-work-tape left-blank probe for raw binary suffixes `pre ++ w`.

## Main results

* `Turing.MultiTapeTM.Universal.transformsWordsAt_binaryProbe`,
  `Turing.MultiTapeTM.Universal.moveInputPos_prefix_add_eq`: probe and head-movement certificates
  on prefixed binary inputs.
* `Turing.MultiTapeTM.Universal.exists_prefixed_binary_init`,
  `Turing.MultiTapeTM.Universal.exists_prefixed_binary_round`,
  `Turing.MultiTapeTM.Universal.exists_prefixed_binary_space_interpreter`: modular prefixed
  binary-input space interpreter construction.
* `Turing.MultiTapeTM.Universal.exists_binary_space_interpreter`: existence of a fixed finite-state
  binary `MultiTapeTM` interpreting `delimit (eDesc d) ++ w` in space
  `O((descLen d + 1) * (simSpace d (w.map eBit) j + 1))`.
* `Turing.MultiTapeTM.Universal.exists_cond_binary_space_interpreter`: conditional counterpart
  interpreting `doubled (delimit (eDesc d)) ++ z` in the same space bound.
* `Turing.MultiTapeTM.Universal.space_ofDeterministic_le_of_halted`,
  `Turing.MultiTapeTM.Universal.RealizesBinarySpacePrefixes.computes_of_simulate`: halting runs
  yield `ComputesInTimeAndSpace` bounds in `C * ((descLen d + 1) * (simSpace d _ t + 1))`.
-/

public section

namespace Turing.MultiTapeTM.Universal

open InputCursor

/-- Observable binary-output, halt-status, and physical visited-space prefix specification for a
fixed interpreter running on `prefixOf d ++ w`. -/
def RealizesBinarySpacePrefixes {K : ℕ} {S : Type} (tm : MultiTapeTM K Bool S)
    (prefixOf : Desc → List Bool) (C : ℕ) : Prop :=
  ∀ (d : Desc) (w : List Bool) (j : ℕ), (∀ n < j, (simulate d (w.map eBit) n).2 = false) →
    let input := prefixOf d ++ w
    ∃ t ≥ j, let cfg := tm.runFrom (tm.initCfg input) t
      cfg.output = (simulate d (w.map eBit) j).1.map (· != 0) ∧
      cfg.state.isNone = (simulate d (w.map eBit) j).2 ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤
        C * ((descLen d + 1) * (simSpace d (w.map eBit) j + 1))

/-! ### Bit-level output callback -/

private theorem emitBit_request (d : Desc) (x : List ℕ) (j : ℕ) :
    (emit (request d x j)).take 1 = (step d x (run d x j)).2.elim [] fun n => [n != 0] := by
  rw [emit_request]
  cases h : (step d x (run d x j)).2 with
  | none => rfl
  | some n =>
    cases n with
    | zero => rfl
    | succ n => simp [encUnary_apply, List.replicate_succ, delimit_cons]

private theorem emitBit_space :
    ComputableInSpaceWithOutput (fun r : Request => (emit r).take 1) eRequest encBits
      fun r => (eRequest r).length := by
  have htake : ComputableInSpaceWithOutput (fun l : List Bool => l.take 1) encBits encBits
      fun l => l.length := by
    have hempty := ComputableInSpaceWithOutput.of_inO
      (ComputableInDegree.of_isEmpty (encIn := encBits) (f := List.isEmpty) fun _ => rfl).inO_one
    have hhead := ComputableInSpaceWithOutput.of_inO
      (ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).inO_one
    have hsing : ComputableInSpaceWithOutput (fun l : List Bool => [l.headD false]) encBits
        encBits fun l => l.length := hhead.of_enc_eq fun _ => rfl
    refine ((hempty.ite (ComputableInSpaceWithOutput.constZero ([] : List Bool)) hsing).of_enc_eq
      (g := fun l : List Bool => l.take 1) fun l => by cases l <;> rfl).weaken
      ⟨2, fun l => by cases l <;> dsimp <;> omega⟩
  obtain ⟨c, hc⟩ := emit_space.length_le
  exact (htake.comp emit_space).weaken ⟨c + 1, fun r => by
    have h1 := hc r; simp only [encBits_apply] at h1; nlinarith⟩

/-! ### Left-blank probe on raw binary suffixes -/

/-- Finite state space for the left-blank probe `binaryProbe` on prefixed binary inputs. -/
inductive BinaryProbeState
  | start | goLeft | goRight (isLeft : Bool) | emitSym (isLeft : Bool) | emitSecondTrue
  deriving DecidableEq

instance : Finite BinaryProbeState :=
  Finite.of_injective
    (fun s => match s with
      | .start => (0 : Fin 7)
      | .goLeft => 1
      | .goRight false => 2
      | .goRight true => 3
      | .emitSym false => 4
      | .emitSym true => 5
      | .emitSecondTrue => 6)
    (fun a b h => by
      rcases a with _ | _ | (_ | _) | (_ | _) | _ <;>
        rcases b with _ | _ | (_ | _) | (_ | _) | _ <;> simp_all)

/-- One-work-tape probe detecting the left blank of a raw binary suffix `w` inside `pre ++ w`
using `List.replicate pre.length true` on its work tape and emitting the encoded cursor
observation. -/
def binaryProbe : MultiTapeTM 1 Bool BinaryProbeState :=
  ofTr .start fun q inp work =>
    match q with
    | .start =>
      match inp with
      | none => ⟨0, fun _ => (none, 0), some false, none⟩
      | some _ => ⟨0, fun _ => (none, 0), none, some .goLeft⟩
    | .goLeft =>
      match work 0 with
      | some _ => ⟨-1, fun _ => (none, 1), none, some .goLeft⟩
      | none => ⟨0, fun _ => (none, -1), none, some (.goRight inp.isNone)⟩
    | .goRight isLeft =>
      match work 0 with
      | some _ => ⟨1, fun _ => (none, -1), none, some (.goRight isLeft)⟩
      | none => ⟨0, fun _ => (none, 1), some isLeft, some (.emitSym isLeft)⟩
    | .emitSym isLeft =>
      ⟨0, fun _ => (none, 0), some true,
        if !isLeft && inp == some true then some .emitSecondTrue else none⟩
    | .emitSecondTrue =>
      ⟨0, fun _ => (none, 0), some true, none⟩

private def probeCfg {pre w : List Bool} (q : Option BinaryProbeState) (pos : ℕ)
    (hpos : pos < (pre ++ w).length + 2) (wh : ℤ) (out : List Bool) :
    Cfg 1 Bool BinaryProbeState (pre ++ w) :=
  ⟨q, ⟨pos, hpos⟩, fun _ => tapeOfList (List.replicate pre.length true), fun _ => wh, out⟩

private theorem binaryProbe_goLeft {pre w out : List Bool} {j : ℕ} (hj : j ≤ w.length)
    (k : ℕ) (hk : k ≤ pre.length) :
    binaryProbe.runFrom (probeCfg (pre := pre) (w := w) (some .goLeft) (pre.length + j)
        (by simp only [List.length_append]; omega) 0 out) k =
      probeCfg (some .goLeft) (pre.length + j - k)
        (by simp only [List.length_append]; omega) (k : ℤ) out := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runFrom_succ, ih (by omega), step_of_state rfl]
    have hsym : (probeCfg (pre := pre) (w := w) (some .goLeft) (pre.length + j - k)
        (by simp only [List.length_append]; omega) (k : ℤ) out).workTapeSymbols 0 = some true := by
      simp [Cfg.workTapeSymbols, probeCfg, tapeOfList_ofNat, show k < pre.length by omega]
    simp only [binaryProbe, tr_ofTr, hsym]
    refine Cfg.ext (by simp [Action.apply, probeCfg])
      (Fin.ext (by simp only [Action.apply_inputPos, probeCfg, val_moveInputPos_neg]; omega))
      (funext fun i => by fin_cases i; simp [Action.apply, probeCfg])
      (funext fun i => by
        fin_cases i
        simp only [Action.apply_workTapePos, probeCfg, SignType.coe_one]
        omega)
      (by simp [Action.apply, probeCfg])

private theorem binaryProbe_goRight {pre w out : List Bool} {j : ℕ} (hj : j ≤ w.length)
    (hL : 0 < pre.length) (isLeft : Bool) (k : ℕ) (hk : k ≤ pre.length) :
    binaryProbe.runFrom (probeCfg (pre := pre) (w := w) (some (.goRight isLeft)) j
        (by simp only [List.length_append]; omega) ((pre.length : ℤ) - 1) out) k =
      probeCfg (some (.goRight isLeft)) (j + k)
        (by simp only [List.length_append]; omega) ((pre.length : ℤ) - 1 - k) out := by
  induction k with
  | zero =>
    refine Cfg.ext rfl (Fin.ext (by simp [runFrom, probeCfg])) rfl
      (funext fun i => by fin_cases i; simp [runFrom, probeCfg]) rfl
  | succ k ih =>
    rw [runFrom_succ, ih (by omega), step_of_state rfl]
    have hpos : (pre.length : ℤ) - 1 - (k : ℤ) = ((pre.length - 1 - k : ℕ) : ℤ) := by omega
    have hsym : (probeCfg (pre := pre) (w := w) (some (.goRight isLeft)) (j + k)
        (by simp only [List.length_append]; omega) ((pre.length : ℤ) - 1 - k)
        out).workTapeSymbols 0 = some true := by
      change tapeOfList (List.replicate pre.length true) ((pre.length : ℤ) - 1 - k) = some true
      rw [hpos]
      simp [tapeOfList_ofNat, show pre.length - 1 - k < pre.length by omega]
    simp only [binaryProbe, tr_ofTr, hsym]
    refine Cfg.ext (by simp [Action.apply, probeCfg])
      (Fin.ext (by simp only [Action.apply_inputPos, probeCfg,
        val_moveInputPos_pos, List.length_append]; omega))
      (funext fun i => by fin_cases i; simp [Action.apply, probeCfg])
      (funext fun i => by
        fin_cases i
        simp only [Action.apply_workTapePos, probeCfg, SignType.coe_neg_one]
        omega)
      (by simp [Action.apply, probeCfg])

private theorem binaryProbe_obs_eq {d : Desc} {w : List Bool} {j : ℕ} (hj : j ≤ w.length + 1) :
    eObservation (observation (w.map eBit) j (descLen d + 1)) =
      if h1 : j = w.length + 1 then [false]
      else if h0 : j = 0 then [true, true]
      else if w[j - 1]'(by omega) then [false, true, true] else [false, true] := by
  rw [eObservation_observation]
  by_cases hright : j = w.length + 1
  · subst hright
    rw [List.getElem?_eq_none (by simp)]; simp [eSym]
  · cases j with
    | zero => simp [eSym]
    | succ m =>
      have hm : m < w.length := by omega
      have hget : (0 :: w.map eBit)[m + 1]? = some (eBit w[m]) := by simp [hm]
      have hmin : min (descLen d + 1) (eBit w[m]) = eBit w[m] := by
        cases w[m] <;> simp [show eBit false = 0 from rfl, show eBit true = 1 from rfl]
      rw [hget, Option.map_some, hmin]
      cases hb : w[m] <;>
        simp [hm.ne, hb, show eBit false = 0 from rfl, show eBit true = 1 from rfl, eSym]

private theorem binaryProbe_phase1 {pre w out : List Bool} {j : ℕ} (hj : j ≤ w.length)
    (hL : 0 < pre.length) :
    binaryProbe.runFrom (probeCfg (pre := pre) (w := w) (some .start) (pre.length + j)
        (by simp only [List.length_append]; omega) 0 out) 1 =
      probeCfg (some .goLeft) (pre.length + j)
        (by simp only [List.length_append]; omega) 0 out := by
  have hidx0 : pre.length + j - 1 < (pre ++ w).length := by simp only [List.length_append]; omega
  have hinp0 : (probeCfg (pre := pre) (w := w) (some .start) (pre.length + j)
      (by simp only [List.length_append]; omega) 0 out).inputSymbol =
      some (pre ++ w)[pre.length + j - 1] := by
    rw [Cfg.inputSymbol_eq_inputAt]
    have hnz : pre.length + j ≠ 0 := by omega
    simp only [probeCfg, inputAt, hnz, ↓reduceIte, List.getElem?_eq_getElem hidx0]
  rw [runFrom_one, step_of_state rfl]
  simp only [binaryProbe, tr_ofTr, hinp0]
  simp [Action.apply, probeCfg]

private theorem binaryProbe_phase2 {pre w out : List Bool} {j : ℕ} (hj : j ≤ w.length)
    (hL : 0 < pre.length) :
    binaryProbe.runFrom (probeCfg (pre := pre) (w := w) (some .start) (pre.length + j)
        (by simp only [List.length_append]; omega) 0 out) (pre.length + 2) =
      probeCfg (some (.goRight (decide (j = 0)))) j
        (by simp only [List.length_append]; omega) ((pre.length : ℤ) - 1) out := by
  rw [show pre.length + 2 = 1 + pre.length + 1 by omega, runFrom_add, runFrom_add,
    binaryProbe_phase1 hj hL, binaryProbe_goLeft hj pre.length le_rfl, runFrom_one,
    step_of_state rfl]
  have hsym : (probeCfg (pre := pre) (w := w) (some .goLeft) (pre.length + j - pre.length)
      (by simp only [List.length_append]; omega) (pre.length : ℤ) out).workTapeSymbols 0 =
      none := by
    simp [Cfg.workTapeSymbols, probeCfg, tapeOfList_ofNat]
  have his : (probeCfg (pre := pre) (w := w) (some .goLeft) (pre.length + j - pre.length)
      (by simp only [List.length_append]; omega) (pre.length : ℤ) out).inputSymbol.isNone =
      decide (j = 0) := by
    rw [Cfg.inputSymbol_eq_inputAt]
    simp only [probeCfg, Nat.add_sub_cancel_left]
    cases j with
    | zero => rfl
    | succ k =>
      have hk' : k < (pre ++ w).length := by simp only [List.length_append]; omega
      simp [inputAt, List.getElem?_eq_getElem hk']
  simp only [binaryProbe, tr_ofTr, hsym, his]
  refine Cfg.ext (by simp [Action.apply, probeCfg]) (Fin.ext (by simp [Action.apply, probeCfg]))
    (funext fun i => by fin_cases i; simp [Action.apply, probeCfg])
    (funext fun i => by
      fin_cases i
      simp only [Action.apply_workTapePos, probeCfg, SignType.coe_neg_one]
      omega)
    (by simp [Action.apply, probeCfg])

private theorem binaryProbe_phase3 {pre w out : List Bool} {j : ℕ} (hj : j ≤ w.length)
    (hL : 0 < pre.length) :
    binaryProbe.runFrom (probeCfg (pre := pre) (w := w) (some .start) (pre.length + j)
        (by simp only [List.length_append]; omega) 0 out) (2 * pre.length + 3) =
      probeCfg (some (.emitSym (decide (j = 0)))) (pre.length + j)
        (by simp only [List.length_append]; omega) 0 (out ++ [decide (j = 0)]) := by
  rw [show 2 * pre.length + 3 = (pre.length + 2) + pre.length + 1 by omega, runFrom_add,
    runFrom_add, binaryProbe_phase2 hj hL, binaryProbe_goRight hj hL (decide (j = 0)) pre.length
      le_rfl, runFrom_one, step_of_state rfl]
  have hsym : (probeCfg (pre := pre) (w := w) (some (.goRight (decide (j = 0))))
      (j + pre.length) (by simp only [List.length_append]; omega)
      ((pre.length : ℤ) - 1 - pre.length) out).workTapeSymbols 0 = none := by
    change tapeOfList (List.replicate pre.length true) ((pre.length : ℤ) - 1 - pre.length) = none
    exact (tapeOfList_eq_none_iff _ _).mpr (Or.inl (by omega))
  simp only [binaryProbe, tr_ofTr, hsym]
  refine Cfg.ext (by simp [Action.apply, probeCfg])
    (Fin.ext (by simp only [Action.apply_inputPos, probeCfg, moveInputPos_zero]; omega))
    (funext fun i => by fin_cases i; simp [Action.apply, probeCfg])
    (funext fun i => by
      fin_cases i
      simp only [Action.apply_workTapePos, probeCfg, SignType.coe_one]
      omega)
    (by simp [Action.apply, probeCfg])

private theorem binaryProbe_tail_pos {pre w : List Bool} {j : ℕ} (hj : j ≤ w.length)
    (s : Option BinaryProbeState) (o : List Bool) (r : ℕ)
    (hs : s = none ∨ (∃ b, s = some (.emitSym b)) ∨ s = some .emitSecondTrue) :
    (binaryProbe.runFrom (probeCfg (pre := pre) (w := w) s (pre.length + j)
        (by simp only [List.length_append]; omega) 0 o) r).workTapePos 0 = 0 := by
  induction r generalizing s o with
  | zero => rfl
  | succ r ih =>
    rw [show r + 1 = 1 + r by omega, runFrom_add, runFrom_one]
    rcases hs with rfl | ⟨b, rfl⟩ | rfl
    · rw [step_of_halt rfl]; exact ih none o (Or.inl rfl)
    · rw [step_of_state rfl]
      simp only [binaryProbe, tr_ofTr, Action.apply, probeCfg, moveInputPos_zero,
        SignType.coe_zero, add_zero]
      split_ifs
      · exact ih _ _ (Or.inr (Or.inr rfl))
      · exact ih _ _ (Or.inl rfl)
    · rw [step_of_state rfl]
      simp only [binaryProbe, tr_ofTr, Action.apply, probeCfg, moveInputPos_zero,
        SignType.coe_zero, add_zero]
      exact ih _ _ (Or.inl rfl)

private theorem binaryProbe_workTapePos_mem {pre w out : List Bool} {j : ℕ}
    (hj : j ≤ w.length) (hL : 0 < pre.length) (m : ℕ) :
    (binaryProbe.runFrom (probeCfg (pre := pre) (w := w) (some .start) (pre.length + j)
        (by simp only [List.length_append]; omega) 0 out) m).workTapePos 0 ∈
      Set.Icc (-1 : ℤ) (pre.length : ℤ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [runFrom, Function.iterate_zero_apply, probeCfg, Set.mem_Icc]; omega
  rcases le_or_gt m (1 + pre.length) with hle1 | hgt1
  · rw [show m = 1 + (m - 1) by omega, runFrom_add, binaryProbe_phase1 hj hL,
      binaryProbe_goLeft hj (m - 1) (by omega)]
    simp only [probeCfg, Set.mem_Icc]; omega
  rcases le_or_gt m (2 * pre.length + 2) with hle2 | hgt2
  · rw [show m = (pre.length + 2) + (m - (pre.length + 2)) by omega, runFrom_add,
      binaryProbe_phase2 hj hL,
      binaryProbe_goRight hj hL (decide (j = 0)) (m - (pre.length + 2)) (by omega)]
    simp only [probeCfg, Set.mem_Icc]; omega
  · rw [show m = (2 * pre.length + 3) + (m - (2 * pre.length + 3)) by omega, runFrom_add,
      binaryProbe_phase3 hj hL, binaryProbe_tail_pos hj _ _ _ (Or.inr (Or.inl ⟨_, rfl⟩))]
    simp only [Set.mem_Icc]; omega

private theorem binaryProbe_run_right {pre w out : List Bool} :
    let p₀ : Fin ((pre ++ w).length + 2) :=
      ⟨pre.length + (w.length + 1), by simp only [List.length_append]; omega⟩
    binaryProbe.runFrom (wordsCfgAt (pre ++ w) p₀ (some binaryProbe.q₀)
        (fun _ => List.replicate pre.length true) out) (2 * pre.length + 5) =
      wordsCfgAt (pre ++ w) p₀ none (fun _ => List.replicate pre.length true) (out ++ [false]) ∧
    (MultiTapeNTM.RunPath.ofDeterministic binaryProbe (wordsCfgAt (pre ++ w) p₀
      (some binaryProbe.q₀) (fun _ => List.replicate pre.length true) out)
      (2 * pre.length + 5)).space ≤ pre.length + 2 := by
  intro p₀
  have hinp : (wordsCfgAt (pre ++ w) p₀ (some binaryProbe.q₀)
      (fun _ : Fin 1 => List.replicate pre.length true) out).inputSymbol = none :=
    (Cfg.inputSymbol_eq_inputAt _).trans (by simp [wordsCfgAt, p₀, inputAt])
  have h1 : binaryProbe.runFrom (wordsCfgAt (pre ++ w) p₀ (some binaryProbe.q₀)
      (fun _ => List.replicate pre.length true) out) 1 =
      wordsCfgAt (pre ++ w) p₀ none (fun _ => List.replicate pre.length true) (out ++ [false]) := by
    rw [runFrom_one, step_of_state rfl, hinp]
    simp only [binaryProbe, tr_ofTr]
    tm_step [wordsCfgAt]
  have hstep (m : ℕ) (hm : 1 ≤ m) :=
    (runFrom_eq_of_halt (τ := 1) binaryProbe _ hm (by rw [h1]; rfl)).trans h1
  refine ⟨hstep _ (by omega), (space_le_of_workTapePos_const _ _ fun m _ =>
    Nat.casesOn m rfl fun _ => congrArg (·.workTapePos) (hstep _ (by omega))).trans (by omega)⟩

private theorem binaryProbe_emit_run {pre w out : List Bool} {j : ℕ} (hj : j ≤ w.length)
    (hL : 0 < pre.length) :
    let p₀ : Fin ((pre ++ w).length + 2) :=
      ⟨pre.length + j, by simp only [List.length_append]; omega⟩
    let e := if h0 : j = 0 then [true, true]
      else if w[j - 1]'(by omega) then [false, true, true] else [false, true]
    binaryProbe.runFrom (wordsCfgAt (pre ++ w) p₀ (some binaryProbe.q₀)
        (fun _ => List.replicate pre.length true) out) (2 * pre.length + 5) =
      wordsCfgAt (pre ++ w) p₀ none (fun _ => List.replicate pre.length true) (out ++ e) := by
  change binaryProbe.runFrom (probeCfg (pre := pre) (w := w) (some .start) (pre.length + j)
    (by simp only [List.length_append]; omega) 0 out) (2 * pre.length + 5) = _
  rw [show 2 * pre.length + 5 = (2 * pre.length + 3) + 2 by omega, runFrom_add,
    binaryProbe_phase3 (pre := pre) (w := w) (out := out) hj hL]
  by_cases hzero : j = 0
  · subst hzero
    change binaryProbe.runFrom (binaryProbe.step _) 1 = _
    rw [step_of_state rfl]
    simp only [decide_true, binaryProbe, tr_ofTr, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ↓reduceDIte]
    rw [runFrom_one, step_of_halt rfl]
    simp [Action.apply, wordsCfgAt, probeCfg, List.append_assoc]
  · have hinp : (probeCfg (pre := pre) (w := w) (some (.emitSym false)) (pre.length + j)
        (by simp only [List.length_append]; omega) 0 (out ++ [false])).inputSymbol =
        some (w[j - 1]'(by omega)) := by
      rw [Cfg.inputSymbol_eq_inputAt]
      simp [probeCfg, inputAt, hzero,
        List.getElem?_append_right (show pre.length ≤ pre.length + j - 1 by omega),
        show pre.length + j - 1 - pre.length = j - 1 by omega,
        List.getElem?_eq_getElem (by omega : j - 1 < w.length)]
    change binaryProbe.runFrom (binaryProbe.step _) 1 = _
    rw [step_of_state rfl]
    simp only [Function.iterate_zero_apply, hzero, decide_false, ↓reduceDIte, binaryProbe, tr_ofTr,
      hinp]
    cases hb : w[j - 1]'(by omega) with
    | false =>
      simp only [Bool.not_false, Bool.true_and, beq_iff_eq, Option.some.injEq, Bool.false_eq_true,
        ↓reduceIte]
      rw [runFrom_one, step_of_halt rfl]
      simp [Action.apply, wordsCfgAt, probeCfg, List.append_assoc]
    | true =>
      simp only [Bool.not_false, Bool.true_and, beq_self_eq_true, ↓reduceIte]
      rw [runFrom_one, step_of_state rfl]
      simp [tr_ofTr, Action.apply, wordsCfgAt, probeCfg, List.append_assoc]

/-- Specification of `binaryProbe`: on `pre ++ w` at input head `pre.length + j`, `binaryProbe`
preserves its `pre.length`-cell unary ruler and emits `eObservation` of the simulated input head
position `j` in time `2 * pre.length + 5` and space `pre.length + 2`. -/
theorem transformsWordsAt_binaryProbe {d : Desc} {pre w : List Bool} {j : ℕ}
    (hj : j ≤ w.length + 1) (hL : 0 < pre.length) :
    TransformsWordsAt binaryProbe (pre ++ w) (pre.length + j) (pre.length + j)
      (fun _ => List.replicate pre.length true) (fun _ => List.replicate pre.length true)
      (eObservation (observation (w.map eBit) j (descLen d + 1)))
      (2 * pre.length + 5) (pre.length + 2) := by
  rintro input p ws out ⟨hin, hp, hws⟩
  subst hin hws
  let p₀ : Fin ((pre ++ w).length + 2) :=
    ⟨pre.length + j, by simp only [List.length_append]; omega⟩
  have hp₀ : p = p₀ := Fin.ext hp
  rw [hp₀, binaryProbe_obs_eq hj]
  by_cases hright : j = w.length + 1
  · subst hright
    obtain ⟨hr, hs⟩ := binaryProbe_run_right (pre := pre) (w := w) (out := out)
    exact ⟨p₀, fun _ => List.replicate pre.length true, [false], hr, ⟨rfl, rfl, rfl, by simp⟩, hs⟩
  · have hj' : j ≤ w.length := by omega
    have hr := binaryProbe_emit_run (pre := pre) (w := w) (out := out) hj' hL
    have hspace : (MultiTapeNTM.RunPath.ofDeterministic binaryProbe (wordsCfgAt (pre ++ w) p₀
        (some binaryProbe.q₀) (fun _ => List.replicate pre.length true) out)
        (2 * pre.length + 5)).space ≤ pre.length + 2 := by
      rw [MultiTapeNTM.RunPath.space, Fin.sum_univ_one]
      refine (spaceUsedByTape_le_card _ (S := Finset.Icc (-1 : ℤ) pre.length) fun m _ =>
        Finset.mem_Icc.mpr (binaryProbe_workTapePos_mem hj' hL m)).trans ?_
      rw [Int.card_Icc]; omega
    exact ⟨p₀, fun _ => List.replicate pre.length true, _, hr,
      ⟨rfl, rfl, rfl, by simp [hright]⟩, hspace⟩

/-! ### Prefixed binary-input physical space interpreter -/

private theorem run_inputPos_le (d : Desc) (w : List Bool) (j : ℕ) :
    (run d (w.map eBit) j).inputPos ≤ w.length + 1 := by
  have h : (run d (w.map eBit) j).inputPos ≤ (w.map eBit).length + 1 :=
    (inv_iterate d (w.map eBit) j).1.inputPos
  simpa only [List.length_map] using h

/-- Moving the physical input head on `pre ++ w` by the cursor snapshot direction tracks the
simulated input head position `(run d (w.map eBit) _).inputPos` shifted by `pre.length`. -/
theorem moveInputPos_prefix_add_eq (d : Desc) (pre w : List Bool) (j : ℕ) :
    let input := pre ++ w
    let p : Fin (input.length + 2) :=
      ⟨pre.length + (run d (w.map eBit) j).inputPos,
        by have := run_inputPos_le d w j; simp only [input, List.length_append]; omega⟩
    (moveInputPos p (snapshot d (w.map eBit) (j + 1)).move).val =
      pre.length + (run d (w.map eBit) (j + 1)).inputPos := by
  dsimp only
  have hcur := run_inputPos_le d w j
  have hnext : (run d (w.map eBit) (j + 1)).inputPos =
      moveInput (run d (w.map eBit) j).inputPos
        (inputSymbol (w.map eBit) (run d (w.map eBit) j).inputPos)
        (snapshot d (w.map eBit) (j + 1)).move := by
    rw [run_succ]
    exact (moveInput_markerMove d (w.map eBit) (run d (w.map eBit) j)).symm
  have hzero : (run d (w.map eBit) j).inputPos = 0 →
      (snapshot d (w.map eBit) (j + 1)).move ≠ -1 := by
    intro hz
    change markerMove (run d (w.map eBit) j).withInputMarker.inputPos _ ≠ -1
    have hw : (run d (w.map eBit) j).withInputMarker.inputPos = 0 := by
      simp [SCfg.withInputMarker, hz]
    rw [hw]; unfold markerMove
    split_ifs with h1 h2
    · decide
    · exfalso; omega
    · decide
  rw [hnext]
  generalize hm : (snapshot d (w.map eBit) (j + 1)).move = m at hzero ⊢
  cases m with
  | zero => rw [moveInputPos_zero]; rfl
  | neg_one =>
    have hnz : (run d (w.map eBit) j).inputPos ≠ 0 := fun h => hzero h rfl
    rw [val_moveInputPos_neg]
    change pre.length + (run d (w.map eBit) j).inputPos - 1 =
      pre.length + ((run d (w.map eBit) j).inputPos - 1)
    omega
  | one =>
    simp only [val_moveInputPos_pos, List.length_append]
    change min (pre.length + (run d (w.map eBit) j).inputPos + 1) (pre.length + w.length + 1) =
      pre.length + if (run d (w.map eBit) j).inputPos = 0 ∨
          (inputSymbol (w.map eBit) (run d (w.map eBit) j).inputPos).isSome = true
        then (run d (w.map eBit) j).inputPos + 1 else (run d (w.map eBit) j).inputPos
    by_cases he : (run d (w.map eBit) j).inputPos = w.length + 1
    · have hnone : (inputSymbol (w.map eBit) (w.length + 1)).isSome = false := by
        simp [inputSymbol]
      simp only [he, hnone, Nat.add_eq_zero_iff, one_ne_zero, and_false, Bool.false_eq_true,
        or_self, ↓reduceIte]
      omega
    · have hs : (run d (w.map eBit) j).inputPos = 0 ∨
          (inputSymbol (w.map eBit) (run d (w.map eBit) j).inputPos).isSome = true := by
        rw [isSome_inputSymbol]; simp only [List.length_map]; omega
      simp only [hs, ↓reduceIte]
      omega

private theorem clear_reg {K : ℕ} (V N : Fin K) (hVN : V ≠ N) (v n x : List Bool) (p : ℕ) :
    TransformsWordsAt ((clearWork Bool).extendTapes (tapeEmb N)).freezeInput x p p
      (registers V N v n) (Function.update (fun _ => []) V v) [] (3 * (n.length + 1))
      (n.length + 1 + K) := by
  apply TransformsWords.freezeInput
  apply (transformsTapes_clearWork_tapeEmb N n).words (fun _ => by simp [registers])
  rintro _ _ _ ⟨rfl, rfl⟩
  refine ⟨?_, rfl⟩
  funext i; by_cases hi : i = N <;> simp [registers, Function.update_apply, hi, hVN.symm]

private theorem write_reg {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInSpaceWithOutput f encA encB fun a => (encA a).length) :
    ∃ k, ∀ K ≥ k, ∀ V N : Fin K, V ≠ N →
      ∃ (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (c : ℕ),
        ∀ a x p, ∃ t, TransformsWordsAt tm x p p (Function.update (fun _ => []) V (encA a))
          (registers V N (encA a) (encB (f a))) [] t (c * ((encA a).length + 1)) := by
  obtain ⟨k, hk⟩ := hf.exists_writeWork
  refine ⟨k, fun K hK V N hVN => ?_⟩
  obtain ⟨S, hS, tm, time, c, ht⟩ := hk K hK V N hVN
  exact ⟨S, hS, tm.freezeInput, c, fun a x p => ⟨time a,
    ((ht a).words (fun _ => rfl) (fun _ _ _ h => h)).freezeInput x p⟩⟩

private theorem move_reg {K : ℕ} (V N : Fin K) (v : List Bool) (d : Desc) (pre w : List Bool)
    (j : ℕ) :
    let m := (snapshot d (w.map eBit) (j + 1)).move
    let ws := registers V N v (encSign m)
    TransformsWordsAt (MultiTapeTM.moveInput.extendTapes (tapeEmb N)) (pre ++ w)
      (pre.length + (run d (w.map eBit) j).inputPos)
      (pre.length + (run d (w.map eBit) (j + 1)).inputPos) ws ws [] 1 (1 + (K - 1)) := by
  dsimp only
  rintro _ p _ out ⟨rfl, hp, rfl⟩
  let ws₀ := registers V N v (encSign (snapshot d (w.map eBit) (j + 1)).move)
  obtain ⟨p', _, _, hr, ⟨_, ⟨hp', rfl, rfl⟩, rfl⟩, hs⟩ :=
    (transformsTapesAt_moveInput.tapeEmb (k := K) N) (pre ++ w) p ws₀ out trivial
  have hmv : moveOfCell (encSign (snapshot d (w.map eBit) (j + 1)).move).head? =
      (snapshot d (w.map eBit) (j + 1)).move := by
    cases (snapshot d (w.map eBit) (j + 1)).move <;> rfl
  refine ⟨p', ws₀, [], by simpa only [Function.update_eq_self] using hr, ⟨rfl, ?_, rfl, rfl⟩, hs⟩
  rw [hp', show p = ⟨pre.length + (run d (w.map eBit) j).inputPos,
    by have := run_inputPos_le d w j; simp only [List.length_append]; omega⟩ from Fin.ext hp]
  simpa only [ws₀, registers, Function.update_self, hmv] using
    moveInputPos_prefix_add_eq d pre w j

private theorem probe_reg {K : ℕ} (V N : Fin K) (hVN : V ≠ N) (e : Fin 2 ↪ Fin K)
    (e₀ : e 0 = N) (e₁ : e 1 = V) (d : Desc) (pre w : List Bool) (hL : 0 < pre.length) (j : ℕ) :
    let x := w.map eBit
    let p := pre.length + (run d x j).inputPos
    let v := eStored (snapshot d x j)
    let budget := encUnary pre.length
    TransformsWordsAt (binaryProbe.appendOutput.extendTapes e) (pre ++ w) p p
      (registers V N v budget) (registers V N (eRequest (request d x j)) budget) []
      ((v.length + 1) + ((2 * pre.length + 5) + ((v ++ eObservation
        (observation x (run d x j).inputPos (descLen d + 1))).length + 2)))
      (((v.length + 2 + 1) + (((pre.length + 2) + ((v ++ eObservation
        (observation x (run d x j).inputPos (descLen d + 1))).length + 1)) +
        ((v ++ eObservation (observation x (run d x j).inputPos (descLen d + 1))).length +
          3 + 1))) + (K - 2)) := by
  have ht := (transformsWordsAt_binaryProbe (d := d) (run_inputPos_le d w j) hL).appendOutput
    (eStored (snapshot d (w.map eBit) j))
  have reg (v n : List Bool) (i : Fin 2) :
      registers V N v n (e i) = Fin.snoc (α := fun _ => List Bool) (fun _ : Fin 1 => n) v i := by
    fin_cases i
    · change registers V N v n (e 0) = n; simp [e₀, registers]
    · change registers V N v n (e 1) = v; simp [e₁, registers, hVN]
  refine ht.extendTapes e (reg _ _) ?_ fun i hi => ?_
  · rw [show eStored (snapshot d (w.map eBit) j) ++
        eObservation (observation (w.map eBit) (run d (w.map eBit) j).inputPos (descLen d + 1)) =
        eRequest (request d (w.map eBit) j) by
      simp [request, eRequest_apply, eStored, encProd_apply]]
    exact reg _ _
  · simp [registers, Function.update_apply, show i ≠ V from fun he => hi ⟨1, e₁.trans he.symm⟩]

private theorem prefixed_binary_round_space_le {Lc Uc Mc Gc a K : ℕ} (prefixOf : Desc → List Bool)
    (ha : ∀ d, (prefixOf d).length ≤ a * (descLen d + 1)) (d : Desc) (w : List Bool) (j : ℕ) :
    let x := w.map eBit
    let wv (n : ℕ) := eStored (snapshot d x n)
    let q := eRequest (request d x j)
    let mark := encBool (run d x j).state.isSome
    let dir := encSign (snapshot d x (j + 1)).move
    let obs := eObservation (observation x (run d x j).inputPos (descLen d + 1))
    mark.length + 1 + K + (Lc * ((wv j).length + 1) +
      (((wv j).length + 2 + 1 + ((prefixOf d).length + 2 + ((wv j ++ obs).length + 1) +
        ((wv j ++ obs).length + 3 + 1)) + (K - 2)) +
      ((encUnary (prefixOf d).length).length + 1 + K + (Uc * (q.length + 1) +
        (Mc * ((wv (j + 1)).length + 1) + (1 + (K - 1) + (dir.length + 1 + K +
          Gc * ((wv (j + 1)).length + 1)))))))) ≤
      3000 * (Lc + Uc + Mc + Gc + a + K + 4) * spaceWeight d x (j + 1) := by
  dsimp only
  let x := w.map eBit; let B := spaceWeight d x (j + 1)
  have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hq : (eRequest (request d x j)).length ≤ 256 * B :=
    (length_request_le d x j).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (simSpace_mono d x (Nat.le_succ j)) 1)))
  have hw : (eStored (snapshot d x j)).length ≤ 256 * B :=
    (length_stored_le_request d x j).trans hq
  have hn : (eStored (snapshot d x (j + 1))).length ≤ 256 * B :=
    (length_stored_le_request d x _).trans (length_request_le d x _)
  have hobs : (eStored (snapshot d x j) ++
      eObservation (observation x (run d x j).inputPos (descLen d + 1))).length =
      (eRequest (request d x j)).length := by
    simp [request, eRequest_apply, eStored, encProd_apply]
  have hd : (encSign (snapshot d x (j + 1)).move).length ≤ 1 := by
    cases (snapshot d x (j + 1)).move <;> decide
  have hplen : (prefixOf d).length ≤ a * B :=
    (ha d).trans (Nat.mul_le_mul_left a (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  simp only [encUnary_apply, List.length_replicate, encBool_apply, List.length_singleton]
  rw [hobs]
  nlinarith [Nat.mul_le_mul_left Lc (show (eStored (snapshot d x j)).length + 1 ≤ 257 * B by omega),
    Nat.mul_le_mul_left Uc (show (eRequest (request d x j)).length + 1 ≤ 257 * B by omega),
    Nat.mul_le_mul_left Mc (show (eStored (snapshot d x (j + 1))).length + 1 ≤ 257 * B by omega),
    Nat.mul_le_mul_left Gc (show (eStored (snapshot d x (j + 1))).length + 1 ≤ 257 * B by omega),
    Nat.le_mul_of_pos_right K hB, Nat.sub_le K 1, Nat.sub_le K 2]

/-- One verified simulation round of `d` on a prefixed binary input `prefixOf d ++ w` using a
space-bounded prefix-length oracle, advancing the checkpoint and emitting the next output bit in
space `O((descLen d + 1) * (simSpace d (w.map eBit) (j + 1) + 1))`. -/
theorem exists_prefixed_binary_round (prefixOf : Desc → List Bool)
    (hpos : ∀ d, 0 < (prefixOf d).length)
    (hlen_le : ∃ a, ∀ d, (prefixOf d).length ≤ a * (descLen d + 1))
    (hlen_space : ComputableInSpaceWithOutput (fun c : Cache => (prefixOf c.desc).length)
      eStored encUnary fun c => (eStored c).length) :
    ∃ k, ∀ K ≥ k, ∀ V N F : Fin K, V ≠ N → V ≠ F → N ≠ F →
      ∃ (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (c : ℕ),
        ∀ d w j, ∃ t, TransformsWordsAt tm (prefixOf d ++ w)
          ((prefixOf d).length + (run d (w.map eBit) j).inputPos)
          ((prefixOf d).length + (run d (w.map eBit) (j + 1)).inputPos)
          (checkpointWords V N d (w.map eBit) j) (checkpointWords V N d (w.map eBit) (j + 1))
          ((step d (w.map eBit) (run d (w.map eBit) j)).2.elim [] fun n => [n != 0])
          t (c * spaceWeight d (w.map eBit) (j + 1)) := by
  obtain ⟨a, ha⟩ := hlen_le
  obtain ⟨kl, hlen⟩ := write_reg hlen_space
  obtain ⟨ku, hup⟩ := ComputableInSpaceWithOutput.exists_replaceWork update_space emitBit_space
  obtain ⟨km, hmove⟩ := write_reg move_space
  obtain ⟨kf, hflag⟩ := write_reg continue_space
  refine ⟨kl + ku + km + kf + 2, fun K hK V N F hVN hVF hNF => ?_⟩
  obtain ⟨SL, _, plen, Lc, hl⟩ := hlen K (by omega) V N hVN
  obtain ⟨SU, _, upd, _, Uc, hu⟩ := hup K (by omega) V N F hVN hVF hNF
  obtain ⟨SM, _, mov, Mc, hm⟩ := hmove K (by omega) V N hVN
  obtain ⟨SF, _, flag, Gc, hg⟩ := hflag K (by omega) V N hVN
  obtain ⟨e, e₀, e₁⟩ := Fin.exists_embedding_eq₂ (show 2 ≤ K by omega)
    (show (0 : Fin 2) ≠ 1 by decide) hVN.symm
  let clear := ((clearWork Bool).extendTapes (tapeEmb N)).freezeInput
  let moveHead := MultiTapeTM.moveInput.extendTapes (tapeEmb N)
  let tm := clear.seq (plen.seq ((binaryProbe.appendOutput.extendTapes e).seq (clear.seq
    (upd.freezeInput.seq (mov.seq (moveHead.seq (clear.seq flag)))))))
  refine ⟨_, inferInstance, tm, 3000 * (Lc + Uc + Mc + Gc + a + K + 4), fun d w j => ?_⟩
  let x := w.map eBit; let inp := prefixOf d ++ w
  let p (n : ℕ) := (prefixOf d).length + (run d x n).inputPos
  let wv (n : ℕ) := eStored (snapshot d x n)
  have h₁ := clear_reg V N hVN (wv j) (encBool (run d x j).state.isSome) inp (p j)
  obtain ⟨_, h₂⟩ := hl (snapshot d x j) inp (p j)
  have h₃ := probe_reg V N hVN e e₀ e₁ d (prefixOf d) w (hpos d) j
  have h₄ := clear_reg V N hVN (eRequest (request d x j)) (encUnary (prefixOf d).length) inp (p j)
  have h₅ := (hu (request d x j)).freezeInput inp (p j)
  rw [update_request, emitBit_request] at h₅
  obtain ⟨_, h₆⟩ := hm (snapshot d x (j + 1)) inp (p j)
  have h₇ := move_reg V N (wv (j + 1)) d (prefixOf d) w j
  have h₈ := clear_reg V N hVN (wv (j + 1)) (encSign (snapshot d x (j + 1)).move) inp (p (j + 1))
  obtain ⟨_, h₉⟩ := hg (snapshot d x (j + 1)) inp (p (j + 1))
  have h := h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq (h₆.seq (h₇.seq (h₈.seq h₉)))))))
  exact ⟨_, (h.congr rfl rfl rfl rfl (by simp [x])).mono le_rfl
    (prefixed_binary_round_space_le prefixOf ha d w j)⟩

/-- Initialization machine for a prefixed binary input `prefixOf d ++ w`: reads `eDesc d` using
`reader` and initializes the checkpoint registers in space `O(descLen d + 1)`. -/
theorem exists_prefixed_binary_init (prefixOf : Desc → List Bool)
    {Q : Type} [Finite Q] (reader : InputReader Bool Q)
    (hread : ∀ d w, reader.read reader.q₀ (prefixOf d ++ w) = (eDesc d, (prefixOf d).length)) :
    ∃ k, ∀ K ≥ k, ∀ V N F : Fin K, V ≠ N → V ≠ F → N ≠ F →
      ∃ (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (time : Desc → ℕ) (c : ℕ),
        ∀ d w, TransformsWordsAt tm (prefixOf d ++ w) 1 ((prefixOf d).length + 1)
          (fun _ => []) (checkpointWords V N d (w.map eBit) 0) [] (time d)
          (c * (descLen d + 1)) := by
  obtain ⟨kU, hU⟩ := ComputableInSpaceWithOutput.exists_replaceWork initCache_space
    (ComputableInSpaceWithOutput.budget_const ([] : List Bool))
  obtain ⟨kF, hF⟩ := continue_space.exists_writeWork
  obtain ⟨b, hb⟩ := initCache_space.length_le
  refine ⟨max kU kF, fun K hK V N F hVN hVF hNF => ?_⟩
  obtain ⟨SU, _, upd, tU, u, hu⟩ := hU K (by omega) V N F hVN hVF hNF
  obtain ⟨SF, _, flag, tF, f, hf⟩ := hF K (by omega) V N hVN
  let tm := (appendRead reader V).seq (upd.freezeInput.seq flag.freezeInput)
  refine ⟨_, inferInstance, tm,
    fun d => 1 + (((prefixOf d).length + 1) + (descLen d + 2)) + (tU d + tF (initCache d)),
    u + f * (b + 1) + K + 3, fun d w => ?_⟩
  let inp := prefixOf d ++ w
  have hr : TransformsWordsAt (appendRead reader V) inp 1 ((prefixOf d).length + 1)
      (fun _ => []) (Function.update (fun _ => []) V (eDesc d)) []
      (1 + (((prefixOf d).length + 1) + (descLen d + 2))) (descLen d + 2 + (K - 1)) := by
    have h := (transformsTapesAt_appendRead reader V inp ⟨1, by simp⟩ (by simp) []).wordsAt
      (p := 1) (p' := (prefixOf d).length + 1) (ws := fun _ => [])
      (ws' := Function.update (fun _ => []) V (eDesc d)) (e := [])
      (fun _ hq => ⟨rfl, hq, rfl⟩) (fun _ _ _ _ _ hq => by
        simpa only [inp, Nat.sub_self, List.drop_zero, hread d w, List.nil_append, Nat.add_comm 1]
          using hq)
    simpa only [inp, Nat.sub_self, List.drop_zero, hread d w, List.nil_append, List.length_nil,
      Nat.zero_add, descLen] using h
  have hi := (hu d).freezeInput inp ((prefixOf d).length + 1)
  have hflag := ((hf (initCache d)).words (fun _ => rfl) (fun _ _ _ h => h)).freezeInput inp
    ((prefixOf d).length + 1)
  refine ((hr.seq (hi.seq hflag)).congr rfl rfl rfl rfl (by simp)).mono le_rfl ?_
  have hsize : (eStored (initCache d)).length ≤ b * (descLen d + 1) := hb d
  have hmul := Nat.mul_le_mul_left f (Nat.succ_le_succ hsize)
  simp only [Nat.succ_eq_add_one] at hmul
  nlinarith only [hmul, Nat.sub_le K 1, Nat.zero_le (f * descLen d), Nat.zero_le (K * descLen d)]

private theorem bin_output_succ (d : Desc) (x : List ℕ) (j : ℕ) :
    (simulate d x (j + 1)).1.map (· != 0) = (simulate d x j).1.map (· != 0) ++
      ((step d x (run d x j)).2.elim [] fun n => [n != 0]) := by
  simp only [simulate, stepOut_iterate_succ, List.map_append]
  cases (step d x (run d x j)).2 <;> simp

private theorem binary_confined_loop {K : ℕ} {SR : Type} (V N : Fin K)
    (body : MultiTapeTM K Bool SR)
    (b : ℕ) (prefixOf : Desc → List Bool)
    (hround : ∀ d w j, ∃ t, TransformsWordsAt body (prefixOf d ++ w)
      ((prefixOf d).length + (run d (w.map eBit) j).inputPos)
      ((prefixOf d).length + (run d (w.map eBit) (j + 1)).inputPos)
      (checkpointWords V N d (w.map eBit) j) (checkpointWords V N d (w.map eBit) (j + 1))
      ((step d (w.map eBit) (run d (w.map eBit) j)).2.elim [] fun n => [n != 0])
      t (b * spaceWeight d (w.map eBit) (j + 1)))
    (d : Desc) (w : List Bool) (j : ℕ) (live : ∀ n < j, (simulate d (w.map eBit) n).2 = false) :
    let x := w.map eBit; let I := prefixOf d ++ w
    let pos (n : ℕ) : Fin (I.length + 2) := ⟨(prefixOf d).length + (run d x n).inputPos,
      by have := run_inputPos_le d w n; simp only [I, x, List.length_append]; omega⟩
    ∃ v ≥ j, ConfinedRun (whileCond (continueTest N) body)
      (wordsCfgAt I (pos 0) (some (.inr ())) (checkpointWords V N d x 0) [])
      (wordsCfgAt I (pos j) (some (.inr ())) (checkpointWords V N d x j)
        ((simulate d x j).1.map (· != 0))) v (b * spaceWeight d x j) := by
  let x := w.map eBit; let I := prefixOf d ++ w
  let pos (n : ℕ) : Fin (I.length + 2) := ⟨(prefixOf d).length + (run d x n).inputPos,
    by have := run_inputPos_le d w n; simp only [I, x, List.length_append]; omega⟩
  refine confined_loop_of_round V N body b d x I pos
    (fun n => (simulate d x n).1.map (· != 0))
    (fun n => (step d x (run d x n)).2.elim [] fun m => [m != 0])
    rfl (bin_output_succ d x) (hround d w) j fun n hn => ?_
  have hl := live n hn
  change (run d x n).state.isNone = false at hl
  cases h : (run d x n).state <;> simp_all

/-- General prefixed binary-input physical space interpreter construction: any prefix encoding
`prefixOf` with a finite-state `InputReader` and linear space-computable prefix length admits one
fixed binary `MultiTapeTM` satisfying `RealizesBinarySpacePrefixes`. -/
theorem exists_prefixed_binary_space_interpreter (prefixOf : Desc → List Bool)
    {Q : Type} [Finite Q] (reader : InputReader Bool Q)
    (hpos : ∀ d, 0 < (prefixOf d).length)
    (hread : ∀ d w, reader.read reader.q₀ (prefixOf d ++ w) = (eDesc d, (prefixOf d).length))
    (hlen_le : ∃ a, ∀ d, (prefixOf d).length ≤ a * (descLen d + 1))
    (hlen_space : ComputableInSpaceWithOutput (fun c : Cache => (prefixOf c.desc).length)
      eStored encUnary fun c => (eStored c).length) :
    ∃ (K : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (C : ℕ),
      RealizesBinarySpacePrefixes tm prefixOf C := by
  obtain ⟨kI, hI⟩ := exists_prefixed_binary_init prefixOf reader hread
  obtain ⟨kR, hR⟩ := exists_prefixed_binary_round prefixOf hpos hlen_le hlen_space
  let K := kI + kR + 3
  let V : Fin K := ⟨0, by dsimp [K]; omega⟩
  let N : Fin K := ⟨1, by dsimp [K]; omega⟩
  let F : Fin K := ⟨2, by dsimp [K]; omega⟩
  obtain ⟨SI, _, prep, startupTime, a, hi⟩ :=
    hI K (by dsimp [K]; omega) V N F (by simp [V, N]) (by simp [V, F]) (by simp [N, F])
  obtain ⟨SR, _, body, b, hb⟩ :=
    hR K (by dsimp [K]; omega) V N F (by simp [V, N]) (by simp [V, F]) (by simp [N, F])
  let loop := whileCond (continueTest N) body
  refine ⟨K, _, inferInstance, prep.seq loop, a + 2 * K * b + 3 * K, fun d w j live => ?_⟩
  let x := w.map eBit; let I := prefixOf d ++ w
  let pos (n : ℕ) : Fin (I.length + 2) := ⟨(prefixOf d).length + (run d x n).inputPos,
    by have := run_inputPos_le d w n; simp only [I, x, List.length_append]; omega⟩
  let words (n : ℕ) := checkpointWords V N d x n
  let start := prep.initCfg I
  obtain ⟨pi, _, _, hrun, ⟨_, hp, rfl, rfl⟩, hspace⟩ :=
    hi d w I (1 : Fin (I.length + 2)) (fun _ => []) [] ⟨rfl, rfl, rfl⟩
  obtain rfl : pi = pos 0 := Fin.ext hp
  have hstart : start = wordsCfgAt I 1 (some prep.q₀) (fun _ => []) [] := prep.initCfg_eq_wordsCfg _
  obtain ⟨u, hu, hhalt⟩ := exists_haltsAt (tm := prep) (cfg := start)
    (show (prep.runFrom start (startupTime d)).Halted from (hstart ▸ hrun) ▸ rfl)
  have hentry : prep.runFrom start u = wordsCfgAt I (pos 0) none (words 0) [] :=
    (hhalt.runFrom_eq hu).symm.trans (hstart ▸ hrun)
  obtain ⟨v, hv, hc⟩ := binary_confined_loop V N body b prefixOf hb d w j live
  let entry : Cfg K Bool (SR ⊕ Unit) I := wordsCfgAt I (pos 0) (some (.inr ())) (words 0) []
  have hcheck : loop.runFrom entry (v + 1) = wordsCfgAt I (pos j)
      (if (run d x j).state.isSome then some (.inl body.q₀) else none) (words j)
      ((simulate d x j).1.map (· != 0)) := by
    rw [runFrom_succ, hc.reaches]; change (whileCond _ _).step (wordsCfgAt _ _ _ _ _) = _
    rw [WhileCond.step_check]; congr 2
  have hsLoop : (MultiTapeNTM.RunPath.ofDeterministic loop entry (v + 1)).space ≤
      2 * K * (b * spaceWeight d x j) + K + 2 * K :=
    (space_add_le _ _ _).trans (Nat.add_le_add (space_le_of_visited_subset_Icc _ _ hc.confined)
      ((MultiTapeNTM.RunPath.space_le_mul_time_add_one _).trans_eq (Nat.mul_comm K 2)))
  have hfinal := hhalt.runFrom_seq (tm₁ := loop) (v + 1)
  rw [hentry] at hfinal
  change (prep.seq loop).runFrom ((prep.seq loop).initCfg I) (u + (v + 1)) =
    (loop.runFrom entry (v + 1)).mapState _ at hfinal
  rw [hcheck] at hfinal
  refine ⟨u + (v + 1), by omega, by rw [hfinal]; rfl, ?_, ?_⟩
  · rw [hfinal]
    change (Option.map Sum.inr _).isNone = (run d x j).state.isNone
    cases (run d x j).state <;> simp
  · have hs := hhalt.space_seq_prefix_le loop (v + 1); rw [hentry] at hs
    refine hs.trans ((Nat.add_le_add ((space_mono prep _ hu).trans (hstart ▸ hspace)) hsLoop).trans
      ?_)
    have hB : 1 ≤ spaceWeight d x j := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hD : descLen d + 1 ≤ spaceWeight d x j := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change _ ≤ (a + 2 * K * b + 3 * K) * spaceWeight d x j
    nlinarith [Nat.mul_le_mul_left a hD, Nat.le_mul_of_pos_right K hB]

/-! ### Unconditional and conditional binary-input space interpreters -/

private theorem delimit_len_space :
    ComputableInSpaceWithOutput (fun c : Cache => (delimit (eDesc c.desc)).length)
      eStored encUnary fun c => (eStored c).length := by
  have hcap := capacity_space
  have hdec : ComputableInSpaceWithOutput (fun c : Cache => descLen c.desc) eStored encUnary
      fun c => (eStored c).length :=
    ComputableInSpaceWithOutput.budget_comp_linear
      (ComputableInSpaceWithOutput.of_inO (ComputableInOWithOutput.lengthUnary.comp_enc eDesc))
      (eCache_desc_budget (ComputableInSpaceWithOutput.of_inO
        (.of_linear (ComputableInDegree.of_undelimit (f := id) fun _ => by simp))))
  refine (hdec.append hcap (g := fun c : Cache => (delimit (eDesc c.desc)).length) fun c => by
    simp only [length_delimit, encUnary_apply, ← List.replicate_add]
    congr 1; change 2 * descLen c.desc + 1 = _; omega).weaken
    ⟨2, fun c => by dsimp only; omega⟩

/-- One fixed finite-state binary multi-tape Turing machine directly interprets every
`delimit (eDesc d) ++ w`, streaming `(simulate d (w.map eBit) j).1.map (· != 0)` at every live
prefix `j` within physical visited work space
`O((descLen d + 1) * (simSpace d (w.map eBit) j + 1))`. -/
theorem exists_binary_space_interpreter :
    ∃ (K : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (C : ℕ),
      RealizesBinarySpacePrefixes tm (fun d => delimit (eDesc d)) C :=
  exists_prefixed_binary_space_interpreter (fun d => delimit (eDesc d)) frameValueReader
    (fun d => by simp) (fun d w => read_frameValueReader (eDesc d) w)
    ⟨2, fun d => by rw [length_delimit]; change 2 * descLen d + 1 ≤ _; omega⟩ delimit_len_space

private def doubledFrameValueReader : InputReader Bool (Fin 4) where
  q₀ := 0
  step
    | 0, true => (some 1, none)
    | 0, false => (none, none)
    | 1, true => (some 2, none)
    | 1, false => (none, none)
    | 2, true => (some 3, none)
    | 2, false => (none, none)
    | 3, bit => (some 0, some bit)

private theorem read_doubledFrameValueReader (word rest : List Bool) :
    doubledFrameValueReader.read 0 (doubled (delimit word) ++ rest) =
      (word, (doubled (delimit word)).length) := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    rw [delimit_cons, doubled_cons, doubled_cons, List.cons_append, List.cons_append,
      List.cons_append, List.cons_append,
      doubledFrameValueReader.read_cons_of_some (q' := 1) _ rfl,
      doubledFrameValueReader.read_cons_of_some (q' := 2) _ rfl,
      doubledFrameValueReader.read_cons_of_some (q' := 3) _ rfl,
      doubledFrameValueReader.read_cons_of_some (q' := 0) _ rfl, ih]
    simp [doubledFrameValueReader, Nat.add_assoc]

private theorem doubled_delimit_len_space :
    ComputableInSpaceWithOutput (fun c : Cache => (doubled (delimit (eDesc c.desc))).length)
      eStored encUnary fun c => (eStored c).length :=
  (delimit_len_space.append delimit_len_space
    (g := fun c : Cache => (doubled (delimit (eDesc c.desc))).length) fun c => by
      have hlen :
          (doubled (delimit (eDesc c.desc))).length = 2 * (delimit (eDesc c.desc)).length := by
        have h := length_delimit (delimit (eDesc c.desc))
        rw [delimit_eq_doubled, List.length_append, List.length_singleton] at h
        omega
      simp only [hlen, encUnary_apply, ← List.replicate_add]
      congr 1; omega).weaken ⟨2, fun c => by dsimp only; omega⟩

/-- One fixed finite-state binary multi-tape Turing machine directly interprets every conditional
input `doubled (delimit (eDesc d)) ++ z` (which equals
`encProd encBits encBits (delimit (eDesc d) ++ w, y)` when `z = encProd encBits encBits (w, y)`),
streaming `(simulate d (z.map eBit) j).1.map (· != 0)` within physical visited work space
`O((descLen d + 1) * (simSpace d (z.map eBit) j + 1))`. -/
theorem exists_cond_binary_space_interpreter :
    ∃ (K : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (C : ℕ),
      RealizesBinarySpacePrefixes tm (fun d => doubled (delimit (eDesc d))) C :=
  exists_prefixed_binary_space_interpreter (fun d => doubled (delimit (eDesc d)))
    doubledFrameValueReader
    (fun d => by simp [doubled, delimit_eq])
    (fun d w => read_doubledFrameValueReader (eDesc d) w)
    ⟨4, fun d => by
      have h := length_delimit (delimit (eDesc d))
      rw [delimit_eq_doubled, List.length_append, List.length_singleton, length_delimit] at h
      change _ ≤ 4 * ((eDesc d).length + 1); omega⟩
    doubled_delimit_len_space

/-- Once a deterministic multi-tape Turing machine has halted by step `t'`, its visited work space
at any step `m` is bounded by its visited work space at step `t'`. -/
theorem space_ofDeterministic_le_of_halted {K : ℕ} {S : Type*} (tm : MultiTapeTM K Bool S)
    {input : List Bool} {t' : ℕ} (hhalt : (tm.runFrom (tm.initCfg input) t').Halted) (m : ℕ) :
    (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) m).space ≤
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t').space := by
  rcases le_or_gt m t' with hle | hgt
  · exact space_mono tm _ hle
  · refine Finset.sum_le_sum fun i _ => spaceUsedByTape_le_card _ fun k hk => ?_
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic]
    rcases le_or_gt k t' with hkt | hkt
    · exact ⟨k, hkt, rfl⟩
    · exact ⟨t', le_rfl, congrArg (fun c => c.workTapePos i)
        (runFrom_eq_of_halt tm _ hkt.le hhalt).symm⟩

/-- On any halting run of `d` on `w.map eBit` within `t` steps, a binary space interpreter halts
with output `(simulate d (w.map eBit) t).1.map (· != 0)` within physical visited work space
`C * ((descLen d + 1) * (simSpace d (w.map eBit) t + 1))`. -/
theorem RealizesBinarySpacePrefixes.computes_of_simulate {K : ℕ} {S : Type}
    {tm : MultiTapeTM K Bool S} {prefixOf : Desc → List Bool} {C : ℕ}
    (h : RealizesBinarySpacePrefixes tm prefixOf C) {d : Desc} {w : List Bool} {t : ℕ}
    {out : List ℕ} (hsim : simulate d (w.map eBit) t = (out, true)) :
    ∃ t' : ℕ, tm.ComputesInTimeAndSpace (prefixOf d ++ w) (out.map (· != 0)) t'
      (C * ((descLen d + 1) * (simSpace d (w.map eBit) t + 1))) := by
  classical
  have hex : ∃ n, (simulate d (w.map eBit) n).2 = true := ⟨t, by rw [hsim]⟩
  let j := Nat.find hex
  have hj_halt : (simulate d (w.map eBit) j).2 = true := Nat.find_spec hex
  have hj_le : j ≤ t := Nat.find_min' hex (by rw [hsim])
  have hj_eq : simulate d (w.map eBit) j = (out, true) :=
    (universal_eq_of_snd d (w.map eBit) hj_halt hj_le).symm.trans hsim
  obtain ⟨t', _, hout, hst, hsp⟩ := h d w j fun n hn =>
    Bool.eq_false_of_not_eq_true (Nat.find_min hex hn)
  have hhalted : (tm.runFrom (tm.initCfg (prefixOf d ++ w)) t').Halted :=
    Option.isNone_iff_eq_none.mp (hst.trans hj_halt)
  have hout' : (tm.runFrom (tm.initCfg (prefixOf d ++ w)) t').output = out.map (· != 0) := by
    simpa only [hj_eq] using hout
  refine ⟨t', ⟨t', hhalted, hout'⟩, MultiTapeTM.runsInTime_iff_halted.mpr hhalted,
    MultiTapeTM.runsInSpace_iff.mpr fun m => ?_⟩
  exact (space_ofDeterministic_le_of_halted tm hhalted m).trans
    (hsp.trans (Nat.mul_le_mul_left C
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (simSpace_mono d _ hj_le) 1))))

end Turing.MultiTapeTM.Universal
