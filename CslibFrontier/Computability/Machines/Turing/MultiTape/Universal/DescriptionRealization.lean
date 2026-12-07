/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputHead
import Mathlib.Data.List.GetD

/-!
# Finite native machines from concrete descriptions

A concrete description supplies a finite native transition function on its declared number of
work tapes. The native machine uses the first matching row. A missing row halts with no further
effects. Missing work-tape actions leave their tapes unchanged and surplus actions have no effect.

The source-dependent input representation clips each number at one more than the description
length. No row can match this cutoff. Every prefix agrees with the original description on the
original natural-number input. Clipping specifies the abstract native input word.

## Main definitions

* `Turing.MultiTapeTM.Universal.Desc.nativeMachine`: the finite native realization.
* `Turing.MultiTapeTM.Universal.Desc.nativeInput`: the clipped native input word.

## Main results

* `Turing.MultiTapeTM.Universal.Desc.native_run`: exact configuration correspondence.
* `Turing.MultiTapeTM.Universal.Desc.native_simulate`: output and halting at each prefix.
* `Turing.MultiTapeTM.Universal.Desc.hennieStearns_halted_prefix`: the two-work-tape simulation
  applied to a halting prefix of a concrete description.
-/

public section

namespace Turing.MultiTapeTM.Universal

/-- Interpret a number in the native alphabet, using `descLen d + 1` for all oversized
input symbols. This last value misses every description row. -/
@[expose] def Desc.nativeSymbol (d : Desc) (v : ℕ) : Fin (descLen d + 2) :=
  ⟨min (descLen d + 1) v, (min_le_left _ _).trans_lt (Nat.lt_succ_self _)⟩

/-- The word supplied to the source-dependent native machine. The order and length agree with the
original input and every oversized symbol is replaced by the cutoff symbol. -/
@[expose] def Desc.nativeInput (d : Desc) (x : List ℕ) : List (Fin (descLen d + 2)) :=
  x.map d.nativeSymbol

private def workAction (a : Act) (i : ℕ) : TapeAct := a.workTapes.getD i (none, 0)

private def nativeAction (d : Desc) (a : Act) :
    Action d.tapes (Fin (descLen d + 2)) (Fin (descLen d + 2)) where
  inputTape := a.inputTape
  workTapes i := ((workAction a i).1.map (Option.map d.nativeSymbol), (workAction a i).2)
  output := a.output.map d.nativeSymbol
  state := a.state.map d.nativeSymbol

/-- The native machine with the description's number of work tapes, and finite state and symbol
types bounded by the length of its unary description. It uses the original transition lookup
order and halts on a missing key. -/
def Desc.nativeMachine (d : Desc) :
    MultiTapeTM d.tapes (Fin (descLen d + 2)) (Fin (descLen d + 2)) :=
  ofTr (d.nativeSymbol d.q₀) fun q inp work =>
    match d.table.find? (·.1 = key q.val (inp.map Fin.val) (Option.map Fin.val ∘ work)) with
    | none => Action.idle none
    | some entry => nativeAction d entry.2

private def numericAction (k : ℕ) (a : Act) : Action k ℕ ℕ :=
  ⟨a.inputTape, fun i => workAction a i, a.output, a.state⟩

private lemma nativeSymbol_val {d : Desc} {v : ℕ} (h : v ≤ descLen d) :
    (d.nativeSymbol v).val = v :=
  min_eq_right (h.trans (Nat.le_succ _))

private lemma map_nativeSymbol {d : Desc} (v : Option ℕ) (h : v.getD 0 ≤ descLen d) :
    (v.map d.nativeSymbol).map Fin.valEmbedding = v := by
  cases v with
  | none => rfl
  | some v => exact congrArg some (nativeSymbol_val h)

private lemma workAction_write_le {d : Desc} {e : Key × Act} (he : e ∈ d.table) (i : ℕ) :
    ((workAction e.2 i).1.getD none).getD 0 ≤ descLen d := by
  by_cases hi : i < e.2.workTapes.length
  · rw [workAction, List.getD_eq_getElem _ _ hi]
    exact write_le he (List.getElem_mem hi)
  · rw [workAction, List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

private lemma map_nativeAction {d : Desc} {e : Key × Act} (he : e ∈ d.table) :
    (nativeAction d e.2).map Fin.valEmbedding Fin.valEmbedding = numericAction d.tapes e.2 := by
  simp only [Action.map, nativeAction, numericAction, Action.mk.injEq, true_and]
  refine ⟨funext fun i => ?_, map_nativeSymbol _ (output_le he), map_nativeSymbol _ (state_le he)⟩
  have h := workAction_write_le he i
  generalize workAction e.2 i = a at h ⊢
  rcases a with ⟨_ | o, m⟩
  · rfl
  · change (some ((o.map d.nativeSymbol).map Fin.valEmbedding), m) = (some o, m)
    rw [map_nativeSymbol o h]

private lemma applyTapes_pad (ts : List Tape) (as : List TapeAct) :
    applyTapes ts (List.ofFn fun i : Fin ts.length => as.getD i (none, 0)) = applyTapes ts as := by
  induction ts generalizing as with
  | nil => rfl
  | cons t ts ih =>
    cases as with
    | nil =>
      simpa [List.ofFn_succ, applyTapes, Tape.apply_none_zero, applyTapes_nil_right] using
        congrArg (t :: ·) (ih [])
    | cons a as =>
      simpa [List.ofFn_succ, applyTapes, List.getD_cons_succ] using
        congrArg (t.apply a :: ·) (ih as)

private lemma numericAction_apply {k : ℕ} {x : List ℕ} {s : SCfg}
    (hs : s.WellShaped k x) (a : Act) :
    (Act.ofAction (numericAction k a)).apply x s = a.apply x s := by
  obtain ⟨q, p, ts⟩ := s
  have hts : ts.length = k := hs.length_workTapes
  subst k
  simp only [Act.apply, Act.ofAction, numericAction, workAction, applyTapes_pad]

private lemma step_clipInput (d : Desc) (x : List ℕ) (s : SCfg) :
    step d ((d.nativeInput x).map Fin.valEmbedding) s = step d x s := by
  rw [step_eq_stepWith, step_eq_stepWith]
  have hin : inputSymbol ((d.nativeInput x).map Fin.valEmbedding) s.inputPos =
      (inputSymbol x s.inputPos).map (min (descLen d + 1)) := by
    by_cases hp : s.inputPos = 0
    · simp [inputSymbol, hp]
    · simp [inputSymbol, hp, Desc.nativeInput, Desc.nativeSymbol, Function.comp_def]
  rw [hin]
  exact stepWith_clip d s _ _ (Nat.lt_succ_self _)

private lemma native_step (d : Desc) {x : List (Fin (descLen d + 2))}
    (c : Cfg d.tapes (Fin (descLen d + 2)) (Fin (descLen d + 2)) x)
    {s : SCfg} {out : List ℕ} (hs : s.WellShaped d.tapes (x.map Fin.valEmbedding))
    (hc : c.map Fin.valEmbedding Fin.valEmbedding = s.toCfg d.tapes (x.map Fin.valEmbedding) out) :
    let next := step d (x.map Fin.valEmbedding) s
    (d.nativeMachine.step c).map Fin.valEmbedding Fin.valEmbedding =
      next.1.toCfg d.tapes (x.map Fin.valEmbedding) (out ++ next.2.toList) ∧
      next.1.WellShaped d.tapes (x.map Fin.valEmbedding) := by
  cases hq : c.state with
  | none =>
    have hsq : s.state = none := by simpa [hq, SCfg.toCfg] using (congrArg Cfg.state hc).symm
    simpa [step, hsq, step_of_halt hq] using And.intro hc hs
  | some q =>
    have hsq : s.state = some q.val := by
      simpa [hq, SCfg.toCfg] using (congrArg Cfg.state hc).symm
    have hk : s.key (x.map Fin.valEmbedding) q.val =
        key q.val (c.inputSymbol.map Fin.val) (Option.map Fin.val ∘ c.workTapeSymbols) := by
      rw [key_toCfg hs out, ← hc, Cfg.inputSymbol_map]
      rfl
    simp only [step_of_state hq, Desc.nativeMachine, tr_ofTr, step, hsq, hk]
    cases he : d.table.find? (·.1 =
        key q.val (c.inputSymbol.map Fin.val) (Option.map Fin.val ∘ c.workTapeSymbols)) with
    | none =>
      have hm : ((Action.idle none).apply c).map Fin.valEmbedding Fin.valEmbedding =
          {c.map Fin.valEmbedding Fin.valEmbedding with state := none} := by
        rw [Action.apply_idle]
        rfl
      refine ⟨?_, ⟨hs.length_workTapes, hs.inputPos_le⟩⟩
      rw [hm, hc]
      simp [SCfg.toCfg]
    | some e =>
      rw [← Action.apply_map, hc, map_nativeAction (List.mem_of_find?_eq_some he)]
      have ha := toCfg_apply hs hsq out (numericAction d.tapes e.2)
      rw [numericAction_apply hs] at ha
      exact ⟨ha.1.symm, ha.2⟩

private lemma native_iterate (d : Desc) (x : List (Fin (descLen d + 2))) (n : ℕ) :
    let y := x.map Fin.valEmbedding
    let r := (stepOut d y)^[n] (init d, [])
    ((d.nativeMachine.runFrom (d.nativeMachine.initCfg x) n).map
      Fin.valEmbedding Fin.valEmbedding = r.1.toCfg d.tapes y r.2) ∧
    r.1.WellShaped d.tapes y := by
  induction n with
  | zero =>
    have h := toCfg_init (d := d) (k := d.tapes) (x := x.map Fin.valEmbedding) rfl
    refine ⟨?_, h.2⟩
    change (Cfg.init (d.nativeSymbol d.q₀) x : Cfg d.tapes _ _ x).map
      Fin.valEmbedding Fin.valEmbedding = (init d).toCfg d.tapes (x.map Fin.valEmbedding) []
    rw [Cfg.map_init, h.1]
    exact congrArg (fun q => Cfg.init q (x.map Fin.valEmbedding)) (nativeSymbol_val (q₀_le d))
  | succ n ih =>
    simpa only [runFrom_succ, Function.iterate_succ_apply', stepOut] using
      native_step d _ ih.2 ih.1

/-- For every original input and every prefix, the native run recovers the state, input-head
position, work tapes and heads, and output of the description. The two configurations are
compared over the clipped input word. -/
theorem Desc.native_run (d : Desc) (x : List ℕ) (n : ℕ) :
    (d.nativeMachine.runFrom (d.nativeMachine.initCfg (d.nativeInput x)) n).map
        Fin.valEmbedding Fin.valEmbedding =
      (run d x n).toCfg d.tapes ((d.nativeInput x).map Fin.valEmbedding) (simulate d x n).1 := by
  have h : stepOut d ((d.nativeInput x).map Fin.valEmbedding) = stepOut d x := by
    funext c
    simp only [stepOut, step_clipInput]
  simpa only [h, run, simulate] using (native_iterate d (d.nativeInput x) n).1

/-- The finite native machine emits the description's output and halts exactly when it does, at
the same source clock. -/
theorem Desc.native_simulate (d : Desc) (x : List ℕ) (n : ℕ) :
    let c := d.nativeMachine.runFrom (d.nativeMachine.initCfg (d.nativeInput x)) n
    (c.output.map Fin.val, c.state.isNone) = simulate d x n := by
  have h := d.native_run x n
  have hout := congrArg Cfg.output h
  have hhalt := congrArg (fun c => c.state.isNone) h
  simp only [Cfg.map_output, Cfg.map_state, Option.isNone_map, SCfg.toCfg] at hout hhalt
  exact Prod.ext hout hhalt

/-- A halted description prefix is realized by the source-dependent two-work-tape simulator over
the clipped input alphabet, with the Hennie–Stearns clock. -/
theorem Desc.hennieStearns_halted_prefix (d : Desc) (x : List ℕ) (n : ℕ)
    (h : (simulate d x n).2 = true) :
    let m := hennieStearns d.nativeMachine
    ∃ T ≤ (80 * d.tapes + 2) * (n + 1) * (Nat.log 2 (n + 1) + 1),
      let c := m.runFrom (m.initCfg ((d.nativeInput x).map Sum.inl)) T
      c.Halted ∧ c.output = (simulate d x n).1.map (Sum.inl ∘ d.nativeSymbol) := by
  have hn := d.native_simulate x n
  have hhalt := (congrArg Prod.snd hn).trans h
  obtain ⟨T, hT, hH, hout⟩ :=
    hennieStearns_spec d.nativeMachine (Option.isNone_iff_eq_none.mp hhalt)
  refine ⟨T, hT, hH, ?_⟩
  rw [hout, ← congrArg Prod.fst hn, List.map_map]
  apply List.map_congr_left
  intro a _
  exact congrArg Sum.inl (Fin.ext (min_eq_right (Nat.le_of_lt_succ a.isLt))).symm

end Turing.MultiTapeTM.Universal
