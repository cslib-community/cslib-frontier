/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.CSP.VariableElimination
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Tactic.Realize

/-!
# Mixed-Radix Lookup (`lookupAssign`)

Realizable exact-basis Word-RAM routine extracting the assigned value of a variable from an LSB
mixed-radix index over an array scope, built on `arrayFoldProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.lookupAssign`: radix assignment value lookup.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Radix assignment lookup (`lookupAssign`) -/

/-- Arguments for reading the value of variable `v` in a mixed-radix assignment. -/
structure LookupArgs where
  /-- Field `dom` of `LookupArgs`. -/
  dom : ℕ
  /-- Field `target` of `LookupArgs`. -/
  target : ℕ
  /-- Field `outPtr` of `LookupArgs`. -/
  outPtr : ℕ
  /-- Field `outLen` of `LookupArgs`. -/
  outLen : ℕ
  /-- Field `idx` of `LookupArgs`. -/
  idx : ℕ

/-- Faithful five-word encoding of `LookupArgs`. -/
word_enc_structure encLookupArgs : LookupArgs where
  dom : wordWords, target : wordWords, outPtr : wordWords, outLen : wordWords, idx : wordWords

instance : WordEncoding LookupArgs := ⟨5, encLookupArgs⟩

private structure LookupEnv where
  dom : ℕ
  target : ℕ

private word_enc_structure encLookupEnv : LookupEnv where
  dom : wordWords, target : wordWords

private instance : WordEncoding LookupEnv := ⟨2, encLookupEnv⟩

private structure LookupState where
  remIdx : ℕ
  found : ℕ
  ans : ℕ

private word_enc_structure encLookupState : LookupState where
  remIdx : wordWords, found : wordWords, ans : wordWords

private instance : WordEncoding LookupState := ⟨3, encLookupState⟩

private def lookupFoldFn (env : LookupEnv) (st : LookupState) (u : ℕ) : LookupState :=
  if st.found = 0 ∧ u = env.target then
    ⟨st.remIdx / env.dom, 1, st.remIdx % env.dom⟩
  else
    ⟨st.remIdx / env.dom, st.found, st.ans⟩

private def lookupStep (p : (LookupEnv × LookupState) × ℕ) : Memory.Prog LookupState :=
  pure (lookupFoldFn p.1.1 p.1.2 p.2)

/-- Look up variable `v` in an LSB-encoded radix-`dom` assignment. -/
def lookupAssign (args : LookupArgs) : Memory.Prog ℕ := do
  let res ← arrayFoldProg lookupStep ⟨args.dom, args.target⟩ args.outPtr args.outLen
    ⟨args.idx, 0, 0⟩
  pure res.ans

theorem lookupAssign_state (args : LookupArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (lookupAssign args) = s := by
  unfold lookupAssign
  rw [StateTransitionSpec.clientState_bind, arrayFoldProg_state (fun _ _ => rfl),
    StateTransitionSpec.clientState_pure]

theorem lookupAssign_cost (args : LookupArgs) (s : Memory.State) :
    memoryCost (lookupAssign args) s ≤ args.outLen := by
  unfold lookupAssign
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  simpa only [Nat.zero_add, Nat.one_mul] using
    memoryCost_arrayFoldProg_le (step := lookupStep) (c := 0) (fun _ _ => le_rfl)
      ⟨args.dom, args.target⟩ args.outPtr args.outLen ⟨args.idx, 0, 0⟩ s

theorem lookupAssign_valid {w : ℕ} (args : LookupArgs) {s : Memory.State}
    (hb : args.outPtr + args.outLen ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lookupAssign args)) := by
  unfold lookupAssign
  exact validHistory_bind_step
    (arrayFoldProg_pure_framed (w := w) (f := lookupFoldFn) (env := ⟨args.dom, args.target⟩)
      (init := ⟨args.idx, 0, 0⟩) hb).validHistory
    (validHistory_pure w _ _)

private theorem foldl_lookupFoldFn_found1 (env : LookupEnv) (zs : List ℕ) (remIdx ans : ℕ) :
    (zs.foldl (lookupFoldFn env) ⟨remIdx, 1, ans⟩).ans = ans := by
  induction zs generalizing remIdx with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.foldl_cons, lookupFoldFn, one_ne_zero, false_and, ↓reduceIte]
    exact ih _

private theorem foldl_lookupFoldFn_eq (env : LookupEnv) (zs : List ℕ) (remIdx : ℕ) :
    (zs.foldl (lookupFoldFn env) ⟨remIdx, 0, 0⟩).ans =
      assignScope zs (lsbDecode env.dom zs.length remIdx) env.target := by
  induction zs generalizing remIdx with
  | nil => rfl
  | cons u rest ih =>
    simp only [List.foldl_cons, lookupFoldFn, List.length_cons, lsbDecode, assignScope]
    by_cases htu : env.target = u
    · subst htu
      simp [foldl_lookupFoldFn_found1]
    · rw [ite_eq_right (fun h => htu h.2.symm), ih (remIdx / env.dom)]
      simp [htu]

private theorem foldl_lookupFoldFn_lt {env : LookupEnv} (hd : 0 < env.dom) (zs : List ℕ)
    (st : LookupState) (hans : st.ans < env.dom) :
    (zs.foldl (lookupFoldFn env) st).ans < env.dom := by
  induction zs generalizing st with
  | nil => exact hans
  | cons u rest ih =>
    simp only [List.foldl_cons, lookupFoldFn]
    split_ifs
    · exact ih _ (Nat.mod_lt _ hd)
    · exact ih _ hans

/-- Under the pure `Memory.spec 0` semantics, `lookupAssign` recovers `args.target`'s value from
the LSB mixed-radix decoding of `args.idx` over `us`.

The `(_hd : 0 < args.dom)` hypothesis is retained as an intentional domain guard matching the
Word-RAM hardware precondition in `lookupAssign_realizes` and `lookupAssign_lt`, even though both
sides coincide at `args.dom = 0` via `Nat.div_zero` and `Nat.mod_zero`. -/
theorem lookupAssign_result {args : LookupArgs} {us : List ℕ} {s : Memory.State}
    (_hd : 0 < args.dom)
    (hus : Block.HoldsList args.outPtr us s.mem) (hlen : us.length = args.outLen) :
    (Memory.spec 0).clientResult s (lookupAssign args) =
      assignScope us (lsbDecode args.dom us.length args.idx) args.target := by
  unfold lookupAssign
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  change ((Memory.spec 0).clientResult s
    (arrayFoldProg (fun ((e, a), v) => pure (lookupFoldFn e a v))
      ⟨args.dom, args.target⟩ args.outPtr args.outLen ⟨args.idx, 0, 0⟩)).ans = _
  rw [arrayFoldProg_pure_result_holdsList (f := lookupFoldFn) hus hlen, foldl_lookupFoldFn_eq]

theorem lookupAssign_realizes :
    Realizes .exact lookupAssign WordEncoding.encode WordEncoding.encode
      (fun w args _ => 0 < args.dom ∧ Fits w 1 ∧ Fits w (args.outPtr + args.outLen))
      (fun _ _ => 0) := by
  have hstep : Realizes .exact lookupStep WordEncoding.encode WordEncoding.encode
      (fun w ((env, _), _) _ => 0 < env.dom ∧ Fits w 1) (fun _ _ => 0) := by
    unfold lookupStep lookupFoldFn
    realize
    all_goals first | exact h.1.ne' | exact h.2
  have hfold := realizes_arrayFoldProg (Env := LookupEnv) (Acc := LookupState)
    (pre := fun w (((env, base), len), _) _ => 0 < env.dom ∧ Fits w 1 ∧ Fits w (base + len))
    hstep fun _ _ _ _ _ _ _ ⟨hd, h1, hfit⟩ =>
      ⟨hfit, fun _ _ => True, trivial, fun _ _ _ _ => ⟨⟨hd, h1⟩, rfl, trivial⟩⟩
  unfold lookupAssign
  realize [hfold]
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem lookupAssign_lt {args : LookupArgs} (hd : 0 < args.dom) (s : Memory.State) :
    (Memory.spec 0).clientResult s (lookupAssign args) < args.dom := by
  unfold lookupAssign
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  change ((Memory.spec 0).clientResult s
    (arrayFoldProg (fun ((e, a), v) => pure (lookupFoldFn e a v))
      ⟨args.dom, args.target⟩ args.outPtr args.outLen ⟨args.idx, 0, 0⟩)).ans < _
  rw [arrayFoldProg_pure_result (f := lookupFoldFn)]
  exact foldl_lookupFoldFn_lt hd _ _ hd

end Cslib.Algorithms.WordRAM.VariableElimination
