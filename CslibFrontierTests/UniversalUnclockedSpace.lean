/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.UnclockedSpace

/-! A single interpreter streams arbitrarily long output from a zero-work-tape source and halts
on a missing transition, including in front of an arbitrarily large unary symbol. -/

namespace CslibFrontierTests.UniversalUnclockedSpace

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

private def printer : Desc := ⟨0, 0, [(⟨0, none, []⟩, ⟨0, [], some 0, some 0⟩)]⟩
private def stop : Desc := ⟨0, 0, []⟩

private theorem printing (j : ℕ) :
    (stepOut printer [])^[j] (init printer, []) = (init printer, List.replicate j 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_succ']
    rfl

example : ∃ (K : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (c : ℕ),
    (∀ j, ∃ t ≥ j, let input := eCursorInput (printer, [])
      let cfg := tm.runFrom (tm.initCfg input) t
      cfg.output = encList encUnary (List.replicate j 0) ∧ cfg.state.isSome ∧
        (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤ c) ∧
    (∀ a : ℕ, ∃ t, (tm.runFrom (tm.initCfg (eCursorInput (stop, [a]))) t).Halted) := by
  obtain ⟨K, S, hS, tm, C, h⟩ := exists_unclocked_space_interpreter
  refine ⟨K, S, hS, tm, C * (descLen printer + 1), ?_, ?_⟩
  · intro j
    have he (i : ℕ) : simulate printer [] i = (List.replicate i 0, false) := by
      rw [simulate, printing]; rfl
    obtain ⟨t, ht, ho, ha, hs⟩ := h printer [] j (fun i _ => congrArg Prod.snd (he i))
    have hw : simSpace printer [] j = 0 := by simp [simSpace, printer]
    rw [he] at ho ha
    exact ⟨t, ht, ho, by simpa using ha, by simpa only [hw, Nat.zero_add, Nat.mul_one] using hs⟩
  · intro a
    exact (h.halts_iff stop [a]).2 ⟨1, rfl⟩

private def printOnce (a : ℕ) : Desc := ⟨0, 0, [(⟨0, none, []⟩, ⟨0, [], some a, none⟩)]⟩

/-- The same machine returns the symbol from a halting transition and diverges on the infinite
printer, which emits a symbol at every step. -/
example : ∃ (K : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S),
    (∀ a, tm.eval (eCursorInput (printOnce a, [])) = Part.some (encList encUnary [a])) ∧
    tm.eval (eCursorInput (printer, [])) = Part.none := by
  obtain ⟨K, S, hS, tm, C, h⟩ := exists_unclocked_space_interpreter
  refine ⟨K, S, hS, tm, fun a => ?_, ?_⟩
  · have hout : (printOnce a).eval [] = Part.some [a] :=
      Part.eq_some_iff.mpr (Desc.mem_eval_iff_computes.mpr ⟨1, rfl⟩)
    rw [h.eval_eq, hout, Part.map_some]
  · rw [h.eval_eq, Part.eq_none_iff']
    change ¬(printer.eval []).Dom
    rw [Desc.dom_eval_iff_halts]
    rintro ⟨j, hj⟩
    rw [simulate, printing] at hj
    exact Bool.noConfusion hj

/-- Describing a source machine and renaming its alphabet preserves its output graph. -/
example {K k C : ℕ} {U S Y : Type} [Fintype S] [Fintype Y] {u : MultiTapeTM K Bool U}
    (h : RealizesSpacePrefixes u C) (eS : S ↪ ℕ) (eY : Y ↪ ℕ) (m : MultiTapeTM k Y S)
    (x y : List Y) :
    u.Computes (eCursorInput (desc eS eY m, x.map eY)) (encList encUnary (y.map eY)) ↔
      m.Computes x y := by
  rw [← mem_eval_iff_computes, h.eval_eq, Part.mem_map_iff]
  simp [Desc.computes_desc]

end CslibFrontierTests.UniversalUnclockedSpace
