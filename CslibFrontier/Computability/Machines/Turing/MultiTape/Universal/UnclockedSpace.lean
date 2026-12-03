/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.Initialize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.SpaceBudget
import Mathlib.Tactic.Linarith

/-!
# A fixed unclocked physical interpreter in simulated visited space

One finite-control binary machine runs from its ordinary blank-work initialization. Its sole
input consists of the source description followed by the source input. Every source prefix
through the first halt appears with its exact cumulative output and halt status. The number of
distinct physical work cells visited up to that point is bounded by a fixed constant times the
description length times the simulated visited space, with a unit offset in both factors.
At the level of partial functions, `RealizesSpacePrefixes.eval_eq` identifies the interpreter's
output on each encoded input with the encoded partial output of its source description.
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal

open InputCursor

/-- The observable output, halt status and physical visited cells at each simulated prefix.
The lower bound on the physical time makes the witnesses cofinal for an infinite source run. -/
def RealizesSpacePrefixes {K : ℕ} {S : Type} (tm : MultiTapeTM K Bool S) (C : ℕ) : Prop :=
  ∀ (d : Desc) (x : List ℕ) (j : ℕ), (∀ n < j, (simulate d x n).2 = false) →
    let input := eCursorInput (d, x)
    ∃ t ≥ j, let cfg := tm.runFrom (tm.initCfg input) t
      cfg.output = encList encUnary (simulate d x j).1 ∧ cfg.state.isNone = (simulate d x j).2 ∧
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤
        C * ((descLen d + 1) * (simSpace d x j + 1))

/-- One fixed finite-control interpreter faithfully realizes all finite observation prefixes in
visited work space `O((|d| + 1) (s + 1))`, including prefixes on nonterminating inputs. -/
theorem exists_unclocked_space_interpreter :
    ∃ (K : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM K Bool S) (C : ℕ),
      RealizesSpacePrefixes tm C := by
  obtain ⟨kI, hI⟩ := exists_initialize_with_time
  obtain ⟨kR, hR⟩ := exists_round
  let K := kI + kR + 3
  let V : Fin K := ⟨0, by dsimp [K]; omega⟩
  let N : Fin K := ⟨1, by dsimp [K]; omega⟩
  let F : Fin K := ⟨2, by dsimp [K]; omega⟩
  have hVN : V ≠ N := by simp [V, N]
  have hVF : V ≠ F := by simp [V, F]
  have hNF : N ≠ F := by simp [N, F]
  obtain ⟨SI, _, prep, startupTime, a, hi⟩ := hI K (by dsimp [K]; omega) V N F hVN hVF hNF
  obtain ⟨SR, _, body, b, hb⟩ := hR K (by dsimp [K]; omega) V N F hVN hVF hNF
  let loop := whileCond (continueTest N) body
  let tm := prep.seq loop
  refine ⟨K, _, inferInstance, tm, a + 2 * K * b + 3 * K, fun d x j live => ?_⟩
  let I := eCursorInput (d, x)
  let start := prep.initCfg I
  let mid := checkpoint V N d x 0 (none : Option SI)
  let ti := startupTime d
  obtain ⟨pi, _, _, hrun, ⟨_, hp, rfl, rfl⟩, hspace⟩ :=
    hi d x I (1 : Fin (I.length + 2)) (fun _ => []) [] ⟨rfl, rfl, rfl⟩
  obtain rfl : pi = checkpointPos d x 0 := Fin.ext hp
  have hstart : start = wordsCfgAt I 1 (some prep.q₀) (fun _ => []) [] := prep.initCfg_eq_wordsCfg _
  have hinit : prep.runFrom start ti = mid := hstart ▸ hrun
  have hsinit : (MultiTapeNTM.RunPath.ofDeterministic prep start ti).space ≤ a * (descLen d + 1) :=
    hstart ▸ hspace
  obtain ⟨u, hu, hhalt⟩ := exists_haltsAt (tm := prep) (cfg := start)
    (show (prep.runFrom start ti).Halted from hinit ▸ rfl)
  have hentry : prep.runFrom start u = mid := (hhalt.runFrom_eq hu).symm.trans hinit
  obtain ⟨v, hv, hc⟩ := confined_loop V N body b hb d x j (fun i hi => by
    have h := live i hi
    change (run d x i).state.isNone = false at h
    simpa using h)
  let B := spaceWeight d x j
  let entry := checkpoint V N d x 0 (some (.inr ()) : Option (SR ⊕ Unit))
  let exitState : Option (SR ⊕ Unit) :=
    if (run d x j).state.isSome then some (.inl body.q₀) else none
  have hcheck : loop.runFrom entry (v + 1) = checkpoint V N d x j exitState := by
    rw [runFrom_succ, hc.reaches]
    change (whileCond _ _).step (wordsCfgAt _ _ _ _ _) = _
    rw [WhileCond.step_check]
    congr 2
  have hsLoop : (MultiTapeNTM.RunPath.ofDeterministic loop entry (v + 1)).space ≤
      2 * K * (b * B) + K + 2 * K := by
    refine (space_add_le _ _ _).trans (Nat.add_le_add
      (space_le_of_visited_subset_Icc _ _ hc.confined) ?_)
    exact (MultiTapeNTM.RunPath.space_le_mul_time_add_one _).trans_eq (Nat.mul_comm K 2)
  have heq : tm.initCfg I = start.mapState (handOver loop.q₀) := rfl
  have hfinal := hhalt.runFrom_seq (tm₁ := loop) (v + 1)
  rw [hentry] at hfinal
  change tm.runFrom (start.mapState _) (u + (v + 1)) = (loop.runFrom entry _).mapState _ at hfinal
  rw [hcheck, ← heq] at hfinal
  refine ⟨u + (v + 1), by omega, ?_, ?_, ?_⟩
  · rw [hfinal]; rfl
  · rw [hfinal]
    change (exitState.map Sum.inr).isNone = (run d x j).state.isNone
    cases h : (run d x j).state <;> simp [exitState, h]
  · have hs := hhalt.space_seq_prefix_le loop (v + 1)
    rw [hentry, ← heq] at hs
    refine hs.trans ((Nat.add_le_add ((space_mono prep _ hu).trans hsinit) hsLoop).trans ?_)
    have hB : 1 ≤ B := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hD : descLen d + 1 ≤ B := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change _ ≤ (a + 2 * K * b + 3 * K) * B
    nlinarith [Nat.mul_le_mul_left a hD, Nat.le_mul_of_pos_right K hB]

/-- On a description followed by framed unary symbols, the interpreter's partial output is the
framed unary encoding of the source's partial output. In particular it diverges on every input
where the source diverges, even when the source keeps emitting symbols. -/
theorem RealizesSpacePrefixes.eval_eq {K : ℕ} {S : Type} {tm : MultiTapeTM K Bool S}
    {C : ℕ} (h : RealizesSpacePrefixes tm C) (d : Desc) (x : List ℕ) :
    tm.eval (eCursorInput (d, x)) = (d.eval x).map (encList encUnary) := by
  classical
  by_cases he : d.Halts x
  · have hs := Nat.find_spec he
    obtain ⟨t, _, hout, hstate, _⟩ := h d x (Nat.find he)
      (fun i hi => Bool.eq_false_of_not_eq_true (Nat.find_min he hi))
    have hd : (simulate d x (Nat.find he)).1 ∈ d.eval x :=
      Desc.mem_eval_iff_computes.mpr ⟨_, Prod.ext rfl hs⟩
    rw [Part.eq_some_iff.mpr hd, Part.map_some, Part.eq_some_iff, mem_eval_iff_computes]
    exact ⟨t, Option.isNone_iff_eq_none.mp (hstate.trans hs), hout⟩
  · rw [Part.eq_none_iff'.mpr (Desc.dom_eval_iff_halts.not.mpr he), Part.map_none,
      Part.eq_none_iff', dom_eval_iff_halts]
    rintro ⟨n, hn⟩
    have live (i : ℕ) : (simulate d x i).2 = false :=
      Bool.eq_false_of_not_eq_true (fun hi => he ⟨i, hi⟩)
    obtain ⟨t, ht, _, hstate, _⟩ := h d x n (fun i _ => live i)
    rw [runFrom_eq_of_halt _ _ ht hn] at hstate
    exact he ⟨n, hstate.symm.trans (congrArg Option.isNone hn)⟩

/-- A faithful unclocked interpreter halts exactly on the source descriptions that halt. -/
theorem RealizesSpacePrefixes.halts_iff {K : ℕ} {S : Type} {tm : MultiTapeTM K Bool S}
    {C : ℕ} (h : RealizesSpacePrefixes tm C) (d : Desc) (x : List ℕ) :
    tm.Halts (eCursorInput (d, x)) ↔ d.Halts x := by
  rw [← dom_eval_iff_halts, h.eval_eq, ← Desc.dom_eval_iff_halts]
  rfl

/-- When the description encodes a finite source machine, the space factor is its actual
visited-tape-cell count, and the output is the renamed output of its ordinary run. -/
theorem RealizesSpacePrefixes.machine {K : ℕ} {U : Type} {u : MultiTapeTM K Bool U}
    {C : ℕ} (h : RealizesSpacePrefixes u C) {k : ℕ} {S Y : Type} [Fintype S] [Fintype Y]
    (eS : S ↪ ℕ) (eY : Y ↪ ℕ) (m : MultiTapeTM k Y S) (x : List Y) (j : ℕ)
    (live : ∀ i < j, (m.runFrom (m.initCfg x) i).state.isNone = false) :
    let d := desc eS eY m
    let input := eCursorInput (d, x.map eY)
    ∃ t ≥ j, let cfg := u.runFrom (u.initCfg input) t
      cfg.output = encList encUnary ((m.runFrom (m.initCfg x) j).output.map eY) ∧
      cfg.state.isNone = (m.runFrom (m.initCfg x) j).state.isNone ∧
      (MultiTapeNTM.RunPath.ofDeterministic u (u.initCfg input) t).space ≤
        C * ((descLen d + 1) *
          ((MultiTapeNTM.RunPath.ofDeterministic m (m.initCfg x) j).space + 1)) := by
  simpa only [simulate_desc, simSpace_desc] using h (desc eS eY m) (x.map eY) j
    (fun i hi => by simpa only [simulate_desc] using live i hi)

end Turing.MultiTapeTM.Universal
