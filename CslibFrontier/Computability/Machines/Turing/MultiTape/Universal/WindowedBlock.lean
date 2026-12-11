/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Windowed

/-!
# Blocks of windowed steps from any configuration

`Turing.MultiTapeTM.Universal.Windowed.universal_eq_sim` runs the windowed simulation only from
the windows of the initial configuration. This file runs it from the windows of **any**
configuration, and keeps the windows small between blocks, so that a verifier can check one block
of steps from a guessed configuration (`Cslib.Complexity.TISP_subset_SigmaTwoTIME_windowed`).

A windowed state *represents* a configuration (`Represents`) when it has its state and one window
per tape, and every window agrees with its tape everywhere. Then:

* `block_spec`: a block of `b` windowed steps (`block`: cut the windows of radius `b`, simulate,
  paste them back) represents the configuration `b` steps later and emits the same symbols;
* `represents_initWin`: the windows of the initial configuration represent it.

A block pastes its windows back into the windows it started from, so over many blocks the windows
can grow. `trimWin r` cuts every window to radius `r` around its head, but only when every cell
beyond radius `r` is blank (`blankBeyond`), and otherwise leaves the state alone. Either way the
windows still represent the same configuration (`represents_trimWin`), whatever `r` is, so a
dishonest radius can only fail to trim. A step (`stepS`) is a block followed by a trim: from any
represented configuration it represents the configuration `b` steps later (`stepS_spec`), and `m`
steps from the initial windows reach the state and the output of `m b` steps
(`stepS_iterate_initWin`).

## Main definitions

* `Turing.MultiTapeTM.Universal.Windowed.Represents`: windows that represent a configuration.
* `Turing.MultiTapeTM.Universal.Windowed.block`: `b` windowed steps on the windows of radius `b`.
* `Turing.MultiTapeTM.Universal.Windowed.trimWin`: trimming the windows to a radius, soundly.
* `Turing.MultiTapeTM.Universal.Windowed.stepS`: a block, then a trim.
-/

public section

namespace Turing.MultiTapeTM.Universal.Windowed

/-! ### Blocks -/

/-- The windowed state `w` represents the configuration `c` on the input `x`: the same state, one
window per tape (the coded input first), and every window agrees with its tape everywhere. -/
@[expose] def Represents (x : List ℕ) (w : Win) (c : SCfg) : Prop :=
  w.state = c.state ∧ w.tapes.length = (view x c).length ∧
    ∀ (k : ℕ) W F, w.tapes[k]? = some W → (view x c)[k]? = some F → ∀ z, cellAt W (z - F.2) = F.1 z

/-- **One block**: `b` windowed steps on the windows of radius `b`, pasted back, and the symbols
emitted. -/
@[expose] def block (d : Desc) (b : ℕ) (w : Win) : Sol :=
  ⟨restore b w (sim d b (extract b w)).win, (sim d b (extract b w)).out⟩

/-- **A block from any represented configuration is correct**: it represents the configuration `b`
steps later and emits the symbols of those steps. -/
theorem block_spec (d : Desc) (x : List ℕ) (b : ℕ) {c : SCfg} {w : Win} (h : Represents x w c) :
    Represents x (block d b w).win (run d x b c).1 ∧ (block d b w).out = (run d x b c).2 := by
  obtain ⟨hq, hlen, hagr⟩ := h
  have hagr' : ∀ (k : ℕ) W F, (extract b w).tapes[k]? = some W → (view x c)[k]? = some F →
      Agr b W F := by
    intro k W F hW hF
    simp only [extract, List.getElem?_map] at hW
    rcases hW₀ : w.tapes[k]? with _ | W₀
    · simp [hW₀] at hW
    · simp only [hW₀, Option.map_some, Option.some.injEq] at hW
      subst hW
      exact Agr.cut fun z _ _ => hagr k W₀ F hW₀ hF z
  obtain ⟨hout, hst, hlen', htr⟩ := sim_spec d x b c (extract b w) hq
    (by simpa [extract] using hlen) hagr'
  refine ⟨⟨?_, ?_, ?_⟩, hout⟩
  · exact hst
  · change (restore b w (sim d b (extract b w)).win).tapes.length = (view x (run d x b c).1).length
    rw [length_restore, hlen', length_view_run]
    simp [extract, hlen]
  · intro k W' F' hW' hF' z
    simp only [block, restore, List.getElem?_zipWith] at hW'
    rcases hW₀ : w.tapes[k]? with _ | W₀ <;>
      rcases hI : (sim d b (extract b w)).win.tapes[k]? with _ | I <;>
      simp only [hW₀, hI, reduceCtorEq, Option.some.injEq] at hW'
    subst hW'
    obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hW₀
    obtain ⟨F, hF⟩ : ∃ F, (view x c)[k]? = some F :=
      ⟨_, List.getElem?_eq_getElem (hlen ▸ hk)⟩
    have hT := htr k (cut b W₀) F I F' (getElem?_extract hW₀) hF hI hF'
    exact (tr_paste hT (lo := z) (hi := z) fun z' _ _ => hagr k W₀ F hW₀ hF z').1 z le_rfl le_rfl

/-- **The windows of the initial configuration represent it.** -/
theorem represents_initWin (d : Desc) (x : List ℕ) : Represents x (initWin d x) (init d) := by
  refine ⟨rfl, by simp [initWin, view, init], fun k W F hW hF z => ?_⟩
  rcases k with _ | k
  · simp only [initWin, view, List.getElem?_cons_zero, Option.some.injEq] at hW hF
    subst hW hF
    exact cellAt_initWin_input x z
  · simp only [initWin, view, init, List.map_replicate, List.getElem?_cons_succ] at hW hF
    obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? hW)
    obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? hF)
    rfl

/-! ### Blank cells beyond a radius -/

/-- Every cell of `t` at distance more than `r` from its head is blank. -/
@[expose] def blankBeyond (r : ℕ) (t : Tape) : Bool :=
  (t.left.drop r).all Option.isNone && (t.right.drop (r + 1)).all Option.isNone

private lemma all_drop_isNone_iff {l : List (Option ℕ)} {r : ℕ} :
    (l.drop r).all Option.isNone = true ↔ ∀ k, r ≤ k → l.getD k none = none := by
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    rw [List.getD_eq_getElem?_getD]
    rcases hl : l[k]? with _ | a
    · rfl
    · have hmem : a ∈ l.drop r := by
        have : (l.drop r)[k - r]? = some a := by
          rw [List.getElem?_drop, Nat.add_sub_cancel' hk, hl]
        exact List.mem_of_getElem? this
      simpa [Option.isNone_iff_eq_none] using h a hmem
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hget := h (r + j) (Nat.le_add_right _ _)
    rw [List.getD_eq_getElem?_getD] at hget
    rw [List.getElem_drop] at *
    have hlt : r + j < l.length := by simp at hj; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hget
    simp [hget]

/-- **The test of `blankBeyond`**: exactly the cells at offset beyond `[-r, r]` are blank. -/
theorem blankBeyond_iff {r : ℕ} {t : Tape} :
    blankBeyond r t = true ↔ ∀ i : ℤ, (i < -(r : ℤ) ∨ (r : ℤ) < i) → cellAt t i = none := by
  simp only [blankBeyond, Bool.and_eq_true, all_drop_isNone_iff]
  constructor
  · rintro ⟨hl, hr⟩ i hi
    rcases hi with hi | hi
    · rw [cellAt_of_neg _ (by omega)]; exact hl _ (by omega)
    · rw [cellAt_of_nonneg _ (by omega)]; exact hr _ (by omega)
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h (-(k : ℤ) - 1) (Or.inl (by omega))
      rwa [cellAt_of_neg _ (by omega), show (-(-(k : ℤ) - 1) - 1).toNat = k by omega] at this
    · have := h k (Or.inr (by omega))
      rwa [cellAt_of_nonneg _ (by omega), Int.toNat_natCast] at this

/-- Cutting a tape whose cells beyond radius `r` are blank keeps every cell. -/
private lemma cellAt_cut_of_blankBeyond {r : ℕ} {t : Tape} (h : blankBeyond r t = true) (i : ℤ) :
    cellAt (cut r t) i = cellAt t i := by
  rw [cellAt_cut]
  split_ifs with hi
  · rfl
  · exact (blankBeyond_iff.mp h i (by omega)).symm

/-! ### Trimming -/

/-- **Trimming**: cut every window to radius `r` when all their cells beyond it are blank. -/
@[expose] def trimWin (r : ℕ) (w : Win) : Win :=
  if w.tapes.all (blankBeyond r) then extract r w else w

/-- **Trimming is sound**: the trimmed windows agree with the same tapes, for every radius. -/
theorem represents_trimWin {x : List ℕ} {w : Win} {c : SCfg} (r : ℕ) (h : Represents x w c) :
    Represents x (trimWin r w) c := by
  unfold trimWin
  split_ifs with hall
  · obtain ⟨hq, hlen, hagr⟩ := h
    refine ⟨hq, by simpa [extract] using hlen, fun k W F hW hF z => ?_⟩
    simp only [extract, List.getElem?_map] at hW
    rcases hW₀ : w.tapes[k]? with _ | W₀
    · simp [hW₀] at hW
    · simp only [hW₀, Option.map_some, Option.some.injEq] at hW
      subst hW
      have hb : blankBeyond r W₀ = true :=
        List.all_eq_true.mp hall W₀ (List.mem_of_getElem? hW₀)
      rw [cellAt_cut_of_blankBeyond hb]
      exact hagr k W₀ F hW₀ hF z
  · exact h

/-- When every window is blank beyond radius `r`, trimming is cutting. -/
lemma trimWin_eq_extract {r : ℕ} {w : Win} (h : ∀ W ∈ w.tapes, blankBeyond r W = true) :
    trimWin r w = extract r w := by
  unfold trimWin
  rw [ite_eq_left (List.all_eq_true.mpr h)]

/-! ### A step: a block, then a trim -/

/-- **A step**: a block of `b` steps, then trimming to radius `r`; the emitted symbols are
appended. -/
@[expose] def stepS (d : Desc) (b r : ℕ) (s : Sol) : Sol :=
  ⟨trimWin r (block d b s.win).win, s.out ++ (block d b s.win).out⟩

/-- **A step is correct from any represented configuration.** -/
theorem stepS_spec (d : Desc) (x : List ℕ) (b r : ℕ) {c : SCfg} {s : Sol}
    (h : Represents x s.win c) :
    Represents x (stepS d b r s).win (run d x b c).1 ∧
      (stepS d b r s).out = s.out ++ (run d x b c).2 := by
  obtain ⟨h₁, h₂⟩ := block_spec d x b h
  exact ⟨represents_trimWin r h₁, by simp only [stepS, h₂]⟩

/-- **`m` steps from a represented configuration are `m b` steps of the machine.** -/
theorem stepS_iterate (d : Desc) (x : List ℕ) (b r : ℕ) :
    ∀ (m : ℕ) {c : SCfg} {s : Sol}, Represents x s.win c →
      Represents x ((stepS d b r)^[m] s).win (run d x (m * b) c).1 ∧
        ((stepS d b r)^[m] s).out = s.out ++ (run d x (m * b) c).2
  | 0, c, s, h => by simpa [run] using h
  | m + 1, c, s, h => by
    obtain ⟨h₁, h₂⟩ := stepS_spec d x b r h
    obtain ⟨h₃, h₄⟩ := stepS_iterate d x b r m h₁
    have hsplit : (m + 1) * b = b + m * b := by ring
    rw [Function.iterate_succ_apply, hsplit, run_add]
    exact ⟨h₃, by rw [h₄, h₂, List.append_assoc]⟩

/-- **From the initial windows**, `m` steps reach the state and the output of `m b` steps. -/
theorem stepS_iterate_initWin (d : Desc) (x : List ℕ) (b r m : ℕ) :
    Represents x ((stepS d b r)^[m] ⟨initWin d x, []⟩).win (run d x (m * b) (init d)).1 ∧
      ((stepS d b r)^[m] ⟨initWin d x, []⟩).out = (run d x (m * b) (init d)).2 := by
  obtain ⟨h₁, h₂⟩ :=
    stepS_iterate d x b r m (s := ⟨initWin d x, []⟩) (represents_initWin d x)
  exact ⟨h₁, by simpa using h₂⟩

end Turing.MultiTapeTM.Universal.Windowed
