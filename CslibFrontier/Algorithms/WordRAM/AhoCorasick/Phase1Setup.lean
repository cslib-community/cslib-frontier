/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.Code
public import CslibFrontier.Algorithms.WordRAM.AhoCorasick.TrieModel
import CslibFrontier.Computability.WordRAM.Allocation

/-!
# Phase 1: Setup, Workspace Zero-Fill, and `TrieMem` Invariant

Verifies `setupAndClearCode`: reads header metadata (`σ`, `|P|`, `‖P‖`, `|t|`), pins the 18
layout registers (`LayoutInv`), and zero-fills all scratch arrays in `O((‖P‖ + 1) · σ)` steps,
establishing `TrieMem inp PTrie.init`.

## Main definitions

* `Cslib.Algorithms.WordRAM.AhoCorasick.Input.trie`: opaque pure trie for `inp.patterns`.
* `Cslib.Algorithms.WordRAM.AhoCorasick.TrieMem`: memory invariant relating Word-RAM memory to a
  partial `PTrie`.

## Main results

* `Cslib.Algorithms.WordRAM.AhoCorasick.Input.trie_spec`,
  `Cslib.Algorithms.WordRAM.AhoCorasick.Input.char_iff`: pure trie guarantees linked to `maxS`.
* `Cslib.Algorithms.WordRAM.AhoCorasick.exec_setupAndClear`: execution proof for Phase 1.
-/

public section

namespace Cslib.Algorithms.WordRAM.AhoCorasick

open Cslib.WordRAM
open Cslib.Algorithms.Lean.AhoCorasick
open Reg

/-- Pure integer-state trie built from `inp.patterns`. -/
def Input.trie (inp : Input) : PTrie := PTrie.build inp.patterns

/-- Unfolding equation for opaque `Input.trie`. -/
theorem Input.trie_eq (inp : Input) : inp.trie = PTrie.build inp.patterns := by rfl

/-- Specification of `inp.trie` under `inp.Valid`. -/
theorem Input.trie_spec {inp : Input} (hv : inp.Valid) :
    TreeInv inp.alphabetSize inp.trie ∧
    inp.trie.numStates ≤ inp.maxS ∧
    (∀ u < inp.trie.numStates, IsNode inp.patterns (inp.trie.strOf u)) ∧
    (∀ w, IsNode inp.patterns w → ∃ u < inp.trie.numStates, inp.trie.strOf u = w) ∧
    (∀ u < inp.trie.numStates, inp.trie.isTerm u =
      if inp.trie.strOf u ≠ [] ∧ inp.trie.strOf u ∈ inp.patterns then 1 else 0) := by
  have hmax : inp.maxS = totalPatternLen inp.patterns + 1 := (layout_order inp).1
  rw [hmax, Input.trie_eq]
  exact build_trie_spec inp.patterns inp.alphabetSize hv.1

/-- Positive trie transition equivalence with `IsNode`. -/
theorem Input.char_iff {inp : Input} (hv : inp.Valid) :
    ∀ u < inp.trie.numStates, ∀ c < inp.alphabetSize,
      IsNode inp.patterns (inp.trie.strOf u ++ [c]) ↔ 0 < inp.trie.trie u c := by
  rw [Input.trie_eq]
  exact trie_char_pos_iff inp.patterns inp.alphabetSize hv.1

/-! ## Phase 1: Setup and scratch-table clearing -/

/-- Word-RAM memory invariant pairing serialized patterns, text, trie table cells, depth/term
arrays, and zero-initialized remaining scratch buffers with a partial `PTrie`. -/
structure TrieMem (inp : Input) (T : PTrie) (mem : ℕ → ℕ) : Prop where
  pats : Block.HoldsList 5 (encodePatterns inp.patterns) mem
  txt : Block.HoldsList inp.textBase inp.text mem
  trie_cell : ∀ u < inp.maxS, ∀ c < inp.alphabetSize,
    mem (inp.trieBase + u * inp.alphabetSize + c) = T.trie u c
  depth_cell : ∀ u < inp.maxS, mem (inp.depthBase + u) = T.depth u
  term_cell : ∀ u < inp.maxS, mem (inp.termBase + u) = T.isTerm u
  zero_df : ∀ a, inp.deltaBase ≤ a → a < inp.depthBase → mem a = 0
  zero_rest : ∀ a, inp.outHeadBase ≤ a → a < inp.outBase → mem a = 0

private theorem trieMem_of_clear_init {inp : Input} {mem : ℕ → ℕ}
    (hpats : Block.HoldsList 5 (encodePatterns inp.patterns) mem)
    (htxt : Block.HoldsList inp.textBase inp.text mem) :
    TrieMem inp PTrie.init
      (clear mem inp.trieBase (2 * (inp.maxS * inp.alphabetSize) + 6 * inp.maxS)) := by
  obtain ⟨_, htb, htr, hdb, hfb, hdp, htm, hoh, hon, hqb, hob⟩ := layout_order inp
  set n := 2 * (inp.maxS * inp.alphabetSize) + 6 * inp.maxS
  have hlen := length_encodePatterns inp.patterns
  have hce : inp.trieBase + n = inp.outBase := by omega
  have h_not {a} (hlt : a < inp.trieBase) : clear mem inp.trieBase n a = mem a :=
    clear_of_not_owns fun hown => Nat.not_le.mpr hlt hown.1
  have h_zero {a} (h1 : inp.trieBase ≤ a) (h2 : a < inp.outBase) : clear mem inp.trieBase n a = 0 :=
    clear_of_owns ⟨h1, hce.symm ▸ h2⟩
  exact ⟨hpats.frame fun _ _ hlt => h_not (by omega), htxt.frame fun _ _ hlt => h_not (by omega),
    fun _ hu _ hc =>
      have := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hc
      h_zero (by omega) (by omega),
    fun _ _ => h_zero (by omega) (by omega), fun _ _ => h_zero (by omega) (by omega),
    fun _ _ _ => h_zero (by omega) (by omega), fun _ _ _ => h_zero (by omega) (by omega)⟩

private theorem exec_setupCode (inp : Input) (w : ℕ) (hw : Fits w inp.wordBound) :
    ∃ x₀, Exec w setupCode (.init inp.encode) x₀ 25 ∧
      LayoutInv inp x₀ ∧ x₀.regs r1 = inp.trieBase ∧
      x₀.mem = (Data.init inp.encode : Data 26).mem ∧
      Block.HoldsList 5 (encodePatterns inp.patterns) (Data.init inp.encode : Data 26).mem ∧
      Block.HoldsList inp.textBase inp.text (Data.init inp.encode : Data 26).mem := by
  obtain ⟨hmaxS, htb, htr, hdb, hfb, hdp, htm, hoh, hon, hqb, hob⟩ := layout_order inp
  have h_ob : Fits w inp.outBase := fits_of_le_outBase hw le_rfl
  have le {a b c : ℕ} (h : c = a + b) (hc : c ≤ inp.outBase) : a ≤ inp.outBase :=
    (h ▸ Nat.le_add_right _ _).trans hc
  have h_tm := le hoh <| le hon <| le hqb <| le hob le_rfl
  have h_fb := le hdp <| le htm h_tm
  have h_tb := le htr <| le hdb <| le hfb h_fb
  have h5 {k} (h : k ≤ 5 := by decide) : k ≤ inp.outBase := h.trans (le (a := 5) rfl <| le htb h_tb)
  generalize hd₀ : (Data.init inp.encode : Data 26) = d₀
  have hinit : Block.HoldsList 1 (inp.alphabetSize :: inp.patterns.length ::
      totalPatternLen inp.patterns :: inp.text.length :: (encodePatterns inp.patterns ++ inp.text))
      d₀.mem := hd₀ ▸ (outputList_eq_iff.mp (outputList_init (r := 26) inp.encode)).2
  simp only [Block.holdsList_cons_iff, Block.holdsList_append_iff] at hinit
  obtain ⟨hm1, hm2, hm3, hm4, hpats, htxt⟩ := hinit
  have htxt' : Block.HoldsList inp.textBase inp.text d₀.mem := by
    rwa [length_encodePatterns, ← Nat.add_assoc, ← htb] at htxt
  have hc {v n} {d : Fin 26} {c : Code .standard 26} {x y : Data 26} (h : v ≤ inp.outBase)
      (hk : Exec w c (x.set d v) y n) : Exec w (.seq (.op (.const d v)) c) x y (n + 1) :=
    Nat.add_comm 1 n ▸ (Exec.const (h_ob.of_le h)).seq hk
  have hl {d a : Fin 26} {v n} {c : Code .standard 26} {x y : Data 26} (hv : x.mem (x.regs a) = v)
      (hk : Exec w c (x.set d v) y n) : Exec w (.seq (.op (.load d a)) c) x y (n + 1) :=
    Nat.add_comm 1 n ▸ (hv ▸ Exec.load).seq hk
  have hb {f : BinOp} {d i j : Fin 26} {v n} {c : Code .standard 26} {x y : Data 26}
      (hv : v = f.eval (x.regs i) (x.regs j)) (h : v ≤ inp.outBase)
      (hk : Exec w c (x.set d v) y n) : Exec w (.seq (.op (.bin f d i j)) c) x y (n + 1) := by
    subst hv
    exact Nat.add_comm 1 n ▸ (Exec.bin (w := w) (f := f) (h_ob.of_le h)).seq hk
  apply Exists.intro
  focus
    constructor
    · unfold setupCode setupHeaderCode setupBaseCode
      change Exec w _ d₀ _ (12 + 13)
      apply Exec.seq
      · exact hc h5 <| hc h5 <| hc h5 <| hl hm1 <| hc h5 <| hl hm2 <| hc h5 <| hl hm3 <|
          hc h5 <| hl hm4 <| hb hmaxS (hob ▸ Nat.le_add_left _ _) <| Exec.const (h_ob.of_le h5)
      · exact hb (show 5 + inp.patterns.length = _ from rfl) (le htb h_tb) <|
          hb htb h_tb <| hb htr (le hdb (le hfb h_fb)) <|
          hb (show inp.maxS * inp.alphabetSize = _ from rfl)
            ((hfb ▸ Nat.le_add_left _ _).trans h_fb) <|
          hb hdb (le hfb h_fb) <| hb hfb h_fb <| hb hdp (le htm h_tm) <| hb htm h_tm <|
          hb hoh (le hon (le hqb (le hob le_rfl))) <| hb hon (le hqb (le hob le_rfl)) <|
          hb hqb (le hob le_rfl) <| hb hob le_rfl <| Exec.copy
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl⟩, rfl, rfl, hpats, htxt'⟩

theorem exec_setupAndClear (inp : Input) (w : ℕ) (hw : Fits w inp.wordBound) :
    ∃ y, ExecWithin w setupAndClearCode (.init inp.encode) y
        (8 * inp.maxS * inp.alphabetSize + 24 * inp.maxS + 31) ∧
      LayoutInv inp y ∧
      TrieMem inp PTrie.init y.mem := by
  obtain ⟨_, htb, htr, hdb, hfb, hdp, htm, hoh, hon, hqb, hob⟩ := layout_order inp
  have hsub : inp.outBase - inp.trieBase = 2 * (inp.maxS * inp.alphabetSize) + 6 * inp.maxS := by
    omega
  obtain ⟨x₀, he₀, hL₀, hr1₀, hm₀, hpats, htxt⟩ := exec_setupCode inp w hw
  have hzf := zeroFill_exec (w := w) (cur := r1) (stop := out) (zero := zero) (one := one)
    (x := x₀) (by decide) (by decide) (by decide) hL₀.h_zero hL₀.h_one
    (by rw [hr1₀, hL₀.h_out]; omega) (by rw [hL₀.h_out]; exact fits_of_le_outBase hw le_rfl)
  refine ⟨_, (he₀.within.seq hzf.within).mono
      (by rw [hr1₀, hL₀.h_out, hsub, Nat.mul_assoc]; omega),
    hL₀.of_preserves hzf.within (by decide), ?_⟩
  rw [show _ = _ from hm₀, hr1₀, hL₀.h_out, hsub]
  exact trieMem_of_clear_init hpats htxt

end Cslib.Algorithms.WordRAM.AhoCorasick
