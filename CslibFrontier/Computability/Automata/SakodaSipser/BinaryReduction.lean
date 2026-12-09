/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.SakodaSipser.Defs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Alphabet Reduction for the Sakoda–Sipser Disproof

This file implements:
1. Exact mirror types `BinNFA1` and `BinDFA2` matching `NFA1` and `DFA2` in `SakodaSipser.lean`.
2. Pigeonhole equivalence `BinDFA2.accepts_eq_true_iff` between bounded-fuel and existential-fuel
   acceptance for `BinDFA2`.
3. Fixed-length `h^2`-bit block encoding `encRel` / `encWord` of words over `Rel h`.
4. A polynomial-state (`≤ h^4 + h`) binary `1NFA` `owlBinNFA` recognizing encoded `OWLh`.
5. A `(2 * D.states + 2)`-state `GenDFA2 (Rel h)` simulator `simGenDFA2` of any binary `BinDFA2`.
-/

@[expose] public section

namespace Cslib.Automata.SakodaSipser.Internal

/-! ## Section 1: Exact Mirror Binary Automata Types -/

/-- A one-way nondeterministic finite automaton (`1NFA`) over `Bool` with `states` states. -/
structure BinNFA1 where
  /-- Number of states. -/
  states : ℕ
  /-- Predicate selecting initial states. -/
  start : Fin states → Bool
  /-- Nondeterministic transition relation on input bits. -/
  step : Fin states → Bool → Fin states → Bool
  /-- Predicate selecting accepting states. -/
  accept : Fin states → Bool

/-- Reachable state predicate of a `BinNFA1` after reading a reversed word `w`. -/
def BinNFA1.reach (M : BinNFA1) : List Bool → Fin M.states → Bool
  | [], q => M.start q
  | b :: w, q =>
    let prev := M.reach w
    decide (∃ r : Fin M.states, prev r = true ∧ M.step r b q = true)

/-- Acceptance of a word `w` by a `BinNFA1` (reading left-to-right via `w.reverse`). -/
def BinNFA1.accepts (M : BinNFA1) (w : List Bool) : Bool :=
  decide (∃ q : Fin M.states, M.reach w.reverse q = true ∧ M.accept q = true)

/-- Tape symbols of a binary `2DFA` with endmarkers `⊢`, `⊣`. -/
inductive BinTapeSym where
  | leftEnd
  | rightEnd
  | bit (b : Bool)
  deriving DecidableEq

/-- Head movement direction of a binary `2DFA`. -/
inductive BinMove where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A two-way deterministic finite automaton (`2DFA`) over `Bool`. -/
structure BinDFA2 where
  /-- Number of states. -/
  states : ℕ
  /-- Initial state. -/
  start : Fin states
  /-- Predicate selecting accepting states. -/
  isAccept : Fin states → Bool
  /-- Predicate selecting rejecting states. -/
  isReject : Fin states → Bool
  /-- Deterministic transition function returning the next state and head move. -/
  step : Fin states → BinTapeSym → Fin states × BinMove

/-- Read the tape symbol at position `pos ∈ [0, w.length + 1]` on `⊢ w ⊣`. -/
def binTapeAt (w : List Bool) (pos : ℕ) : BinTapeSym :=
  if pos = 0 then .leftEnd
  else if h : pos - 1 < w.length then .bit w[pos - 1]
  else .rightEnd

/-- Run a `BinDFA2` for `fuel` steps on `⊢ w ⊣` starting at `(q, pos)`. -/
def BinDFA2.runFuel (D : BinDFA2) (w : List Bool) : ℕ → Fin D.states → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, q, pos =>
    if D.isAccept q then true
    else if D.isReject q then false
    else
      let (q', mv) := D.step q (binTapeAt w pos)
      let pos' := match mv with
        | .left => pos - 1
        | .stay => pos
        | .right => min (pos + 1) (w.length + 1)
      D.runFuel w fuel q' pos'

/-- A `BinDFA2` accepts `w` iff it reaches an accepting state within `(w.length + 2) * D.states + 1`
steps. -/
def BinDFA2.accepts (D : BinDFA2) (w : List Bool) : Bool :=
  D.runFuel w ((w.length + 2) * D.states + 1) D.start 1

/-! ## Section 2: Pigeonhole Fuel Equivalence for `BinDFA2` -/

/-- Generic deterministic trace pigeonhole lemma: if a deterministic transition `step : α → α`
on a finite type `α` first hits a predicate `stop` at time `t`, then `t < Fintype.card α`. -/
private lemma first_hit_lt_card {α : Type*} [Fintype α] (step : α → α) (stop : α → Prop)
    (x : α) (t : ℕ) (ht : stop (step^[t] x)) (hmin : ∀ s < t, ¬ stop (step^[s] x)) :
    t < Fintype.card α := by
  by_contra hge
  push Not at hge
  have hlt : Fintype.card α < Fintype.card (Fin (t + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (t + 1) => step^[k.val] x) hlt
  have hlt_ij : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  rcases hlt_ij with h | h
  · let s := i.val + (t - j.val)
    have hs_lt : s < t := by omega
    have htrace : step^[s] x = step^[t] x := by
      have h1 : s = (t - j.val) + i.val := by omega
      have h2 : t = (t - j.val) + j.val := by omega
      rw [h1, Function.iterate_add_apply, heq, ← Function.iterate_add_apply, ← h2]
    exact hmin s hs_lt (htrace ▸ ht)
  · let s := j.val + (t - i.val)
    have hs_lt : s < t := by omega
    have htrace : step^[s] x = step^[t] x := by
      have h1 : s = (t - i.val) + j.val := by omega
      have h2 : t = (t - i.val) + i.val := by omega
      rw [h1, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply, ← h2]
    exact hmin s hs_lt (htrace ▸ ht)

/-- Head movement update on a binary tape of length `len`. -/
def binMovePos (len pos : ℕ) (mv : BinMove) : ℕ :=
  match mv with
  | .left => pos - 1
  | .stay => pos
  | .right => min (pos + 1) (len + 1)

/-- Monotonicity of `BinDFA2.runFuel` in the fuel argument. -/
lemma BinDFA2.runFuel_mono (D : BinDFA2) (w : List Bool) :
    ∀ {f₁ f₂ : ℕ}, f₁ ≤ f₂ → ∀ q pos,
      D.runFuel w f₁ q pos = true → D.runFuel w f₂ q pos = true
  | 0, _, _, _, _, h => by simp [BinDFA2.runFuel] at h
  | f₁ + 1, 0, hle, _, _, _ => by omega
  | f₁ + 1, f₂ + 1, hle, q, pos, h => by
    simp only [BinDFA2.runFuel] at h ⊢
    by_cases hacc : D.isAccept q = true
    · simp [hacc]
    · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
      by_cases hrej : D.isReject q = true
      · simp [haccF, hrej] at h
      · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
        simp only [haccF, Bool.false_eq_true, ↓reduceIte, hrejF] at h ⊢
        exact D.runFuel_mono w (Nat.le_of_succ_le_succ hle) _ _ h

/-- Single unconditional configuration step of `BinDFA2` on the finite configuration space
`Fin D.states × Fin (w.length + 2)`. -/
private def BinDFA2.stepBounded (D : BinDFA2) (w : List Bool)
    (cfg : Fin D.states × Fin (w.length + 2)) : Fin D.states × Fin (w.length + 2) :=
  let (q', mv) := D.step cfg.1 (binTapeAt w cfg.2.val)
  (q', ⟨binMovePos w.length cfg.2.val mv, by
    have hlt := cfg.2.isLt
    cases mv <;> simp only [binMovePos] <;> omega⟩)

private lemma BinDFA2.runFuel_eq_true_iff_hit (D : BinDFA2) (w : List Bool) :
    ∀ (k : ℕ) (cfg : Fin D.states × Fin (w.length + 2)),
      D.runFuel w k cfg.1 cfg.2.val = true ↔
        ∃ t < k,
          D.isAccept ((D.stepBounded w)^[t] cfg).1 = true ∧
          ∀ s < t,
            D.isAccept ((D.stepBounded w)^[s] cfg).1 = false ∧
            D.isReject ((D.stepBounded w)^[s] cfg).1 = false
  | 0, cfg => by
    simp [BinDFA2.runFuel]
  | k + 1, cfg => by
    rcases cfg with ⟨q, pos⟩
    simp only [BinDFA2.runFuel]
    by_cases hacc : D.isAccept q = true
    · simp only [hacc, ↓reduceIte, true_iff]
      exact ⟨0, Nat.zero_lt_succ k, by simpa using hacc, fun s hs => by omega⟩
    · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
      by_cases hrej : D.isReject q = true
      · simp only [haccF, Bool.false_eq_true, ↓reduceIte, hrej, false_iff, not_exists, not_and]
        intro t _ hta hmin
        cases t with
        | zero => simp [haccF] at hta
        | succ t' =>
          have h0 := (hmin 0 (Nat.zero_lt_succ t')).2
          simp [hrej] at h0
      · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
        simp only [haccF, Bool.false_eq_true, ↓reduceIte, hrejF]
        have hstep_val :
            D.runFuel w k (D.step q (binTapeAt w pos.val)).1
              (match (D.step q (binTapeAt w pos.val)).2 with
                | .left => pos.val - 1
                | .stay => pos.val
                | .right => min (pos.val + 1) (w.length + 1)) =
            D.runFuel w k (D.stepBounded w (q, pos)).1 (D.stepBounded w (q, pos)).2.val := by
          rfl
        rw [hstep_val, D.runFuel_eq_true_iff_hit w k (D.stepBounded w (q, pos))]
        constructor
        · rintro ⟨t, ht, hta, hmin⟩
          refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, ?_⟩
          · simpa [Function.iterate_succ_apply] using hta
          · intro s hs
            cases s with
            | zero => simp [haccF, hrejF]
            | succ s' =>
              simpa [Function.iterate_succ_apply] using hmin s' (Nat.lt_of_succ_lt_succ hs)
        · rintro ⟨t, ht, hta, hmin⟩
          cases t with
          | zero => simp [haccF] at hta
          | succ t' =>
            refine ⟨t', Nat.lt_of_succ_lt_succ ht, ?_, ?_⟩
            · simpa [Function.iterate_succ_apply] using hta
            · intro s hs
              simpa [Function.iterate_succ_apply] using hmin (s + 1) (Nat.succ_lt_succ hs)

/-- A `BinDFA2` accepts `w` within the standard fuel bound iff it reaches an accepting state for
some finite amount of fuel. -/
theorem BinDFA2.accepts_eq_true_iff (D : BinDFA2) (w : List Bool) :
    D.accepts w = true ↔ ∃ fuel, D.runFuel w fuel D.start 1 = true := by
  constructor
  · intro h
    exact ⟨(w.length + 2) * D.states + 1, h⟩
  · rintro ⟨fuel, hfuel⟩
    let cfg0 : Fin D.states × Fin (w.length + 2) := (D.start, ⟨1, by omega⟩)
    obtain ⟨t, _, hta, hmin⟩ := (D.runFuel_eq_true_iff_hit w fuel cfg0).mp hfuel
    have ht_lt : t < Fintype.card (Fin D.states × Fin (w.length + 2)) :=
      first_hit_lt_card (D.stepBounded w) (fun c => D.isAccept c.1 = true) cfg0 t hta
        (fun s hs hacc => by
          have := (hmin s hs).1
          rw [hacc] at this
          exact Bool.noConfusion this)
    have hcard : Fintype.card (Fin D.states × Fin (w.length + 2)) = (w.length + 2) * D.states := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    rw [hcard] at ht_lt
    exact (D.runFuel_eq_true_iff_hit w ((w.length + 2) * D.states + 1) cfg0).mpr
      ⟨t, by omega, hta, hmin⟩

/-! ## Section 3: Fixed-Length `h^2`-Bit Block Encoding of `Rel h` -/

lemma zero_lt_sq {h : ℕ} (hh : 2 ≤ h) : 0 < h * h := by nlinarith

lemma sq_sub_one_lt {h : ℕ} (hh : 2 ≤ h) : h * h - 1 < h * h := by
  have : 4 ≤ h * h := by nlinarith
  omega

/-- Encode a binary relation `R : Rel h` as a list of `h * h` bits in row-major order. -/
def encRel (h : ℕ) (R : Rel h) : List Bool :=
  List.ofFn fun k : Fin (h * h) =>
    have hh_pos : 0 < h := by
      cases h with
      | zero => exact absurd k.isLt (Nat.not_lt_zero _)
      | succ _ => exact Nat.succ_pos _
    R.rel ⟨k.val / h, Nat.div_lt_of_lt_mul k.isLt⟩ ⟨k.val % h, Nat.mod_lt k.val hh_pos⟩

/-- Encode a word `W : List (Rel h)` as the concatenation of `h * h`-bit blocks. -/
def encWord (h : ℕ) (W : List (Rel h)) : List Bool :=
  (W.map (encRel h)).flatten

@[simp]
lemma encRel_length (h : ℕ) (R : Rel h) : (encRel h R).length = h * h := by
  simp [encRel]

@[simp]
lemma encWord_nil (h : ℕ) : encWord h [] = [] := rfl

@[simp]
lemma encWord_cons (h : ℕ) (R : Rel h) (W : List (Rel h)) :
    encWord h (R :: W) = encRel h R ++ encWord h W := rfl

lemma encWord_append (h : ℕ) (W₁ W₂ : List (Rel h)) :
    encWord h (W₁ ++ W₂) = encWord h W₁ ++ encWord h W₂ := by
  simp [encWord]

@[simp]
lemma encWord_length (h : ℕ) (W : List (Rel h)) :
    (encWord h W).length = W.length * (h * h) := by
  induction W with
  | nil => simp
  | cons R W ih =>
    simp only [encWord_cons, List.length_append, encRel_length, ih, List.length_cons]
    ring

lemma encRel_getElem (h : ℕ) (R : Rel h) (i j : Fin h)
    (hlt : i.val * h + j.val < (encRel h R).length := by
      rw [encRel_length]
      calc i.val * h + j.val < i.val * h + h := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * h := by ring
        _ ≤ h * h := Nat.mul_le_mul_right h i.isLt) :
    (encRel h R)[i.val * h + j.val]'hlt = R.rel i j := by
  have hh_pos : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  simp only [encRel, List.getElem_ofFn]
  congr 1
  · apply Fin.ext
    change (i.val * h + j.val) / h = i.val
    rw [Nat.mul_comm, Nat.mul_add_div hh_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · apply Fin.ext
    change (i.val * h + j.val) % h = j.val
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

lemma encWord_getElem (h : ℕ) (W : List (Rel h)) (t off : ℕ)
    (ht : t < W.length) (hoff : off < h * h)
    (hlt : t * (h * h) + off < (encWord h W).length := by
      rw [encWord_length]
      calc t * (h * h) + off < t * (h * h) + h * h := Nat.add_lt_add_left hoff _
        _ = (t + 1) * (h * h) := by ring
        _ ≤ W.length * (h * h) := Nat.mul_le_mul_right (h * h) ht)
    (hoff' : off < (encRel h (W[t]'ht)).length := by rw [encRel_length]; exact hoff) :
    (encWord h W)[t * (h * h) + off]'hlt = (encRel h (W[t]'ht))[off]'hoff' := by
  induction W generalizing t with
  | nil => exact absurd ht (Nat.not_lt_zero _)
  | cons R W ih =>
    cases t with
    | zero =>
      simp only [encWord_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [encRel_length]; exact hoff)]
    | succ t' =>
      simp only [encWord_cons, List.getElem_cons_succ]
      have hge : (encRel h R).length ≤ (t' + 1) * (h * h) + off := by
        rw [encRel_length]
        nlinarith
      rw [List.getElem_append_right hge]
      have hidx : (t' + 1) * (h * h) + off - (encRel h R).length = t' * (h * h) + off := by
        rw [encRel_length]
        have : (t' + 1) * (h * h) + off = t' * (h * h) + off + h * h := by ring
        omega
      simp only [hidx]
      exact ih t' (Nat.lt_of_succ_lt_succ ht)
        (by rw [encWord_length]; nlinarith [Nat.lt_of_succ_lt_succ ht]) hoff'

/-! ## Section 4: Polynomial-State Binary `1NFA` Recognizing Encoded `OWLh` -/

/-- State type for the binary `1NFA` recognizing encoded `OWLh`.
- `Sum.inl i` represents being at a block boundary in node `i : Fin h`.
- `Sum.inr (i, j, k)` represents guessing edge `(i, j)` for the current block, having already
  read bits `0, ..., k.val` and verified the edge bit if `i * h + j ≤ k.val`. -/
abbrev OWLState (h : ℕ) := Fin h ⊕ (Fin h × Fin h × Fin (h * h - 1))

/-- Explicit equivalence between `OWLState h` and `Fin (h + h * h * (h * h - 1))`. -/
def owlStateEquiv (h : ℕ) : OWLState h ≃ Fin (h + h * h * (h * h - 1)) :=
  (Equiv.sumCongr (Equiv.refl (Fin h))
    (((Equiv.prodAssoc (Fin h) (Fin h) (Fin (h * h - 1))).symm.trans
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin (h * h - 1))))).trans
      finProdFinEquiv)).trans
    finSumFinEquiv

/-- Initial state predicate for the `OWLState h` binary `1NFA` (any boundary node). -/
def owlStart (h : ℕ) : OWLState h → Bool
  | .inl _ => true
  | .inr _ => false

/-- Accepting state predicate for the `OWLState h` binary `1NFA` (any boundary node). -/
def owlAccept (h : ℕ) : OWLState h → Bool
  | .inl _ => true
  | .inr _ => false

/-- Bit-level transition relation of the `OWLState h` binary `1NFA` verifying guessed edges. -/
def owlStep (h : ℕ) : OWLState h → Bool → OWLState h → Bool
  | .inl i, b, .inr (i', j, k) =>
      decide (i' = i ∧ k.val = 0 ∧ (i.val * h + j.val = 0 → b = true))
  | .inr (i, j, k), b, .inr (i', j', k') =>
      decide (i' = i ∧ j' = j ∧ k'.val = k.val + 1 ∧
        (i.val * h + j.val = k.val + 1 → b = true))
  | .inr (i, j, k), b, .inl j' =>
      decide (j' = j ∧ k.val + 1 = h * h - 1 ∧
        (i.val * h + j.val = h * h - 1 → b = true))
  | .inl _, _, .inl _ => false

/-- Binary `1NFA` with `h + h * h * (h * h - 1) ≤ h ^ 4 + h` states recognizing encoded `OWLh`. -/
def owlBinNFA (h : ℕ) (_hh : 2 ≤ h) : BinNFA1 where
  states := h + h * h * (h * h - 1)
  start q := owlStart h ((owlStateEquiv h).symm q)
  step q b q' := owlStep h ((owlStateEquiv h).symm q) b ((owlStateEquiv h).symm q')
  accept q := owlAccept h ((owlStateEquiv h).symm q)

theorem owlBinNFA_states_le (h : ℕ) (hh : 2 ≤ h) :
    (owlBinNFA h hh).states ≤ h ^ 4 + h := by
  change h + h * h * (h * h - 1) ≤ h ^ 4 + h
  have h1 : h * h * (h * h - 1) ≤ h * h * (h * h) :=
    Nat.mul_le_mul_left (h * h) (Nat.sub_le (h * h) 1)
  have h2 : h * h * (h * h) = h ^ 4 := by ring
  omega

/-- Single-bit transition on reachable state sets of a `BinNFA1`. -/
def BinNFA1.stepSet (M : BinNFA1) (S : Fin M.states → Bool) (b : Bool) : Fin M.states → Bool :=
  fun q => decide (∃ r : Fin M.states, S r = true ∧ M.step r b q = true)

/-- Forward (left-to-right) subset reachability for a `BinNFA1`. -/
def BinNFA1.reachFrom (M : BinNFA1) (S : Fin M.states → Bool) : List Bool → Fin M.states → Bool
  | [] => S
  | b :: w => M.reachFrom (M.stepSet S b) w

lemma BinNFA1.reachFrom_append (M : BinNFA1) (S : Fin M.states → Bool) (u v : List Bool) :
    M.reachFrom S (u ++ v) = M.reachFrom (M.reachFrom S u) v := by
  induction u generalizing S with
  | nil => rfl
  | cons b u ih => exact ih (M.stepSet S b)

lemma BinNFA1.reach_reverse_eq_reachFrom (M : BinNFA1) (w : List Bool) :
    M.reach w.reverse = M.reachFrom M.start w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u b ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [M.reachFrom_append, ← ih]
    funext q
    rfl

private def boundaryPred (h : ℕ) (hh : 2 ≤ h) (P : Fin h → Bool) :
    Fin (owlBinNFA h hh).states → Bool :=
  fun q =>
    match (owlStateEquiv h).symm q with
    | .inl i => P i
    | .inr _ => false

private def interiorPred (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) (m : ℕ) :
    Fin (owlBinNFA h hh).states → Bool :=
  fun q =>
    match (owlStateEquiv h).symm q with
    | .inl _ => false
    | .inr (i, j, k) =>
        decide (k.val = m ∧ P i = true ∧ (i.val * h + j.val ≤ m → R.rel i j = true))

private lemma owlBinNFA_stepSet_iff (h : ℕ) (hh : 2 ≤ h)
    (S : Fin (owlBinNFA h hh).states → Bool) (b : Bool) (s : OWLState h) :
    (owlBinNFA h hh).stepSet S b (owlStateEquiv h s) = true ↔
      ∃ r : OWLState h, S (owlStateEquiv h r) = true ∧ owlStep h r b s = true := by
  unfold BinNFA1.stepSet
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨r, hSr, hstep⟩
    have hr : (owlStateEquiv h) ((owlStateEquiv h).symm r) = r :=
      (owlStateEquiv h).apply_symm_apply r
    refine ⟨(owlStateEquiv h).symm r, ?_, ?_⟩
    · rw [hr]; exact hSr
    · simpa [owlBinNFA] using hstep
  · rintro ⟨r, hSr, hstep⟩
    exact ⟨owlStateEquiv h r, hSr, by simpa [owlBinNFA] using hstep⟩

private lemma encRel_bit_eq_rel_of_eq (h : ℕ) (R : Rel h) (i j : Fin h) (idx : ℕ)
    (hidx : idx < (encRel h R).length) (heq : i.val * h + j.val = idx) :
    (encRel h R)[idx]'hidx = R.rel i j := by
  subst heq
  exact encRel_getElem h R i j hidx

private lemma owlBinNFA_block_step0 (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) :
    (owlBinNFA h hh).stepSet (boundaryPred h hh P)
        ((encRel h R)[0]'(by rw [encRel_length]; exact zero_lt_sq hh)) =
      interiorPred h hh R P 0 := by
  funext q
  obtain ⟨s, rfl⟩ := (owlStateEquiv h).surjective q
  apply Bool.eq_iff_iff.mpr
  rw [owlBinNFA_stepSet_iff]
  cases s with
  | inl j' =>
    simp only [interiorPred, Equiv.symm_apply_apply, Bool.false_eq_true, iff_false, not_exists,
      not_and]
    rintro (i | ⟨i, j, k⟩) hS hstep
    · simp [owlStep] at hstep
    · simp [boundaryPred] at hS
  | inr x =>
    rcases x with ⟨i, j, k⟩
    simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hS, hstep⟩
      rcases r with i' | ⟨i', j', k'⟩
      · simp only [boundaryPred, Equiv.symm_apply_apply] at hS
        simp only [owlStep, decide_eq_true_eq] at hstep
        rcases hstep with ⟨rfl, hk0, hbit⟩
        refine ⟨hk0, hS, fun hle => ?_⟩
        have h0 : i.val * h + j.val = 0 := Nat.eq_zero_of_le_zero hle
        rw [← encRel_bit_eq_rel_of_eq h R i j 0 _ h0]
        exact hbit h0
      · simp [boundaryPred] at hS
    · rintro ⟨hk0, hPi, hrel⟩
      refine ⟨.inl i, by simp [boundaryPred, hPi], ?_⟩
      simp only [owlStep, decide_eq_true_eq, true_and]
      refine ⟨hk0, fun h0 => ?_⟩
      rw [encRel_bit_eq_rel_of_eq h R i j 0 _ h0]
      exact hrel (Nat.le_of_eq h0)

private lemma owlBinNFA_block_step_mid (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool)
    (m : ℕ) (hm : m + 1 < h * h - 1) :
    (owlBinNFA h hh).stepSet (interiorPred h hh R P m)
        ((encRel h R)[m + 1]'(by rw [encRel_length]; omega)) =
      interiorPred h hh R P (m + 1) := by
  funext q
  obtain ⟨s, rfl⟩ := (owlStateEquiv h).surjective q
  apply Bool.eq_iff_iff.mpr
  rw [owlBinNFA_stepSet_iff]
  cases s with
  | inl j' =>
    have hR : interiorPred h hh R P (m + 1) (owlStateEquiv h (.inl j')) = false := by
      simp [interiorPred]
    rw [hR]
    simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
    rintro (i | ⟨i, j, k⟩) hS hstep
    · simp [interiorPred] at hS
    · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
      simp only [owlStep, decide_eq_true_eq] at hstep
      omega
  | inr x =>
    rcases x with ⟨i, j, k'⟩
    have hR : interiorPred h hh R P (m + 1) (owlStateEquiv h (.inr (i, j, k'))) = true ↔
        k'.val = m + 1 ∧ P i = true ∧ (i.val * h + j.val ≤ m + 1 → R.rel i j = true) := by
      simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq]
    rw [hR]
    constructor
    · rintro ⟨r, hS, hstep⟩
      rcases r with i0 | ⟨i0, j0, k0⟩
      · simp [interiorPred] at hS
      · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
        simp only [owlStep, decide_eq_true_eq] at hstep
        rcases hS with ⟨hk0, hPi, hrel⟩
        rcases hstep with ⟨rfl, rfl, hk', hbit⟩
        refine ⟨by omega, hPi, fun hle => ?_⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact hrel (Nat.lt_succ_iff.mp hlt)
        · rw [← encRel_bit_eq_rel_of_eq h R i j (m + 1) _ heq]
          exact hbit (by omega)
    · rintro ⟨hk', hPi, hrel⟩
      refine ⟨.inr (i, j, ⟨m, by omega⟩), ?_, ?_⟩
      · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq, true_and]
        exact ⟨hPi, fun hle => hrel (Nat.le_succ_of_le hle)⟩
      · simp only [owlStep, decide_eq_true_eq, true_and]
        refine ⟨hk', fun heq => ?_⟩
        rw [encRel_bit_eq_rel_of_eq h R i j (m + 1) _ heq]
        exact hrel (Nat.le_of_eq heq)

private lemma owlBinNFA_block_step_last (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) :
    (owlBinNFA h hh).stepSet (interiorPred h hh R P (h * h - 2))
        ((encRel h R)[h * h - 1]'(by rw [encRel_length]; exact sq_sub_one_lt hh)) =
      boundaryPred h hh (fun j => decide (∃ i : Fin h, P i = true ∧ R.rel i j = true)) := by
  have hB : 4 ≤ h * h := by nlinarith
  funext q
  obtain ⟨s, rfl⟩ := (owlStateEquiv h).surjective q
  apply Bool.eq_iff_iff.mpr
  rw [owlBinNFA_stepSet_iff]
  cases s with
  | inr x =>
    rcases x with ⟨i, j, k'⟩
    simp only [boundaryPred, Equiv.symm_apply_apply, Bool.false_eq_true, iff_false, not_exists,
      not_and]
    rintro (i0 | ⟨i0, j0, k0⟩) hS hstep
    · simp [interiorPred] at hS
    · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
      simp only [owlStep, decide_eq_true_eq] at hstep
      have := k'.isLt
      omega
  | inl j' =>
    simp only [boundaryPred, Equiv.symm_apply_apply, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hS, hstep⟩
      rcases r with i0 | ⟨i0, j0, k0⟩
      · simp [interiorPred] at hS
      · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
        simp only [owlStep, decide_eq_true_eq] at hstep
        rcases hS with ⟨hk0, hPi, hrel⟩
        rcases hstep with ⟨rfl, _, hbit⟩
        refine ⟨i0, hPi, ?_⟩
        have hidx_lt : i0.val * h + j'.val < h * h := by
          calc i0.val * h + j'.val < i0.val * h + h := Nat.add_lt_add_left j'.isLt _
            _ = (i0.val + 1) * h := by ring
            _ ≤ h * h := Nat.mul_le_mul_right h i0.isLt
        by_cases hlast : i0.val * h + j'.val = h * h - 1
        · rw [← encRel_bit_eq_rel_of_eq h R i0 j' (h * h - 1) _ hlast]
          exact hbit hlast
        · exact hrel (by omega)
    · rintro ⟨i, hPi, hRij⟩
      refine ⟨.inr (i, j', ⟨h * h - 2, by omega⟩), ?_, ?_⟩
      · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq, true_and]
        exact ⟨hPi, fun _ => hRij⟩
      · simp only [owlStep, decide_eq_true_eq, true_and]
        refine ⟨by omega, fun hlast => ?_⟩
        rw [encRel_bit_eq_rel_of_eq h R i j' (h * h - 1) _ hlast]
        exact hRij

private lemma owlBinNFA_reachFrom_encRel_take (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) :
    ∀ m : ℕ, m < h * h - 1 →
      (owlBinNFA h hh).reachFrom (boundaryPred h hh P) ((encRel h R).take (m + 1)) =
        interiorPred h hh R P m
  | 0, hm => by
    have h0 : 0 < (encRel h R).length := by rw [encRel_length]; omega
    rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append]
    exact owlBinNFA_block_step0 h hh R P
  | m + 1, hm => by
    have hm1 : m + 1 < (encRel h R).length := by rw [encRel_length]; omega
    rw [List.take_succ_eq_append_getElem hm1, BinNFA1.reachFrom_append,
      owlBinNFA_reachFrom_encRel_take h hh R P m (by omega)]
    exact owlBinNFA_block_step_mid h hh R P m hm

private lemma owlBinNFA_reachFrom_encRel (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) :
    (owlBinNFA h hh).reachFrom (boundaryPred h hh P) (encRel h R) =
      boundaryPred h hh (fun j => decide (∃ i : Fin h, P i = true ∧ R.rel i j = true)) := by
  have hB : 4 ≤ h * h := by nlinarith
  have hlen : (encRel h R).length = h * h := encRel_length h R
  have hsplit : encRel h R =
      (encRel h R).take (h * h - 1) ++
        [(encRel h R)[h * h - 1]'(by rw [hlen]; exact sq_sub_one_lt hh)] := by
    calc encRel h R
      _ = (encRel h R).take (encRel h R).length := List.take_length.symm
      _ = (encRel h R).take ((h * h - 1) + 1) := by
            congr 1
            omega
      _ = (encRel h R).take (h * h - 1) ++
            [(encRel h R)[h * h - 1]'(by rw [hlen]; exact sq_sub_one_lt hh)] :=
            List.take_succ_eq_append_getElem (by rw [hlen]; exact sq_sub_one_lt hh)
  have htake : (encRel h R).take (h * h - 1) = (encRel h R).take ((h * h - 2) + 1) := by
    congr 1
    omega
  rw [hsplit, BinNFA1.reachFrom_append, htake,
    owlBinNFA_reachFrom_encRel_take h hh R P (h * h - 2) (by omega)]
  exact owlBinNFA_block_step_last h hh R P

private lemma owlBinNFA_reachFrom_encWord (h : ℕ) (hh : 2 ≤ h) (W : List (Rel h))
    (P : Fin h → Bool) :
    (owlBinNFA h hh).reachFrom (boundaryPred h hh P) (encWord h W) =
      boundaryPred h hh (fun j => decide (∃ i : Fin h, P i = true ∧ W.prod.rel i j = true)) := by
  induction W generalizing P with
  | nil =>
    simp only [encWord_nil, BinNFA1.reachFrom, List.prod_nil, Rel.one_rel, decide_eq_true_eq]
    congr 1
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hPj
      exact ⟨j, hPj, rfl⟩
    · rintro ⟨i, hPi, rfl⟩
      exact hPi
  | cons R W ih =>
    rw [encWord_cons, BinNFA1.reachFrom_append, owlBinNFA_reachFrom_encRel, ih]
    congr 1
    funext z
    apply Bool.eq_iff_iff.mpr
    simp only [List.prod_cons, Rel.mul_rel, decide_eq_true_eq]
    constructor
    · rintro ⟨y, ⟨x, hPx, hRxy⟩, hWyz⟩
      exact ⟨x, hPx, y, hRxy, hWyz⟩
    · rintro ⟨x, hPx, y, hRxy, hWyz⟩
      exact ⟨y, ⟨x, hPx, hRxy⟩, hWyz⟩

/-- `owlBinNFA h hh` accepts `encWord h W` iff `W` is live (i.e. `W.prod ≠ Rel.zero h`). -/
theorem owlBinNFA_accepts_encWord (h : ℕ) (hh : 2 ≤ h) (W : List (Rel h)) :
    (owlBinNFA h hh).accepts (encWord h W) = decide (Rel.isLive W) := by
  have hstart : (owlBinNFA h hh).start = boundaryPred h hh (fun _ => true) := by
    funext q
    simp only [owlBinNFA, boundaryPred]
    cases (owlStateEquiv h).symm q <;> rfl
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Rel.isLive]
  simp only [BinNFA1.accepts, BinNFA1.reach_reverse_eq_reachFrom, hstart,
    owlBinNFA_reachFrom_encWord, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hreach, _⟩
    cases hs : (owlStateEquiv h).symm q with
    | inl j =>
      simp only [boundaryPred, hs, decide_eq_true_eq, true_and] at hreach
      obtain ⟨i, hrel⟩ := hreach
      intro hzero
      have := congrArg (fun R : Rel h => R.rel i j) hzero
      simp [hrel] at this
    | inr x =>
      simp [boundaryPred, hs] at hreach
  · intro hne
    have hex : ∃ i j : Fin h, W.prod.rel i j = true := by
      by_contra hall
      push Not at hall
      apply hne
      apply Rel.ext
      funext i j
      exact Bool.eq_false_iff.mpr (hall i j)
    obtain ⟨i, j, hij⟩ := hex
    refine ⟨owlStateEquiv h (.inl j), ?_, ?_⟩
    · simp only [boundaryPred, Equiv.symm_apply_apply, decide_eq_true_eq, true_and]
      exact ⟨i, hij⟩
    · simp [owlBinNFA, owlAccept]

/-! ## Section 5: `(2 * D.states + 2)`-State `GenDFA2 (Rel h)` Simulation of `BinDFA2` -/

/-- State space of the `GenDFA2 (Rel h)` simulating a binary `BinDFA2` with `n` states. -/
inductive SimState (n : ℕ) where
  | init
  | acc
  | atSide (q : Fin n) (side : Bool)
  deriving DecidableEq

/-- Explicit equivalence `SimState n ≃ Fin (2 * n + 2)`. -/
def simStateEquiv (n : ℕ) : SimState n ≃ Fin (2 * n + 2) :=
  let e1 : SimState n ≃ (Fin n × Fin 2) ⊕ Fin 2 :=
    { toFun := fun
        | .atSide q side => Sum.inl (q, if side then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        | .init => Sum.inr ⟨0, by omega⟩
        | .acc => Sum.inr ⟨1, by omega⟩
      invFun := fun
        | Sum.inl (q, b) => .atSide q (b.val == 1)
        | Sum.inr b => if b.val == 0 then .init else .acc
      left_inv := fun s => by
        cases s with
        | init => rfl
        | acc => rfl
        | atSide q side => cases side <;> rfl
      right_inv := fun x => by
        rcases x with ⟨q, b⟩ | b
        · rcases b with ⟨_ | _ | _, hb⟩
          · rfl
          · rfl
          · omega
        · rcases b with ⟨_ | _ | _, hb⟩
          · rfl
          · rfl
          · omega }
  e1.trans
    ((Equiv.sumCongr
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)))
      (Equiv.refl (Fin 2))).trans finSumFinEquiv)

/-- Outcome of simulating `D` locally inside a single `h * h`-bit block `encRel h R`. -/
inductive BlockOutcome (n : ℕ) where
  | accept
  | exitLeft (q : Fin n)
  | exitRight (q : Fin n)
  | rejectOrLoop
  deriving DecidableEq

/-- Run `D` locally inside the `h * h`-bit block `encRel h R` for `fuel` steps starting at
`(q, off)`. -/
def blockRunFuel (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (R : Rel h) :
    ℕ → Fin D.states → Fin (h * h) → BlockOutcome D.states
  | 0, _, _ => .rejectOrLoop
  | fuel + 1, q, off =>
    if D.isAccept q then .accept
    else if D.isReject q then .rejectOrLoop
    else
      let b := (encRel h R)[off.val]'(by rw [encRel_length]; exact off.isLt)
      let (q', mv) := D.step q (.bit b)
      match mv with
      | .left =>
        if h0 : off.val = 0 then .exitLeft q'
        else blockRunFuel h hh D R fuel q' ⟨off.val - 1, by omega⟩
      | .stay =>
        blockRunFuel h hh D R fuel q' off
      | .right =>
        if hlast : off.val + 1 = h * h then .exitRight q'
        else blockRunFuel h hh D R fuel q' ⟨off.val + 1, by omega⟩

/-- Summary transition of `D` across block `encRel h R` starting on `side` (`false` = left end
`0`, `true` = right end `h * h - 1`), with fuel `(h * h) * D.states + 1`. -/
def blockExit (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (R : Rel h)
    (q : Fin D.states) (side : Bool) : BlockOutcome D.states :=
  let off0 : Fin (h * h) :=
    if side then ⟨h * h - 1, sq_sub_one_lt hh⟩ else ⟨0, zero_lt_sq hh⟩
  blockRunFuel h hh D R ((h * h) * D.states + 1) q off0

/-- Macro-head movement induced by a `BinMove` at the left endmarker `⊢`. -/
def leftEndMove : BinMove → GenMove
  | .right => .right
  | _ => .stay

/-- Macro-head movement induced by a `BinMove` at the right endmarker `⊣`. -/
def rightEndMove : BinMove → GenMove
  | .left => .left
  | _ => .stay

/-- Transition function of `simGenDFA2` on `SimState D.states`. -/
def simStep (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) :
    SimState D.states → GenTapeSym (Rel h) → Option (SimState D.states × GenMove)
  | .init, .leftEnd => some (.atSide D.start false, .right)
  | .init, _ => none
  | .acc, _ => none
  | .atSide q _, .leftEnd =>
    if D.isAccept q then some (.acc, .stay)
    else if D.isReject q then none
    else
      let (q', mv) := D.step q .leftEnd
      some (.atSide q' false, leftEndMove mv)
  | .atSide q _, .rightEnd =>
    if D.isAccept q then some (.acc, .stay)
    else if D.isReject q then none
    else
      let (q', mv) := D.step q .rightEnd
      some (.atSide q' true, rightEndMove mv)
  | .atSide q side, .sym R =>
    match blockExit h hh D R q side with
    | .accept => some (.acc, .stay)
    | .exitLeft q' => some (.atSide q' true, .left)
    | .exitRight q' => some (.atSide q' false, .right)
    | .rejectOrLoop => none

/-- `(2 * D.states + 2)`-state `GenDFA2 (Rel h)` simulating binary `BinDFA2` `D` on `encWord h`. -/
def simGenDFA2 (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) : GenDFA2 (Rel h) where
  states := 2 * D.states + 2
  start := simStateEquiv D.states .init
  isAccept q :=
    match (simStateEquiv D.states).symm q with
    | .acc => true
    | _ => false
  step q sym :=
    match simStep h hh D ((simStateEquiv D.states).symm q) sym with
    | none => none
    | some (s', mv) => some (simStateEquiv D.states s', mv)

lemma simGenDFA2_states (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) :
    (simGenDFA2 h hh D).states = 2 * D.states + 2 := rfl

/-! ### Block Pigeonhole Equivalence -/

private def blockImmediate (h : ℕ) (D : BinDFA2) (R : Rel h)
    (cfg : Fin D.states × Fin (h * h)) : Option (BlockOutcome D.states) :=
  if D.isAccept cfg.1 then some .accept
  else if D.isReject cfg.1 then some .rejectOrLoop
  else
    let b := (encRel h R)[cfg.2.val]'(by rw [encRel_length]; exact cfg.2.isLt)
    let (q', mv) := D.step cfg.1 (.bit b)
    match mv with
    | .left => if cfg.2.val = 0 then some (.exitLeft q') else none
    | .stay => none
    | .right => if cfg.2.val + 1 = h * h then some (.exitRight q') else none

private def blockStepCfg (h : ℕ) (D : BinDFA2) (R : Rel h)
    (cfg : Fin D.states × Fin (h * h)) : Fin D.states × Fin (h * h) :=
  let b := (encRel h R)[cfg.2.val]'(by rw [encRel_length]; exact cfg.2.isLt)
  let (q', mv) := D.step cfg.1 (.bit b)
  match mv with
  | .left =>
    if h0 : cfg.2.val = 0 then cfg
    else (q', ⟨cfg.2.val - 1, by omega⟩)
  | .stay => (q', cfg.2)
  | .right =>
    if hlast : cfg.2.val + 1 = h * h then cfg
    else (q', ⟨cfg.2.val + 1, by omega⟩)

private lemma blockImmediate_step (h : ℕ) (D : BinDFA2) (R : Rel h)
    (q : Fin D.states) (off : Fin (h * h))
    (hacc : D.isAccept q = false) (hrej : D.isReject q = false)
    (q' : Fin D.states) (mv : BinMove)
    (hstep : D.step q (.bit ((encRel h R)[off.val]'(by rw [encRel_length]; exact off.isLt))) =
      (q', mv)) :
    blockImmediate h D R (q, off) =
      match mv with
      | .left => if off.val = 0 then some (.exitLeft q') else none
      | .stay => none
      | .right => if off.val + 1 = h * h then some (.exitRight q') else none := by
  unfold blockImmediate
  simp only [hacc, Bool.false_eq_true, ↓reduceIte, hrej, hstep]
  cases mv <;> rfl

private lemma blockStepCfg_step (h : ℕ) (D : BinDFA2) (R : Rel h)
    (q : Fin D.states) (off : Fin (h * h))
    (q' : Fin D.states) (mv : BinMove)
    (hstep : D.step q (.bit ((encRel h R)[off.val]'(by rw [encRel_length]; exact off.isLt))) =
      (q', mv)) :
    blockStepCfg h D R (q, off) =
      match mv with
      | .left => if _ : off.val = 0 then (q, off) else (q', ⟨off.val - 1, by omega⟩)
      | .stay => (q', off)
      | .right =>
        if _ : off.val + 1 = h * h then (q, off) else (q', ⟨off.val + 1, by omega⟩) := by
  unfold blockStepCfg
  simp only [hstep]
  cases mv <;> rfl

private lemma blockRunFuel_succ_step (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (R : Rel h)
    (k : ℕ) (q : Fin D.states) (off : Fin (h * h))
    (hacc : D.isAccept q = false) (hrej : D.isReject q = false)
    (q' : Fin D.states) (mv : BinMove)
    (hstep : D.step q (.bit ((encRel h R)[off.val]'(by rw [encRel_length]; exact off.isLt))) =
      (q', mv)) :
    blockRunFuel h hh D R (k + 1) q off =
      match mv with
      | .left =>
        if _ : off.val = 0 then .exitLeft q'
        else blockRunFuel h hh D R k q' ⟨off.val - 1, by omega⟩
      | .stay => blockRunFuel h hh D R k q' off
      | .right =>
        if _ : off.val + 1 = h * h then .exitRight q'
        else blockRunFuel h hh D R k q' ⟨off.val + 1, by omega⟩ := by
  simp only [blockRunFuel, hacc, Bool.false_eq_true, ↓reduceIte, hrej, hstep]
  cases mv <;> rfl

private lemma blockRunFuel_eq_iff_hit (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (R : Rel h)
    (out : BlockOutcome D.states) (hout : out ≠ .rejectOrLoop) :
    ∀ (k : ℕ) (cfg : Fin D.states × Fin (h * h)),
      blockRunFuel h hh D R k cfg.1 cfg.2 = out ↔
        ∃ t < k,
          blockImmediate h D R ((blockStepCfg h D R)^[t] cfg) = some out ∧
          ∀ s < t, blockImmediate h D R ((blockStepCfg h D R)^[s] cfg) = none
  | 0, cfg => by
    simp only [blockRunFuel, Nat.not_lt_zero, false_and, exists_false, iff_false]
    exact Ne.symm hout
  | k + 1, cfg => by
    rcases cfg with ⟨q, off⟩
    by_cases hacc : D.isAccept q = true
    · have himm : blockImmediate h D R (q, off) = some .accept := by
        simp [blockImmediate, hacc]
      simp only [blockRunFuel, hacc, ↓reduceIte]
      constructor
      · intro hEq
        exact ⟨0, Nat.zero_lt_succ k, by simpa [hEq] using himm, fun s hs => by omega⟩
      · rintro ⟨t, _, ht, hmin⟩
        cases t with
        | zero =>
          simp only [Function.iterate_zero_apply, himm, Option.some.injEq] at ht
          exact ht
        | succ t' =>
          have h0 := hmin 0 (Nat.zero_lt_succ t')
          simp [himm] at h0
    · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
      by_cases hrej : D.isReject q = true
      · have himm : blockImmediate h D R (q, off) = some .rejectOrLoop := by
          simp [blockImmediate, haccF, hrej]
        simp only [blockRunFuel, haccF, Bool.false_eq_true, ↓reduceIte, hrej]
        constructor
        · intro hEq; exact absurd hEq.symm hout
        · rintro ⟨t, _, ht, hmin⟩
          cases t with
          | zero =>
            simp only [Function.iterate_zero_apply, himm, Option.some.injEq] at ht
            exact absurd ht.symm hout
          | succ t' =>
            have h0 := hmin 0 (Nat.zero_lt_succ t')
            simp [himm] at h0
      · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
        cases hstep :
            D.step q (.bit ((encRel h R)[off.val]'(by rw [encRel_length]; exact off.isLt))) with
        | mk q' mv =>
          have hbr := blockRunFuel_succ_step h hh D R k q off haccF hrejF q' mv hstep
          have himm_eq := blockImmediate_step h D R q off haccF hrejF q' mv hstep
          have hsc_eq := blockStepCfg_step h D R q off q' mv hstep
          rw [hbr]
          cases mv with
          | left =>
            by_cases h0 : off.val = 0
            · have himm : blockImmediate h D R (q, off) = some (.exitLeft q') := by
                simpa [h0] using himm_eq
              simp only [h0, ↓reduceDIte]
              constructor
              · intro hEq
                exact ⟨0, Nat.zero_lt_succ k, by simpa [hEq] using himm, fun s hs => by omega⟩
              · rintro ⟨t, _, ht, hmin⟩
                cases t with
                | zero =>
                  simp only [Function.iterate_zero_apply, himm, Option.some.injEq] at ht
                  exact ht
                | succ t' =>
                  have hs0 := hmin 0 (Nat.zero_lt_succ t')
                  simp [himm] at hs0
            · have himm : blockImmediate h D R (q, off) = none := by
                simpa [h0] using himm_eq
              have hsc : blockStepCfg h D R (q, off) = (q', ⟨off.val - 1, by omega⟩) := by
                simpa [h0] using hsc_eq
              simp only [h0, ↓reduceDIte]
              rw [blockRunFuel_eq_iff_hit h hh D R out hout k (q', ⟨off.val - 1, by omega⟩), ← hsc]
              constructor
              · rintro ⟨t, ht, hta, hmin⟩
                refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, ?_⟩
                · simpa [Function.iterate_succ_apply] using hta
                · intro s hs
                  cases s with
                  | zero => simpa using himm
                  | succ s' =>
                    simpa [Function.iterate_succ_apply] using hmin s' (Nat.lt_of_succ_lt_succ hs)
              · rintro ⟨t, ht, hta, hmin⟩
                cases t with
                | zero => simp [himm] at hta
                | succ t' =>
                  refine ⟨t', Nat.lt_of_succ_lt_succ ht, ?_, ?_⟩
                  · simpa [Function.iterate_succ_apply] using hta
                  · intro s hs
                    simpa [Function.iterate_succ_apply] using hmin (s + 1) (Nat.succ_lt_succ hs)
          | stay =>
            have himm : blockImmediate h D R (q, off) = none := himm_eq
            have hsc : blockStepCfg h D R (q, off) = (q', off) := hsc_eq
            rw [blockRunFuel_eq_iff_hit h hh D R out hout k (q', off), ← hsc]
            constructor
            · rintro ⟨t, ht, hta, hmin⟩
              refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, ?_⟩
              · simpa [Function.iterate_succ_apply] using hta
              · intro s hs
                cases s with
                | zero => simpa using himm
                | succ s' =>
                  simpa [Function.iterate_succ_apply] using hmin s' (Nat.lt_of_succ_lt_succ hs)
            · rintro ⟨t, ht, hta, hmin⟩
              cases t with
              | zero => simp [himm] at hta
              | succ t' =>
                refine ⟨t', Nat.lt_of_succ_lt_succ ht, ?_, ?_⟩
                · simpa [Function.iterate_succ_apply] using hta
                · intro s hs
                  simpa [Function.iterate_succ_apply] using hmin (s + 1) (Nat.succ_lt_succ hs)
          | right =>
            by_cases hlast : off.val + 1 = h * h
            · have himm : blockImmediate h D R (q, off) = some (.exitRight q') := by
                simpa [hlast] using himm_eq
              simp only [hlast, ↓reduceDIte]
              constructor
              · intro hEq
                exact ⟨0, Nat.zero_lt_succ k, by simpa [hEq] using himm, fun s hs => by omega⟩
              · rintro ⟨t, _, ht, hmin⟩
                cases t with
                | zero =>
                  simp only [Function.iterate_zero_apply, himm, Option.some.injEq] at ht
                  exact ht
                | succ t' =>
                  have hs0 := hmin 0 (Nat.zero_lt_succ t')
                  simp [himm] at hs0
            · have himm : blockImmediate h D R (q, off) = none := by
                simpa [hlast] using himm_eq
              have hsc : blockStepCfg h D R (q, off) = (q', ⟨off.val + 1, by omega⟩) := by
                simpa [hlast] using hsc_eq
              simp only [hlast, ↓reduceDIte]
              rw [blockRunFuel_eq_iff_hit h hh D R out hout k (q', ⟨off.val + 1, by omega⟩), ← hsc]
              constructor
              · rintro ⟨t, ht, hta, hmin⟩
                refine ⟨t + 1, Nat.succ_lt_succ ht, ?_, ?_⟩
                · simpa [Function.iterate_succ_apply] using hta
                · intro s hs
                  cases s with
                  | zero => simpa using himm
                  | succ s' =>
                    simpa [Function.iterate_succ_apply] using hmin s' (Nat.lt_of_succ_lt_succ hs)
              · rintro ⟨t, ht, hta, hmin⟩
                cases t with
                | zero => simp [himm] at hta
                | succ t' =>
                  refine ⟨t', Nat.lt_of_succ_lt_succ ht, ?_, ?_⟩
                  · simpa [Function.iterate_succ_apply] using hta
                  · intro s hs
                    simpa [Function.iterate_succ_apply] using hmin (s + 1) (Nat.succ_lt_succ hs)

private lemma blockRunFuel_pigeonhole (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (R : Rel h)
    (bfuel : ℕ) (q : Fin D.states) (off : Fin (h * h)) (out : BlockOutcome D.states)
    (hout : out ≠ .rejectOrLoop) (hres : blockRunFuel h hh D R bfuel q off = out) :
    blockRunFuel h hh D R ((h * h) * D.states + 1) q off = out := by
  obtain ⟨t, _, ht, hmin⟩ := (blockRunFuel_eq_iff_hit h hh D R out hout bfuel (q, off)).mp hres
  have ht_lt : t < Fintype.card (Fin D.states × Fin (h * h)) :=
    first_hit_lt_card (blockStepCfg h D R) (fun c => blockImmediate h D R c = some out)
      (q, off) t ht (fun s hs heq => by
        have hnone := hmin s hs
        rw [heq] at hnone
        cases hnone)
  have hcard : Fintype.card (Fin D.states × Fin (h * h)) = (h * h) * D.states := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  rw [hcard] at ht_lt
  exact (blockRunFuel_eq_iff_hit h hh D R out hout ((h * h) * D.states + 1) (q, off)).mpr
    ⟨t, by omega, ht, hmin⟩

/-! ### Relating Local Block Execution to Global `BinDFA2` Execution -/

/-- Binary tape position corresponding to macro-head `(pos, side)` on a word of length `Wlen`. -/
private def binPos (h Wlen pos : ℕ) (side : Bool) : ℕ :=
  if pos = 0 then 0
  else if pos ≤ Wlen then
    if side then (pos - 1) * (h * h) + h * h else (pos - 1) * (h * h) + 1
  else Wlen * (h * h) + 1

private lemma binTapeAt_encWord_block (h : ℕ) (W : List (Rel h)) (t : ℕ) (ht : t < W.length)
    (off : Fin (h * h)) :
    binTapeAt (encWord h W) (t * (h * h) + off.val + 1) =
      .bit ((encRel h (W[t]'ht))[off.val]'(by rw [encRel_length]; exact off.isLt)) := by
  have hlt : t * (h * h) + off.val < (encWord h W).length := by
    rw [encWord_length]
    calc t * (h * h) + off.val < t * (h * h) + h * h := Nat.add_lt_add_left off.isLt _
      _ = (t + 1) * (h * h) := by ring
      _ ≤ W.length * (h * h) := Nat.mul_le_mul_right (h * h) ht
  have hne : t * (h * h) + off.val + 1 ≠ 0 := Nat.succ_ne_zero _
  simp only [binTapeAt, hne, ↓reduceIte, Nat.add_sub_cancel, hlt, ↓reduceDIte]
  congr 1
  exact encWord_getElem h W t off.val ht off.isLt hlt (by rw [encRel_length]; exact off.isLt)

private lemma blockRunFuel_sound (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h))
    (t : ℕ) (ht : t < W.length) :
    ∀ (bfuel : ℕ) (q : Fin D.states) (off : Fin (h * h)),
      (blockRunFuel h hh D (W[t]'ht) bfuel q off = .accept →
        ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true) ∧
      (∀ q', blockRunFuel h hh D (W[t]'ht) bfuel q off = .exitLeft q' →
        (∃ fuel, D.runFuel (encWord h W) fuel q' (t * (h * h)) = true) →
        ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true) ∧
      (∀ q', blockRunFuel h hh D (W[t]'ht) bfuel q off = .exitRight q' →
        (∃ fuel, D.runFuel (encWord h W) fuel q' ((t + 1) * (h * h) + 1) = true) →
        ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true)
  | 0, q, off => by
    simp [blockRunFuel]
  | bfuel + 1, q, off => by
    have htape := binTapeAt_encWord_block h W t ht off
    have hlen : (encWord h W).length = W.length * (h * h) := encWord_length h W
    by_cases hacc : D.isAccept q = true
    · simp only [blockRunFuel, hacc, ↓reduceIte]
      refine ⟨fun _ => ⟨1, by simp [BinDFA2.runFuel, hacc]⟩,
        fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
      by_cases hrej : D.isReject q = true
      · simp only [blockRunFuel, haccF, Bool.false_eq_true, ↓reduceIte, hrej]
        exact ⟨fun h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
      · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
        cases hstep :
            D.step q (.bit ((encRel h (W[t]'ht))[off.val]'(by rw [encRel_length]; exact off.isLt)))
          with
        | mk q' mv =>
          rw [blockRunFuel_succ_step h hh D (W[t]'ht) bfuel q off haccF hrejF q' mv hstep]
          have hrun_step : ∀ fuel,
              D.runFuel (encWord h W) (fuel + 1) q (t * (h * h) + off.val + 1) =
                D.runFuel (encWord h W) fuel q'
                  (binMovePos (encWord h W).length (t * (h * h) + off.val + 1) mv) := by
            intro fuel
            simp only [BinDFA2.runFuel, haccF, Bool.false_eq_true, ↓reduceIte, hrejF, htape,
              hstep, binMovePos]
          cases mv with
          | left =>
            by_cases h0 : off.val = 0
            · rw [dite_eq_left h0]
              refine ⟨fun h => (by cases h), ?_, fun _ h => (by cases h)⟩
              rintro q'' hEq ⟨fuel, hfuel⟩
              cases hEq
              refine ⟨fuel + 1, ?_⟩
              rw [hrun_step fuel]
              simpa [binMovePos, h0] using hfuel
            · simp only [h0, ↓reduceDIte]
              have ih := blockRunFuel_sound h hh D W t ht bfuel q' ⟨off.val - 1, by omega⟩
              have hpos :
                  binMovePos (encWord h W).length (t * (h * h) + off.val + 1) .left =
                    t * (h * h) + (off.val - 1) + 1 := by
                simp only [binMovePos]; omega
              refine ⟨fun h => ?_, fun q'' h hnext => ?_, fun q'' h hnext => ?_⟩
              · obtain ⟨fuel, hfuel⟩ := ih.1 h
                exact ⟨fuel + 1, by rw [hrun_step fuel, hpos]; exact hfuel⟩
              · obtain ⟨fuel, hfuel⟩ := ih.2.1 q'' h hnext
                exact ⟨fuel + 1, by rw [hrun_step fuel, hpos]; exact hfuel⟩
              · obtain ⟨fuel, hfuel⟩ := ih.2.2 q'' h hnext
                exact ⟨fuel + 1, by rw [hrun_step fuel, hpos]; exact hfuel⟩
          | stay =>
            have ih := blockRunFuel_sound h hh D W t ht bfuel q' off
            refine ⟨fun h => ?_, fun q'' h hnext => ?_, fun q'' h hnext => ?_⟩
            · obtain ⟨fuel, hfuel⟩ := ih.1 h
              exact ⟨fuel + 1, by rw [hrun_step fuel]; exact hfuel⟩
            · obtain ⟨fuel, hfuel⟩ := ih.2.1 q'' h hnext
              exact ⟨fuel + 1, by rw [hrun_step fuel]; exact hfuel⟩
            · obtain ⟨fuel, hfuel⟩ := ih.2.2 q'' h hnext
              exact ⟨fuel + 1, by rw [hrun_step fuel]; exact hfuel⟩
          | right =>
            by_cases hlast : off.val + 1 = h * h
            · simp only [hlast, ↓reduceDIte]
              refine ⟨fun h => (by cases h), fun _ h => (by cases h), ?_⟩
              rintro q'' hEq ⟨fuel, hfuel⟩
              cases hEq
              have hpos :
                  binMovePos (encWord h W).length (t * (h * h) + off.val + 1) .right =
                    (t + 1) * (h * h) + 1 := by
                simp only [binMovePos, hlen]
                have h1 : t * (h * h) + off.val + 1 + 1 = (t + 1) * (h * h) + 1 := by
                  have : (t + 1) * (h * h) = t * (h * h) + h * h := by ring
                  omega
                have h2 : (t + 1) * (h * h) ≤ W.length * (h * h) :=
                  Nat.mul_le_mul_right (h * h) ht
                rw [h1, Nat.min_eq_left (by omega)]
              exact ⟨fuel + 1, by rw [hrun_step fuel, hpos]; exact hfuel⟩
            · simp only [hlast, ↓reduceDIte]
              have ih := blockRunFuel_sound h hh D W t ht bfuel q' ⟨off.val + 1, by omega⟩
              have hpos :
                  binMovePos (encWord h W).length (t * (h * h) + off.val + 1) .right =
                    t * (h * h) + (off.val + 1) + 1 := by
                simp only [binMovePos, hlen]
                have hle : t * (h * h) + off.val + 1 + 1 ≤ W.length * (h * h) + 1 := by
                  have h1 : t * (h * h) + off.val + 1 + 1 ≤ (t + 1) * (h * h) + 1 := by
                    have : (t + 1) * (h * h) = t * (h * h) + h * h := by ring
                    have := off.isLt
                    omega
                  have h2 : (t + 1) * (h * h) ≤ W.length * (h * h) :=
                    Nat.mul_le_mul_right (h * h) ht
                  omega
                rw [Nat.min_eq_left hle]
                omega
              refine ⟨fun h => ?_, fun q'' h hnext => ?_, fun q'' h hnext => ?_⟩
              · obtain ⟨fuel, hfuel⟩ := ih.1 h
                exact ⟨fuel + 1, by rw [hrun_step fuel, hpos]; exact hfuel⟩
              · obtain ⟨fuel, hfuel⟩ := ih.2.1 q'' h hnext
                exact ⟨fuel + 1, by rw [hrun_step fuel, hpos]; exact hfuel⟩
              · obtain ⟨fuel, hfuel⟩ := ih.2.2 q'' h hnext
                exact ⟨fuel + 1, by rw [hrun_step fuel, hpos]; exact hfuel⟩

private lemma blockRunFuel_complete (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h))
    (t : ℕ) (ht : t < W.length) :
    ∀ (fuel : ℕ) (q : Fin D.states) (off : Fin (h * h)),
      D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true →
      blockRunFuel h hh D (W[t]'ht) fuel q off = .accept ∨
      (∃ q' fuel', fuel' < fuel ∧
        blockRunFuel h hh D (W[t]'ht) fuel q off = .exitLeft q' ∧
        D.runFuel (encWord h W) fuel' q' (t * (h * h)) = true) ∨
      (∃ q' fuel', fuel' < fuel ∧
        blockRunFuel h hh D (W[t]'ht) fuel q off = .exitRight q' ∧
        D.runFuel (encWord h W) fuel' q' ((t + 1) * (h * h) + 1) = true)
  | 0, _, _, hrun => by simp [BinDFA2.runFuel] at hrun
  | fuel + 1, q, off, hrun => by
    have htape := binTapeAt_encWord_block h W t ht off
    have hlen : (encWord h W).length = W.length * (h * h) := encWord_length h W
    simp only [BinDFA2.runFuel, htape] at hrun
    by_cases hacc : D.isAccept q = true
    · exact Or.inl (by simp [blockRunFuel, hacc])
    · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
      by_cases hrej : D.isReject q = true
      · simp [haccF, hrej] at hrun
      · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
        simp only [haccF, Bool.false_eq_true, ↓reduceIte, hrejF] at hrun
        cases hstep :
            D.step q (.bit ((encRel h (W[t]'ht))[off.val]'(by rw [encRel_length]; exact off.isLt)))
          with
        | mk q' mv =>
          simp only [hstep] at hrun
          rw [blockRunFuel_succ_step h hh D (W[t]'ht) fuel q off haccF hrejF q' mv hstep]
          cases mv with
          | left =>
            by_cases h0 : off.val = 0
            · simp only [h0, ↓reduceDIte]
              refine Or.inr (Or.inl ⟨q', fuel, Nat.lt_succ_self fuel, rfl, ?_⟩)
              simpa [h0] using hrun
            · simp only [h0, ↓reduceDIte]
              have hpos : t * (h * h) + off.val + 1 - 1 = t * (h * h) + (off.val - 1) + 1 := by
                omega
              rw [hpos] at hrun
              rcases blockRunFuel_complete h hh D W t ht fuel q' ⟨off.val - 1, by omega⟩ hrun
                with hA | ⟨q'', f', hf', hL, hR⟩ | ⟨q'', f', hf', hRi, hR⟩
              · exact Or.inl hA
              · exact Or.inr (Or.inl ⟨q'', f', Nat.lt_succ_of_lt hf', hL, hR⟩)
              · exact Or.inr (Or.inr ⟨q'', f', Nat.lt_succ_of_lt hf', hRi, hR⟩)
          | stay =>
            rcases blockRunFuel_complete h hh D W t ht fuel q' off hrun
              with hA | ⟨q'', f', hf', hL, hR⟩ | ⟨q'', f', hf', hRi, hR⟩
            · exact Or.inl hA
            · exact Or.inr (Or.inl ⟨q'', f', Nat.lt_succ_of_lt hf', hL, hR⟩)
            · exact Or.inr (Or.inr ⟨q'', f', Nat.lt_succ_of_lt hf', hRi, hR⟩)
          | right =>
            by_cases hlast : off.val + 1 = h * h
            · simp only [hlast, ↓reduceDIte]
              have hpos :
                  min (t * (h * h) + off.val + 1 + 1) ((encWord h W).length + 1) =
                    (t + 1) * (h * h) + 1 := by
                rw [hlen]
                have h1 : t * (h * h) + off.val + 1 + 1 = (t + 1) * (h * h) + 1 := by
                  have : (t + 1) * (h * h) = t * (h * h) + h * h := by ring
                  omega
                have h2 : (t + 1) * (h * h) ≤ W.length * (h * h) :=
                  Nat.mul_le_mul_right (h * h) ht
                rw [h1, Nat.min_eq_left (by omega)]
              rw [hpos] at hrun
              exact Or.inr (Or.inr ⟨q', fuel, Nat.lt_succ_self fuel, rfl, hrun⟩)
            · simp only [hlast, ↓reduceDIte]
              have hpos :
                  min (t * (h * h) + off.val + 1 + 1) ((encWord h W).length + 1) =
                    t * (h * h) + (off.val + 1) + 1 := by
                rw [hlen]
                have hle : t * (h * h) + off.val + 1 + 1 ≤ W.length * (h * h) + 1 := by
                  have h1 : t * (h * h) + off.val + 1 + 1 ≤ (t + 1) * (h * h) + 1 := by
                    have : (t + 1) * (h * h) = t * (h * h) + h * h := by ring
                    have := off.isLt
                    omega
                  have h2 : (t + 1) * (h * h) ≤ W.length * (h * h) :=
                    Nat.mul_le_mul_right (h * h) ht
                  omega
                rw [Nat.min_eq_left hle]
                omega
              rw [hpos] at hrun
              rcases blockRunFuel_complete h hh D W t ht fuel q' ⟨off.val + 1, by omega⟩ hrun
                with hA | ⟨q'', f', hf', hL, hR⟩ | ⟨q'', f', hf', hRi, hR⟩
              · exact Or.inl hA
              · exact Or.inr (Or.inl ⟨q'', f', Nat.lt_succ_of_lt hf', hL, hR⟩)
              · exact Or.inr (Or.inr ⟨q'', f', Nat.lt_succ_of_lt hf', hRi, hR⟩)

/-! ### Helper Lemmas on `binPos` and `simGenDFA2` Transitions -/

private lemma binPos_at_block (h : ℕ) (hh : 2 ≤ h) (Wlen pos : ℕ) (side : Bool)
    (hp1 : 1 ≤ pos) (hp2 : pos ≤ Wlen) :
    binPos h Wlen pos side =
      (pos - 1) * (h * h) +
        (if side then (⟨h * h - 1, sq_sub_one_lt hh⟩ : Fin (h * h))
         else ⟨0, zero_lt_sq hh⟩).val + 1 := by
  have hB : 4 ≤ h * h := by nlinarith
  have hne : pos ≠ 0 := by omega
  simp only [binPos, hne, ↓reduceIte, hp2]
  cases side
  · simp
  · simp; omega

private lemma binPos_left_step (h Wlen : ℕ) (mv : BinMove) :
    binPos h Wlen (genMovePos Wlen 0 (leftEndMove mv)) false =
      binMovePos (Wlen * (h * h)) 0 mv := by
  cases mv with
  | left => simp [binPos, genMovePos, leftEndMove, binMovePos]
  | stay => simp [binPos, genMovePos, leftEndMove, binMovePos]
  | right =>
    simp only [genMovePos, leftEndMove, binMovePos]
    have h1 : min 1 (Wlen + 1) = 1 := by omega
    have h2 : min 1 (Wlen * (h * h) + 1) = 1 := by omega
    rw [h1, h2]
    cases Wlen with
    | zero => simp [binPos]
    | succ k => simp [binPos]

private lemma binPos_right_step (h Wlen : ℕ) (mv : BinMove) :
    binPos h Wlen (genMovePos Wlen (Wlen + 1) (rightEndMove mv)) true =
      binMovePos (Wlen * (h * h)) (Wlen * (h * h) + 1) mv := by
  cases mv with
  | left =>
    simp only [genMovePos, rightEndMove, binMovePos, Nat.add_sub_cancel]
    cases Wlen with
    | zero => simp [binPos]
    | succ k =>
      simp only [binPos, Nat.succ_ne_zero, ↓reduceIte, le_refl, Nat.add_sub_cancel]
      ring
  | stay =>
    simp only [genMovePos, rightEndMove, binMovePos, binPos, Nat.succ_ne_zero, ↓reduceIte,
      Nat.not_succ_le_self]
  | right =>
    simp only [genMovePos, rightEndMove, binMovePos, binPos, Nat.succ_ne_zero, ↓reduceIte,
      Nat.not_succ_le_self]
    omega

private lemma binPos_exitLeft (h Wlen t : ℕ) (ht : t < Wlen) :
    binPos h Wlen t true = t * (h * h) := by
  cases t with
  | zero => simp [binPos]
  | succ k =>
    have hle : k + 1 ≤ Wlen := by omega
    simp only [binPos, Nat.succ_ne_zero, ↓reduceIte, hle, Nat.add_sub_cancel]
    ring

private lemma binPos_exitRight (h Wlen t : ℕ) (ht : t < Wlen) :
    binPos h Wlen (min (t + 2) (Wlen + 1)) false = (t + 1) * (h * h) + 1 := by
  have hmin : min (t + 2) (Wlen + 1) = t + 2 := by omega
  rw [hmin]
  by_cases hle : t + 2 ≤ Wlen
  · simp [binPos, hle]
  · have heq : Wlen = t + 1 := by omega
    simp [binPos, heq]

private lemma simGenDFA2_sound (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h)) :
    ∀ (n : ℕ) (q : Fin D.states) (side : Bool) (pos : ℕ),
      pos ≤ W.length + 1 →
      (simGenDFA2 h hh D).reachesAcceptIn W n (simStateEquiv D.states (.atSide q side)) pos →
      ∃ fuel, D.runFuel (encWord h W) fuel q (binPos h W.length pos side) = true
  | 0, q, side, pos, _, hreach => by
    simp [GenDFA2.reachesAcceptIn, simGenDFA2] at hreach
  | n + 1, q, side, pos, hpos, hreach => by
    simp only [GenDFA2.reachesAcceptIn, simGenDFA2, Equiv.symm_apply_apply,
      Bool.false_eq_true, false_or] at hreach
    obtain ⟨q_next, pos_next, hnext, hreach'⟩ := hreach
    simp only [GenDFA2.nextConfig, Equiv.symm_apply_apply,
      Bool.false_eq_true, ↓reduceIte] at hnext
    by_cases hp0 : pos = 0
    · subst hp0
      have hgt : genTapeAt W 0 = .leftEnd := by simp [genTapeAt]
      rw [hgt] at hnext
      simp only [simStep] at hnext
      by_cases hacc : D.isAccept q = true
      · exact ⟨1, by simp [BinDFA2.runFuel, hacc]⟩
      · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
        by_cases hrej : D.isReject q = true
        · simp [haccF, hrej] at hnext
        · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
          simp only [haccF, Bool.false_eq_true, ↓reduceIte, hrejF] at hnext
          cases hstep : D.step q .leftEnd with
          | mk q' mv =>
            simp only [hstep, Option.some.injEq, Prod.mk.injEq] at hnext
            rcases hnext with ⟨rfl, rfl⟩
            have hpos' : genMovePos W.length 0 (leftEndMove mv) ≤ W.length + 1 := by
              cases mv <;> simp [leftEndMove, genMovePos]
            obtain ⟨fuel, hfuel⟩ := simGenDFA2_sound h hh D W n q' false _ hpos' hreach'
            rw [binPos_left_step, ← encWord_length h W] at hfuel
            refine ⟨fuel + 1, ?_⟩
            simp only [binPos, ↓reduceIte, BinDFA2.runFuel, haccF, Bool.false_eq_true, hrejF,
              binTapeAt, hstep]
            simpa [binMovePos] using hfuel
    · by_cases hple : pos ≤ W.length
      · have ht : pos - 1 < W.length := by omega
        have hgt : genTapeAt W pos = .sym (W[pos - 1]'ht) := by
          simp [genTapeAt, hp0, ht]
        rw [hgt] at hnext
        simp only [simStep] at hnext
        have hbp := binPos_at_block h hh W.length pos side (by omega) hple
        set off0 : Fin (h * h) :=
          if side then ⟨h * h - 1, sq_sub_one_lt hh⟩ else ⟨0, zero_lt_sq hh⟩
        have hsound := blockRunFuel_sound h hh D W (pos - 1) ht ((h * h) * D.states + 1) q off0
        rw [hbp]
        cases hout : blockExit h hh D (W[pos - 1]'ht) q side with
        | accept =>
          exact hsound.1 hout
        | rejectOrLoop =>
          simp [hout] at hnext
        | exitLeft q' =>
          simp only [hout, Option.some.injEq, Prod.mk.injEq] at hnext
          rcases hnext with ⟨rfl, rfl⟩
          have hpos' : genMovePos W.length pos .left ≤ W.length + 1 := by
            simp [genMovePos]; omega
          obtain ⟨fuel, hfuel⟩ := simGenDFA2_sound h hh D W n q' true _ hpos' hreach'
          have hgp : genMovePos W.length pos .left = pos - 1 := rfl
          rw [hgp, binPos_exitLeft h W.length (pos - 1) ht] at hfuel
          exact hsound.2.1 q' hout ⟨fuel, hfuel⟩
        | exitRight q' =>
          simp only [hout, Option.some.injEq, Prod.mk.injEq] at hnext
          rcases hnext with ⟨rfl, rfl⟩
          have hpos' : genMovePos W.length pos .right ≤ W.length + 1 := by
            simp [genMovePos]
          obtain ⟨fuel, hfuel⟩ := simGenDFA2_sound h hh D W n q' false _ hpos' hreach'
          have hgp : genMovePos W.length pos .right = min ((pos - 1) + 2) (W.length + 1) := by
            simp only [genMovePos]; congr 1; omega
          rw [hgp, binPos_exitRight h W.length (pos - 1) ht] at hfuel
          exact hsound.2.2 q' hout ⟨fuel, hfuel⟩
      · have hpeq : pos = W.length + 1 := by omega
        subst hpeq
        have hgt : genTapeAt W (W.length + 1) = .rightEnd := by
          simp [genTapeAt]
        rw [hgt] at hnext
        simp only [simStep] at hnext
        by_cases hacc : D.isAccept q = true
        · exact ⟨1, by simp [BinDFA2.runFuel, hacc]⟩
        · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
          by_cases hrej : D.isReject q = true
          · simp [haccF, hrej] at hnext
          · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
            simp only [haccF, Bool.false_eq_true, ↓reduceIte, hrejF] at hnext
            cases hstep : D.step q .rightEnd with
            | mk q' mv =>
              simp only [hstep, Option.some.injEq, Prod.mk.injEq] at hnext
              rcases hnext with ⟨rfl, rfl⟩
              have hpos' : genMovePos W.length (W.length + 1) (rightEndMove mv) ≤ W.length + 1 := by
                cases mv <;> simp [rightEndMove, genMovePos]
              obtain ⟨fuel, hfuel⟩ := simGenDFA2_sound h hh D W n q' true _ hpos' hreach'
              rw [binPos_right_step, ← encWord_length h W] at hfuel
              have hbt : binTapeAt (encWord h W) (W.length * (h * h) + 1) = .rightEnd := by
                simp [binTapeAt]
              refine ⟨fuel + 1, ?_⟩
              simp only [binPos, Nat.succ_ne_zero, ↓reduceIte, Nat.not_succ_le_self,
                BinDFA2.runFuel, haccF, Bool.false_eq_true, hrejF, hbt, hstep]
              simpa [binMovePos, encWord_length] using hfuel

private lemma simGenDFA2_complete (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h)) :
    ∀ (fuel : ℕ) (q : Fin D.states) (side : Bool) (pos : ℕ),
      pos ≤ W.length + 1 →
      D.runFuel (encWord h W) fuel q (binPos h W.length pos side) = true →
      ∃ n, (simGenDFA2 h hh D).reachesAcceptIn W n
        (simStateEquiv D.states (.atSide q side)) pos := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro q side pos hpos hrun
    cases fuel with
    | zero => simp [BinDFA2.runFuel] at hrun
    | succ f =>
      by_cases hp0 : pos = 0
      · subst hp0
        have hgt : genTapeAt W 0 = .leftEnd := by simp [genTapeAt]
        simp only [binPos, ↓reduceIte, BinDFA2.runFuel, binTapeAt] at hrun
        by_cases hacc : D.isAccept q = true
        · refine ⟨1, Or.inr ⟨simStateEquiv D.states .acc, 0, ?_, ?_⟩⟩
          · simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, hacc, genMovePos]
          · simp [GenDFA2.reachesAcceptIn, simGenDFA2]
        · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
          by_cases hrej : D.isReject q = true
          · simp [haccF, hrej] at hrun
          · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
            simp only [haccF, Bool.false_eq_true, ↓reduceIte, hrejF] at hrun
            cases hstep : D.step q .leftEnd with
            | mk q' mv =>
              simp only [hstep] at hrun
              have hnext :
                  (simGenDFA2 h hh D).nextConfig W (simStateEquiv D.states (.atSide q side), 0) =
                    some (simStateEquiv D.states (.atSide q' false),
                      genMovePos W.length 0 (leftEndMove mv)) := by
                simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, haccF, hrejF, hstep]
              have hpos' : genMovePos W.length 0 (leftEndMove mv) ≤ W.length + 1 := by
                cases mv <;> simp [leftEndMove, genMovePos]
              have hrun' :
                  D.runFuel (encWord h W) f q'
                    (binPos h W.length (genMovePos W.length 0 (leftEndMove mv)) false) = true := by
                rw [binPos_left_step, ← encWord_length h W]
                simpa [binMovePos] using hrun
              obtain ⟨n, hn⟩ := ih f (Nat.lt_succ_self f) q' false _ hpos' hrun'
              exact ⟨n + 1, Or.inr ⟨_, _, hnext, hn⟩⟩
      · by_cases hple : pos ≤ W.length
        · have ht : pos - 1 < W.length := by omega
          have hgt : genTapeAt W pos = .sym (W[pos - 1]'ht) := by
            simp [genTapeAt, hp0, ht]
          have hbp := binPos_at_block h hh W.length pos side (by omega) hple
          rw [hbp] at hrun
          set off0 : Fin (h * h) :=
            if side then ⟨h * h - 1, sq_sub_one_lt hh⟩ else ⟨0, zero_lt_sq hh⟩
          rcases blockRunFuel_complete h hh D W (pos - 1) ht (f + 1) q off0 hrun
            with hA | ⟨q', f', hf', hL, hR⟩ | ⟨q', f', hf', hRi, hR⟩
          · have hexit : blockExit h hh D (W[pos - 1]'ht) q side = .accept :=
              blockRunFuel_pigeonhole h hh D (W[pos - 1]'ht) (f + 1) q off0 .accept
                (by simp) hA
            refine ⟨1, Or.inr ⟨simStateEquiv D.states .acc, pos, ?_, ?_⟩⟩
            · simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, hexit, genMovePos]
            · simp [GenDFA2.reachesAcceptIn, simGenDFA2]
          · have hexit : blockExit h hh D (W[pos - 1]'ht) q side = .exitLeft q' :=
              blockRunFuel_pigeonhole h hh D (W[pos - 1]'ht) (f + 1) q off0 (.exitLeft q')
                (by simp) hL
            have hnext :
                (simGenDFA2 h hh D).nextConfig W (simStateEquiv D.states (.atSide q side), pos) =
                  some (simStateEquiv D.states (.atSide q' true), pos - 1) := by
              simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, hexit, genMovePos]
            have hrun' :
                D.runFuel (encWord h W) f' q' (binPos h W.length (pos - 1) true) = true := by
              rw [binPos_exitLeft h W.length (pos - 1) ht]
              exact hR
            obtain ⟨n, hn⟩ := ih f' hf' q' true (pos - 1) (by omega) hrun'
            exact ⟨n + 1, Or.inr ⟨_, _, hnext, hn⟩⟩
          · have hexit : blockExit h hh D (W[pos - 1]'ht) q side = .exitRight q' :=
              blockRunFuel_pigeonhole h hh D (W[pos - 1]'ht) (f + 1) q off0 (.exitRight q')
                (by simp) hRi
            have hgp : genMovePos W.length pos .right = min ((pos - 1) + 2) (W.length + 1) := by
              simp only [genMovePos]; congr 1; omega
            have hnext :
                (simGenDFA2 h hh D).nextConfig W (simStateEquiv D.states (.atSide q side), pos) =
                  some (simStateEquiv D.states (.atSide q' false),
                    min ((pos - 1) + 2) (W.length + 1)) := by
              simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, hexit, hgp]
            have hrun' :
                D.runFuel (encWord h W) f' q'
                  (binPos h W.length (min ((pos - 1) + 2) (W.length + 1)) false) = true := by
              rw [binPos_exitRight h W.length (pos - 1) ht]
              exact hR
            obtain ⟨n, hn⟩ := ih f' hf' q' false _ (by omega) hrun'
            exact ⟨n + 1, Or.inr ⟨_, _, hnext, hn⟩⟩
        · have hpeq : pos = W.length + 1 := by omega
          subst hpeq
          have hgt : genTapeAt W (W.length + 1) = .rightEnd := by simp [genTapeAt]
          have hbt : binTapeAt (encWord h W) (W.length * (h * h) + 1) = .rightEnd := by
            simp [binTapeAt]
          simp only [binPos, Nat.succ_ne_zero, ↓reduceIte, Nat.not_succ_le_self,
            BinDFA2.runFuel, hbt] at hrun
          by_cases hacc : D.isAccept q = true
          · refine ⟨1, Or.inr ⟨simStateEquiv D.states .acc, W.length + 1, ?_, ?_⟩⟩
            · simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, hacc, genMovePos]
            · simp [GenDFA2.reachesAcceptIn, simGenDFA2]
          · have haccF : D.isAccept q = false := Bool.eq_false_iff.mpr hacc
            by_cases hrej : D.isReject q = true
            · simp [haccF, hrej] at hrun
            · have hrejF : D.isReject q = false := Bool.eq_false_iff.mpr hrej
              simp only [haccF, Bool.false_eq_true, ↓reduceIte, hrejF] at hrun
              cases hstep : D.step q .rightEnd with
              | mk q' mv =>
                simp only [hstep] at hrun
                have hnext :
                    (simGenDFA2 h hh D).nextConfig W
                        (simStateEquiv D.states (.atSide q side), W.length + 1) =
                      some (simStateEquiv D.states (.atSide q' true),
                        genMovePos W.length (W.length + 1) (rightEndMove mv)) := by
                  simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, haccF, hrejF, hstep]
                have hpos' :
                    genMovePos W.length (W.length + 1) (rightEndMove mv) ≤ W.length + 1 := by
                  cases mv <;> simp [rightEndMove, genMovePos]
                have hrun' :
                    D.runFuel (encWord h W) f q'
                      (binPos h W.length
                        (genMovePos W.length (W.length + 1) (rightEndMove mv)) true) = true := by
                  rw [binPos_right_step, ← encWord_length h W]
                  simpa [binMovePos, encWord_length] using hrun
                obtain ⟨n, hn⟩ := ih f (Nat.lt_succ_self f) q' true _ hpos' hrun'
                exact ⟨n + 1, Or.inr ⟨_, _, hnext, hn⟩⟩

/-- Exact acceptance correspondence between `simGenDFA2 h hh D` on `W` and binary `BinDFA2` `D`
on `encWord h W`. -/
theorem simGenDFA2_accepts_iff (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h)) :
    (simGenDFA2 h hh D).Accepts W ↔ D.accepts (encWord h W) = true := by
  rw [BinDFA2.accepts_eq_true_iff]
  have hinit_step :
      (simGenDFA2 h hh D).nextConfig W ((simGenDFA2 h hh D).start, 0) =
        some (simStateEquiv D.states (.atSide D.start false), 1) := by
    simp [GenDFA2.nextConfig, simGenDFA2, genTapeAt, simStep, genMovePos]
  have hbp1 : binPos h W.length 1 false = 1 := by
    cases W with
    | nil => simp [binPos]
    | cons _ _ => simp [binPos]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp [GenDFA2.reachesAcceptIn, simGenDFA2] at hn
    | succ n' =>
      simp only [GenDFA2.reachesAcceptIn, simGenDFA2, Equiv.symm_apply_apply,
        Bool.false_eq_true, false_or] at hn
      obtain ⟨q', pos', hstep, hreach⟩ := hn
      change (simGenDFA2 h hh D).nextConfig W ((simGenDFA2 h hh D).start, 0) =
        some (q', pos') at hstep
      rw [hinit_step] at hstep
      rcases Prod.mk.inj (Option.some.inj hstep) with ⟨rfl, rfl⟩
      have := simGenDFA2_sound h hh D W n' D.start false 1 (by omega) hreach
      simpa [hbp1] using this
  · rintro ⟨fuel, hfuel⟩
    rw [← hbp1] at hfuel
    obtain ⟨n, hn⟩ := simGenDFA2_complete h hh D W fuel D.start false 1 (by omega) hfuel
    exact ⟨n + 1, Or.inr ⟨_, _, hinit_step, hn⟩⟩

end Cslib.Automata.SakodaSipser.Internal

end
