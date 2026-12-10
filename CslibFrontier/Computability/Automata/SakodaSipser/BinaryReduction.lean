/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.SakodaSipser.Defs
import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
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

/-- Generic deterministic fuel-run pigeonhole lemma: if a fuel-indexed runner `run` on a finite
state space `α` returns `default` at fuel `0` and steps via `(imm x).getD (run k (step x))`,
then any non-default outcome reached with arbitrary fuel `k` is already reached within
`Fintype.card α + 1` steps. -/
private lemma fuelRun_pigeonhole {α β : Type*} [Fintype α] (run : ℕ → α → β) (step : α → α)
    (imm : α → Option β) (default : β)
    (h0 : ∀ x, run 0 x = default)
    (hsucc : ∀ k x, run (k + 1) x = (imm x).getD (run k (step x)))
    {k : ℕ} {x : α} {out : β} (hout : out ≠ default) (hrun : run k x = out) :
    run (Fintype.card α + 1) x = out := by
  have hiff : ∀ k x,
      run k x = out ↔
        ∃ t < k, imm (step^[t] x) = some out ∧ ∀ s < t, imm (step^[s] x) = none := by
    intro k
    induction k with
    | zero => exact fun x => by simp [h0, hout.symm]
    | succ k ih =>
      intro x
      rw [hsucc]
      cases himm : imm x with
      | some y =>
        simp only [Option.getD_some]
        refine ⟨fun h => ⟨0, Nat.zero_lt_succ k, h ▸ himm, fun s hs => by omega⟩, ?_⟩
        rintro ⟨t, _, ht, hmin⟩
        cases t with
        | zero => simpa [himm] using ht
        | succ t' =>
          exact absurd (himm.symm.trans (hmin 0 (Nat.zero_lt_succ t'))) (Option.some_ne_none y)
      | none =>
        simp only [Option.getD_none, ih (step x)]
        constructor
        · rintro ⟨t, ht, hta, hmin⟩
          refine ⟨t + 1, Nat.succ_lt_succ ht, by simpa [Function.iterate_succ_apply] using hta, ?_⟩
          rintro (_ | s') hs
          · exact himm
          · simpa [Function.iterate_succ_apply] using hmin s' (Nat.lt_of_succ_lt_succ hs)
        · rintro ⟨_ | t', ht, hta, hmin⟩
          · simp [himm] at hta
          · exact ⟨t', Nat.lt_of_succ_lt_succ ht, by simpa [Function.iterate_succ_apply] using hta,
              fun s hs => by
                simpa [Function.iterate_succ_apply] using hmin (s + 1) (Nat.succ_lt_succ hs)⟩
  obtain ⟨t, _, ht, hmin⟩ := (hiff k x).mp hrun
  have ht_lt : t < Fintype.card α := by
    by_contra hge
    push Not at hge
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun m : Fin (t + 1) => step^[m.val] x)
      ((Fintype.card_fin (t + 1)).symm ▸ Nat.lt_succ_of_le hge)
    suffices ∀ a b : Fin (t + 1), a.val < b.val → step^[a.val] x = step^[b.val] x → False by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact this i j h heq
      · exact this j i h heq.symm
    intro a b hab heq'
    have htrace : step^[a.val + (t - b.val)] x = step^[t] x := by
      rw [Nat.add_comm a.val, Function.iterate_add_apply, heq', ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega)]
    exact Option.some_ne_none out (ht.symm.trans (htrace ▸ hmin _ (by omega)))
  exact (hiff (Fintype.card α + 1) x).mpr ⟨t, by omega, ht, hmin⟩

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
    cases hacc : D.isAccept q
    · cases hrej : D.isReject q
      · simp only [hacc, hrej, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact D.runFuel_mono w (Nat.le_of_succ_le_succ hle) _ _ h
      · simp [hacc, hrej] at h
    · simp

/-- Single unconditional configuration step of `BinDFA2` on the finite configuration space
`Fin D.states × Fin (w.length + 2)`. -/
private def BinDFA2.stepBounded (D : BinDFA2) (w : List Bool)
    (cfg : Fin D.states × Fin (w.length + 2)) : Fin D.states × Fin (w.length + 2) :=
  let (q', mv) := D.step cfg.1 (binTapeAt w cfg.2.val)
  (q', ⟨binMovePos w.length cfg.2.val mv, by
    have hlt := cfg.2.isLt
    cases mv <;> simp only [binMovePos] <;> omega⟩)

/-- A `BinDFA2` accepts `w` within the standard fuel bound iff it reaches an accepting state for
some finite amount of fuel. -/
theorem BinDFA2.accepts_eq_true_iff (D : BinDFA2) (w : List Bool) :
    D.accepts w = true ↔ ∃ fuel, D.runFuel w fuel D.start 1 = true := by
  constructor
  · intro h
    exact ⟨(w.length + 2) * D.states + 1, h⟩
  · rintro ⟨fuel, hfuel⟩
    have hres := fuelRun_pigeonhole
      (fun k (c : Fin D.states × Fin (w.length + 2)) => D.runFuel w k c.1 c.2.val)
      (D.stepBounded w)
      (fun c =>
        if D.isAccept c.1 then some true
        else if D.isReject c.1 then some false
        else none)
      false (fun _ => rfl)
      (fun k ⟨q, pos⟩ => by
        simp only [BinDFA2.runFuel]
        cases hacc : D.isAccept q
        · cases hrej : D.isReject q
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_none]
            rfl
          · simp
        · simp)
      (x := (D.start, ⟨1, by omega⟩))
      (by decide) hfuel
    have hcard : Fintype.card (Fin D.states × Fin (w.length + 2)) = (w.length + 2) * D.states := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
    simpa [BinDFA2.accepts, hcard] using hres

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
      rw [List.getElem_append_left (encRel_length h R ▸ hoff)]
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
      have ht' : t' < W.length := Nat.lt_of_succ_lt_succ ht
      have hlt' : t' * (h * h) + off < (encWord h W).length := by
        rw [encWord_length]
        nlinarith
      exact ih t' ht' hlt' hoff'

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

private lemma owlBinNFA_stepSet_eq_of_iff (h : ℕ) (hh : 2 ≤ h)
    (S T : Fin (owlBinNFA h hh).states → Bool) (b : Bool)
    (hiff : ∀ s : OWLState h,
      (∃ r : OWLState h, S (owlStateEquiv h r) = true ∧ owlStep h r b s = true) ↔
        T (owlStateEquiv h s) = true) :
    (owlBinNFA h hh).stepSet S b = T := by
  funext q
  obtain ⟨s, rfl⟩ := (owlStateEquiv h).surjective q
  apply Bool.eq_iff_iff.mpr
  rw [← hiff s]
  unfold BinNFA1.stepSet
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨r, hSr, hstep⟩
    refine ⟨(owlStateEquiv h).symm r, ?_, by simpa [owlBinNFA] using hstep⟩
    rwa [(owlStateEquiv h).apply_symm_apply r]
  · rintro ⟨r, hSr, hstep⟩
    exact ⟨owlStateEquiv h r, hSr, by simpa [owlBinNFA] using hstep⟩

private lemma encRel_bit_eq_rel_of_eq (h : ℕ) (R : Rel h) (i j : Fin h) (idx : ℕ)
    (hidx : idx < (encRel h R).length) (heq : i.val * h + j.val = idx) :
    (encRel h R)[idx]'hidx = R.rel i j := by
  subst heq
  exact encRel_getElem h R i j hidx

private lemma owlBinNFA_block_step0 (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) :
    (owlBinNFA h hh).stepSet (boundaryPred h hh P)
        ((encRel h R)[0]'(encRel_length h R ▸ zero_lt_sq hh)) =
      interiorPred h hh R P 0 := by
  apply owlBinNFA_stepSet_eq_of_iff
  rintro (j' | ⟨i, j, k⟩)
  · simp only [interiorPred, Equiv.symm_apply_apply, Bool.false_eq_true, iff_false, not_exists,
      not_and]
    rintro (i | ⟨i, j, k⟩) hS hstep
    · simp [owlStep] at hstep
    · simp [boundaryPred] at hS
  · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq]
    constructor
    · rintro ⟨i' | ⟨i', j', k'⟩, hS, hstep⟩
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
  apply owlBinNFA_stepSet_eq_of_iff
  rintro (j' | ⟨i, j, k'⟩)
  · simp only [interiorPred, Equiv.symm_apply_apply, Bool.false_eq_true, iff_false, not_exists,
      not_and]
    rintro (i | ⟨i, j, k⟩) hS hstep
    · simp at hS
    · simp only [decide_eq_true_eq] at hS
      simp only [owlStep, decide_eq_true_eq] at hstep
      omega
  · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq]
    constructor
    · rintro ⟨i0 | ⟨i0, j0, k0⟩, hS, hstep⟩
      · simp at hS
      · simp only [decide_eq_true_eq] at hS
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
      · simp only [decide_eq_true_eq, true_and]
        exact ⟨hPi, fun hle => hrel (Nat.le_succ_of_le hle)⟩
      · simp only [owlStep, decide_eq_true_eq, true_and]
        refine ⟨hk', fun heq => ?_⟩
        rw [encRel_bit_eq_rel_of_eq h R i j (m + 1) _ heq]
        exact hrel (Nat.le_of_eq heq)

private lemma owlBinNFA_block_step_last (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) :
    (owlBinNFA h hh).stepSet (interiorPred h hh R P (h * h - 2))
        ((encRel h R)[h * h - 1]'(encRel_length h R ▸ sq_sub_one_lt hh)) =
      boundaryPred h hh (fun j => decide (∃ i : Fin h, P i = true ∧ R.rel i j = true)) := by
  have hB : 4 ≤ h * h := by nlinarith
  apply owlBinNFA_stepSet_eq_of_iff
  rintro (j' | ⟨i, j, k'⟩)
  · simp only [boundaryPred, Equiv.symm_apply_apply, decide_eq_true_eq]
    constructor
    · rintro ⟨i0 | ⟨i0, j0, k0⟩, hS, hstep⟩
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
  · simp only [boundaryPred, Equiv.symm_apply_apply, Bool.false_eq_true, iff_false, not_exists,
      not_and]
    rintro (i0 | ⟨i0, j0, k0⟩) hS hstep
    · simp [interiorPred] at hS
    · simp only [interiorPred, Equiv.symm_apply_apply, decide_eq_true_eq] at hS
      simp only [owlStep, decide_eq_true_eq] at hstep
      have := k'.isLt
      omega

private lemma owlBinNFA_reachFrom_encRel_take (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) :
    ∀ m : ℕ, m < h * h - 1 →
      (owlBinNFA h hh).reachFrom (boundaryPred h hh P) ((encRel h R).take (m + 1)) =
        interiorPred h hh R P m
  | 0, hm => by
    have h0 : 0 < (encRel h R).length := encRel_length h R ▸ zero_lt_sq hh
    rw [List.take_succ_eq_append_getElem h0, List.take_zero, List.nil_append]
    exact owlBinNFA_block_step0 h hh R P
  | m + 1, hm => by
    have hm1 : m + 1 < (encRel h R).length := by
      rw [encRel_length]
      omega
    rw [List.take_succ_eq_append_getElem hm1, BinNFA1.reachFrom_append,
      owlBinNFA_reachFrom_encRel_take h hh R P m (by omega)]
    exact owlBinNFA_block_step_mid h hh R P m hm

private lemma owlBinNFA_reachFrom_encRel (h : ℕ) (hh : 2 ≤ h) (R : Rel h) (P : Fin h → Bool) :
    (owlBinNFA h hh).reachFrom (boundaryPred h hh P) (encRel h R) =
      boundaryPred h hh (fun j => decide (∃ i : Fin h, P i = true ∧ R.rel i j = true)) := by
  have hB : 4 ≤ h * h := by nlinarith
  have hlen : (encRel h R).length = h * h := encRel_length h R
  have hlast : h * h - 1 < (encRel h R).length := hlen ▸ sq_sub_one_lt hh
  have hsplit : encRel h R =
      (encRel h R).take (h * h - 1) ++ [(encRel h R)[h * h - 1]'hlast] := by
    calc encRel h R
      _ = (encRel h R).take (encRel h R).length := List.take_length.symm
      _ = (encRel h R).take ((h * h - 1) + 1) := by
            congr 1
            omega
      _ = (encRel h R).take (h * h - 1) ++ [(encRel h R)[h * h - 1]'hlast] :=
            List.take_succ_eq_append_getElem hlast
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

private lemma blockRunFuel_succ_step (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (R : Rel h)
    (k : ℕ) (q : Fin D.states) (off : Fin (h * h))
    (hacc : D.isAccept q = false) (hrej : D.isReject q = false)
    (q' : Fin D.states) (mv : BinMove)
    (hstep : D.step q (.bit ((encRel h R)[off.val]'(off.isLt.trans_eq (encRel_length h R).symm))) =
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

private lemma blockRunFuel_pigeonhole (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (R : Rel h)
    (bfuel : ℕ) (q : Fin D.states) (off : Fin (h * h)) (out : BlockOutcome D.states)
    (hout : out ≠ .rejectOrLoop) (hres : blockRunFuel h hh D R bfuel q off = out) :
    blockRunFuel h hh D R ((h * h) * D.states + 1) q off = out := by
  have hbound := fuelRun_pigeonhole
    (fun k (c : Fin D.states × Fin (h * h)) => blockRunFuel h hh D R k c.1 c.2)
    (blockStepCfg h D R) (blockImmediate h D R) .rejectOrLoop (fun _ => rfl)
    (fun k ⟨q₀, off₀⟩ => by
      simp only [blockRunFuel, blockImmediate, blockStepCfg]
      cases hacc : D.isAccept q₀
      · cases hrej : D.isReject q₀
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hstep : D.step q₀
              (.bit ((encRel h R)[off₀.val]'(off₀.isLt.trans_eq (encRel_length h R).symm))) with
          | mk q' mv =>
            simp only [hstep]
            cases mv with
            | left =>
              by_cases h0 : off₀.val = 0 <;> simp [h0]
            | stay => rfl
            | right =>
              by_cases hlast : off₀.val + 1 = h * h <;> simp [hlast]
        · simp
      · simp)
    (x := (q, off)) hout hres
  have hcard : Fintype.card (Fin D.states × Fin (h * h)) = (h * h) * D.states := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  rwa [hcard] at hbound

/-! ### Relating Local Block Execution to Global `BinDFA2` Execution -/

/-- Binary tape position corresponding to macro-head `(pos, side)` on a word of length `Wlen`. -/
private def binPos (h Wlen pos : ℕ) (side : Bool) : ℕ :=
  if pos = 0 then 0
  else if pos ≤ Wlen then
    if side then (pos - 1) * (h * h) + h * h else (pos - 1) * (h * h) + 1
  else Wlen * (h * h) + 1

private lemma binDFA2_runFuel_encWord_block_step (h : ℕ) (D : BinDFA2) (W : List (Rel h))
    (t : ℕ) (ht : t < W.length) (fuel : ℕ) (q : Fin D.states) (off : Fin (h * h))
    (hacc : D.isAccept q = false) (hrej : D.isReject q = false)
    (q' : Fin D.states) (mv : BinMove)
    (hstep :
      D.step q (.bit ((encRel h (W[t]'ht))[off.val]'(off.isLt.trans_eq (encRel_length h _).symm))) =
        (q', mv)) :
    D.runFuel (encWord h W) (fuel + 1) q (t * (h * h) + off.val + 1) =
      D.runFuel (encWord h W) fuel q'
        (binMovePos (encWord h W).length (t * (h * h) + off.val + 1) mv) := by
  have hlt : t * (h * h) + off.val < (encWord h W).length := by
    rw [encWord_length]
    calc t * (h * h) + off.val < t * (h * h) + h * h := Nat.add_lt_add_left off.isLt _
      _ = (t + 1) * (h * h) := by ring
      _ ≤ W.length * (h * h) := Nat.mul_le_mul_right (h * h) ht
  have htape :
      binTapeAt (encWord h W) (t * (h * h) + off.val + 1) =
        .bit ((encRel h (W[t]'ht))[off.val]'(off.isLt.trans_eq (encRel_length h _).symm)) := by
    simp only [binTapeAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hlt, ↓reduceDIte]
    congr 1
    exact encWord_getElem h W t off.val ht off.isLt hlt (off.isLt.trans_eq (encRel_length h _).symm)
  simp only [BinDFA2.runFuel, hacc, Bool.false_eq_true, ↓reduceIte, hrej, htape, hstep, binMovePos]

private lemma binMovePos_encWord_block_right (h : ℕ) (W : List (Rel h)) (t : ℕ)
    (ht : t < W.length) (off : Fin (h * h)) :
    binMovePos (encWord h W).length (t * (h * h) + off.val + 1) .right =
      t * (h * h) + (off.val + 1) + 1 := by
  simp only [binMovePos, encWord_length]
  have hle : t * (h * h) + off.val + 1 + 1 ≤ W.length * (h * h) + 1 := by
    have h1 : (t + 1) * (h * h) = t * (h * h) + h * h := by ring
    have h2 : (t + 1) * (h * h) ≤ W.length * (h * h) := Nat.mul_le_mul_right (h * h) ht
    have := off.isLt
    omega
  rw [Nat.min_eq_left hle]
  omega

private lemma blockRunFuel_sound (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h))
    (t : ℕ) (ht : t < W.length) :
    ∀ (bfuel : ℕ) (q : Fin D.states) (off : Fin (h * h)),
      match blockRunFuel h hh D (W[t]'ht) bfuel q off with
      | .accept => ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true
      | .exitLeft q' =>
        (∃ fuel, D.runFuel (encWord h W) fuel q' (t * (h * h)) = true) →
        ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true
      | .exitRight q' =>
        (∃ fuel, D.runFuel (encWord h W) fuel q' ((t + 1) * (h * h) + 1) = true) →
        ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true
      | .rejectOrLoop => True
  | 0, _, _ => trivial
  | bfuel + 1, q, off => by
    cases hacc : D.isAccept q
    · cases hrej : D.isReject q
      · cases hstep :
            D.step q
              (.bit ((encRel h (W[t]'ht))[off.val]'(off.isLt.trans_eq (encRel_length h _).symm)))
          with
        | mk q' mv =>
          rw [blockRunFuel_succ_step h hh D (W[t]'ht) bfuel q off hacc hrej q' mv hstep]
          have hrun_step := fun fuel =>
            binDFA2_runFuel_encWord_block_step h D W t ht fuel q off hacc hrej q' mv hstep
          have hlift_ih : ∀ (off' : Fin (h * h)),
              binMovePos (encWord h W).length (t * (h * h) + off.val + 1) mv =
                t * (h * h) + off'.val + 1 →
              match blockRunFuel h hh D (W[t]'ht) bfuel q' off' with
              | .accept =>
                ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true
              | .exitLeft q'' =>
                (∃ fuel, D.runFuel (encWord h W) fuel q'' (t * (h * h)) = true) →
                ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true
              | .exitRight q'' =>
                (∃ fuel, D.runFuel (encWord h W) fuel q'' ((t + 1) * (h * h) + 1) = true) →
                ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true
              | .rejectOrLoop => True := by
            intro off' hpos
            have ih := blockRunFuel_sound h hh D W t ht bfuel q' off'
            have lift :
                (∃ fuel, D.runFuel (encWord h W) fuel q' (t * (h * h) + off'.val + 1) = true) →
                ∃ fuel, D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true :=
              fun ⟨fuel, hfuel⟩ => ⟨fuel + 1, (hrun_step fuel).trans (hpos ▸ hfuel)⟩
            revert ih
            cases blockRunFuel h hh D (W[t]'ht) bfuel q' off' with
            | accept => exact lift
            | exitLeft _ | exitRight _ => exact fun h hnext => lift (h hnext)
            | rejectOrLoop => exact fun _ => trivial
          cases mv with
          | left =>
            by_cases h0 : off.val = 0
            · rw [dite_eq_left h0]
              rintro ⟨fuel, hfuel⟩
              refine ⟨fuel + 1, ?_⟩
              rw [hrun_step fuel]
              simpa [binMovePos, h0] using hfuel
            · simp only [h0, ↓reduceDIte]
              have hpos :
                  binMovePos (encWord h W).length (t * (h * h) + off.val + 1) .left =
                    t * (h * h) + (off.val - 1) + 1 := by
                dsimp [binMovePos]
                omega
              exact hlift_ih ⟨off.val - 1, by omega⟩ hpos
          | stay =>
            exact hlift_ih off rfl
          | right =>
            by_cases hlast : off.val + 1 = h * h
            · simp only [hlast, ↓reduceDIte]
              rintro ⟨fuel, hfuel⟩
              have hpos :
                  binMovePos (encWord h W).length (t * (h * h) + off.val + 1) .right =
                    (t + 1) * (h * h) + 1 := by
                rw [binMovePos_encWord_block_right h W t ht off, hlast]
                ring
              exact ⟨fuel + 1, (hrun_step fuel).trans (hpos ▸ hfuel)⟩
            · simp only [hlast, ↓reduceDIte]
              exact hlift_ih ⟨off.val + 1, by omega⟩
                (binMovePos_encWord_block_right h W t ht off)
      · simp [blockRunFuel, hacc, hrej]
    · simp only [blockRunFuel, hacc, ↓reduceIte]
      exact ⟨1, by simp [BinDFA2.runFuel, hacc]⟩

private lemma blockRunFuel_complete (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h))
    (t : ℕ) (ht : t < W.length) :
    ∀ (fuel : ℕ) (q : Fin D.states) (off : Fin (h * h)),
      D.runFuel (encWord h W) fuel q (t * (h * h) + off.val + 1) = true →
      match blockRunFuel h hh D (W[t]'ht) fuel q off with
      | .accept => True
      | .exitLeft q' =>
        ∃ fuel' < fuel, D.runFuel (encWord h W) fuel' q' (t * (h * h)) = true
      | .exitRight q' =>
        ∃ fuel' < fuel, D.runFuel (encWord h W) fuel' q' ((t + 1) * (h * h) + 1) = true
      | .rejectOrLoop => False
  | 0, _, _, hrun => by simp [BinDFA2.runFuel] at hrun
  | fuel + 1, q, off, hrun => by
    cases hacc : D.isAccept q
    · cases hrej : D.isReject q
      · cases hstep :
            D.step q
              (.bit ((encRel h (W[t]'ht))[off.val]'(off.isLt.trans_eq (encRel_length h _).symm)))
          with
        | mk q' mv =>
          rw [binDFA2_runFuel_encWord_block_step h D W t ht fuel q off hacc hrej q' mv hstep]
            at hrun
          rw [blockRunFuel_succ_step h hh D (W[t]'ht) fuel q off hacc hrej q' mv hstep]
          have hlift_ih : ∀ (off' : Fin (h * h)),
              binMovePos (encWord h W).length (t * (h * h) + off.val + 1) mv =
                t * (h * h) + off'.val + 1 →
              match blockRunFuel h hh D (W[t]'ht) fuel q' off' with
              | .accept => True
              | .exitLeft q'' =>
                ∃ fuel' < fuel + 1, D.runFuel (encWord h W) fuel' q'' (t * (h * h)) = true
              | .exitRight q'' =>
                ∃ fuel' < fuel + 1,
                  D.runFuel (encWord h W) fuel' q'' ((t + 1) * (h * h) + 1) = true
              | .rejectOrLoop => False := by
            intro off' hpos
            have ih := blockRunFuel_complete h hh D W t ht fuel q' off' (hpos ▸ hrun)
            revert ih
            cases blockRunFuel h hh D (W[t]'ht) fuel q' off' with
            | accept => exact fun _ => trivial
            | rejectOrLoop => exact id
            | exitLeft _ | exitRight _ =>
              exact fun ⟨f', hf', hR⟩ => ⟨f', Nat.lt_succ_of_lt hf', hR⟩
          cases mv with
          | left =>
            by_cases h0 : off.val = 0
            · simp only [h0, ↓reduceDIte]
              exact ⟨fuel, Nat.lt_succ_self fuel, by simpa [binMovePos, h0] using hrun⟩
            · simp only [h0, ↓reduceDIte]
              have hpos :
                  binMovePos (encWord h W).length (t * (h * h) + off.val + 1) .left =
                    t * (h * h) + (off.val - 1) + 1 := by
                dsimp [binMovePos]
                omega
              exact hlift_ih ⟨off.val - 1, by omega⟩ hpos
          | stay =>
            exact hlift_ih off rfl
          | right =>
            by_cases hlast : off.val + 1 = h * h
            · simp only [hlast, ↓reduceDIte]
              have hpos :
                  binMovePos (encWord h W).length (t * (h * h) + off.val + 1) .right =
                    (t + 1) * (h * h) + 1 := by
                rw [binMovePos_encWord_block_right h W t ht off, hlast]
                ring
              exact ⟨fuel, Nat.lt_succ_self fuel, hpos ▸ hrun⟩
            · simp only [hlast, ↓reduceDIte]
              exact hlift_ih ⟨off.val + 1, by omega⟩
                (binMovePos_encWord_block_right h W t ht off)
      · simp [BinDFA2.runFuel, hacc, hrej] at hrun
    · simp [blockRunFuel, hacc]

/-! ### Helper Lemmas on `binPos` and `simGenDFA2` Transitions -/

private lemma genMovePos_le (Wlen pos : ℕ) (mv : GenMove) (hpos : pos ≤ Wlen + 1) :
    genMovePos Wlen pos mv ≤ Wlen + 1 := by
  cases mv <;> simp only [genMovePos] <;> omega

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
  · simp only [↓reduceIte]
    omega

private lemma binPos_exitLeft (h Wlen pos : ℕ) (hp1 : 1 ≤ pos) (hp2 : pos ≤ Wlen) :
    binPos h Wlen (genMovePos Wlen pos .left) true = (pos - 1) * (h * h) := by
  simp only [genMovePos]
  cases hpm : pos - 1 with
  | zero => simp [binPos]
  | succ k =>
    have hle : k + 1 ≤ Wlen := by omega
    simp only [binPos, Nat.succ_ne_zero, ↓reduceIte, hle, Nat.add_sub_cancel]
    ring

private lemma binPos_exitRight (h Wlen pos : ℕ) (hp1 : 1 ≤ pos) (hp2 : pos ≤ Wlen) :
    binPos h Wlen (genMovePos Wlen pos .right) false = ((pos - 1) + 1) * (h * h) + 1 := by
  have hgp : genMovePos Wlen pos .right = pos + 1 := by
    simp only [genMovePos]
    omega
  rw [hgp]
  have hsub : pos - 1 + 1 = pos := by omega
  rw [hsub]
  by_cases hle : pos + 1 ≤ Wlen
  · simp [binPos, hle]
  · have heq : Wlen = pos := by omega
    simp [binPos, heq]

/-- Trichotomy for one step of both `simGenDFA2` and `D` at an endmarker (`pos = 0` or
`pos = W.length + 1`). -/
private lemma simGenDFA2_end_cases (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h))
    (q : Fin D.states) (side : Bool) (pos : ℕ) (hpos : pos = 0 ∨ pos = W.length + 1) :
    (D.isAccept q = true ∧
      (simGenDFA2 h hh D).nextConfig W (simStateEquiv D.states (.atSide q side), pos) =
        some (simStateEquiv D.states .acc, pos)) ∨
    ((simGenDFA2 h hh D).nextConfig W (simStateEquiv D.states (.atSide q side), pos) = none ∧
      ∀ f, D.runFuel (encWord h W) (f + 1) q (binPos h W.length pos side) = false) ∨
    (∃ q' side' pos', pos' ≤ W.length + 1 ∧
      (simGenDFA2 h hh D).nextConfig W (simStateEquiv D.states (.atSide q side), pos) =
        some (simStateEquiv D.states (.atSide q' side'), pos') ∧
      ∀ f, D.runFuel (encWord h W) (f + 1) q (binPos h W.length pos side) =
        D.runFuel (encWord h W) f q' (binPos h W.length pos' side')) := by
  obtain ⟨isRight, rfl⟩ : ∃ isRight : Bool, pos = if isRight then W.length + 1 else 0 :=
    hpos.elim (fun h0 => ⟨false, h0⟩) (fun h1 => ⟨true, h1⟩)
  have hbt :
      binTapeAt (encWord h W) (binPos h W.length (if isRight then W.length + 1 else 0) side) =
        if isRight then .rightEnd else .leftEnd := by
    cases isRight <;> simp [binPos, binTapeAt]
  cases hacc : D.isAccept q
  · cases hrej : D.isReject q
    · right
      right
      cases hstep : D.step q (if isRight then .rightEnd else .leftEnd) with
      | mk q' mv =>
        refine ⟨q', isRight,
          genMovePos W.length (if isRight then W.length + 1 else 0)
            (if isRight then rightEndMove mv else leftEndMove mv),
          genMovePos_le W.length _ _ (by cases isRight <;> omega), ?_, ?_⟩
        · cases isRight <;>
          · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
            simp [GenDFA2.nextConfig, simGenDFA2, genTapeAt, simStep, hacc, hrej, hstep]
        · intro f
          simp only [BinDFA2.runFuel, hacc, hrej, Bool.false_eq_true, ↓reduceIte, hbt, hstep]
          congr 1
          cases isRight with
          | false =>
            cases mv with
            | left | stay => simp [binPos, genMovePos, leftEndMove]
            | right =>
              simp only [Bool.false_eq_true, ↓reduceIte, binPos, genMovePos, leftEndMove,
                encWord_length]
              have h1 : min 1 (W.length + 1) = 1 := by omega
              have h2 : min 1 (W.length * (h * h) + 1) = 1 := by omega
              rw [h1, h2]
              cases W <;> simp
          | true =>
            cases mv with
            | left =>
              simp only [↓reduceIte, binPos, Nat.succ_ne_zero, Nat.not_succ_le_self,
                genMovePos, rightEndMove, Nat.add_sub_cancel]
              cases W with
              | nil => simp
              | cons _ tl =>
                simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, le_refl,
                  Nat.add_sub_cancel]
                ring
            | stay => simp [binPos, genMovePos, rightEndMove]
            | right =>
              simp only [↓reduceIte, binPos, Nat.succ_ne_zero, Nat.not_succ_le_self,
                genMovePos, rightEndMove, encWord_length]
              omega
    · right
      left
      refine ⟨?_, fun f => by simp [BinDFA2.runFuel, hacc, hrej]⟩
      cases isRight <;> simp [GenDFA2.nextConfig, simGenDFA2, genTapeAt, simStep, hacc, hrej]
  · left
    refine ⟨rfl, ?_⟩
    cases isRight <;> simp [GenDFA2.nextConfig, simGenDFA2, genTapeAt, simStep, hacc, genMovePos]

private lemma simGenDFA2_sound (h : ℕ) (hh : 2 ≤ h) (D : BinDFA2) (W : List (Rel h)) :
    ∀ (n : ℕ) (q : Fin D.states) (side : Bool) (pos : ℕ),
      pos ≤ W.length + 1 →
      (simGenDFA2 h hh D).reachesAcceptIn W n (simStateEquiv D.states (.atSide q side)) pos →
      ∃ fuel, D.runFuel (encWord h W) fuel q (binPos h W.length pos side) = true
  | 0, _, _, _, _, hreach => by
    simp [GenDFA2.reachesAcceptIn, simGenDFA2] at hreach
  | n + 1, q, side, pos, hpos, hreach => by
    have hnot_acc :
        (simGenDFA2 h hh D).isAccept (simStateEquiv D.states (.atSide q side)) = false := by
      simp [simGenDFA2]
    simp only [GenDFA2.reachesAcceptIn, hnot_acc, Bool.false_eq_true, false_or] at hreach
    obtain ⟨q_next, pos_next, hnext, hreach'⟩ := hreach
    by_cases hmid : 1 ≤ pos ∧ pos ≤ W.length
    · have ht : pos - 1 < W.length := by omega
      have hgt : genTapeAt W pos = .sym (W[pos - 1]'ht) := by
        simp [genTapeAt, Nat.ne_of_gt hmid.1, ht]
      simp only [GenDFA2.nextConfig, simGenDFA2, Equiv.symm_apply_apply, Bool.false_eq_true,
        ↓reduceIte, hgt, simStep, blockExit] at hnext
      set off0 : Fin (h * h) :=
        if side then ⟨h * h - 1, sq_sub_one_lt hh⟩ else ⟨0, zero_lt_sq hh⟩
      have hsound := blockRunFuel_sound h hh D W (pos - 1) ht ((h * h) * D.states + 1) q off0
      rw [binPos_at_block h hh W.length pos side hmid.1 hmid.2]
      revert hsound
      cases hout : blockRunFuel h hh D (W[pos - 1]'ht) ((h * h) * D.states + 1) q off0 with
      | accept => exact id
      | rejectOrLoop => simp [off0, hout] at hnext
      | exitLeft q' =>
        intro hsound
        simp only [off0, hout, Option.some.injEq] at hnext
        rcases hnext with ⟨rfl, rfl⟩
        obtain ⟨fuel, hfuel⟩ := simGenDFA2_sound h hh D W n q' true _
          (genMovePos_le W.length pos .left hpos) hreach'
        rw [binPos_exitLeft h W.length pos hmid.1 hmid.2] at hfuel
        exact hsound ⟨fuel, hfuel⟩
      | exitRight q' =>
        intro hsound
        simp only [off0, hout, Option.some.injEq] at hnext
        rcases hnext with ⟨rfl, rfl⟩
        obtain ⟨fuel, hfuel⟩ := simGenDFA2_sound h hh D W n q' false _
          (genMovePos_le W.length pos .right hpos) hreach'
        rw [binPos_exitRight h W.length pos hmid.1 hmid.2] at hfuel
        exact hsound ⟨fuel, hfuel⟩
    · rcases simGenDFA2_end_cases h hh D W q side pos (by omega) with
        ⟨hacc, _⟩ | ⟨hnone, _⟩ | ⟨q', side', pos', hpos', hstep, hrun⟩
      · exact ⟨1, by simp [BinDFA2.runFuel, hacc]⟩
      · rw [hnone] at hnext
        cases hnext
      · rw [hstep] at hnext
        rcases Prod.mk.inj (Option.some.inj hnext) with ⟨rfl, rfl⟩
        obtain ⟨fuel, hfuel⟩ := simGenDFA2_sound h hh D W n q' side' pos' hpos' hreach'
        exact ⟨fuel + 1, (hrun fuel).trans hfuel⟩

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
      by_cases hmid : 1 ≤ pos ∧ pos ≤ W.length
      · have ht : pos - 1 < W.length := by omega
        have hgt : genTapeAt W pos = .sym (W[pos - 1]'ht) := by
          simp [genTapeAt, Nat.ne_of_gt hmid.1, ht]
        rw [binPos_at_block h hh W.length pos side hmid.1 hmid.2] at hrun
        set off0 : Fin (h * h) :=
          if side then ⟨h * h - 1, sq_sub_one_lt hh⟩ else ⟨0, zero_lt_sq hh⟩
        have hcomp := blockRunFuel_complete h hh D W (pos - 1) ht (f + 1) q off0 hrun
        cases hout : blockRunFuel h hh D (W[pos - 1]'ht) (f + 1) q off0 with
        | rejectOrLoop =>
          simp [hout] at hcomp
        | accept =>
          have hexit : blockExit h hh D (W[pos - 1]'ht) q side = .accept :=
            blockRunFuel_pigeonhole h hh D (W[pos - 1]'ht) (f + 1) q off0 .accept (by simp) hout
          refine ⟨1, Or.inr ⟨simStateEquiv D.states .acc, pos, ?_, ?_⟩⟩
          · simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, hexit, genMovePos]
          · simp [GenDFA2.reachesAcceptIn, simGenDFA2]
        | exitLeft q' =>
          simp only [hout] at hcomp
          obtain ⟨f', hf', hR⟩ := hcomp
          have hexit : blockExit h hh D (W[pos - 1]'ht) q side = .exitLeft q' :=
            blockRunFuel_pigeonhole h hh D (W[pos - 1]'ht) (f + 1) q off0 (.exitLeft q')
              (by simp) hout
          have hnext :
              (simGenDFA2 h hh D).nextConfig W (simStateEquiv D.states (.atSide q side), pos) =
                some (simStateEquiv D.states (.atSide q' true), genMovePos W.length pos .left) := by
            simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, hexit]
          rw [← binPos_exitLeft h W.length pos hmid.1 hmid.2] at hR
          obtain ⟨n, hn⟩ := ih f' hf' q' true _ (genMovePos_le W.length pos .left hpos) hR
          exact ⟨n + 1, Or.inr ⟨_, _, hnext, hn⟩⟩
        | exitRight q' =>
          simp only [hout] at hcomp
          obtain ⟨f', hf', hR⟩ := hcomp
          have hexit : blockExit h hh D (W[pos - 1]'ht) q side = .exitRight q' :=
            blockRunFuel_pigeonhole h hh D (W[pos - 1]'ht) (f + 1) q off0 (.exitRight q')
              (by simp) hout
          have hnext :
              (simGenDFA2 h hh D).nextConfig W (simStateEquiv D.states (.atSide q side), pos) =
                some (simStateEquiv D.states (.atSide q' false),
                  genMovePos W.length pos .right) := by
            simp [GenDFA2.nextConfig, simGenDFA2, hgt, simStep, hexit]
          rw [← binPos_exitRight h W.length pos hmid.1 hmid.2] at hR
          obtain ⟨n, hn⟩ := ih f' hf' q' false _ (genMovePos_le W.length pos .right hpos) hR
          exact ⟨n + 1, Or.inr ⟨_, _, hnext, hn⟩⟩
      · rcases simGenDFA2_end_cases h hh D W q side pos (by omega) with
          ⟨_, hacc⟩ | ⟨_, hfalse⟩ | ⟨q', side', pos', hpos', hstep, hrun_eq⟩
        · exact ⟨1, Or.inr ⟨simStateEquiv D.states .acc, pos, hacc,
            by simp [GenDFA2.reachesAcceptIn, simGenDFA2]⟩⟩
        · rw [hfalse] at hrun
          cases hrun
        · rw [hrun_eq] at hrun
          obtain ⟨n, hn⟩ := ih f (Nat.lt_succ_self f) q' side' pos' hpos' hrun
          exact ⟨n + 1, Or.inr ⟨_, _, hstep, hn⟩⟩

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
