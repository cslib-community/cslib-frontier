/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Richardson
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring

/-!
# Weighted pseudorandom generators and ROBP interval transition matrices

A *weighted pseudorandom generator* (WPRG, or pseudorandom pseudodistribution) `WeightedPRG Ω X L`
assigns each seed `z : Ω` a string `gen z : Fin L → X` and a signed real weight `weight z : ℝ`.
Its expectation on a test function `f` is `𝔼 z : Ω, weight z * f (gen z)` (`WeightedPRG.expect`),
and its `L₁` weight norm is `𝔼 z : Ω, |weight z|` (`WeightedPRG.l1Weight`). Ordinary generators
embed with constant weight `1` (`WeightedPRG.ofGenerator`), and seed spaces reindex cleanly along
equivalences (`WeightedPRG.reindex`).

For a read-once branching program `P : ReadOnceProgram L S X`, `runInterval P a b s x` executes `P`
on the half-open time slice `[a, b)` starting from state `s`, and `stepMatrix P i` is the uniform
one-step transition matrix at layer `i`. Under a uniform input `x : Fin L → X`, the transition
probability on `[a, b)` equals `Matrix.intervalProd (stepMatrix P) a b`
(`expect_runInterval_eq_intervalProd`). Any `W : WeightedPRG Ω X L` that `δ`-fools all
`ReadOnceProgram L S X` automatically fools every subinterval transition matrix `[a, b)` in
row-`ℓ₁` (`∞`-operator) norm within `2 * δ`, with no width factor `|S|`
(`WeightedPRG.sum_abs_intervalMatrix_sub_le`), and conversely `[0, L)` row-`ℓ₁` fooling implies
acceptance-probability fooling (`WeightedPRG.foolsProgram_of_sum_abs_intervalMatrix_le`).

## Main definitions

* `Cslib.Crypto.PRG.WeightedPRG`: a weighted pseudorandom generator `(gen, weight)`.
* `Cslib.Crypto.PRG.WeightedPRG.ofGenerator`, `Cslib.Crypto.PRG.WeightedPRG.reindex`: embedding
  ordinary generators and reindexing seed spaces.
* `Cslib.Crypto.PRG.WeightedPRG.expect`, `Cslib.Crypto.PRG.WeightedPRG.l1Weight`,
  `Cslib.Crypto.PRG.WeightedPRG.evalExpect`, `Cslib.Crypto.PRG.WeightedPRG.FoolsProgram`,
  `Cslib.Crypto.PRG.WeightedPRG.FoolsWidth`: expectations, `L₁` norm, and ROBP fooling predicates.
* `Cslib.Crypto.PRG.runInterval`, `Cslib.Crypto.PRG.subProgram`, `Cslib.Crypto.PRG.padProgram`,
  `Cslib.Crypto.PRG.stepMatrix`, `Cslib.Crypto.PRG.WeightedPRG.intervalMatrix`: ROBP interval
  execution, subprograms, padding, and transition matrices.

## Main results

* `Cslib.Crypto.PRG.expect_runInterval_eq_intervalProd`: uniform interval transition probabilities
  equal `Matrix.intervalProd (stepMatrix P) a b`.
* `Cslib.Crypto.PRG.WeightedPRG.sum_abs_intervalMatrix_sub_le`: sharp `2 * δ` row-`ℓ₁` fooling of
  all subinterval transition matrices without a width factor.
* `Cslib.Crypto.PRG.WeightedPRG.foolsProgram_of_sum_abs_intervalMatrix_le`: acceptance fooling from
  `[0, L)` row-`ℓ₁` transition-matrix fooling.
* `Cslib.Crypto.PRG.foolsProgram_truncate`: truncating a length-`L'` generator to `L ≤ L'`
  preserves ROBP fooling error via `padProgram`.

## Implementation notes

`runInterval` recurses on the right endpoint `b` to match `Matrix.intervalProd` directly, keeping
`expect_runInterval_eq_intervalProd` a single right-endpoint induction. Core `WeightedPRG`
accessors (`ofGenerator`, `expect`, `l1Weight`, `evalExpect`, `FoolsProgram`, `FoolsWidth`,
`reindex`, `intervalMatrix`) and ROBP helpers (`runInterval`, `subProgram`, `padProgram`,
`stepMatrix`) are marked `@[expose]` so concrete witnesses and downstream Richardson–INW modules
can unfold them directly.

## References

* [M. Braverman, G. Cohen, S. Garg, *Pseudorandom Pseudo-Distributions with Near-Optimal Error
  for Read-Once Branching Programs*][BravermanCohenGarg2020]
* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [G. Cohen, D. Doron, O. Renard, O. Sberlo, A. Ta-Shma, *Error Reduction for Weighted PRGs
  Against Read Once Branching Programs*][CohenDoronRenardSberloTaShma2021]
-/

public section

namespace Cslib.Crypto.PRG

open Cslib Cslib.BranchingPrograms Finset Matrix
open scoped BigOperators

/-! ### Core `WeightedPRG` definitions -/

/-- A *weighted pseudorandom generator* (pseudodistribution) on seed space `Ω` producing length-`L`
strings over alphabet `X`, with signed real weight `weight z` on each seed `z : Ω`. -/
structure WeightedPRG (Ω X : Type*) (L : ℕ) where
  /-- Generated output string on seed `z`. -/
  gen : Ω → (Fin L → X)
  /-- Signed real weight on seed `z`. -/
  weight : Ω → ℝ

namespace WeightedPRG

variable {Ω Ω' S X : Type*} {L : ℕ}

/-- Embed an ordinary generator `G : Ω → (Fin L → X)` as a `WeightedPRG` with unit weights. -/
@[expose] def ofGenerator (G : Ω → (Fin L → X)) : WeightedPRG Ω X L where
  gen := G
  weight := fun _ => 1

/-- Weighted expectation of a real-valued test `f` under `W`:
`𝔼 z : Ω, W.weight z * f (W.gen z)`. -/
@[expose] noncomputable def expect [Fintype Ω] (W : WeightedPRG Ω X L)
    (f : (Fin L → X) → ℝ) : ℝ :=
  𝔼 z : Ω, W.weight z * f (W.gen z)

/-- The `L₁` weight norm `𝔼 z : Ω, |W.weight z|` of a weighted PRG. -/
@[expose] noncomputable def l1Weight [Fintype Ω] (W : WeightedPRG Ω X L) : ℝ :=
  𝔼 z : Ω, |W.weight z|

/-- Acceptance expectation of a read-once branching program `P` under `W`. -/
@[expose] noncomputable def evalExpect [Fintype Ω] (W : WeightedPRG Ω X L)
    (P : ReadOnceProgram L S X) : ℝ :=
  W.expect fun x => if P.eval x = true then 1 else 0

/-- `W` `ε`-fools a read-once branching program `P` when `W.evalExpect P` lies within `ε` of the
uniform acceptance probability of `P`. -/
@[expose] def FoolsProgram [Fintype Ω] [Fintype X] (W : WeightedPRG Ω X L)
    (P : ReadOnceProgram L S X) (ε : ℝ) : Prop :=
  |W.evalExpect P - 𝔼 x : Fin L → X, (if P.eval x = true then (1 : ℝ) else 0)| ≤ ε

/-- `W` `ε`-fools all width-`w` length-`L` read-once branching programs over `X`. -/
@[expose] def FoolsWidth [Fintype Ω] [Fintype X] (W : WeightedPRG Ω X L) (w : ℕ) (ε : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S], Fintype.card S ≤ w → ∀ P : ReadOnceProgram L S X, W.FoolsProgram P ε

theorem l1Weight_ofGenerator [Fintype Ω] [Nonempty Ω] (G : Ω → (Fin L → X)) :
    (ofGenerator G).l1Weight = 1 := by
  simp only [l1Weight, ofGenerator, abs_one, Fintype.expect_const]

theorem evalExpect_ofGenerator [Fintype Ω] (G : Ω → (Fin L → X)) (P : ReadOnceProgram L S X) :
    (ofGenerator G).evalExpect P = (Finset.dens {z : Ω | P.eval (G z) = true} : ℝ) := by
  classical
  simp only [evalExpect, expect, ofGenerator, one_mul]
  exact Fintype.expect_boole _

/-- Reindex the seed space of a `WeightedPRG` along an equivalence `e : Ω' ≃ Ω`. -/
@[expose] def reindex (W : WeightedPRG Ω X L) (e : Ω' ≃ Ω) : WeightedPRG Ω' X L where
  gen z := W.gen (e z)
  weight z := W.weight (e z)

private theorem expect_reindex [Fintype Ω] [Fintype Ω'] (W : WeightedPRG Ω X L) (e : Ω' ≃ Ω)
    (f : (Fin L → X) → ℝ) :
    (W.reindex e).expect f = W.expect f :=
  Fintype.expect_equiv e (fun z => W.weight (e z) * f (W.gen (e z)))
    (fun z => W.weight z * f (W.gen z)) fun _ => rfl

theorem foolsProgram_reindex [Fintype Ω] [Fintype Ω'] [Fintype X] (W : WeightedPRG Ω X L)
    (e : Ω' ≃ Ω) (P : ReadOnceProgram L S X) (ε : ℝ) :
    (W.reindex e).FoolsProgram P ε ↔ W.FoolsProgram P ε := by
  simp only [FoolsProgram, evalExpect, expect_reindex]

end WeightedPRG

/-! ### ROBP interval execution, subprograms, and padding -/

section ROBPIntervals

variable {S X : Type*} {L : ℕ}

/-- Run a read-once branching program `P` on the half-open time interval `[a, b)` starting from
state `s`, reading `x i` at step `i`. Defined by recursion on `b`, mirroring
`Matrix.intervalProd`. -/
@[expose] def runInterval (P : ReadOnceProgram L S X) (a : ℕ) : ℕ → S → (Fin L → X) → S
  | 0, s, _ => s
  | b + 1, s, x =>
    if h : a ≤ b ∧ b < L then
      P.step ⟨b, h.2⟩ (runInterval P a b s x) (x ⟨b, h.2⟩)
    else s

@[simp] theorem runInterval_self (P : ReadOnceProgram L S X) (a : ℕ) (s : S) (x : Fin L → X) :
    runInterval P a a s x = s := by
  cases a with
  | zero => rfl
  | succ a =>
    have hnot : ¬ (a + 1 ≤ a) := by omega
    simp only [runInterval, hnot, false_and, ↓reduceDIte]

theorem runInterval_of_le (P : ReadOnceProgram L S X) {a b : ℕ} (h : b ≤ a) (s : S)
    (x : Fin L → X) : runInterval P a b s x = s := by
  cases b with
  | zero => rfl
  | succ b =>
    have hnot : ¬ a ≤ b := by omega
    simp only [runInterval, hnot, false_and, ↓reduceDIte]

theorem runInterval_succ_right (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b < L)
    (s : S) (x : Fin L → X) :
    runInterval P a (b + 1) s x = P.step ⟨b, hb⟩ (runInterval P a b s x) (x ⟨b, hb⟩) := by
  simp only [runInterval, hab, hb, and_self, ↓reduceDIte]

/-- Composition of interval runs along `[a, b)` then `[b, c)`. -/
theorem runInterval_comp (P : ReadOnceProgram L S X) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) (s : S) (x : Fin L → X) :
    runInterval P b c (runInterval P a b s x) x = runInterval P a c s x := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hbc
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    rfl
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
    · simp only [runInterval_self]
    · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
      have hac' : a ≤ c := hab.trans hbc'
      have hc' : c < L := Nat.lt_of_succ_le hc
      rw [runInterval_succ_right P hbc' hc', runInterval_succ_right P hac' hc', ih hbc' hc'.le]

/-- `runInterval P a b s x` depends only on coordinates `i` with `a ≤ i.val < b`. -/
theorem runInterval_congr (P : ReadOnceProgram L S X) {a b : ℕ} (s : S) {x y : Fin L → X}
    (hxy : ∀ i : Fin L, a ≤ i.val → i.val < b → x i = y i) :
    runInterval P a b s x = runInterval P a b s y := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold runInterval
    split_ifs with h
    · rw [ih fun i ha hb => hxy i ha (Nat.lt_succ_of_lt hb),
        hxy ⟨b, h.2⟩ h.1 (Nat.lt_succ_self b)]
    · rfl

/-- Running from time `0` to time `L` starting at `P.start` equals `P.finalState`. -/
theorem runInterval_zero_length (P : ReadOnceProgram L S X) (x : Fin L → X) :
    runInterval P 0 L P.start x = P.finalState x := by
  have hfold : ∀ m (hm : m ≤ L),
      runInterval P 0 m P.start x =
        Fin.foldl m (fun s i => P.step (Fin.castLE hm i) s (x (Fin.castLE hm i))) P.start := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm' : m < L := Nat.lt_of_succ_le hm
      rw [runInterval_succ_right P (Nat.zero_le m) hm', Fin.foldl_succ_last, ih hm'.le]
      rfl
  exact hfold L le_rfl

/-- The subprogram of `P` active only on `[a, b)`, starting at `s` and accepting `accept`. -/
@[expose] def subProgram (P : ReadOnceProgram L S X) (a b : ℕ) (s : S) (accept : S → Bool) :
    ReadOnceProgram L S X where
  start := s
  step i u c := if a ≤ i.val ∧ i.val < b then P.step i u c else u
  accept := accept

/-- The final state of `subProgram P a b s accept` is `runInterval P a b s x`. -/
theorem finalState_subProgram (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (s : S) (accept : S → Bool) (x : Fin L → X) :
    (subProgram P a b s accept).finalState x = runInterval P a b s x := by
  have hpref : ∀ m ≤ L,
      runInterval (subProgram P a b s accept) 0 m s x =
        if m ≤ a then s
        else if m ≤ b then runInterval P a m s x
        else runInterval P a b s x := by
    intro m hm
    induction m with
    | zero => simp only [runInterval_self, Nat.zero_le, ↓reduceIte]
    | succ m ih =>
      have hm' : m < L := Nat.lt_of_succ_le hm
      rw [runInterval_succ_right _ (Nat.zero_le m) hm', ih hm'.le]
      dsimp only [subProgram]
      -- Split into the three regimes: before `a`, inside `[a, b)`, and past `b`.
      by_cases hma : m < a
      · rw [ite_eq_left (by omega : m ≤ a), ite_eq_left (by omega : m + 1 ≤ a),
          ite_eq_right (by omega : ¬ (a ≤ m ∧ m < b))]
      · by_cases hmb : m < b
        · rw [ite_eq_right (by omega : ¬ m + 1 ≤ a), ite_eq_left (by omega : m + 1 ≤ b),
            ite_eq_left (⟨by omega, hmb⟩ : a ≤ m ∧ m < b)]
          rcases Nat.eq_or_lt_of_le (not_lt.mp hma) with rfl | hlt
          · rw [ite_eq_left le_rfl, runInterval_succ_right P le_rfl hm', runInterval_self]
          · rw [ite_eq_right (not_le.mpr hlt), ite_eq_left hmb.le,
              runInterval_succ_right P hlt.le hm']
        · rw [ite_eq_right (by omega : ¬ (a ≤ m ∧ m < b)),
            ite_eq_right (by omega : ¬ m + 1 ≤ a), ite_eq_right (by omega : ¬ m + 1 ≤ b)]
          split_ifs with h1 h2
          · obtain rfl : a = b := by omega
            exact (runInterval_self P a s x).symm
          · obtain rfl : m = b := by omega
            rfl
          · rfl
  rw [← runInterval_zero_length]
  change runInterval (subProgram P a b s accept) 0 L s x = _
  rw [hpref L le_rfl]
  split_ifs with hLa hLb
  · obtain rfl : a = b := by omega
    exact (runInterval_self P a s x).symm
  · obtain rfl : b = L := by omega
    rfl
  · rfl

/-- Pad a length-`L` read-once branching program to length `L'` with identity transitions past
`L`. -/
@[expose] def padProgram (L' : ℕ) (P : ReadOnceProgram L S X) : ReadOnceProgram L' S X where
  start := P.start
  step i s c := if h : i.val < L then P.step ⟨i.val, h⟩ s c else s
  accept := P.accept

theorem eval_padProgram {L' : ℕ} (hLL' : L ≤ L') (P : ReadOnceProgram L S X) (x : Fin L' → X) :
    (padProgram L' P).eval x = P.eval (fun i => x (Fin.castLE hLL' i)) := by
  have hpref : ∀ m ≤ L',
      runInterval (padProgram L' P) 0 m P.start x =
        if m ≤ L then runInterval P 0 m P.start (fun i => x (Fin.castLE hLL' i))
        else runInterval P 0 L P.start (fun i => x (Fin.castLE hLL' i)) := by
    intro m hm
    induction m with
    | zero => simp only [runInterval_self, Nat.zero_le, ↓reduceIte]
    | succ m ih =>
      have hm' : m < L' := Nat.lt_of_succ_le hm
      rw [runInterval_succ_right _ (Nat.zero_le m) hm', ih hm'.le]
      dsimp only [padProgram]
      by_cases hmL : m < L
      · rw [dite_eq_left hmL, ite_eq_left hmL.le, ite_eq_left (Nat.succ_le_of_lt hmL),
          runInterval_succ_right P (Nat.zero_le m) hmL]
        rfl
      · rw [dite_eq_right hmL, ite_eq_right (by omega : ¬ m + 1 ≤ L)]
        split_ifs with hle
        · obtain rfl : m = L := by omega
          rfl
        · rfl
  rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← runInterval_zero_length,
    ← runInterval_zero_length]
  change P.accept (runInterval (padProgram L' P) 0 L' P.start x) = _
  rw [hpref L' le_rfl]
  split_ifs with hle
  · obtain rfl : L' = L := by omega
    rfl
  · rfl

/-- Truncating a generator of length `L' ≥ L` to its first `L` coordinates preserves ROBP fooling
error. -/
theorem foolsProgram_truncate {Ω : Type*} [Fintype Ω] [Fintype X] [Nonempty X] {L' : ℕ}
    (hLL' : L ≤ L') (G : Ω → (Fin L' → X)) (P : ReadOnceProgram L S X) {ε : ℝ}
    (hG : (WeightedPRG.ofGenerator G).FoolsProgram (padProgram L' P) ε) :
    (WeightedPRG.ofGenerator fun z i => G z (Fin.castLE hLL' i)).FoolsProgram P ε := by
  classical
  -- Step 1: Identify the generator expectation on `P` with that of `G` on `padProgram L' P`.
  have hgen : (WeightedPRG.ofGenerator fun z i => G z (Fin.castLE hLL' i)).evalExpect P =
      (WeightedPRG.ofGenerator G).evalExpect (padProgram L' P) := by
    simp only [WeightedPRG.evalExpect, WeightedPRG.expect, WeightedPRG.ofGenerator,
      eval_padProgram hLL']
    rfl
  -- Step 2: Identify the uniform acceptance probability by marginalizing the `L' - L` pad symbols.
  have huni :
      (𝔼 x : Fin L → X, (if P.eval x = true then (1 : ℝ) else 0)) =
        (𝔼 x : Fin L' → X, (if (padProgram L' P).eval x = true then (1 : ℝ) else 0)) := by
    simp_rw [eval_padProgram hLL']
    let e : (Fin L' → X) ≃ (Fin L → X) × (Fin (L' - L) → X) :=
      (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le hLL').symm) (Equiv.refl X)).trans
        ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl X)).trans
          (Equiv.sumArrowEquivProdArrow (Fin L) (Fin (L' - L)) X))
    have heval (p : (Fin L → X) × (Fin (L' - L) → X)) :
        p.fst = fun i => e.symm p (Fin.castLE hLL' i) := by
      funext i
      have hfin :
          finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hLL').symm (Fin.castLE hLL' i)) =
            Sum.inl i := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        rfl
      change p.fst i = Sum.elim p.fst p.snd
        (finSumFinEquiv.symm (finCongr (Nat.add_sub_of_le hLL').symm (Fin.castLE hLL' i)))
      rw [hfin, Sum.elim_inl]
    rw [← Fintype.expect_equiv e.symm
      (fun p => if P.eval p.fst = true then (1 : ℝ) else 0)
      (fun x => if P.eval (fun i => x (Fin.castLE hLL' i)) = true then (1 : ℝ) else 0)
      (fun p => by rw [← heval p])]
    rw [Fintype.expect_prod_type]
    refine Finset.expect_congr rfl fun _ _ => (Fintype.expect_const _).symm
  rw [WeightedPRG.FoolsProgram, hgen, huni]
  exact hG

/-! ### Transition matrices and sharp `2 * δ` subinterval fooling -/

/-- The uniform one-step transition matrix of `P` at layer `i : Fin L`. -/
@[expose] noncomputable def stepMatrix [Fintype X] [DecidableEq S] (P : ReadOnceProgram L S X)
    (i : Fin L) : Matrix S S ℝ :=
  fun s t => 𝔼 c : X, if P.step i s c = t then (1 : ℝ) else 0

theorem stepMatrix_nonneg [Fintype X] [DecidableEq S] (P : ReadOnceProgram L S X)
    (i : Fin L) (s t : S) : 0 ≤ stepMatrix P i s t :=
  Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num

theorem sum_stepMatrix_eq_one [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    (P : ReadOnceProgram L S X) (i : Fin L) (s : S) :
    ∑ t, stepMatrix P i s t = 1 := by
  simp only [stepMatrix]
  rw [← Finset.expect_sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.expect_const]

/-- Under uniform `x : Fin L → X`, the transition probability of `P` on `[a, b)` equals
`Matrix.intervalProd (stepMatrix P) a b`. -/
theorem expect_runInterval_eq_intervalProd [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    (P : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) (s t : S) :
    𝔼 x : Fin L → X, (if runInterval P a b s x = t then (1 : ℝ) else 0) =
      intervalProd (stepMatrix P) a b s t := by
  induction b generalizing t with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp only [runInterval_self, intervalProd_self, Matrix.one_apply, Fintype.expect_const]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp only [runInterval_self, intervalProd_self, Matrix.one_apply, Fintype.expect_const]
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      have hb' : b < L := Nat.lt_of_succ_le hb
      rw [intervalProd_succ_right (stepMatrix P) hab' hb', Matrix.mul_apply]
      let bi : Fin L := ⟨b, hb'⟩
      -- Step 1: Decompose the `[a, b + 1)` indicator over the intermediate state `u` at layer `b`.
      have hsplit :
          𝔼 x : Fin L → X, (if runInterval P a (b + 1) s x = t then (1 : ℝ) else 0) =
            ∑ u : S, 𝔼 x : Fin L → X,
              (if runInterval P a b s x = u then (1 : ℝ) else 0) *
                (if P.step bi u (x bi) = t then (1 : ℝ) else 0) := by
        rw [← Finset.expect_sum_comm]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [runInterval_succ_right P hab' hb', Finset.sum_eq_single (runInterval P a b s x)]
        · simp only [↓reduceIte, one_mul, bi]
        · intro u _ hu
          simp only [ite_eq_right (Ne.symm hu), zero_mul]
        · intro h
          exact absurd (mem_univ _) h
      rw [hsplit]
      -- Step 2: Factor each summand using independence of coordinate `bi` from `[a, b)`.
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← ih hab' hb'.le u]
      have hindep :
          𝔼 x : Fin L → X,
            (if runInterval P a b s x = u then (1 : ℝ) else 0) *
              (if P.step bi u (x bi) = t then (1 : ℝ) else 0) =
          𝔼 x : Fin L → X, 𝔼 c : X,
            (if runInterval P a b s (Function.update x bi c) = u then (1 : ℝ) else 0) *
              (if P.step bi u (Function.update x bi c bi) = t then (1 : ℝ) else 0) :=
        (Fintype.expect_expect_update (fun x =>
          (if runInterval P a b s x = u then (1 : ℝ) else 0) *
            (if P.step bi u (x bi) = t then (1 : ℝ) else 0)) bi).symm
      rw [hindep]
      have hcongr (x : Fin L → X) (c : X) :
          runInterval P a b s (Function.update x bi c) = runInterval P a b s x :=
        runInterval_congr P s fun i _ hi =>
          Function.update_of_ne (fun h => by
            have hval := congrArg Fin.val h
            dsimp only [bi] at hval
            omega) c x
      simp only [hcongr, Function.update_self, ← Finset.mul_expect]
      rw [← Finset.expect_mul]
      rfl

/-- The `(a, b)` interval transition matrix induced by a weighted PRG `W` on `P`. -/
@[expose] noncomputable def WeightedPRG.intervalMatrix {Ω : Type*} [Fintype Ω] [DecidableEq S]
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) (a b : ℕ) : Matrix S S ℝ :=
  fun s t => W.expect fun x => if runInterval P a b s x = t then 1 else 0

/-- Indicator decomposition over accepting states: `1_{acc u}` equals `∑_{t : acc t} 1_{u = t}`. -/
private theorem indicator_eq_sum_filter_ite [Fintype S] [DecidableEq S]
    (acc : S → Bool) (u : S) :
    (if acc u = true then (1 : ℝ) else 0) =
      ∑ t ∈ Finset.univ.filter (fun t => acc t = true), if u = t then (1 : ℝ) else 0 := by
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Express `W.evalExpect Q` as a sum of `W.intervalMatrix P a b s t` over accepting states `t`
whenever `Q.eval x = acc (runInterval P a b s x)`. -/
private theorem WeightedPRG.evalExpect_eq_sum_filter_intervalMatrix {Ω : Type*} [Fintype Ω]
    [Fintype S] [DecidableEq S] (W : WeightedPRG Ω X L) (P Q : ReadOnceProgram L S X)
    {a b : ℕ} (s : S) (acc : S → Bool) (hQ : ∀ x, Q.eval x = acc (runInterval P a b s x)) :
    W.evalExpect Q =
      ∑ t ∈ Finset.univ.filter (fun t => acc t = true), W.intervalMatrix P a b s t := by
  simp only [WeightedPRG.evalExpect, WeightedPRG.expect, WeightedPRG.intervalMatrix]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [← Finset.mul_sum, hQ (W.gen z), indicator_eq_sum_filter_ite]

/-- Express the uniform acceptance probability of `Q` as a sum of
`intervalProd (stepMatrix P) a b s t` over accepting states `t` whenever
`Q.eval x = acc (runInterval P a b s x)`. -/
private theorem expect_eval_eq_sum_filter_intervalProd [Fintype S] [DecidableEq S]
    [Fintype X] [Nonempty X] (P Q : ReadOnceProgram L S X) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (s : S) (acc : S → Bool) (hQ : ∀ x, Q.eval x = acc (runInterval P a b s x)) :
    (𝔼 x : Fin L → X, if Q.eval x = true then (1 : ℝ) else 0) =
      ∑ t ∈ Finset.univ.filter (fun t => acc t = true), intervalProd (stepMatrix P) a b s t := by
  have hrew (t : S) : intervalProd (stepMatrix P) a b s t =
      𝔼 x : Fin L → X, (if runInterval P a b s x = t then (1 : ℝ) else 0) :=
    (expect_runInterval_eq_intervalProd P hab hb s t).symm
  simp_rw [hrew]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [hQ x, indicator_eq_sum_filter_ite]

/-- **Sharp `2 * δ` row-`ℓ₁` fooling of all subinterval transition matrices**: if `W` `δ`-fools
every `ReadOnceProgram L S X`, then for every `P : ReadOnceProgram L S X`, every `a ≤ b ≤ L`, and
every `s : S`, the row-`ℓ₁` error between `W.intervalMatrix P a b` and
`intervalProd (stepMatrix P) a b` is at most `2 * δ` (independent of `|S|`). -/
theorem WeightedPRG.sum_abs_intervalMatrix_sub_le {Ω : Type*} [Fintype Ω] [Fintype S]
    [DecidableEq S] [Fintype X] [Nonempty X]
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) {δ : ℝ}
    (hW : ∀ Q : ReadOnceProgram L S X, W.FoolsProgram Q δ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) (s : S) :
    ∑ t, |W.intervalMatrix P a b s t - intervalProd (stepMatrix P) a b s t| ≤ 2 * δ := by
  classical
  let diff : S → ℝ := fun t => W.intervalMatrix P a b s t - intervalProd (stepMatrix P) a b s t
  let posAcc : S → Bool := fun t => decide (0 ≤ diff t)
  let negAcc : S → Bool := fun t => decide (¬ 0 ≤ diff t)
  -- Express each filtered sum of `diff` as the fooling error of a single subprogram on `[a, b)`.
  have hsum_acc (acc : S → Bool) :
      ∑ t ∈ Finset.univ.filter (fun t => acc t = true), diff t =
        W.evalExpect (subProgram P a b s acc) -
          𝔼 x : Fin L → X, (if (subProgram P a b s acc).eval x = true then (1 : ℝ) else 0) := by
    have hQ (x : Fin L → X) : (subProgram P a b s acc).eval x = acc (runInterval P a b s x) := by
      rw [ReadOnceProgram.eval, finalState_subProgram P hab hb]
      rfl
    rw [W.evalExpect_eq_sum_filter_intervalMatrix P _ s acc hQ,
      expect_eval_eq_sum_filter_intervalProd P _ hab hb s acc hQ, Finset.sum_sub_distrib]
  have hpos : ∑ t ∈ Finset.univ.filter (fun t => posAcc t = true), diff t ≤ δ := by
    rw [hsum_acc posAcc]
    exact (le_abs_self _).trans (hW (subProgram P a b s posAcc))
  have hneg : -(∑ t ∈ Finset.univ.filter (fun t => negAcc t = true), diff t) ≤ δ := by
    rw [hsum_acc negAcc]
    exact (neg_le_abs _).trans (hW (subProgram P a b s negAcc))
  have hsplit : ∑ t : S, |diff t| =
      (∑ t ∈ Finset.univ.filter (fun t => posAcc t = true), diff t) +
        -(∑ t ∈ Finset.univ.filter (fun t => negAcc t = true), diff t) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : 0 ≤ diff t
    · rw [ite_eq_left (decide_eq_true h : posAcc t = true),
        ite_eq_right (by simp [negAcc, h] : negAcc t ≠ true), add_zero, abs_of_nonneg h]
    · rw [ite_eq_right (by simp [posAcc, h] : posAcc t ≠ true),
        ite_eq_left (decide_eq_true h : negAcc t = true), zero_add, abs_of_neg (lt_of_not_ge h)]
  calc ∑ t, |diff t|
      = (∑ t ∈ Finset.univ.filter (fun t => posAcc t = true), diff t) +
          -(∑ t ∈ Finset.univ.filter (fun t => negAcc t = true), diff t) := hsplit
    _ ≤ δ + δ := add_le_add hpos hneg
    _ = 2 * δ := by ring

/-- Acceptance-probability fooling follows from row-`ℓ₁` transition-matrix fooling on `[0, L)`. -/
theorem WeightedPRG.foolsProgram_of_sum_abs_intervalMatrix_le {Ω : Type*} [Fintype Ω]
    [Fintype S] [DecidableEq S] [Fintype X] [Nonempty X]
    (W : WeightedPRG Ω X L) (P : ReadOnceProgram L S X) {ε : ℝ}
    (h : ∑ t, |W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t| ≤ ε) :
    W.FoolsProgram P ε := by
  have hQ (x : Fin L → X) : P.eval x = P.accept (runInterval P 0 L P.start x) := by
    rw [ReadOnceProgram.eval, ← runInterval_zero_length]
  rw [WeightedPRG.FoolsProgram,
    W.evalExpect_eq_sum_filter_intervalMatrix P P P.start P.accept hQ,
    expect_eval_eq_sum_filter_intervalProd P P (Nat.zero_le L) le_rfl P.start P.accept hQ,
    ← Finset.sum_sub_distrib]
  calc |∑ t ∈ Finset.univ.filter (fun t => P.accept t = true),
          (W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t)|
      ≤ ∑ t ∈ Finset.univ.filter (fun t => P.accept t = true),
          |W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : S, |W.intervalMatrix P 0 L P.start t - intervalProd (stepMatrix P) 0 L P.start t| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
    _ ≤ ε := h

end ROBPIntervals

end Cslib.Crypto.PRG
