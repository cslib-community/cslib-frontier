/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.FinCases

/-!
# Tests and Axiom Guards for `MyhillNerodeMinimalDFAAndSyntacticMonoid`

Ordinary-`import` client checks covering:
1. Direct `decide` execution of `DFA.minimize`, `DFA.instDecidableMemAcceptMinimize`,
   `DFA.TransMonoid`, and `DFA.wordToTrans` on `bloatedParityDFA`, `containsAADFA`, and boundary
   DFAs (`Empty` alphabet, empty language `∅`, universal language `univ`).
2. `DFA.Iso.{refl, symm, trans, map_evalFrom, accepts_eq}`, complement reachability/reducedness
   equivalences, and Mathlib `DFA.inter` / `DFA.union` / `Compl`.
3. Canonical unique isomorphism (`∃!`) to both `parityDFA` and Mathlib's `Language.toDFA`,
   universal state-count minimality, and two-way `Language.isRegular_iff_exists_fin_rightCongruence`
   over both `Bool` and the infinite alphabet `ℕ`.
4. Explicit `.val`, action, recognition, and two-sided syntactic congruence specifications, unique
   `MulEquiv` invariance (`∃!`), and the moved `parityDFA` (`Multiplicative (ZMod 2)`,
   non-aperiodic) versus `containsAADFA` (order 6, noncommutative, strictly aperiodic) separation.
5. Zero-`Real` and zero-`Complex` import closure and standard-axiom guards on public definitions and
   theorems.
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid

/-! ### Witness DFAs moved out of the library -/

private def parityDFA : DFA Bool Bool where
  step q b := bne q b
  start := false
  accept := {q | q = true}

private instance : DecidablePred (· ∈ parityDFA.accept) :=
  fun q => inferInstanceAs (Decidable (q = true))

private def containsAADFA : DFA Bool (Fin 3) where
  step q b :=
    match q.val, b with
    | 0, false => 0
    | 0, true => 1
    | 1, false => 0
    | 1, true => 2
    | _, _ => 2
  start := 0
  accept := {q | q = 2}

private instance : DecidablePred (· ∈ containsAADFA.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2))

private def bloatedParityDFA : DFA Bool (Fin 6) where
  step q b :=
    match q.val, b with
    | 0, false => 0
    | 0, true => 1
    | 1, false => 1
    | 1, true => 2
    | 2, false => 2
    | 2, true => 3
    | 3, false => 3
    | 3, true => 0
    | 4, false => 4
    | 4, true => 5
    | _, false => 5
    | _, true => 4
  start := 0
  accept := {q | q.val % 2 = 1}

private instance : DecidablePred (· ∈ bloatedParityDFA.accept) :=
  fun q => inferInstanceAs (Decidable (q.val % 2 = 1))

private def emptyAlphaDFA : DFA Empty Bool where
  step q _ := q
  start := false
  accept := {q | q = true}

private instance : DecidablePred (· ∈ emptyAlphaDFA.accept) :=
  fun q => inferInstanceAs (Decidable (q = true))

private def emptyLangDFA : DFA Bool (Fin 3) where
  step q _ := q
  start := 0
  accept := ∅

private instance : DecidablePred (· ∈ emptyLangDFA.accept) :=
  fun _ => isFalse fun h => h

private def univLangDFA : DFA Bool (Fin 4) where
  step q _ := q
  start := 0
  accept := Set.univ

private instance : DecidablePred (· ∈ univLangDFA.accept) :=
  fun _ => isTrue trivial

/-! ### 1. Direct `decide` execution on `minimize`, `TransMonoid`, and `wordToTrans` -/

example : Fintype.card emptyAlphaDFA.MinState = 1 := by decide
example : Fintype.card emptyAlphaDFA.TransMonoid = 1 := by decide
example : Fintype.card emptyLangDFA.MinState = 1 := by decide
example : Fintype.card univLangDFA.MinState = 1 := by decide

example : Fintype.card bloatedParityDFA.MinState = 2 := by decide
example : Fintype.card bloatedParityDFA.minimize.MinState = 2 := by decide
example : bloatedParityDFA.minimize.eval [true, true, true] ∈ bloatedParityDFA.minimize.accept := by
  decide
example : bloatedParityDFA.minimize.eval [true, true] ∉ bloatedParityDFA.minimize.accept := by
  decide
example : Fintype.card bloatedParityDFA.TransMonoid = 4 := by decide
example : Fintype.card bloatedParityDFA.minimize.TransMonoid = 2 := by decide
example : bloatedParityDFA.wordToTrans [true, true, true, true] = 1 := by decide
example : bloatedParityDFA.minimize.wordToTrans [true, true] = 1 := by decide

example : Fintype.card containsAADFA.MinState = 3 := by decide
example : containsAADFA.minimize.eval [false, true, true, false] ∈ containsAADFA.minimize.accept :=
  by decide
example : containsAADFA.minimize.eval [true, false, true] ∉ containsAADFA.minimize.accept := by
  decide
example : Fintype.card containsAADFA.TransMonoid = 6 := by decide
example : containsAADFA.wordToTrans [false, false] = containsAADFA.wordToTrans [false] := by decide
example : containsAADFA.wordToTrans [false] * containsAADFA.wordToTrans [true] ≠
    containsAADFA.wordToTrans [true] * containsAADFA.wordToTrans [false] := by decide
example : ∀ x : containsAADFA.TransMonoid, x ^ 3 = x ^ 2 := by decide

/-! ### 2. Minimization, `DFA.Iso`, `Language.toDFA`, and infinite-alphabet regularity -/

private theorem parityDFA_reachable : parityDFA.IsReachable := by
  intro q
  cases q with
  | false => exact ⟨[], rfl⟩
  | true => exact ⟨[true], rfl⟩

private theorem parityDFA_reduced : parityDFA.IsReduced := by
  intro q₁ q₂ h
  have hnil : [] ∈ parityDFA.acceptsFrom q₁ ↔ [] ∈ parityDFA.acceptsFrom q₂ := by rw [h]
  cases q₁ <;> cases q₂
  · rfl
  · exact False.elim (Bool.false_ne_true (hnil.mpr rfl))
  · exact False.elim (Bool.false_ne_true (hnil.mp rfl))
  · rfl

private theorem bloatedParityDFA_accepts_eq : bloatedParityDFA.accepts = parityDFA.accepts := by
  have hstep : ∀ (q : Fin 6) (w : List Bool),
      (bloatedParityDFA.evalFrom q w ∈ bloatedParityDFA.accept) ↔
        (parityDFA.evalFrom (decide (q.val % 2 = 1)) w ∈ parityDFA.accept) := by
    intro q w
    induction w generalizing q with
    | nil =>
      simp only [DFA.evalFrom_nil, bloatedParityDFA, parityDFA, Set.mem_ofPred_eq,
        decide_eq_true_eq]
    | cons b ws ih =>
      have h1 : decide ((bloatedParityDFA.step q b).val % 2 = 1) =
          parityDFA.step (decide (q.val % 2 = 1)) b := by
        fin_cases q <;> cases b <;> rfl
      rw [DFA.evalFrom_cons, DFA.evalFrom_cons, ← h1]
      exact ih (bloatedParityDFA.step q b)
  ext w
  exact hstep 0 w

example :
    bloatedParityDFA.minimize.accepts = parityDFA.accepts ∧
    (∃! _e : DFA.Iso bloatedParityDFA.minimize parityDFA, True) ∧
    (∃! _e : DFA.Iso bloatedParityDFA.minimize parityDFA.accepts.toDFA, True) ∧
    Fintype.card Bool ≤ Fintype.card (Fin 6) ∧
    (∃! e : bloatedParityDFA.minimize.TransMonoid ≃* parityDFA.TransMonoid,
      ∀ w : List Bool, e (bloatedParityDFA.minimize.wordToTrans w) = parityDFA.wordToTrans w) := by
  have hAcc : bloatedParityDFA.minimize.accepts = parityDFA.accepts :=
    bloatedParityDFA.accepts_minimize.trans bloatedParityDFA_accepts_eq
  have hMinR := bloatedParityDFA.isReachable_minimize
  have hMinRed := bloatedParityDFA.isReduced_minimize
  have hIso := DFA.existsUnique_iso_of_accepts_eq bloatedParityDFA.minimize parityDFA
    hMinR hMinRed parityDFA_reachable parityDFA_reduced hAcc
  have hToDFA := DFA.existsUnique_iso_toDFA hMinR hMinRed hAcc
  have hMinBound := DFA.card_le_of_isReachable_isReduced parityDFA bloatedParityDFA
    parityDFA_reachable parityDFA_reduced bloatedParityDFA_accepts_eq.symm
  have hMon := DFA.existsUnique_transMonoid_mulEquiv bloatedParityDFA.minimize parityDFA
    hMinR hMinRed parityDFA_reachable parityDFA_reduced hAcc
  exact ⟨hAcc, hIso, hToDFA, hMinBound, hMon⟩

/-- Exercises `DFA.Iso.{refl, symm, trans, map_evalFrom, accepts_eq}` and complement `↔`. -/
example :
    parityDFAᶜ.IsReachable ∧ parityDFAᶜ.IsReduced ∧
    [true, true] ∈ parityDFAᶜ.accepts ∧
    [true, true, true] ∈ (parityDFA.inter containsAADFA).accepts ∧
    [true, true] ∉ (parityDFA.inter containsAADFA).accepts ∧
    [true] ∈ (parityDFA.union containsAADFA).accepts ∧
    (DFA.Iso.refl parityDFA).trans (DFA.Iso.refl parityDFA).symm = DFA.Iso.refl parityDFA := by
  have hR : parityDFAᶜ.IsReachable := (DFA.isReachable_compl_iff parityDFA).mpr parityDFA_reachable
  have hRed : parityDFAᶜ.IsReduced := (DFA.isReduced_compl_iff parityDFA).mpr parityDFA_reduced
  have hRefl : (DFA.Iso.refl parityDFA).trans (DFA.Iso.refl parityDFA).symm =
      DFA.Iso.refl parityDFA := by
    ext q
    rfl
  refine ⟨hR, hRed, ?_, ?_, ?_, ?_, hRefl⟩
  · change parityDFA.eval [true, true] ∉ parityDFA.accept; decide
  · rw [DFA.accepts_inter]
    exact ⟨by change parityDFA.eval [true, true, true] ∈ parityDFA.accept; decide,
      by change containsAADFA.eval [true, true, true] ∈ containsAADFA.accept; decide⟩
  · rw [DFA.accepts_inter]
    intro h
    exact (by decide : parityDFA.eval [true, true] ∉ parityDFA.accept) h.left
  · rw [DFA.accepts_union]
    exact Or.inl (by change parityDFA.eval [true] ∈ parityDFA.accept; decide)

/-- Exercises `Language.isRegular_iff_exists_fin_rightCongruence` on an infinite alphabet `ℕ`
(confirming no `[Fintype α]` hypothesis is required). -/
example :
    let hasZero : Language ℕ := {w | 0 ∈ w}
    hasZero.IsRegular ∧
      ∃ (n : ℕ) (cls : List ℕ → Fin n),
        ∀ u v : List ℕ, cls u = cls v ↔ ∀ w : List ℕ, u ++ w ∈ hasZero ↔ v ++ w ∈ hasZero := by
  let hasZero : Language ℕ := {w | 0 ∈ w}
  have hReg : hasZero.IsRegular := by
    let D : DFA ℕ Bool := ⟨fun q a => q || decide (a = 0), false, {q | q = true}⟩
    refine ⟨Bool, inferInstance, D, ?_⟩
    have heval : ∀ (q : Bool) (w : List ℕ), D.evalFrom q w = (q || decide (0 ∈ w)) := by
      intro q w
      induction w generalizing q with
      | nil => simp only [DFA.evalFrom_nil, List.not_mem_nil, decide_false, Bool.or_false]
      | cons a ws ih =>
        rw [DFA.evalFrom_cons, ih]
        change ((q || decide (a = 0)) || decide (0 ∈ ws)) = (q || decide (0 ∈ a :: ws))
        by_cases ha : a = 0
        · subst ha
          simp only [decide_true, Bool.or_true, Bool.true_or, List.mem_cons, true_or]
        · have hne : (0 : ℕ) ≠ a := fun h => ha h.symm
          simp only [ha, decide_false, Bool.or_false, List.mem_cons, hne, false_or]
    ext w
    simp only [DFA.mem_accepts, DFA.eval, heval, Bool.false_or, D, Set.mem_ofPred_eq,
      decide_eq_true_eq, hasZero]
    rfl
  exact ⟨hReg, (Language.isRegular_iff_exists_fin_rightCongruence hasZero).mp hReg⟩

/-! ### 3. Action/recognition API and `parityDFA` vs. `containsAADFA` syntactic separation -/

example (w : List Bool) :
    (parityDFA.wordToTrans w).val parityDFA.start = parityDFA.eval w ∧
    (w ∈ parityDFA.accepts ↔ (parityDFA.wordToTrans w).val parityDFA.start ∈ parityDFA.accept) ∧
    (1 : parityDFA.TransMonoid).val = id ∧
    (parityDFA.wordToTrans [true] * parityDFA.wordToTrans w).val false =
      (parityDFA.wordToTrans w).val true := by
  refine ⟨(parityDFA.evalFrom_start_eq_wordToTrans w).symm,
    parityDFA.mem_accepts_iff_wordToTrans w, parityDFA.transMonoid_one_val, ?_⟩
  rw [DFA.transMonoid_mul_val, DFA.wordToTrans_val]
  rfl

private theorem parityDFA_evalFrom_eq_bne (q : Bool) (w : List Bool) :
    parityDFA.evalFrom q w = bne q (parityDFA.evalFrom false w) := by
  induction w generalizing q with
  | nil => cases q <;> rfl
  | cons b ws ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    change parityDFA.evalFrom (bne q b) ws = bne q (parityDFA.evalFrom (bne false b) ws)
    rw [ih (bne q b), ih (bne false b)]
    cases q <;> cases b <;> cases parityDFA.evalFrom false ws <;> rfl

private theorem parityDFA_trans_val (f : parityDFA.TransMonoid) (q : Bool) :
    f.val q = bne q (f.val false) := by
  obtain ⟨w, hw⟩ := parityDFA.wordToTrans_surjective f
  rw [← hw, DFA.wordToTrans_val, DFA.wordToTrans_val]
  exact parityDFA_evalFrom_eq_bne q w

/-- Group-versus-aperiodic syntactic separation moved to tests: `parityDFA` has syntactic monoid
isomorphic to `Multiplicative (ZMod 2)` (not aperiodic: `¬ ∀ x, ∃ t, x ^ (t + 1) = x ^ t`),
whereas `containsAADFA` has an order-6 noncommutative strictly aperiodic syntactic monoid
(`∀ x, x ^ 3 = x ^ 2`). -/
private theorem parityDFA_vs_containsAADFA_syntactic_separation :
    parityDFA.IsReachable ∧ parityDFA.IsReduced ∧
    Fintype.card parityDFA.MinState = 2 ∧
    Nonempty (parityDFA.TransMonoid ≃* Multiplicative (ZMod 2)) ∧
    (¬ ∀ x : parityDFA.TransMonoid, ∃ t : ℕ, x ^ (t + 1) = x ^ t) ∧
    containsAADFA.IsReachable ∧ containsAADFA.IsReduced ∧
    Fintype.card containsAADFA.MinState = 3 ∧
    Fintype.card containsAADFA.TransMonoid = 6 ∧
    (∃ x y : containsAADFA.TransMonoid, x * y ≠ y * x) ∧
    (∀ x : containsAADFA.TransMonoid, x ^ 3 = x ^ 2) := by
  let ePar : parityDFA.TransMonoid ≃* Multiplicative (ZMod 2) :=
    { toFun := fun f => Multiplicative.ofAdd (if f.val false then (1 : ZMod 2) else 0)
      invFun := fun z =>
        if Multiplicative.toAdd z = 0 then parityDFA.wordToTrans []
        else parityDFA.wordToTrans [true]
      left_inv := fun f => by
        cases hf : f.val false with
        | false =>
          have heq : (if Multiplicative.toAdd
              (Multiplicative.ofAdd (if f.val false then (1 : ZMod 2) else 0)) = 0
              then parityDFA.wordToTrans [] else parityDFA.wordToTrans [true]) =
              parityDFA.wordToTrans [] := by
            simp only [hf, Bool.false_eq_true, ↓reduceIte, toAdd_ofAdd]
          change (if Multiplicative.toAdd
              (Multiplicative.ofAdd (if f.val false then (1 : ZMod 2) else 0)) = 0
              then parityDFA.wordToTrans [] else parityDFA.wordToTrans [true]) = f
          rw [heq]
          apply Subtype.ext
          funext q
          rw [parityDFA_trans_val f q, hf]
          cases q <;> rfl
        | true =>
          have hne : (1 : ZMod 2) ≠ 0 := by decide
          have heq : (if Multiplicative.toAdd
              (Multiplicative.ofAdd (if f.val false then (1 : ZMod 2) else 0)) = 0
              then parityDFA.wordToTrans [] else parityDFA.wordToTrans [true]) =
              parityDFA.wordToTrans [true] := by
            simp only [hf, ↓reduceIte, toAdd_ofAdd, hne]
          change (if Multiplicative.toAdd
              (Multiplicative.ofAdd (if f.val false then (1 : ZMod 2) else 0)) = 0
              then parityDFA.wordToTrans [] else parityDFA.wordToTrans [true]) = f
          rw [heq]
          apply Subtype.ext
          funext q
          rw [parityDFA_trans_val f q, hf]
          rfl
      right_inv := fun z => by
        have h : ∀ a : ZMod 2,
            Multiplicative.ofAdd
              (if (if a = 0 then parityDFA.wordToTrans []
                else parityDFA.wordToTrans [true]).val false
              then (1 : ZMod 2) else 0) = Multiplicative.ofAdd a := by
          intro a
          fin_cases a <;> rfl
        exact h (Multiplicative.toAdd z)
      map_mul' := fun f g => by
        have hfg : (f * g).val false = bne (f.val false) (g.val false) := by
          rw [DFA.transMonoid_mul_val]
          exact parityDFA_trans_val g (f.val false)
        change Multiplicative.ofAdd (if (f * g).val false then (1 : ZMod 2) else 0) =
          Multiplicative.ofAdd (if f.val false then (1 : ZMod 2) else 0) *
          Multiplicative.ofAdd (if g.val false then (1 : ZMod 2) else 0)
        rw [hfg, ← ofAdd_add]
        cases f.val false <;> cases g.val false <;> rfl }
  have hParNotAper : ¬ ∀ x : parityDFA.TransMonoid, ∃ t : ℕ, x ^ (t + 1) = x ^ t := by
    intro h
    obtain ⟨t, ht⟩ := h (parityDFA.wordToTrans [true])
    have hx := congrArg ePar ht
    rw [map_pow, map_pow] at hx
    have hmul : ePar (parityDFA.wordToTrans [true]) ^ t * ePar (parityDFA.wordToTrans [true]) =
        ePar (parityDFA.wordToTrans [true]) ^ t * 1 := by
      rw [← pow_succ, mul_one]
      exact hx
    have h1 : ePar (parityDFA.wordToTrans [true]) = 1 := mul_left_cancel hmul
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h1
  have hAAR : containsAADFA.IsReachable := by
    intro q
    fin_cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[true], rfl⟩
    · exact ⟨[true, true], rfl⟩
  have hAARed : containsAADFA.IsReduced := by
    intro q₁ q₂ h
    have hAcc : ∀ w : List Bool, containsAADFA.evalFrom q₁ w ∈ containsAADFA.accept ↔
        containsAADFA.evalFrom q₂ w ∈ containsAADFA.accept := fun w => by
      have hw : w ∈ containsAADFA.acceptsFrom q₁ ↔ w ∈ containsAADFA.acceptsFrom q₂ := by rw [h]
      exact hw
    fin_cases q₁ <;> fin_cases q₂
    · rfl
    · exact False.elim ((by decide : ¬ (containsAADFA.evalFrom 0 [true] ∈ containsAADFA.accept ↔
        containsAADFA.evalFrom 1 [true] ∈ containsAADFA.accept)) (hAcc [true]))
    · exact False.elim ((by decide : ¬ (containsAADFA.evalFrom 0 [] ∈ containsAADFA.accept ↔
        containsAADFA.evalFrom 2 [] ∈ containsAADFA.accept)) (hAcc []))
    · exact False.elim ((by decide : ¬ (containsAADFA.evalFrom 1 [true] ∈ containsAADFA.accept ↔
        containsAADFA.evalFrom 0 [true] ∈ containsAADFA.accept)) (hAcc [true]))
    · rfl
    · exact False.elim ((by decide : ¬ (containsAADFA.evalFrom 1 [] ∈ containsAADFA.accept ↔
        containsAADFA.evalFrom 2 [] ∈ containsAADFA.accept)) (hAcc []))
    · exact False.elim ((by decide : ¬ (containsAADFA.evalFrom 2 [] ∈ containsAADFA.accept ↔
        containsAADFA.evalFrom 0 [] ∈ containsAADFA.accept)) (hAcc []))
    · exact False.elim ((by decide : ¬ (containsAADFA.evalFrom 2 [] ∈ containsAADFA.accept ↔
        containsAADFA.evalFrom 1 [] ∈ containsAADFA.accept)) (hAcc []))
    · rfl
  exact ⟨parityDFA_reachable, parityDFA_reduced, by decide, ⟨ePar⟩, hParNotAper,
    hAAR, hAARed, by decide, by decide,
    ⟨containsAADFA.wordToTrans [false], containsAADFA.wordToTrans [true], by decide⟩, by decide⟩

example : Fintype.card parityDFA.TransMonoid ≤ 4 :=
  parityDFA.card_transMonoid_le

/-- Exercises `DFA.Iso.{map_evalFrom, accepts_eq}`, `DFA.wordToTrans_eq_iff_syntactic`, and
minimization cardinality bounds. -/
example (w : List Bool) :
    (DFA.Iso.refl parityDFA).toEquiv (parityDFA.evalFrom false w) = parityDFA.evalFrom false w ∧
    (DFA.Iso.refl parityDFA).accepts_eq = rfl ∧
    1 ≤ Fintype.card bloatedParityDFA.MinState ∧
    Fintype.card bloatedParityDFA.MinState ≤ Fintype.card (Fin 6) ∧
    (∀ x y : List Bool,
      x ++ [true, true] ++ y ∈ parityDFA.accepts ↔ x ++ [] ++ y ∈ parityDFA.accepts) := by
  refine ⟨(DFA.Iso.refl parityDFA).map_evalFrom false w, rfl,
    bloatedParityDFA.one_le_card_minState, bloatedParityDFA.card_minState_le, ?_⟩
  exact (parityDFA.wordToTrans_eq_iff_syntactic parityDFA_reachable parityDFA_reduced
    [true, true] []).mp (by decide)

/-! ### 4. Axiom guards on public definitions and theorems -/

/--
info: 'DFA.Iso.accepts_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DFA.Iso.accepts_eq

/--
info: 'DFA.minimize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DFA.minimize

/--
info: 'DFA.wordToTrans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DFA.wordToTrans

/--
info: 'DFA.accepts_minimize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DFA.accepts_minimize

/--
info: 'DFA.existsUnique_iso_of_accepts_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DFA.existsUnique_iso_of_accepts_eq

/--
info: 'DFA.existsUnique_iso_toDFA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DFA.existsUnique_iso_toDFA

/--
info: 'Language.isRegular_iff_exists_fin_rightCongruence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Language.isRegular_iff_exists_fin_rightCongruence

/--
info: 'DFA.wordToTrans_eq_iff_syntactic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DFA.wordToTrans_eq_iff_syntactic

/--
info: 'DFA.existsUnique_transMonoid_mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DFA.existsUnique_transMonoid_mulEquiv

end CslibFrontierTests.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
