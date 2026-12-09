/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.GuruswamiSudanHasseJet
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Non-Vacuity Witnesses and Axiom Guards for `GuruswamiSudanHasseJet`

AI-agent assisted formalization; NOT human peer review.

Strict `module` client checks (ordinary `import`, zero `BPP/` dependencies, zero `native_decide`):
1. Characteristic-`2` finite witness over `BinaryField 5` (`GF(32)`) showing `(X + 1) ^ 4` has zero
   formal derivative yet order-`5` Hasse jet disambiguating it everywhere.
2. High-rate (`d / q > 1 / 2`) & beyond-unique-decoding witness in characteristic `2`
   (`BinaryField 16`, `q = 65536`, `d = 33600`, `mult = 28`, `D = 1337712`, nontrivial jet order
   `u = 100 ≤ d`) on a **genuinely corrupted** oracle `g ≠ p` (`48825 / 65536 ≈ 0.74501` agreement,
   25.5% corrupted, strictly below Berlekamp–Welch `(1 + d / q) / 2 ≈ 0.7563`), giving error
   strictly `< q ^ 2 / 4`.
3. Below-Sudan Johnson-radius + low-rate (`d / q < 1 / 3`) Lipton witness in characteristic `2`
   (`BinaryField 15`, `q = 32768`, `d = 2`, `mult = 6`, `D = 1680`, `u = 2 ≤ d`,
   `α = 344 / 32768 < √(2 * d / q)`) on a **genuinely corrupted** oracle `g ≠ p` agreeing with `p`
   on **exactly** `344 * 32768` of `32768 ^ 2` points (98.95% corrupted), recovering `p x` via
   `lagrangeDecode` with probability `≥ 2 / 3` at every `x`.
4. Nonzero Lipton node boundary witness over `ZMod 2` (`|(ZMod 2) \ {0}| = 1 < 2`).
5. Standard-axiom `#print axioms` guards on all 3 public theorems.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Data.Code.GuruswamiSudanHasseJet

open Cslib Cslib.Code Finset Polynomial

/-- Helper building a genuinely corrupted oracle `g` on `Fin 2 → F` agreeing with `p` precisely
on the stripe `{y | y 0 ∈ S}` (so `#{y | g y = p y} = S.card * |F|`). -/
private theorem card_filter_stripeCorrupt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : (Fin 2 → F) → F) (S : Finset F) :
    let g : (Fin 2 → F) → F := fun y => if y 0 ∈ S then p y else p y + 1
    #{y : Fin 2 → F | g y = p y} = S.card * Fintype.card F := by
  intro g
  have hfilt : (univ.filter fun y : Fin 2 → F => g y = p y) =
      univ.filter (fun y : Fin 2 → F => y 0 ∈ S) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, g]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · refine ⟨fun heq => ?_, fun h' => absurd h' h⟩
      have := congrArg (· - p y) heq
      simp [add_sub_cancel_left] at this
  change #(univ.filter fun y : Fin 2 → F => g y = p y) = _
  rw [hfilt]
  refine (Finset.card_bij (t := S ×ˢ (univ : Finset F)) (fun (y : Fin 2 → F) _ => (y 0, y 1))
    (fun y hy => mem_product.2 ⟨(mem_filter.1 hy).2, mem_univ _⟩)
    (fun y₁ _ y₂ _ h => _root_.funext fun i => by
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h)
    (fun ab hab => ⟨![ab.1, ab.2], mem_filter.2 ⟨mem_univ _, (mem_product.1 hab).1⟩,
      Prod.ext rfl rfl⟩)).trans ?_
  rw [card_product, card_univ]

/-! ### 1. Characteristic-2 Pure 4th-Power Hasse-Jet Witness (`GF(32)`) -/

example :
    let F := BinaryField 5
    let P : Polynomial F := (X + 1) ^ 4
    P.derivative = 0 ∧
      #{c : F | hasseJet 5 c P = hasseJet 5 c 0} = 0 := by
  let P : Polynomial (BinaryField 5) := (X + 1) ^ 4
  refine ⟨?_, ?_⟩
  · have h4 : ((4 : ℕ) : BinaryField 5) = 0 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, Nat.cast_add, Nat.cast_two, CharTwo.two_eq_zero, add_zero]
    rw [derivative_pow, h4, map_zero, zero_mul, zero_mul]
  · have hP_deg : P.natDegree ≤ 4 := by
      dsimp only [P]
      refine natDegree_pow_le.trans ?_
      have h1 : (X + 1 : Polynomial (BinaryField 5)).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (by simp)
      omega
    have hne : P ≠ 0 := pow_ne_zero 4 (X_add_C_ne_zero 1)
    have hle := card_filter_hasseJet_eq_le_div (F := BinaryField 5) (d := 4) (u := 5)
      (by decide) hP_deg (by simp) hne
    dsimp only [P] at hle
    omega

/-! ### 2. High-Rate (`d / q > 1 / 2`) Corrupted-Oracle Witness with `u = 100 ≤ d` (`GF(65536)`) -/

example (M : MvPolynomial (Fin 2) (BinaryField 16)) (hM : M.totalDegree ≤ 33600) :
    let F := BinaryField 16
    let p : (Fin 2 → F) → F := fun x => MvPolynomial.eval x M
    2 * 33600 > Fintype.card F ∧
    100 ≤ 33600 ∧
    (48825 : ℝ) / Fintype.card F < (1 + (33600 : ℝ) / Fintype.card F) / 2 ∧
    ∃ (g : (Fin 2 → F) → F) (z : Fin 2 → F),
      g ≠ p ∧
      #{y : Fin 2 → F | g y = p y} = 48825 * Fintype.card F ∧
      let g' := gsHasseJetLineDecode g 33600 28 1337712 100 z
        (fun v r => ((MvPolynomial.aeval
          (fun i => Polynomial.C (z i) + Polynomial.C (v i) * Polynomial.X)
          M).hasseDeriv r.val).eval 0)
      (#{x | g' x ≠ p x} : ℝ) < (Fintype.card F : ℝ) ^ 2 / 4 := by
  have hcard : Fintype.card (BinaryField 16) = 65536 := BinaryField.card (by decide)
  let p : (Fin 2 → BinaryField 16) → BinaryField 16 := fun x => MvPolynomial.eval x M
  refine ⟨by omega, by decide, by rw [hcard]; norm_num, ?_⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (BinaryField 16)))
    (by rw [card_univ, hcard]; decide : 48825 ≤ #(univ : Finset (BinaryField 16)))
  let g : (Fin 2 → BinaryField 16) → BinaryField 16 :=
    fun y => if y 0 ∈ S then p y else p y + 1
  have hagree : #{y : Fin 2 → BinaryField 16 | g y = p y} =
      48825 * Fintype.card (BinaryField 16) := by
    simpa only [hS] using card_filter_stripeCorrupt p S
  have hgne : g ≠ p := by
    intro heq
    have hall : #{y : Fin 2 → BinaryField 16 | g y = p y} = 65536 ^ 2 := by
      rw [heq, filter_true_of_mem fun _ _ => rfl, card_univ, Fintype.card_fun, Fintype.card_fin,
        hcard]
    rw [hcard] at hagree
    omega
  obtain ⟨z, hz⟩ := exists_advice_card_gsHasseJetLineDecode_ne_le (d := 33600) (mult := 28)
    (D := 1337712) (u := 100) (by decide) (by decide) (by decide) (by rw [hcard]; norm_num)
    M hM (fun _ => rfl) g (by rw [hagree, hcard]; norm_num)
  refine ⟨g, z, hgne, hagree, hz.trans_lt ?_⟩
  rw [hagree, hcard]
  norm_num

/-! ### 3. Below-Sudan Johnson-Radius + Lipton Corrupted-Oracle Witness (`GF(32768)`) -/

example :
    let F := BinaryField 15
    let M : MvPolynomial (Fin 2) F := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
    let p : (Fin 2 → F) → F := fun x => x 0 ^ 2 + x 1
    (344 + 1) * (344 + 2) < 2 * 2 * Fintype.card F ∧
    3 * (2 + 1) ≤ Fintype.card F ∧
    ∃ (g : (Fin 2 → F) → F) (z : Fin 2 → F) (ν : Fin 3 ↪ F),
      g ≠ p ∧
      #{y : Fin 2 → F | g y = p y} = 344 * Fintype.card F ∧
      (∀ i, ν i ≠ 0) ∧
      ∀ x : Fin 2 → F,
        2 * (Fintype.card F : ℝ) ^ 2 ≤
          3 * (#{v : Fin 2 → F |
            lagrangeDecode ν (gsHasseJetLineDecode g 2 6 1680 2 z
              (fun w r => ((MvPolynomial.aeval
                (fun i => Polynomial.C (z i) + Polynomial.C (w i) * Polynomial.X)
                M).hasseDeriv r.val).eval 0)) x v = p x} : ℝ) := by
  have hcard : Fintype.card (BinaryField 15) = 32768 := BinaryField.card (by decide)
  let M : MvPolynomial (Fin 2) (BinaryField 15) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1
  let p : (Fin 2 → BinaryField 15) → BinaryField 15 := fun x => x 0 ^ 2 + x 1
  have hM_deg : M.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    · simp
  have hM_eval : ∀ x : Fin 2 → BinaryField 15, MvPolynomial.eval x M = p x := fun x => by
    simp [M, p]
  refine ⟨by rw [hcard]; norm_num, by omega, ?_⟩
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (BinaryField 15)))
    (by rw [card_univ, hcard]; decide : 344 ≤ #(univ : Finset (BinaryField 15)))
  let g : (Fin 2 → BinaryField 15) → BinaryField 15 :=
    fun y => if y 0 ∈ S then p y else p y + 1
  have hagree : #{y : Fin 2 → BinaryField 15 | g y = p y} =
      344 * Fintype.card (BinaryField 15) := by
    simpa only [hS] using card_filter_stripeCorrupt p S
  have hgne : g ≠ p := by
    intro heq
    have hall : #{y : Fin 2 → BinaryField 15 | g y = p y} = 32768 ^ 2 := by
      rw [heq, filter_true_of_mem fun _ _ => rfl, card_univ, Fintype.card_fun, Fintype.card_fin,
        hcard]
    rw [hcard] at hagree
    omega
  obtain ⟨z, -, hlip⟩ := exists_advice_gsHasseJetBoost_to_lipton (N := 2) (d := 2) (mult := 6)
    (D := 1680) (u := 2) (by decide) (by decide) (by decide) M hM_deg hM_eval g
    (α := 344 / 32768) (by rw [hagree, hcard]; norm_num) (by rw [hcard]; norm_num)
    (by rw [hcard]; norm_num) (by rw [hcard]; norm_num)
  have hdq : 2 + 2 ≤ Fintype.card (BinaryField 15) := by omega
  exact ⟨g, z, nonzeroNodes hdq, hgne, hagree, nonzeroNodes_ne_zero hdq,
    hlip (nonzeroNodes hdq) (nonzeroNodes_ne_zero hdq)⟩

/-! ### 4. Boundary Witness: No `2` Nonzero Lipton Nodes Over `ZMod 2` -/

example : ¬ ∃ ν : Fin 2 ↪ ZMod 2, ∀ i, ν i ≠ 0 := by
  rintro ⟨ν, hν⟩
  have hle : Fintype.card (Fin 2) ≤ Fintype.card {x : ZMod 2 // x ≠ 0} :=
    Fintype.card_le_of_injective (fun i => ⟨ν i, hν i⟩) fun i j hij =>
      ν.injective (Subtype.ext_iff.1 hij)
  have hc1 : Fintype.card (Fin 2) = 2 := by decide
  have hc2 : Fintype.card {x : ZMod 2 // x ≠ 0} = 1 := by decide
  omega

/-! ### 5. Standard-Axiom Guards -/

/--
info: 'Cslib.Code.card_filter_hasseJet_eq_le_div' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.card_filter_hasseJet_eq_le_div

/--
info: 'Cslib.Code.exists_advice_card_gsHasseJetLineDecode_ne_le' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.exists_advice_card_gsHasseJetLineDecode_ne_le

/--
info: 'Cslib.Code.exists_advice_gsHasseJetBoost_to_lipton' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Code.exists_advice_gsHasseJetBoost_to_lipton

end CslibFrontierTests.Foundations.Data.Code.GuruswamiSudanHasseJet
