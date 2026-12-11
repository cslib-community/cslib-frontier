/-
Copyright (c) 2026 Samuel Schlesinger, Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.TopDown.Correlation
import CslibFrontier.Computability.Communication.TopDown.RoundEquiv
import CslibFrontier.Computability.Communication.TopDown.RoundHierarchy
import Mathlib.Tactic.NormNum

/-!
# Top-Down Communication Protocol Tests

Consolidated concrete tests for round-protocol correlation, equivalence, and hierarchy.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Communication.TopDown.Correlation

open Cslib Cslib.BitString Cslib.Circuits.Frontier Cslib.Communication

/-- `mapOutput` and `embedAlphabet` preserve protocol semantics on concrete 0-round protocols. -/
example (x y : BitString 4) :
    ((RoundProtocol.output (⟨2, by decide⟩ : Fin 4) : KWRoundProtocol (Fin 4) Unit 0).mapOutput
      (fun i : Fin 4 => (i.val : ℕ))).run x y = 2 := by
  simp

example (x y : BitString 4) :
    ((RoundProtocol.output (⟨1, by decide⟩ : Fin 4) : KWRoundProtocol (Fin 4) Unit 0).embedAlphabet
      (fun _ : Unit => (0 : Fin 2)) (fun _ => ())).run x y = ⟨1, by decide⟩ := by
  rw [RoundProtocol.run_embedAlphabet _ _ (fun _ => rfl)]
  rfl

/-- `restrictBlock` and `restrictSuffix` preserve `SolvesKW` on concrete dictator protocols. -/
example :
    ((RoundProtocol.output (1 : Fin (2 * 3)) :
        KWRoundProtocol (Fin (2 * 3)) Unit 0).restrictBlock
      (0 : Fin 2) (fun _ _ => false) false).SolvesKW
      (fun y => BitString.blocksEquiv.symm
        (Function.update (fun (_ : Fin 2) (_ : Fin 3) => false) 0 y) 1 ^^ false) := by
  have hP : (RoundProtocol.output (1 : Fin (2 * 3)) :
      KWRoundProtocol (Fin (2 * 3)) Unit 0).SolvesKW (fun x => x 1) :=
    fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact RoundProtocol.restrictBlock_solvesKW hP _ _ _

example :
    ((RoundProtocol.output (0 : Fin (3 + 2)) :
        KWRoundProtocol (Fin (3 + 2)) Unit 0).restrictSuffix (by decide)
      (fun _ => false) false).SolvesKW
      (fun y => Fin.append y (fun _ : Fin 2 => false) 0 ^^ false) := by
  have hP : (RoundProtocol.output (0 : Fin (3 + 2)) :
      KWRoundProtocol (Fin (3 + 2)) Unit 0).SolvesKW (fun x => x 0) :=
    fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact RoundProtocol.restrictSuffix_solvesKW (by decide) hP _ _

/-- `strictMajorityProtocol` solves the KW game of the 3-bit majority of dictator protocols. -/
example :
    (RoundProtocol.strictMajorityProtocol (m := 3) (T := 3) (d := 0) (M := Unit) (by decide)
      (fun l x => x l) (fun l => .output l)).SolvesKW
      (fun x => strictMajority 3 fun l => x l) :=
  RoundProtocol.strictMajorityProtocol_solvesKW (by decide) fun l x y hx hy => by
    simp [DiffersAt, hx, hy]

/-- Concrete 1-round (`d = 0`) instantiation of `agreement_parity_lt_of_triangular` and
`abs_agreement_parity_sub_half_lt_of_triangular` at `n = 128`. -/
example :
    agreement {x | parity 128 x = true} {x | x 0 = true} < 127 / 128 ∧
    |agreement {x | parity 128 x = true} {x | x 0 = true} - 1 / 2| < 63 / 128 := by
  have hP : (RoundProtocol.output (0 : Fin 128) : KWRoundProtocol (Fin 128) Unit 1).SolvesKW
      (fun x => x 0) := fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact ⟨RoundProtocol.agreement_parity_lt_of_triangular
      (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num),
    RoundProtocol.abs_agreement_parity_sub_half_lt_of_triangular
      (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete 1-round (`d = 0`) instantiations of strict-majority and majority agreement bounds. -/
example :
    agreement {x | strictMajority 72 x = true} {x | x 0 = true} <
      1 - 1 / (80 * ((72 : ℝ) + 1)) ∧
    agreement {x | majority 72 x = true} {x | x 0 = true} <
      1 - 1 / (80 * ((72 : ℝ) + 1)) := by
  have hP : (RoundProtocol.output (0 : Fin 72) : KWRoundProtocol (Fin 72) Unit 1).SolvesKW
      (fun x => x 0) := fun x y hx hy => by simp [DiffersAt, hx, hy]
  exact ⟨RoundProtocol.agreement_strictMajority_lt_of_triangular
      (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num),
    RoundProtocol.agreement_majority_lt_of_triangular
      (d := 0) (m := 0) (.output 0) hP (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete non-vacuous instantiation of `abs_agreement_parity_sub_half_le` at `d = 0, r = 2`,
where `ε₀ = 1/4, T = 87382` satisfies `1 ≤ 3 * (1/4)^2 * (1/128)^2 * T` and the boosted alphabet
fits in `mBits = T + 1` bits on `n = 2 * (128 * 32768 * (T + 4))`. -/
example :
    let T : ℕ := 87382
    let n : ℕ := 2 * (128 * 32768 * (T + 4))
    |agreement {x | parity n x = true} {x | x ⟨0, by decide⟩ = true} - 1 / 2| ≤
      (1 / 4 : ℝ) + (1 / 2 - 1 / 4) * (127 / 128 : ℝ) ^ 2 := by
  intro T n
  have hP : (RoundProtocol.output (⟨0, by decide⟩ : Fin n) :
      KWRoundProtocol (Fin n) Unit 0).SolvesKW (fun x => x ⟨0, by decide⟩) := fun x y hx hy => by
    intro h
    exact Bool.noConfusion (hx.symm.trans (h.trans hy))
  have hM_gen : ∀ t : ℕ, ((2 : ℝ) ^ t + t + 1) ≤ (2 : ℝ) ^ ((t + 1 : ℕ) : ℝ) := fun t => by
    rw [Real.rpow_natCast, pow_succ]
    have htle : (t : ℝ) + 1 ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
    linarith
  have hM : ((2 : ℝ) ^ T + T + Fintype.card Unit) ≤ (2 : ℝ) ^ ((T + 1 : ℕ) : ℝ) := by
    simpa only [Fintype.card_unit, Nat.cast_one] using hM_gen T
  exact RoundProtocol.abs_agreement_parity_sub_half_le (n := n) (d := 0) (r := 2) (T := T)
    (by decide) (RoundProtocol.output ⟨0, by decide⟩) hP (mBits := ((T + 1 : ℕ) : ℝ))
    (ε₀ := 1 / 4) (by norm_num) (by norm_num [T]) hM (by norm_num [n, T])

end CslibFrontierTests.Computability.Communication.TopDown.Correlation

namespace CslibFrontierTests.Computability.Communication.TopDown.RoundEquiv

open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.AltFormula Cslib.Communication

/-- A negated literal is not monotone, while the depth-1 positive conjunction for 2-bit AND is
monotone and yields a monotone KW round protocol. -/
example :
    ¬ AltFormula.IsMonotone (n := 1) (d := 0) (0, false) ∧
    let F : AltFormula 2 1 := [(0, true), (1, true)]
    F.IsMonotone ∧
    (AltFormula.kwProtocol (AltFormula.size F) 0 .and F false).SolvesMonotoneKW
      (fun x => x 0 && x 1) := by
  refine ⟨by simp, ?_⟩
  intro F
  have hmon : F.IsMonotone := by
    intro g hg
    simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> rfl
  have hev : ∀ x : BitString 2, AltFormula.eval .and F x = (x 0 && x 1) := fun x => by
    simp [F, AltFormula.eval, Cslib.Logic.PL.Literal.eval]
  exact ⟨hmon, AltFormula.kwProtocol_solvesMonotone hmon hev 0⟩

/-- A 2-round protocol with consecutive Alice rounds solving monotone KW for 2-bit AND exercises
`embedAlphabet`, `toAltFormula`, `eval_toAltFormula_eq`, `size_toAltFormula_le`,
`isMonotone_toAltFormula`, `monotone_of_solvesMonotoneKW`, and the two-way monotone theorems. -/
example :
    let P : KWRoundProtocol (Fin 2) Bool 2 :=
      .alice (fun x => x 0) fun b0 =>
        .alice (fun x => x 1) fun _ => if b0 then .output 1 else .output 0
    let f : BitString 2 → Bool := fun x => x 0 && x 1
    (P.embedAlphabet not not).run (fun _ => false) (fun _ => true) = 0 ∧
    (P.embedAlphabet not not).SolvesMonotoneKW f ∧
    Monotone f ∧
    (P.toAltFormula f).IsMonotone ∧
    (∀ x, AltFormula.eval (P.toAltOp f) (P.toAltFormula f) x = f x) ∧
    AltFormula.size (P.toAltFormula f) ≤ 18 := by
  intro P f
  have hP : P.SolvesMonotoneKW f := by
    intro x y hx hy
    simp only [f, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
    simp only [P, RoundProtocol.run_alice, ExceedsAt]
    cases hx0 : x 0 with
    | false => exact ⟨hy.1, hx0⟩
    | true =>
      have hx1 : x 1 = false := by
        rcases hx with h | h
        · exact absurd h (by rw [hx0]; decide)
        · exact h
      exact ⟨hy.2, hx1⟩
  refine ⟨by rw [RoundProtocol.run_embedAlphabet _ _ Bool.not_not]; rfl,
    hP.embedAlphabet not not Bool.not_not,
    RoundProtocol.monotone_of_solvesMonotoneKW hP, P.isMonotone_toAltFormula hP,
    P.eval_toAltFormula_eq hP.solvesKW, ?_⟩
  simpa using P.size_toAltFormula_le f

/-- Constant-function boundary case for `toAltFormula` and the existential backward theorem. -/
example :
    let P : KWRoundProtocol (Fin 2) Bool 1 := .output 0
    let ctrue : BitString 2 → Bool := fun _ => true
    (P.toAltFormula ctrue).IsMonotone ∧
    (∀ x, AltFormula.eval (P.toAltOp ctrue) (P.toAltFormula ctrue) x = true) ∧
    ∃ (op : AltOp) (F : AltFormula 2 1),
      (∀ x, AltFormula.eval op F x = true) ∧ AltFormula.size F ≤ 3 := by
  intro P ctrue
  have hP : P.SolvesMonotoneKW ctrue := fun x _ hx => absurd hx (by decide)
  obtain ⟨op, F, hev, hsz⟩ := exists_altFormula_of_kwRoundProtocol (by decide) hP.solvesKW
  exact ⟨P.isMonotone_toAltFormula hP, P.eval_toAltFormula_eq hP.solvesKW,
    op, F, hev, by simpa using hsz⟩

end CslibFrontierTests.Computability.Communication.TopDown.RoundEquiv

namespace CslibFrontierTests.Computability.Communication.TopDown.RoundHierarchy

open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Sipser Cslib.Communication

/-- The all-true language admits an explicit 1-round KW protocol over `Fin n` (Alice sends the
first `false` coordinate), placing it in `RoundKWPoly 1` and hence in `AC0Depth 1`. -/
example :
    let L : Language Bool := {w | ∀ b ∈ w, b = true}
    L ∈ RoundKWPoly 1 ∧ L ∈ AC0Depth 1 := by
  intro L
  have hmem : L ∈ RoundKWPoly 1 := by
    refine ⟨id, by fun_prop, fun n hn => ?_⟩
    let send : (Fin n → Bool) → Fin n := fun x =>
      ((List.finRange n).find? fun i => !x i).getD ⟨0, hn⟩
    refine ⟨.alice send fun i => .output i, fun x y hx hy => ?_⟩
    have hy' : ∀ i : Fin n, y i = true := fun i =>
      (Language.slice_eq_true_iff.1 hy) (y i) (List.mem_ofFn.2 ⟨i, rfl⟩)
    have hx' : ∃ i : Fin n, x i = false := by
      by_contra h
      push Not at h
      have htrue : L.slice n x = true := Language.slice_eq_true_iff.2 fun b hb => by
        rcases List.mem_ofFn.1 hb with ⟨i, rfl⟩
        exact Bool.eq_true_of_not_eq_false (h i)
      exact Bool.false_ne_true (hx.symm.trans htrue)
    rcases hx' with ⟨i₀, hi₀⟩
    cases hfind : (List.finRange n).find? (fun i => !x i) with
    | none =>
      have hnone := List.find?_eq_none.1 hfind i₀ (List.mem_finRange i₀)
      simp [hi₀] at hnone
    | some j =>
      have hj := List.find?_some hfind
      have hxj : x j = false := by simpa using hj
      simp [RoundProtocol.run_alice, send, hfind, DiffersAt, hxj, hy' j]
  exact ⟨hmem, (RoundKWPoly_eq_AC0Depth le_rfl).subset hmem⟩

/-- At `d = 1, s = 2`, the depth-2 Sipser tree `OR_2 ∘ AND_2` on `4` leaves has a 2-round KW
protocol over an alphabet of size at most `8`, whereas no 1-round protocol over an arbitrary
(even infinite, e.g. `ℕ`) alphabet solves it. -/
example :
    treeLeaves (sipserWidths 2 0) = 4 ∧
    (∃ (M : Type) (_ : Fintype M), Fintype.card M ≤ 8 ∧
      ∃ P : KWRoundProtocol (Fin (treeLeaves (sipserWidths 2 0))) M 2,
        P.SolvesKW (altTree true (sipserWidths 2 0))) ∧
    (∀ P : KWRoundProtocol (Fin (treeLeaves (sipserWidths 2 0))) ℕ 1,
      ¬ P.SolvesKW (altTree true (sipserWidths 2 0))) := by
  have hleaves : treeLeaves (sipserWidths 2 0) = 4 := by decide
  obtain ⟨M, inst, hcard, P, hP⟩ := exists_kwRoundProtocol_sipser_succ 1 2 le_rfl le_rfl
  refine ⟨hleaves, ⟨M, inst, by simpa [hleaves] using hcard, P, hP⟩,
    fun Q => not_solvesKW_sipser_one le_rfl Q⟩

/-- At `d = 2, s = 5`, `2 ^ 5 = 32 > 2 * (2 + 1) ^ 2 = 18`, so no 2-round KW protocol over `Bool`
solves the depth-3 Sipser tree; at `d = 2, s = 2`, the `Real.rpow` lower bound applies with
`sipserExp 1 = 8` and `sipserConst 1 = 160`. -/
example :
    (∀ P : KWRoundProtocol (Fin (treeLeaves (sipserWidths 5 1))) Bool 2,
      ¬ P.SolvesKW (altTree true (sipserWidths 5 1))) ∧
    (∀ {M : Type} [Fintype M] (P : KWRoundProtocol (Fin (treeLeaves (sipserWidths 2 1))) M 2),
      P.SolvesKW (altTree true (sipserWidths 2 1)) →
      (2 : ℝ) ^ ((treeLeaves (sipserWidths 2 1) : ℝ) ^ ((8 : ℝ)⁻¹) / 160) ≤
        2 * ((Fintype.card M + 1 : ℕ) : ℝ) ^ 2) := by
  refine ⟨fun P hP => ?_, fun {M} _ P hP => ?_⟩
  · have hlb := two_pow_le_card_alphabet_of_solvesKW_sipser (d := 2) (s := 5) le_rfl (by decide)
      P hP
    simp only [Fintype.card_bool] at hlb
    omega
  · have hlb := two_rpow_le_card_alphabet_of_solvesKW_sipser (d := 2) (s := 2) le_rfl le_rfl P hP
    simpa [sipserExp, sipserConst] using hlb

/-- The strict polynomial-alphabet round hierarchy yields separating languages at `d = 1` vs `2`
and `d = 1` vs `4`. -/
example :
    (∃ L, L ∈ RoundKWPoly 2 ∧ L ∉ RoundKWPoly 1) ∧
    (∃ L, L ∈ RoundKWPoly 4 ∧ L ∉ RoundKWPoly 1) := by
  obtain ⟨L₁, hL₁, hL₁'⟩ := Set.exists_of_ssubset (RoundKWPoly_ssubset_succ (d := 1) le_rfl)
  obtain ⟨L₂, hL₂, hL₂'⟩ :=
    Set.exists_of_ssubset (RoundKWPoly_ssubset_of_lt (d₁ := 1) (d₂ := 4) le_rfl (by decide))
  exact ⟨⟨L₁, hL₁, hL₁'⟩, ⟨L₂, hL₂, hL₂'⟩⟩

end CslibFrontierTests.Computability.Communication.TopDown.RoundHierarchy
