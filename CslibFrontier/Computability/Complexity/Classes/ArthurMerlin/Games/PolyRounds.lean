/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Games

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Public-coin games with polynomially many rounds

Arthur–Merlin games (`Cslib.Complexity.AMPolyGameClass`, `Cslib.Complexity.AMPolyRounds`) whose
move patterns and game shapes (`Cslib.Complexity.GameShape`) vary with the input length
`n = (enc a).length`, computed in polynomial time from `n` in unary.

For any constant pattern `π`, padding each move of a dynamic polynomial-time shape to a uniform
polynomial bound via `Cslib.Complexity.GameShape.stripPad` shows that the constant-pattern
specialization of `AMPolyGameClass` coincides exactly with `AMGameClass`
(`Cslib.Complexity.AMGameClass_eq_AMPolyGameClass`, `Cslib.Complexity.AMk_eq_AMPolyRounds`).

## Main definitions

* `Cslib.Complexity.IsAMPolyGameVerifier`, `Cslib.Complexity.AMPolyGameClass`,
  `Cslib.Complexity.AMPolyRounds`: public-coin game verifiers with input-length-dependent shapes.

## Main results

* `Cslib.Complexity.isAMPolyGameVerifier_iff_value`: normalized rational value characterization.
* `Cslib.Complexity.AMGameClass_eq_AMPolyGameClass`, `Cslib.Complexity.AMk_eq_AMPolyRounds`:
  constant-pattern dynamic public-coin games coincide with fixed-polynomial-shape games.

## References

* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07] (only Theorem 8.8 is cited; other section locators unverified)
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM GameShape

variable {α : Type}

/-- `V` is a public-coin poly-round game verifier for `A` with dynamic shape `g` evaluated at
the encoded input length `(enc a).length`. -/
@[expose] def IsAMPolyGameVerifier (enc : α ↪ List Bool) (g : ℕ → GameShape)
    (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a, (a ∈ A → 2 * 2 ^ verifierBits (g (enc a).length) ≤ 3 * evalNat (g (enc a).length) fun t =>
      (V (a, t)).toNat) ∧
    (a ∉ A → 3 * evalNat (g (enc a).length) (fun t => (V (a, t)).toNat) ≤
      2 ^ verifierBits (g (enc a).length))

/-- Game-value characterization of `IsAMPolyGameVerifier`. -/
theorem isAMPolyGameVerifier_iff_value {enc : α ↪ List Bool} {g : ℕ → GameShape}
    {V : α × List Bool → Bool} {A : Set α} :
    IsAMPolyGameVerifier enc g V A ↔ ∀ a,
      (a ∈ A → 2 ≤ 3 * evalRat true (g (enc a).length) (fun t => ((V (a, t)).toNat : ℚ))) ∧
      (a ∉ A → 3 * evalRat true (g (enc a).length) (fun t => ((V (a, t)).toNat : ℚ)) ≤ 1) := by
  refine forall_congr' fun a => and_congr (imp_congr_right fun _ => ?_)
    (imp_congr_right fun _ => ?_) <;>
    (rw [← Nat.cast_le (α := ℚ)]; push_cast; rw [evalNat_eq_two_pow_mul_evalRat]
     have hp : (0 : ℚ) < 2 ^ verifierBits (g (enc a).length) := by positivity)
  · rw [mul_comm (2 : ℚ), mul_left_comm (3 : ℚ)]
    exact mul_le_mul_iff_right₀ hp
  · rw [mul_left_comm (3 : ℚ)]
    simpa only [mul_one] using mul_le_mul_iff_right₀ (b := 3 * _) (c := (1 : ℚ)) hp

/-- Problems decided by polynomial-time public-coin game verifiers whose move pattern at input
length `n` is `π n`. -/
@[expose] def AMPolyGameClass (enc : α ↪ List Bool) (π : ℕ → List GamePlayer) : Set (Set α) :=
  {A | ∃ (g : ℕ → GameShape) (V : α × List Bool → Bool),
    (∀ n, (g n).map Prod.fst = π n) ∧
      ComputableInPolyTime g encUnary encGameShape ∧
      ComputableInPolyTime V (encPair enc encBits) encBool ∧
      IsAMPolyGameVerifier enc g V A}

/-- `AM[k(n)]` for input-length-dependent alternating move count `k : ℕ → ℕ`, Arthur first. -/
@[expose] def AMPolyRounds (enc : α ↪ List Bool) (k : ℕ → ℕ) : Set (Set α) :=
  AMPolyGameClass enc (fun n => GamePlayer.alternating .verifier (k n))

/-- **Constant-pattern dynamic public-coin games coincide with `AMGameClass`**: polynomial-time
fixed-pattern shapes embed into uniform polynomial-length shapes by right-padding each move. -/
theorem AMGameClass_eq_AMPolyGameClass {enc : α ↪ List Bool} (π : List GamePlayer) :
    AMGameClass enc π = AMPolyGameClass enc (fun _ => π) := by
  refine le_antisymm ?_ ?_
  · rintro A ⟨G, V, hG, hV, hA⟩
    refine ⟨evalShape G, V, fun n => ?_, computableInPolyTime_evalShape G, hV, hA⟩
    simp [evalShape, ← hG]
  · rintro A ⟨g, V, hg, hgp, hV, hA⟩
    obtain ⟨c, d, hglen⟩ := hgp.polyBounded_length.exists_le
    let P : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
    have hP_ge (n : ℕ) (x : GamePlayer × ℕ) (hx : x ∈ g n) : x.2 ≤ P.eval n := by
      have h1 : x.2 ≤ (encGameShape (g n)).length :=
        (le_transcriptLength_of_mem hx).trans (transcriptLength_le_length_encGameShape (g n))
      simpa [P] using h1.trans (hglen n)
    have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.encoding_length enc).comp (.fst _ _)
    refine ⟨π.map (·, P),
      fun x => V (x.1, stripPad (P.eval (enc x.1).length) (g (enc x.1).length) x.2),
      by simp [Function.comp_def],
      hV.comp ((ComputableInPolyTime.fst _ _).prod
        (computableInPolyTime_stripPad ((ComputableInPolyTime.unary_eval P).comp hn)
          (hgp.comp hn) (.snd _ _))), ?_⟩
    rw [isAMPolyGameVerifier_iff_value] at hA
    rw [isAMGameVerifier_iff_value]
    intro a
    have hev : evalShape (π.map (·, P)) (enc a).length =
        (g (enc a).length).map fun x => (x.1, P.eval (enc a).length) := by
      have hπ : (g (enc a).length).map Prod.fst = π := hg (enc a).length
      rw [← hπ]
      simp [evalShape, Function.comp_def]
    rw [hev, evalRat_stripPad true (P.eval (enc a).length) (g (enc a).length)
      (hP_ge (enc a).length) fun t => ((V (a, t)).toNat : ℚ)]
    exact hA a

/-- Every constant-round `AM[k]` coincides with `AMPolyRounds enc (fun _ => k)`. -/
theorem AMk_eq_AMPolyRounds {enc : α ↪ List Bool} (k : ℕ) :
    AMk enc k = AMPolyRounds enc (fun _ => k) :=
  AMGameClass_eq_AMPolyGameClass _

end Cslib.Complexity
