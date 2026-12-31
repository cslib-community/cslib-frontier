/-
Copyright (c) 2026 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.WPP
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Complexity.Classes.SharpP.Aggregation
import CslibFrontier.Computability.Complexity.Classes.SharpP.WeightedReplay
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adaptive WPP oracles and nonzero gaps

For a fixed WPP oracle, a query has an ordinary GapP test for each of its two replies.
Squaring the tests gives positive weights for correct replies and zero weights for wrong
replies, even for signed targets varying among words of the same length. Replay of a guessed
transcript determines each query from the preceding replies. The sum of the accepting transcript
weights is positive exactly when some certificate accepts, since no weights can cancel.
The verifier clock is polynomial in the encoded input and certificate length. Both the transcript
and its unary indices are therefore polynomially bounded in the original input length; prefix
replay computes query words in polynomial time even on incorrect transcripts.

## Main results

* `NPWithOracle_subset_coCeqP_of_mem_WPP`: a direct argument allowing any number of accepting
  certificates; no claim that WPP is closed under adaptive queries.
* `UPWithOracle_subset_coCeqP_of_mem_WPP`: the encoded fixed-oracle containment of
  [Spakowski, Thakur and Tripathi, Theorem 5.6(b)][SpakowskiThakurTripathi2005].

## References

* [H. Spakowski, M. Thakur and R. Tripathi, *Quantum and Classical Complexity Classes:
  Separations, Collapses, and Closure Properties*][SpakowskiThakurTripathi2005],
  Rochester TR 801, October 2004 revision, Definition 5.2 (p. 22) and Theorem 5.6(b) (p. 24).
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {B : Set (List Bool)}

open Classical in
/-- A verifier with adaptive access to a fixed WPP oracle gives a nonzero-gap language.
This direct result does not require unambiguity: the square of each valid-answer factor is
positive and the sum over all witnesses cannot cancel. -/
theorem NPWithOracle_subset_coCeqP_of_mem_WPP (hB : B ∈ WPP encBits) :
    NPWithOracle B enc ⊆ coCeqP enc := by
  rintro L hL
  obtain ⟨p, V, hV, hL⟩ := mem_NPWithOracle.mp hL
  obtain ⟨yes, hy, hyes⟩ := mem_coCeqP_iff_exists_GapP.mp (WPP_subset_coCeqP hB)
  obtain ⟨no, hn, hno⟩ := mem_CeqP.mp (WPP_subset_CeqP hB)
  have hweights (w : List Bool) :
      if w ∈ B then 0 < (yes * yes) w ∧ (no * no) w = 0
      else 0 < (no * no) w ∧ (yes * yes) w = 0 := by
    by_cases hw : w ∈ B
    · have hpos : 0 < yes w * yes w := by
        simpa only [pow_two] using (sq_pos_iff.mpr ((hyes w).mp hw) : 0 < yes w ^ 2)
      simp [hw, (hno w).mp hw, hpos]
    · have hpos : 0 < no w * no w := by
        simpa only [pow_two] using (sq_pos_iff.mpr (mt (hno w).mpr hw) : 0 < no w ^ 2)
      have hz : yes w = 0 := not_not.mp (mt (hyes w).mpr hw)
      simp [hw, hz, hpos]
  obtain ⟨G, hG, hG_nonneg, hG_pos⟩ := hV.exists_nonneg_GapP_of_answer_gaps
    (GapP.mul_mem hy hy) (GapP.mul_mem hn hn) hweights
  let r (a : α) := p.eval (enc a).length
  refine mem_coCeqP_iff_exists_GapP.mpr
    ⟨_, GapP.sum_bits_mem (r := r) hG (by polytime [r]), fun a => ?_⟩
  let F := ∑ w : Fin (r a) → Bool, G (a, List.ofFn w)
  change a ∈ L ↔ F ≠ 0
  have hFnonneg : 0 ≤ F := Finset.sum_nonneg fun w _ => hG_nonneg (a, List.ofFn w)
  have hFpos : 0 < F ↔ ∃ w : Fin (r a) → Bool, V (a, List.ofFn w) = true := by
    dsimp only [F]
    rw [Finset.sum_pos_iff_of_nonneg fun w _ => hG_nonneg (a, List.ofFn w)]
    simp only [Finset.mem_univ, true_and, hG_pos]
  rw [← hFnonneg.lt_iff_ne', hFpos, hL a, ← acceptCount_pos_iff,
    acceptCount, Finset.card_pos, Finset.filter_nonempty_iff]
  simp only [r, Finset.mem_univ, true_and]

/-- **[Spakowski, Thakur and Tripathi, Theorem 5.6(b)][SpakowskiThakurTripathi2005].**
In the encoded verifier model, `UP` relative to a fixed `B ∈ WPP` is contained in ordinary
`coC=P`. Unambiguity is measured with that oracle, as in Definition 5.2 of the October 2004
Rochester report, not over all possible reply transcripts. -/
theorem UPWithOracle_subset_coCeqP_of_mem_WPP (hB : B ∈ WPP encBits) :
    UPWithOracle B enc ⊆ coCeqP enc :=
  (UPWithOracle_subset_NPWithOracle B enc).trans (NPWithOracle_subset_coCeqP_of_mem_WPP hB)

-- This verifier really changes its second request when the first reply changes.
private example :
    ∃ B ∈ WPP encBits, ∃ program : List Bool × List Bool → WordQueryComp Unit Bool,
      IsOraclePolyTimeOn (encProd encBits encBits) encBool program ∧
      OracleComp.queriesWith (languageOracle B) (program ([false], [])) =
        [((), [false]), ((), [true, false])] ∧
      OracleComp.queriesWith (languageOracle ∅) (program ([false], [])) =
        [((), [false]), ((), [false, false])] ∧
      (∀ x, OracleComp.interpret (m := Id) (languageOracle B) (program x) =
        !(x.1.headD false)) ∧
      {w : List Bool | w.headD false = false} ∈ coCeqP encBits := by
  let B : Set (List Bool) := {w | w = [false] ∨ w = [true, false]}
  let test (w : List Bool) := decide (w = [false] ∨ w = [true, false])
  let target (w : List Bool) : ℤ := if w.headD false then -2 else 1
  have htarget : ComputableInPolyTime target encBits encIntBin := by polytime [target]
  have htarget_ne (w) : target w ≠ 0 := by
    dsimp only [target]
    split <;> decide
  have hB : B ∈ WPP encBits := by
    have ht : ComputableInPolyTime test encBits encBool := by polytime [test]
    refine ⟨_, GapP.ite_mem ht (mem_GapP_of_polyTime htarget) GapP.zero_mem,
      target, htarget, htarget_ne, ?_, ?_⟩
    · intro w
      cases test w <;> simp
    · intro w
      rw [show w ∈ B ↔ test w = true from decide_eq_true_iff.symm]
      cases test w
      · simp [Ne.symm (htarget_ne w)]
      · simp
  let first (x : List Bool × List Bool) : List Bool := [x.1.headD false]
  let next (b : Bool) : List Bool := [b, false]
  let program (x : List Bool × List Bool) : WordQueryComp Unit Bool := do
    let b ← queryBit (first x)
    queryBit (next b)
  have hfirst : ComputableInPolyTime first (encProd encBits encBits) encBits :=
    (ComputableInPolyTime.of_finite (encIn := encBool) (fun b : Bool => [b])).comp
      (g := fun x : List Bool × List Bool => x.1.headD false) (by fun_prop)
  have hnext := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) next).comp
    (ComputableInPolyTime.snd (encProd encBits encBits) encBool)
  have hprog : IsOraclePolyTimeOn (encProd encBits encBits) encBool program :=
    (isOraclePPTOn_queryBit hfirst).isOraclePolyTimeOn.bind_with
      (isOraclePPTOn_queryBit hnext).isOraclePolyTimeOn
  have heval (x) : OracleComp.interpret (m := Id) (languageOracle B) (program x) =
      !(x.1.headD false) := by
    have ha : OracleComp.interpret (m := Id) (languageOracle B) (queryBit (first x)) =
        !(x.1.headD false) := by
      rw [interpret_queryBit, Bool.eq_iff_iff]
      simp [first, B]
    have hb (b : Bool) :
        OracleComp.interpret (m := Id) (languageOracle B) (queryBit (next b)) = b := by
      rw [interpret_queryBit]
      cases b <;> simp [next, B]
    simp only [program, OracleComp.interpret_bind, ha, hb]
    rfl
  refine ⟨B, hB, program, hprog, ?_, ?_, heval, UPWithOracle_subset_coCeqP_of_mem_WPP hB ?_⟩
  · simp [program, OracleComp.queriesWith_bind, interpret_queryBit, first, next, B]
  · simp [program, OracleComp.queriesWith_bind, interpret_queryBit, first, next]
  · refine mem_UPWithOracle.mpr
      ⟨0, fun x => !(x.1.headD false), .of_program hprog heval, ?_, ?_⟩
    · intro a
      rw [Polynomial.eval_zero, acceptCount_zero]
      split <;> decide
    · intro a
      rw [Polynomial.eval_zero, acceptCount_zero]
      change a.headD false = false ↔ (if !(a.headD false) = true then 1 else 0) = 1
      cases a.headD false <;> decide

end Cslib.Complexity
