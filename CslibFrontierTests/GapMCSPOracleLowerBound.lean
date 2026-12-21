/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import Cslib.Computability.Circuit.Full
import CslibFrontier.Computability.Circuit.Boolean.Oracle.ModGates
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Kolmogorov.MKtP.Locality
import CslibFrontier.Computability.MCSP.HardnessConsequences
import CslibFrontier.Computability.MCSP.OracleACLowerBound
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# Tests for the `GapMCSP` lower bound against circuits with oracle gates

An instance of Theorem 52 (`Cslib.GapMCSP.exists_eventually_two_pow_sq_lt_eight_mul_size`): two
levels of oracle gates of fan-in at most `n + 1`, each gate with a function of its own, do not give
circuits of polynomial size. Two oracle gates of one fan-in in such a circuit may compute different
functions. The theorem's demands on a circuit follow from solving the promise problem with the
sizes of the truth table's circuits counted over the De Morgan basis, or counted in gates of fan-in
two on both sides. The theorem needs its condition on the fan-in of the oracle gates: a single
oracle gate reading all `2 ^ n` bits of the truth table solves `GapMCSP[n ^ c, n ^ (2 c)]`, and one
gate is not more than `2 ^ (n ^ 2) / 8`.
-/

namespace Cslib.GapMCSP.Tests.OracleACLowerBound

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter Finset

/-- A function with a De Morgan circuit of `s` gates has a circuit of at most `s` gates over all
gates of fan-in two. -/
private theorem mem_computableFunctions_full {n s : ℕ} {f : BooleanFunction n}
    (h : f ∈ Cslib.Circuits.Boolean.computableFunctions n s) :
    f ∈ Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n s := by
  obtain ⟨c, hc, hs⟩ := h
  obtain ⟨d, hd, hsize⟩ := c.exists_simulation_le
    (fullInterpretation_simulatesWithCost (k := 2) Cslib.Circuits.Boolean.interpretation
      (by intro op; cases op <;> decide +revert))
  exact ⟨d, fun x => (congrFun hd x).trans (hc x), by omega⟩

/-- A table without a circuit of `s₂ n` gates of fan-in two is a no-instance over the De Morgan
basis. -/
private theorem mem_noSet_of_notMem_full {s₂ : ℕ → ℕ} {n : ℕ} {T : Fin (2 ^ n) → Bool}
    (h : (truthTable n).symm T ∉
      Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (s₂ n)) :
    List.ofFn T ∈ noSet s₂ :=
  ofFn_mem_noSet_iff.2 (not_le.1 fun hc =>
    h (mem_computableFunctions_full (mem_computableFunctions_iff_complexity_le.2 hc)))

-- A yes-instance over the De Morgan basis has a circuit of that size in gates of fan-in two, so a
-- circuit accepting every table with such a circuit accepts every De Morgan yes-instance.
example (s₁ : ℕ → ℕ) (n : ℕ) (T : Fin (2 ^ n) → Bool) (h : List.ofFn T ∈ yesSet s₁) :
    (truthTable n).symm T ∈
      Cslib.Circuits.computableFunctions (fullInterpretation (k := 2)) n (s₁ n) :=
  mem_computableFunctions_full
    (mem_computableFunctions_iff_complexity_le.2 (ofFn_mem_yesSet_iff.1 h))

-- With oracle gates of fan-in at most `n + 1` on two levels, each computing its own function, no
-- circuit of size at most `n ^ k` solves the promise problem.
example : ∃ c : ℕ, ∀ k, ∀ᶠ n in atTop, ∀ C : Circuit modGatewiseOracleSignature (2 ^ n) 1,
    (C.mapOp ModGatewiseOracleOp.forget).depthWith (fun _ => 1) ≤ 2 →
    OracleFanInByLevel (C.mapOp ModGatewiseOracleOp.forget).program (fun _ => 1)
      (fun _ => n + 1) →
    C.size ≤ n ^ k →
    ¬((∀ T, List.ofFn T ∈ yesSet (· ^ c) →
          C.eval (modGatewiseOracleInterpretation 1) T 0 = true) ∧
      ∀ T, List.ofFn T ∈ noSet (· ^ (2 * c)) →
        C.eval (modGatewiseOracleInterpretation 1) T 0 = false) := by
  obtain ⟨c, h⟩ := exists_eventually_two_pow_sq_lt_eight_mul_size
  refine ⟨c, fun k => ?_⟩
  have hprod (j : ℕ) : ∀ᶠ n in atTop, (∏ _i ∈ Icc 1 2, (n + 1)) * n ^ j ≤ 2 ^ n := by
    filter_upwards [Nat.eventually_mul_add_one_pow_le_pow 1 (2 + j) one_lt_two] with n hn
    rw [prod_const, Nat.card_Icc]
    refine le_trans ?_ ((one_mul _).symm.trans_le hn)
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n.le_succ j)
  filter_upwards [h 2 (fun n _ => n + 1) (fun n _ _ => n.succ_pos) hprod (fun _ => 1)
      (fun _ _ _ => le_rfl), Nat.eventually_mul_add_one_pow_le_pow 8 k one_lt_two]
    with n hbound hsmall
  rintro C hdepth hfan hsize ⟨hyes, hno⟩
  have hlarge := hbound C hdepth hfan hyes fun T hT => hno T (mem_noSet_of_notMem_full hT)
  have hk : C.size ≤ (n + 1) ^ k := hsize.trans (Nat.pow_le_pow_left n.le_succ k)
  have hsq : 2 ^ n ≤ 2 ^ n ^ 2 := Nat.pow_le_pow_right two_pos (Nat.le_self_pow two_ne_zero n)
  omega

/-- Two oracle gates on one input bit, computing the bit and its negation, and their
conjunction. -/
private def twoQueries : Circuit modGatewiseOracleSignature 1 1 :=
  ⟨(((Program.empty : Program modGatewiseOracleSignature 1 0).gate
        ⟨.query 1 fun x => x 0, fun _ => .input 0⟩).gate
      ⟨.query 1 fun x => !x 0, fun _ => .input 0⟩).gate
        ⟨.base (.ac (.and 2)), fun i => .gate i⟩,
    fun _ => .gate 2⟩

-- The two gates compute different functions of the same argument.
example : ∀ x : Fin 1 → Bool, twoQueries.eval (modGatewiseOracleInterpretation 1) x 0 = false := by
  decide

/-- One oracle gate reading all `2 ^ n` input bits. -/
private def oneQuery (n : ℕ) : Circuit modOracleSignature (2 ^ n) 1 :=
  ⟨.gate .empty ⟨.query (2 ^ n), fun i => .input i⟩, fun _ => .gate 0⟩

-- With a suitable oracle, the single gate solves the promise problem.
example (c n : ℕ) (hn : 1 ≤ n) :
    (∀ T, List.ofFn T ∈ yesSet (· ^ c) →
        (oneQuery n).eval (modOracleInterpretation 1 (yesSet (· ^ c))) T 0 = true) ∧
      ∀ T, List.ofFn T ∈ noSet (· ^ (2 * c)) →
        (oneQuery n).eval (modOracleInterpretation 1 (yesSet (· ^ c))) T 0 = false := by
  have heval (T : Fin (2 ^ n) → Bool) :
      (oneQuery n).eval (modOracleInterpretation 1 (yesSet (· ^ c))) T 0 =
        (yesSet (· ^ c)).slice (2 ^ n) T := rfl
  refine ⟨fun T hT => ?_, fun T hT => ?_⟩
  · rw [heval, slice_yesSet_eq_true_iff]
    exact ofFn_mem_yesSet_iff.1 hT
  · rw [heval, Bool.eq_false_iff, Ne, slice_yesSet_eq_true_iff, not_le]
    have h := ofFn_mem_noSet_iff.1 hT
    exact (Nat.pow_le_pow_right hn (by omega : c ≤ 2 * c)).trans_lt h

-- It has depth one, respects the bound `2 ^ n` on the fan-in, and is too small for the conclusion
-- of Theorem 52.
example (n : ℕ) (hn : 2 ≤ n) :
    (oneQuery n).depthWith (fun _ => 1) ≤ 1 ∧
      OracleFanInByLevel (oneQuery n).program (fun _ => 1) (fun _ => 2 ^ n) ∧
      ¬2 ^ n ^ 2 < 8 * (oneQuery n).size := by
  refine ⟨(Circuit.depthWith_le_iff _ _).2 fun _ => ?_, fun (k : Fin 1) q h => ?_, ?_⟩
  · change (Program.empty.gate _).depthsWith (fun _ => 1) (Fin.last 0) ≤ 1
    rw [Program.depthsWith_gate_last, Line.depthWith_eq_cost]
    exact fun _ => rfl
  · obtain rfl := Subsingleton.elim k 0
    have h' : ModOracleOp.query (2 ^ n) = .query q := h
    exact (ModOracleOp.query.inj h').ge
  · have h : 2 ^ 2 ^ 2 ≤ 2 ^ n ^ 2 := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hn 2)
    change ¬2 ^ n ^ 2 < 8 * 1
    omega

-- The fan-in bound `2 ^ n` on the one level does not meet the condition of Theorem 52.
example : ¬∀ k, ∀ᶠ n in atTop, (∏ _i ∈ Icc 1 1, 2 ^ n) * n ^ k ≤ 2 ^ n := by
  intro h
  obtain ⟨n, h1, h2⟩ := ((h 1).and (eventually_ge_atTop 2)).exists
  simp only [Icc_self, prod_singleton, pow_one] at h1
  have := Nat.mul_le_mul_left (2 ^ n) h2
  have := Nat.two_pow_pos n
  omega

end Cslib.GapMCSP.Tests.OracleACLowerBound

/-! ### Gap-MKtP locality and bounded MCSP search checks -/

namespace CslibFrontierTests.GapMKtPLocality

open Cslib Cslib.Kolmogorov Cslib.Circuits.Boolean

/-- No word of length `100` has `Kt` at most `6`: printing it takes `100` steps. -/
example (x : BitString 100) : ¬levinKt (List.ofFn x) ≤ (6 : ℕ) := fun h => by
  have := (clog_two_length_le_levinKt (List.ofFn x)).trans h
  rw [List.length_ofFn, show Nat.clog 2 100 = 7 by decide] at this
  exact absurd (ENat.natCast_le_natCast.1 this) (by omega)

/-- The promise is not vacuous: at length `100` and threshold `10` there are no-instances. -/
example : ∃ x : List Bool, x.length = 100 ∧ x ∈ GapMKtP.noSet fun _ => 10 := by
  obtain ⟨x, hx, h⟩ := DescriptionMethod.universalTM.exists_length_eq_le_ecomplexity 100
  refine ⟨x, hx, GapMKtP.mem_noSet_iff.2 (lt_of_lt_of_le ?_ (h.trans (plain_le_levinKt x)))⟩
  exact_mod_cast (show 10 < 100 by omega)

/-- A constant leaf counts towards the size. -/
example : (⟨0, Fin.elim0, .gate (.base (.const true)) Fin.elim0⟩ : XorOracleFormula 0).numLeaves =
    1 := by
  simp [XorOracleFormula.numLeaves, OracleOp.arity]

/-- The parity of no input bits is `false`. -/
example (O : Language Bool) (x : BitString 3) :
    (⟨1, fun _ => ∅, .input 0⟩ : XorOracleFormula 3).eval O x = false := by
  simp [XorOracleFormula.eval]

end CslibFrontierTests.GapMKtPLocality

namespace CslibFrontierTests.HardnessConsequences

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

-- Concrete bounded MCSP search on `[false, true]` and `[true, false]` at thresholds 0 and 1.
example : MCSP.boundedMCSPSearch [false, true] 0 2 = true := by decide
example : MCSP.boundedMCSPSearch [true, false] 0 2 = false := by decide
example : MCSP.boundedMCSPSearch [true, false] 1 32 = true := by decide

example : complexity interpretation (single (MCSP.tableFunction 1 [false, true])) = 0 :=
  Nat.eq_zero_of_le_zero
    ((MCSP.boundedMCSPSearch_eq_true_iff (m := 1) (S := 0) (K := 2) rfl (by decide)).mp (by decide))

example : 1 ≤ complexity interpretation (single (MCSP.tableFunction 1 [true, false])) := by
  have hgt : ¬ (complexity interpretation (single (MCSP.tableFunction 1 [true, false])) ≤ 0) := by
    rw [← MCSP.boundedMCSPSearch_eq_true_iff (m := 1) (S := 0) (K := 2) rfl (by decide)]
    decide
  omega

end CslibFrontierTests.HardnessConsequences
