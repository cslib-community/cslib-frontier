/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
public import CslibFrontier.Computability.MCSP.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# The formula of a succinct reduction as a verifier

Let `R` be a polynomial-time succinct 3-CNF reduction of a problem `H`
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`). A satisfying assignment of the
formula of `x` is read off a truth table `T` of `2 ^ b` bits, `b = max (variableBits x)
(addressBits x)` (`PolySuccinctReduction.tableBits`), as `v ↦ T v`; checking that a table satisfies
every clause of the formula is polynomial-time in the table.

The easy-witness lemmas apply this check on padded words `w`, whose instance is `x = undelimit w`
and whose padding passes a test `ok`: the verifier `PolySuccinctReduction.tableVerifier R ok`
accepts `(w, T)` when `ok w` holds and `T` satisfies the formula of `x`, with witnesses of
`PolySuccinctReduction.tableLen R ok w = 2 ^ b` bits on such words. Every `x ∈ H` has an accepted
table (`PolySuccinctReduction.exists_tableVerifier_eq_true`), and a truth table of a function `f`
that is accepted gives a circuit witness for the formula of `x` with at most two gates more than
`f` (`PolySuccinctReduction.exists_circuit_of_tableVerifier`): with its inputs reordered (the table
is read with the least significant bit first, the variables of the formula by their binary words,
most significant bit first) and the extra high-order inputs fixed to `false`.

## Main definitions

All names are in `Cslib.Complexity.CookLevin.Quasilinear`.

* `PolySuccinctReduction.tableBits`: the number of bits of the tables.
* `PolySuccinctReduction.tableLen`, `PolySuccinctReduction.tableVerifier`: the verifier of the
  tables on padded words.

## Main results

* `PolySuccinctReduction.computableInPolyTime_tableVerifier`: the verifier is polynomial-time.
* `PolySuccinctReduction.exists_tableVerifier_eq_true`: the instances in `H` have accepted
  tables.
* `PolySuccinctReduction.exists_circuit_of_tableVerifier`: an accepted truth table gives a circuit
  witness.
* `PolySuccinctReduction.exists_degree_tableBits`: the tables have polynomially many input bits.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1
-/

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
  Cslib.BitString

public section

namespace Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction

variable {H : Set (List Bool)} (R : PolySuccinctReduction H)

/-! ### The tables and their check -/

/-- The number of bits of the truth tables of the instance `x`: the larger of the number of bits of
a variable and of a clause index. -/
def tableBits (x : List Bool) : ℕ := max (R.variableBits x) (R.addressBits x)

/-- The check of the table `T` against the clauses of the formula of `x = undelimit w`: every clause
below `2 ^ addressBits x` is satisfied by the assignment `v ↦ T v` (and `T` has at least as many
bits as there are clauses, when the check is true on a table of `2 ^ tableBits x` bits). -/
private def satCheck (w T : List Bool) : Bool :=
  (List.range T.length).all fun i =>
    !decide (i < 2 ^ R.addressBits (undelimit w)) ||
      (R.clause (undelimit w, i)).eval fun v => T.getD v false

/-- The number of bits of the tables is computable in unary in polynomial time. -/
private theorem computableInPolyTime_tableBits :
    ComputableInPolyTime R.tableBits encBits encUnary :=
  ComputableInPolyTime.unary_max' R.variableBits_polyTime R.addressBits_polyTime

/-- Evaluating a clause at the assignment `v ↦ T v` is polynomial-time in `T` and the clause. -/
private theorem computableInPolyTime_clauseEval :
    ComputableInPolyTime (fun a : List Bool × Clause ℕ => a.2.eval fun v => a.1.getD v false)
      (encProd encBits (encList (encProd encNat encBool))) encBool := by
  have hT : ComputableInPolyTime (fun a : List Bool × Clause ℕ => a.1)
      (encProd encBits (encList (encProd encNat encBool))) encBits := ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun a : List Bool × Clause ℕ => a.2)
      (encProd encBits (encList (encProd encNat encBool))) (encList (encProd encNat encBool)) :=
    ComputableInPolyTime.snd _ _
  have htest : ComputableInPolyTime
      (fun b : List Bool × (ℕ × Bool) => b.1.getD b.2.1 false == b.2.2)
      (encProd encBits (encProd encNat encBool)) encBool := by
    have hT' : ComputableInPolyTime (fun b : List Bool × (ℕ × Bool) => b.1)
        (encProd encBits (encProd encNat encBool)) encBits := ComputableInPolyTime.fst _ _
    have hl : ComputableInPolyTime (fun b : List Bool × (ℕ × Bool) => b.2)
        (encProd encBits (encProd encNat encBool)) (encProd encNat encBool) :=
      ComputableInPolyTime.snd _ _
    have hi : ComputableInPolyTime (fun b : List Bool × (ℕ × Bool) => b.2.1)
        (encProd encBits (encProd encNat encBool)) encNat :=
      (ComputableInPolyTime.fst _ _).comp hl
    have hp : ComputableInPolyTime (fun b : List Bool × (ℕ × Bool) => b.2.2)
        (encProd encBits (encProd encNat encBool)) encBool :=
      (ComputableInPolyTime.snd _ _).comp hl
    have hget : ComputableInPolyTime
        (fun b : List Bool × (ℕ × Bool) => b.1.getD (min b.1.length b.2.1) false)
        (encProd encBits (encProd encNat encBool)) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hT'
        (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.length_bits.comp hT') hi)
        false
    have heq : (fun b : List Bool × (ℕ × Bool) => b.1.getD b.2.1 false == b.2.2) =
        fun b => b.1.getD (min b.1.length b.2.1) false == b.2.2 := by
      funext b
      rcases lt_or_ge b.2.1 b.1.length with h | h
      · rw [Nat.min_eq_right h.le]
      · rw [Nat.min_eq_left h, List.getD_eq_default _ _ (le_refl _),
          List.getD_eq_default _ _ h]
    rw [heq]
    exact hget.beq hp
  exact ComputableInPolyTime.anyWith (par := fun a : List Bool × Clause ℕ => a.1)
    (list := fun a => a.2) htest hT hc

/-- **The table check is polynomial-time.** -/
private theorem computableInPolyTime_satCheck :
    ComputableInPolyTime (fun a : List Bool × List Bool => R.satCheck a.1 a.2)
      (encProd encBits encBits) encBool := by
  have hw : ComputableInPolyTime (fun a : List Bool × List Bool => a.1) (encProd encBits encBits)
      encBits := ComputableInPolyTime.fst _ _
  have hT : ComputableInPolyTime (fun a : List Bool × List Bool => a.2) (encProd encBits encBits)
      encBits := ComputableInPolyTime.snd _ _
  have hx : ComputableInPolyTime (fun a : List Bool × List Bool => undelimit a.1)
      (encProd encBits encBits) encBits := ComputableInPolyTime.undelimit.comp hw
  have hlist : ComputableInPolyTime (fun a : List Bool × List Bool => List.range a.2.length)
      (encProd encBits encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.length_bits.comp hT)
  have hpar : ComputableInPolyTime (fun a : List Bool × List Bool => (undelimit a.1, a.2))
      (encProd encBits encBits) (encProd encBits encBits) := hx.prod hT
  have hxu : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.1.1)
      (encProd (encProd encBits encBits) encUnary) encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hTu : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.1.2)
      (encProd (encProd encBits encBits) encUnary) encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hiu : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ => u.2)
      (encProd (encProd encBits encBits) encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hlt : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ =>
      decide (u.2 < 2 ^ R.addressBits u.1.1)) (encProd (encProd encBits encBits) encUnary)
      encBool := ComputableInPolyTime.unary_lt_two_pow' (R.addressBits_polyTime.comp hxu) hiu
  have hclause : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ =>
      R.clause (u.1.1, u.2)) (encProd (encProd encBits encBits) encUnary)
      (encList (encProd encNat encBool)) :=
    R.clause_polyTime.comp (hxu.prod (ComputableInPolyTime.unary_to_binary.comp hiu))
  have hcl : ComputableInPolyTime (fun u : (List Bool × List Bool) × ℕ =>
      (R.clause (u.1.1, u.2)).eval fun v => u.1.2.getD v false)
      (encProd (encProd encBits encBits) encUnary) encBool :=
    computableInPolyTime_clauseEval.comp (hTu.prod hclause)
  have htest := ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hlt) hcl
  exact ComputableInPolyTime.allWith (test := fun u : (List Bool × List Bool) × ℕ =>
    !decide (u.2 < 2 ^ R.addressBits u.1.1) ||
      (R.clause (u.1.1, u.2)).eval fun v => u.1.2.getD v false) htest hpar hlist

/-- The check of a table accepts exactly the tables that satisfy the formula. -/
private theorem satCheck_iff {w T : List Bool} (hT : T.length = 2 ^ R.tableBits (undelimit w)) :
    R.satCheck w T = true ↔ (R.formula (undelimit w)).eval (fun v => T.getD v false) = true := by
  have hpow : 2 ^ R.addressBits (undelimit w) ≤ 2 ^ R.tableBits (undelimit w) :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  unfold satCheck formula
  rw [CNF.eval_map_eq_true_iff, List.all_eq_true]
  simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, hT]
  constructor
  · intro h i hi
    exact (h i (lt_of_lt_of_le hi hpow)).resolve_left (by omega)
  · intro h i hi
    by_cases hi' : i < 2 ^ R.addressBits (undelimit w)
    · exact Or.inr (h i hi')
    · exact Or.inl (not_lt.mp hi')

/-- The variables of the formula of `x` are below `2 ^ variableBits x`. -/
private theorem lt_two_pow_of_mem_vars_formula {x : List Bool} {v : ℕ}
    (hv : v ∈ (R.formula x).vars) : v < 2 ^ R.variableBits x := by
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
  exact R.clause_lt x i _ hb

/-- A satisfiable instance has a satisfying table of `2 ^ tableBits x` bits. -/
private theorem exists_table {x : List Bool} (hx : x ∈ H) :
    ∃ T : List Bool, T.length = 2 ^ R.tableBits x ∧
      (R.formula x).eval (fun v => T.getD v false) = true := by
  obtain ⟨σ, hσ⟩ : (R.formula x).Satisfiable := (R.mem_iff x).1 hx
  refine ⟨(List.range (2 ^ R.tableBits x)).map σ, by simp,
    (CNF.eval_congr fun v hv => ?_).trans hσ⟩
  have hv' : v < 2 ^ R.tableBits x := (R.lt_two_pow_of_mem_vars_formula hv).trans_le
    (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  simp [List.getD_eq_getElem?_getD, hv']

/-- The wiring that feeds a table function of `n` bits with the `r ≤ n` bits of a variable, least
significant first, and `false` for the other bits. -/
private def lowWiring (r n : ℕ) (j : Fin n) : Fin r ⊕ Bool :=
  if h : j.val < r then .inl ⟨r - 1 - j.val, by omega⟩ else .inr false

/-- The word of the wired inputs is the reversed bits followed by `false`s. -/
private theorem ofFn_substitute_lowWiring {r n : ℕ} (hn : r ≤ n) (u : Fin r → Bool) :
    List.ofFn (substitute (lowWiring r n) u) =
      (List.ofFn u).reverse ++ List.replicate (n - r) false := by
  refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
  simp only [List.getElem_ofFn] at h₁ ⊢
  by_cases hj : j < r
  · rw [List.getElem_append_left (by simpa using hj), List.getElem_reverse]
    simp [substitute, lowWiring, hj]
  · rw [List.getElem_append_right (by simpa using hj)]
    simp [substitute, lowWiring, hj]

/-- **A satisfying table gives a circuit witness.** If the table `T` of length `2 ^ n`,
`n ≥ variableBits x`, satisfies the formula of `x`, then the formula is satisfied by the
assignment, with variables read in binary, of a circuit with at most two gates more than the
function of `n` bits with truth table `T`. -/
private theorem exists_circuit_of_table {x : List Bool} {n : ℕ} (hn : R.variableBits x ≤ n)
    {T : List Bool} (hT : T.length = 2 ^ n)
    (hsat : (R.formula x).eval (fun v => T.getD v false) = true) :
    ∃ C : Circuit signature (R.variableBits x) 1,
      C.size ≤ complexity interpretation (single (MCSP.tableFunction n T)) + 2 ∧
      (R.formula x).eval (fun v => C.eval interpretation
        (BitString.ofList _ (binaryWord (R.variableBits x) v)) 0) = true := by
  set r := R.variableBits x with hr
  obtain ⟨C, hC, hsize⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single fun u : BitString r => MCSP.tableFunction n T (substitute (lowWiring r n) u))
  refine ⟨C, hsize.le.trans (complexity_substitute_le _ _),
    Eq.trans (CNF.eval_congr fun v hv => ?_).symm hsat⟩
  have hv' : v < 2 ^ r := R.lt_two_pow_of_mem_vars_formula hv
  have hlen : (binaryWord r v).length = r := length_binaryWord hv'
  rw [Circuit.computes_single_iff.1 hC]
  simp only [MCSP.tableFunction, MCSP.tableValue, ofFn_substitute_lowWiring hn,
    BitString.ofFn_ofList hlen, List.reverse_append, List.reverse_reverse,
    List.reverse_replicate, hT, boundedBinaryValue_eq, binaryValue_replicate_false_append,
    binaryValue_binaryWord]
  rw [Nat.min_eq_right (hv'.le.trans (Nat.pow_le_pow_right (by norm_num) hn))]

/-- **The tables have polynomially many input bits**: `tableBits x ≤ A (|x| + 1) ^ D`. -/
theorem exists_degree_tableBits :
    ∃ D A : ℕ, ∀ x : List Bool, R.tableBits x ≤ A * (x.length + 1) ^ D := by
  obtain ⟨c1, d1, h1⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  obtain ⟨c2, d2, h2⟩ := R.addressBits_polyTime.polyBounded_length.exists_le
  refine ⟨max d1 d2, c1 + c2, fun x => ?_⟩
  have hv : R.variableBits x ≤ c1 * (x.length + 1) ^ d1 := by simpa using h1 x
  have ha : R.addressBits x ≤ c2 * (x.length + 1) ^ d2 := by simpa using h2 x
  have hX : 1 ≤ x.length + 1 := by omega
  have e1 := Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right hX (le_max_left d1 d2))
  have e2 := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_right hX (le_max_right d1 d2))
  unfold tableBits
  rw [add_mul]
  omega

/-! ### The verifier on padded words -/

variable (ok : List Bool → Bool)

/-- The length of the witnesses of the verifier `tableVerifier R ok`: a truth table of
`2 ^ tableBits x` bits, `x = undelimit w`, on the words `w` with `ok w`, and zero on the others. -/
@[expose] def tableLen (w : List Bool) : ℕ :=
  if ok w then 2 ^ R.tableBits (undelimit w) else 0

/-- **The formula of a succinct reduction as a verifier** on padded words: the word `w` passes
the test `ok` and the table `T` satisfies the formula of `x = undelimit w`. -/
def tableVerifier (a : List Bool × List Bool) : Bool :=
  ok a.1 && R.satCheck a.1 a.2

/-- The witness length is polynomial-time, in binary, when the test is. -/
theorem computableInPolyTime_tableLen {ok : List Bool → Bool}
    (hok : ComputableInPolyTime ok encBits encBool) :
    ComputableInPolyTime (R.tableLen ok) encBits encNat :=
  ComputableInPolyTime.ite' hok
    (ComputableInPolyTime.binary_two_pow.comp
      (R.computableInPolyTime_tableBits.comp ComputableInPolyTime.undelimit))
    (ComputableInPolyTime.const 0)

/-- **The verifier is polynomial-time** when the test is. -/
theorem computableInPolyTime_tableVerifier {ok : List Bool → Bool}
    (hok : ComputableInPolyTime ok encBits encBool) :
    ComputableInPolyTime (R.tableVerifier ok) (encProd encBits encBits) encBool :=
  ComputableInPolyTime.bool_and' (hok.comp (ComputableInPolyTime.fst _ _))
    R.computableInPolyTime_satCheck

/-- **The instances in `H` have accepted tables**, on every padded word that passes the test. -/
theorem exists_tableVerifier_eq_true {ok : List Bool → Bool} {w : List Bool}
    (hok : ok w = true) (hx : undelimit w ∈ H) :
    ∃ T : List Bool, T.length = R.tableLen ok w ∧ R.tableVerifier ok (w, T) = true := by
  obtain ⟨T, hT, hsat⟩ := R.exists_table hx
  refine ⟨T, by simp only [tableLen, hok, ↓reduceIte, hT], ?_⟩
  simp only [tableVerifier, hok, Bool.true_and]
  exact (R.satCheck_iff hT).2 hsat

/-- **An accepted truth table gives a circuit witness.** If the verifier accepts, on a word `w`
that passes the test, the first `tableLen R ok w` bits of the truth table of a function `f`, then
the formula of `undelimit w` is satisfied by the assignment, with variables read in binary, of a
circuit with at most two gates more than `f`. -/
theorem exists_circuit_of_tableVerifier {ok : List Bool → Bool} {w : List Bool}
    (hok : ok w = true) {f : BooleanFunction (Nat.clog 2 (R.tableLen ok w))}
    (hf : R.tableVerifier ok (w, (List.ofFn (MCSP.truthTable _ f)).take (R.tableLen ok w)) =
      true) :
    ∃ C : Circuit signature (R.variableBits (undelimit w)) 1,
      C.size ≤ complexity interpretation (single f) + 2 ∧
      (R.formula (undelimit w)).eval (fun v => C.eval interpretation
        (BitString.ofList _ (binaryWord (R.variableBits (undelimit w)) v)) 0) = true := by
  have hlen : R.tableLen ok w = 2 ^ R.tableBits (undelimit w) := by
    simp only [tableLen, hok, ↓reduceIte]
  have hn : Nat.clog 2 (R.tableLen ok w) = R.tableBits (undelimit w) := by
    rw [hlen]
    exact Nat.clog_pow 2 _ (by norm_num)
  have hT : (List.ofFn (MCSP.truthTable _ f)).length = 2 ^ Nat.clog 2 (R.tableLen ok w) :=
    List.length_ofFn
  have htake : (List.ofFn (MCSP.truthTable _ f)).take (R.tableLen ok w) =
      List.ofFn (MCSP.truthTable _ f) :=
    List.take_of_length_le (le_of_eq (by rw [hT, hn, hlen]))
  rw [htake] at hf
  have hT' : (List.ofFn (MCSP.truthTable _ f)).length = 2 ^ R.tableBits (undelimit w) :=
    hT.trans (by rw [hn])
  have hsat := (R.satCheck_iff (w := w) hT').1 (Bool.and_eq_true_iff.mp hf).2
  have hle : R.variableBits (undelimit w) ≤ Nat.clog 2 (R.tableLen ok w) := by
    rw [hn]
    exact le_max_left _ _
  obtain ⟨C, hC, hCsat⟩ := R.exists_circuit_of_table hle hT hsat
  rw [MCSP.tableFunction_ofFn_truthTable] at hC
  exact ⟨C, hC, hCsat⟩

end Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction
