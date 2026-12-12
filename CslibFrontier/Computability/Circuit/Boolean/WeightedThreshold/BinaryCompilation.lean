/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Init
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.BitListSynthesis
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.SmallWeights
import CslibFrontier.Foundations.Data.Nat.Bitwise.SumTree
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Full-Basis Compilation of Threshold, Symmetric, and Modular Gates

Original formalization of binary full-basis (`fullInterpretation (k := 2)`) circuit-size
(`complexity`) bounds for arbitrary real-weight linear threshold gates, symmetric gates,
bounded-integer-weight linear and exact threshold gates, and unbounded-weight modular
threshold/range gates, together with unbounded-depth total-fan-in (`Circuit.totalFanIn`)
simulation bounds:

1. **Symmetric, integer-weight `LTF`/`ETHR`, and arbitrary real-weight `LTF` compilation
   (`complexity_evalSym_lt`, `complexity_evalLTF_le_popcount`, `complexity_evalETHR_le_popcount`,
   `complexity_evalLTF_lt`, `complexity_evalETHR_lt`, `complexity_ltfEval_lt`,
   `complexity_ltfEval_le`, `complexity_le_weightedThreshold_totalFanIn`):**
   Pairs classical Wallace/Dadda full-adder column compression with a Shannon multiplexer tree for
   symmetric gates (`< 8 * k` binary gates for `1 ≤ k`) and carry-chain comparators for
   integer-weight threshold gates (`≤ 6 * ∑ i, (w i).natAbs.bitIndices.length +
   Nat.log 2 (∑ i, (w i).natAbs) + 1` binary gates for arbitrary `f` and `w`, specializing to
   `< 8 * f * (Nat.log 2 W + 1)` binary gates for `1 ≤ f` and weight bound `W`).
   Combining with `Cslib.SmallWeights.exists_small_real_threshold` (which supplies the factorial
   integer weight bound `(f + 1)!`, after [Muroga1971], Section 9.3.2) bounds every `f`-ary
   arbitrary real-weight linear threshold function `ltfEval w θ` (`1 ≤ f`) by strictly fewer than
   `8 * f * (ltfBitWidth f + 1)` binary gates (`O(f^2 log (f + 2))` gates with zero dependence on
   the magnitudes of `w` and `θ`), and simulates arbitrary unbounded-depth real-weight threshold
   circuits of bounded gate fan-in `F` with binary size linear in `Circuit.totalFanIn` and
   `Circuit.size`.
2. **Unbounded-weight modular threshold (`MOD_{q, ∞}`) and modular range compilation
   (`evalMod`, `evalModRange`, `complexity_mod_le`, `complexity_modRange_le`):**
   Reduces arbitrary integer weights `w : Fin f → ℤ` and threshold `θ : ℤ` to canonical residues in
   `[0, q)` and accumulates `(∑_i w_i x_i - θ) mod q` across `f` carry-safe `⌈log₂ q⌉`-bit modular
   additions, proving `B₂` gate-count bounds with explicit constants: at most
   `14 * f * Nat.clog 2 q` binary gates for `evalMod q w θ` and at most `16 * f * Nat.clog 2 q`
   binary gates for `evalModRange q w θ lo hi` (with zero dependence on the magnitudes of `w` and
   `θ`).
3. **Unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` simulation
   (`ThresholdModOp`, `thresholdModSignature`, `complexity_le_thresholdMod_totalFanIn`):**
   Simulates unbounded-depth circuits over symmetric, weight-`W` threshold, and modulus-`≤ Q`
   unbounded-weight modular gates with multiplicative total-fan-in overhead
   `14 * max (Nat.log 2 W + 1) (Nat.clog 2 Q)`.

The curried computable evaluators `evalLTF` (non-strict `θ ≤ ∑`) and `evalSym` (indexed by a
finite Hamming-weight table `Fin (k + 1) → Bool`) are defined here rather than reusing
`Cslib.Circuits.Boolean.IntLTF.eval` (`CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold`,
which bundles parameters into a structure and carries heavier Turing-machine encoding public
imports), `Cslib.Circuits.Boolean.IntThreshold.interpretation`
(`CslibFrontier.Computability.Circuit.Boolean.IntThreshold`, which uses strict inequality
`bias < ∑`), or `CslibFrontier.Computability.Circuit.Boolean.SymmetricNC1` (which indexes symmetric
functions by `ℕ → Bool`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.ltfBitWidth`: explicit `O(f log (f + 2))` bit-width
  bound `f * (Nat.log 2 (f + 1) + 1)` satisfying `(f + 1).factorial ≤ 2 ^ ltfBitWidth f`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalSym`: arbitrary symmetric Boolean gate specified by
  its Hamming-weight table `h : Fin (k + 1) → Bool`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalLTF`: integer-weight linear threshold gate
  `y ↦ decide (θ ≤ ∑ i, if y i then w i else 0)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalETHR`: integer-weight exact threshold gate
  `y ↦ decide ((∑ i, if y i then w i else 0) = θ)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.realLtfGateCost`: per-gate `B₂` simulation cost for
  arbitrary real-weight threshold gates via `ltfBitWidth`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalMod`: unbounded-weight modular threshold gate
  `MOD_{q, ∞}` testing `(∑ i, if x i then w i else 0) ≡ θ [ZMOD q]`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalModRange`: unbounded-weight modular range gate
  testing `(((∑ i, if x i then w i else 0) - θ) % q).toNat ∈ [lo, hi)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.ThresholdModOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdModSignature`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdModInterpretation`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdModScale`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdModGateCost`: signature, semantics, and
  per-gate simulation cost for unbounded-depth
  `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` circuits.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalSym_lt`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalLTF_le_popcount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalETHR_le_popcount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalLTF_lt`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalETHR_lt`: `B₂` gate-count bounds
  for symmetric gates and integer-weight linear and exact threshold gates (charging six gates
  per set coefficient bit plus the total-weight bit width, and specializing to bounded-weight
  gates).
* `Cslib.Circuits.Boolean.WeightedThreshold.complexity_ltfEval_lt`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_ltfEval_le`: sharp `B₂` gate-count bounds
  for arbitrary real-weight `LTF` gates.
* `Cslib.Circuits.Boolean.WeightedThreshold.fullInterpretation_simulatesWithCost_weightedThreshold`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_le_weightedThreshold_totalFanIn`:
  unbounded-depth real-weight `LTF` simulation and total-fan-in compilation bound.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalMod_eq_evalModRange`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_modRange_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_mod_le`: `B₂` gate-count bounds with
  explicit constants for `evalModRange` and `evalMod` with arbitrary unbounded integer weights.
* `Cslib.Circuits.Boolean.WeightedThreshold.fullInterpretation_simulatesWithCost_thresholdMod`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_le_thresholdMod_totalFanIn`:
  unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` simulation and
  total-fan-in compilation bound.

## References

* [S. Muroga, *Threshold Logic and Its Applications*, Section 9.3.2][Muroga1971]
-/

public section

open Finset Cslib.Circuits Cslib.Circuits.Boolean.BitListSynthesis

namespace Cslib.Circuits.Boolean.WeightedThreshold

private abbrev B2 : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2)

private abbrev BFun (n : ℕ) : Type := (Fin n → Bool) → Bool

/-! ### Bit-width, gate definitions, and elementary `B₂` synthesis helpers -/

/-- Explicit `O(f log (f + 2))` bit-width bound `f * (Nat.log 2 (f + 1) + 1)` satisfying
`(f + 1).factorial ≤ 2 ^ ltfBitWidth f`. -/
@[expose]
def ltfBitWidth (f : ℕ) : ℕ :=
  f * (Nat.log 2 (f + 1) + 1)

/-- Arbitrary symmetric Boolean gate specified by its Hamming-weight table
`h : Fin (k + 1) → Bool`. -/
@[expose]
def evalSym {k : ℕ} (h : Fin (k + 1) → Bool) (y : BitString k) : Bool :=
  h ⟨BitString.weight y, Nat.lt_succ_of_le (BitString.weight_le_length y)⟩

/-- Integer-weight linear threshold gate `y ↦ decide (θ ≤ ∑ i, if y i then w i else 0)`. -/
@[expose]
def evalLTF {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) (y : BitString f) : Bool :=
  decide (θ ≤ ∑ i : Fin f, if y i then w i else 0)

/-- Integer-weight exact threshold gate `y ↦ decide ((∑ i, if y i then w i else 0) = θ)`. -/
@[expose]
def evalETHR {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) (y : BitString f) : Bool :=
  decide ((∑ i : Fin f, if y i then w i else 0) = θ)

private theorem ha_spec (a b : Bool) :
    b2n (xor a b) + 2 * b2n (a && b) = b2n a + b2n b := by
  cases a <;> cases b <;> decide

private theorem full_unary {n : ℕ} {s : Set (BFun n)} {f : BFun n} (hf : f ∈ s)
    (op : Bool → Bool) :
    Synthesis B2 s {fun x => op (f x)} 1 :=
  full_bin_mem hf hf (fun a _ => op a)

private theorem complexity_zero_arity_le (g : BitString 0 → Bool) :
    complexity B2 (single g) ≤ 1 := by
  have heq : g = fun _ : BitString 0 => g Fin.elim0 := by
    funext x
    exact congrArg g (Subsingleton.elim x Fin.elim0)
  rw [heq]
  exact (Synthesis.full_const (k := 2) (s := inputs 0) (g Fin.elim0)).complexity_le

private theorem program_cost_linear {σ : Signature} {n g : ℕ} (p : Program σ n g) (a : ℕ) :
    p.cost (fun op => a * σ.Arity op + 1) = a * p.cost σ.Arity + g := by
  induction p with
  | empty => simp only [Program.cost_empty, mul_zero, add_zero]
  | gate q line ih =>
    simp only [Program.cost_gate, ih]
    ring

private theorem synthesis_cmpGeAux {n : ℕ} :
    ∀ (bits : List (BFun n)) (t : ℕ) (carry : BFun n) {s : Set (BFun n)},
      carry ∈ s → listSet bits ⊆ s → t < 2 ^ bits.length →
      Synthesis B2 s
        {fun x => decide (2 * t + 1 ≤ 2 * bitsListVal bits x + b2n (carry x))}
        bits.length
  | [], t, carry, s, hcarry, _, ht => by
    obtain rfl : t = 0 := by
      simp only [List.length_nil, pow_zero] at ht
      omega
    refine (Synthesis.of_mem hcarry).mono Set.Subset.rfl ?_ le_rfl
    rintro _ rfl
    have heq :
        (fun x => decide (2 * 0 + 1 ≤ 2 * bitsListVal [] x + b2n (carry x))) = carry := by
      funext x
      simp only [bitsListVal, b2n]
      cases carry x <;> rfl
    rw [heq]
    exact Set.mem_singleton _
  | b :: rest, t, carry, s, hcarry, hbits, ht => by
    have hb : b ∈ s := hbits (List.mem_cons_self ..)
    have hrest : listSet rest ⊆ s := fun f hf => hbits (List.mem_cons_of_mem b hf)
    have ht' : t / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, pow_succ] at ht
      omega
    let op : Bool → Bool → Bool := if t % 2 = 0 then or else and
    let carry' : BFun n := fun x => op (b x) (carry x)
    have hstep : Synthesis B2 s {carry'} 1 := full_bin_mem hb hcarry op
    have hrec := synthesis_cmpGeAux rest (t / 2) carry' (s := s ∪ {carry'})
      (Set.mem_union_right _ rfl) (fun f hf => Set.mem_union_left _ (hrest hf)) ht'
    refine (hstep.trans hrec).mono Set.Subset.rfl ?_ (by simp only [List.length_cons]; omega)
    rintro _ rfl
    have heq :
        (fun x => decide (2 * t + 1 ≤ 2 * bitsListVal (b :: rest) x + b2n (carry x))) =
        (fun x => decide (2 * (t / 2) + 1 ≤ 2 * bitsListVal rest x + b2n (carry' x))) := by
      funext x
      simp only [bitsListVal, carry', op]
      rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h0 | h1
      · simp only [h0, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (b x) with hbx | hbx <;>
          rcases Bool.eq_false_or_eq_true (carry x) with hcx | hcx <;>
          simp only [hbx, hcx, b2n, ↓reduceIte, Bool.false_eq_true, Bool.true_or, Bool.false_or,
            decide_eq_decide] <;> omega
      · simp only [h1, one_ne_zero, ↓reduceIte]
        rcases Bool.eq_false_or_eq_true (b x) with hbx | hbx <;>
          rcases Bool.eq_false_or_eq_true (carry x) with hcx | hcx <;>
          simp only [hbx, hcx, b2n, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.false_and,
            decide_eq_decide] <;> omega
    rw [heq]
    exact Set.mem_singleton _

/-- One-gate-per-bit little-endian `≥` comparator against a compile-time constant `t`. -/
private theorem synthesis_cmpGe {n : ℕ} (bits : List (BFun n)) (t : ℕ)
    {s : Set (BFun n)} (hT : (fun _ => true) ∈ s) (hbits : listSet bits ⊆ s)
    (ht : t < 2 ^ bits.length) :
    Synthesis B2 s {fun x => decide (t ≤ bitsListVal bits x)} bits.length := by
  refine (synthesis_cmpGeAux bits t (fun _ => true) hT hbits ht).mono Set.Subset.rfl ?_ le_rfl
  rintro _ rfl
  have heq : (fun x => decide (t ≤ bitsListVal bits x)) =
      (fun x => decide (2 * t + 1 ≤ 2 * bitsListVal bits x + b2n true)) := by
    funext x
    simp only [b2n, ↓reduceIte, decide_eq_decide]
    omega
  rw [heq]
  exact Set.mem_singleton _

/-! ### Classical Wallace/Dadda column compression and Shannon multiplexer tree -/

private def colSum {n : ℕ} (col : List (BFun n)) (x : Fin n → Bool) : ℕ :=
  (col.map fun f => b2n (f x)).sum

private def colsVal {n : ℕ} : List (List (BFun n)) → (Fin n → Bool) → ℕ
  | [], _ => 0
  | col :: rest, x => colSum col x + 2 * colsVal rest x

private def colsSet {n : ℕ} (cols : List (List (BFun n))) : Set (BFun n) :=
  {f | ∃ col ∈ cols, f ∈ col}

private def totalBits {n : ℕ} (cols : List (List (BFun n))) : ℕ :=
  (cols.map List.length).sum

private theorem colSum_append {n : ℕ} (a b : List (BFun n)) (x : Fin n → Bool) :
    colSum (a ++ b) x = colSum a x + colSum b x := by
  simp only [colSum, List.map_append, List.sum_append]

private theorem synthesis_reduceCol_aux {n : ℕ} :
    ∀ (m : ℕ) (col : List (BFun n)) {s : Set (BFun n)},
      col.length ≤ m → (fun _ => false) ∈ s → listSet col ⊆ s →
      ∃ (out : BFun n) (carries : List (BFun n)) (cost : ℕ),
        (∀ x, b2n (out x) + 2 * colSum carries x = colSum col x) ∧
        cost + 5 * carries.length + (if col = [] then 0 else 3) ≤ 5 * col.length ∧
        Synthesis B2 s ({out} ∪ listSet carries) cost
  | _, [], _, _, hF, _ =>
    ⟨fun _ => false, [], 0,
      fun _ => by simp only [b2n, Bool.false_eq_true, ↓reduceIte, colSum, List.map_nil,
        List.sum_nil, mul_zero, add_zero],
      by simp only [List.length_nil, ↓reduceIte, mul_zero, add_zero, le_rfl],
      (Synthesis.of_mem hF).mono Set.Subset.rfl
        (Set.union_subset Set.Subset.rfl
          (by simp only [listSet, List.not_mem_nil, Set.ofPred_false, Set.empty_subset])) le_rfl⟩
  | _, [a], _, _, _, hcol =>
    ⟨a, [], 0,
      fun x => by simp only [colSum, List.map_nil, List.sum_nil, mul_zero, add_zero,
        List.map_cons, List.sum_cons],
      by simp only [List.length_nil, List.cons_ne_nil, ↓reduceIte, List.length_singleton]; omega,
      (Synthesis.of_mem (hcol (List.mem_cons_self ..))).mono Set.Subset.rfl
        (Set.union_subset Set.Subset.rfl
          (by simp only [listSet, List.not_mem_nil, Set.ofPred_false, Set.empty_subset])) le_rfl⟩
  | _, [a, b], _, _, _, hcol => by
    have ha : a ∈ _ := hcol (List.mem_cons_self ..)
    have hb : b ∈ _ := hcol (List.mem_cons_of_mem a (List.mem_cons_self ..))
    refine ⟨fun x => xor (a x) (b x), [fun x => a x && b x], 2, fun x => ?_,
      by simp only [List.length_cons, List.length_nil, List.cons_ne_nil, ↓reduceIte]; omega, ?_⟩
    · simp only [colSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact ha_spec (a x) (b x)
    · refine ((full_bin_mem ha hb xor).union (full_bin_mem ha hb and)).mono Set.Subset.rfl ?_
        le_rfl
      rintro g (rfl | hmem)
      · exact Set.mem_union_left _ rfl
      · simp only [listSet, List.mem_singleton, Set.mem_ofPred_eq] at hmem
        exact Set.mem_union_right _ hmem
  | m + 1, a :: b :: c :: rest, s, hlen, hF, hcol => by
    have hfa := synthesis_fullAdder (hcol (List.mem_cons_self ..))
      (hcol (List.mem_cons_of_mem a (List.mem_cons_self ..)))
      (hcol (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_self ..))))
    let sm : BFun n := fun x => faSum (a x) (b x) (c x)
    let cy : BFun n := fun x => faCarry (a x) (b x) (c x)
    have hcol' : listSet (sm :: rest) ⊆ s ∪ ({sm} ∪ {cy}) := by
      rintro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact Set.mem_union_right _ (Set.mem_union_left _ rfl)
      · exact Set.mem_union_left _
          (hcol (List.mem_cons_of_mem a (List.mem_cons_of_mem b (List.mem_cons_of_mem c hmem))))
    obtain ⟨out, carries', cost', hval', hcost', hsyn'⟩ :=
      synthesis_reduceCol_aux m (sm :: rest) (by simp only [List.length_cons] at hlen ⊢; omega)
        (Set.mem_union_left _ hF) hcol'
    refine ⟨out, cy :: carries', 5 + cost', fun x => ?_,
      by simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons] at hcost' ⊢; omega, ?_⟩
    · have hv := hval' x
      have hfa_eq := fa_spec (a x) (b x) (c x)
      simp only [colSum, List.map_cons, List.sum_cons] at hv ⊢
      change b2n (sm x) + 2 * b2n (cy x) = b2n (a x) + b2n (b x) + b2n (c x) at hfa_eq
      linarith
    · refine (hfa.comp hsyn').mono Set.Subset.rfl ?_ le_rfl
      rintro g (rfl | hmem)
      · exact Set.mem_union_right _ (Set.mem_union_left _ rfl)
      · rcases List.mem_cons.mp hmem with rfl | hrest'
        · exact Set.mem_union_left _ (Set.mem_union_right _ rfl)
        · exact Set.mem_union_right _ (Set.mem_union_right _ hrest')

private def addCarries {n : ℕ} (carries : List (BFun n)) :
    List (List (BFun n)) → List (List (BFun n))
  | [] => if carries = [] then [] else [carries]
  | c :: rest => (carries ++ c) :: rest

private theorem totalBits_addCarries {n : ℕ} (carries : List (BFun n))
    (rest : List (List (BFun n))) :
    totalBits (addCarries carries rest) = carries.length + totalBits rest := by
  cases rest with
  | nil =>
    simp only [addCarries, totalBits, List.map_nil, List.sum_nil, add_zero]
    split_ifs with h
    · subst h
      rfl
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  | cons c rs =>
    simp only [addCarries, totalBits, List.map_cons, List.sum_cons, List.length_append, add_assoc]

private theorem colsVal_addCarries {n : ℕ} (carries : List (BFun n))
    (rest : List (List (BFun n))) (x : Fin n → Bool) :
    colsVal (addCarries carries rest) x = colSum carries x + colsVal rest x := by
  cases rest with
  | nil =>
    simp only [addCarries, colsVal, add_zero]
    split_ifs with h
    · subst h
      simp only [colSum, List.map_nil, List.sum_nil, colsVal]
    · simp only [colsVal, mul_zero, add_zero]
  | cons c rs =>
    simp only [addCarries, colsVal, colSum_append, add_assoc]

private theorem colsSet_addCarries_subset {n : ℕ} (carries : List (BFun n))
    (rest : List (List (BFun n))) :
    colsSet (addCarries carries rest) ⊆ listSet carries ∪ colsSet rest := by
  rintro g ⟨col, hcol, hgm⟩
  cases rest with
  | nil =>
    simp only [addCarries] at hcol
    split_ifs at hcol
    · cases hcol
    · exact Set.mem_union_left _ (List.mem_singleton.mp hcol ▸ hgm)
  | cons c rs =>
    rcases List.mem_cons.mp hcol with rfl | hrs
    · exact (List.mem_append.mp hgm).imp id fun h2 => ⟨c, List.mem_cons_self .., h2⟩
    · exact Set.mem_union_right _ ⟨col, List.mem_cons_of_mem c hrs, hgm⟩

private theorem length_addCarries_le {n : ℕ} (carries : List (BFun n))
    (rest : List (List (BFun n))) :
    (addCarries carries rest).length ≤ rest.length + 1 := by
  cases rest with
  | nil =>
    simp only [addCarries, List.length_nil, zero_add]
    split_ifs <;> simp only [List.length_nil, List.length_singleton, zero_le, le_rfl]
  | cons c rs =>
    simp only [addCarries, List.length_cons]
    omega

private theorem synthesis_compressAll_aux {n : ℕ} :
    ∀ (N : ℕ) (cols : List (List (BFun n))) {s : Set (BFun n)},
      2 * totalBits cols + cols.length ≤ N →
      (fun _ => false) ∈ s → colsSet cols ⊆ s →
      ∃ (bits : List (BFun n)) (cost : ℕ),
        (∀ x, bitsListVal bits x = colsVal cols x) ∧
        cost + (if totalBits cols = 0 then 0 else 3) ≤ 5 * totalBits cols ∧
        Synthesis B2 s (listSet bits) cost
  | _, [], _, _, _, _ =>
    ⟨[], 0, fun _ => rfl, by simp only [totalBits, List.map_nil, List.sum_nil, ↓reduceIte,
      mul_zero, add_zero, le_rfl],
      Synthesis.of_subset (by simp only [listSet, List.not_mem_nil, Set.ofPred_false,
        Set.empty_subset])⟩
  | N + 1, c :: rest, s, hN, hF, hcols => by
    have hrest_sub : colsSet rest ⊆ s := fun g ⟨col, hcol, hg⟩ =>
      hcols ⟨col, List.mem_cons_of_mem c hcol, hg⟩
    by_cases hc_nil : c = []
    · subst hc_nil
      have htb : totalBits ([] :: rest) = totalBits rest := by
        simp only [totalBits, List.map_cons, List.length_nil, List.sum_cons, zero_add]
      obtain ⟨bits', cost', hval', hcost', hsyn'⟩ :=
        synthesis_compressAll_aux N rest
          (by
            rw [htb, List.length_cons] at hN
            omega) hF hrest_sub
      refine ⟨(fun _ => false) :: bits', cost', fun x => ?_, by rwa [htb], ?_⟩
      · simp only [bitsListVal, b2n, Bool.false_eq_true, ↓reduceIte, zero_add, hval' x, colsVal,
          colSum, List.map_nil, List.sum_nil]
      · refine ((Synthesis.of_mem hF).union hsyn').mono Set.Subset.rfl ?_ (by omega)
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact Set.mem_union_left _ rfl
        · exact Set.mem_union_right _ hmem
    · obtain ⟨out, carries, cost₁, hval₁, hcost₁, hsyn₁⟩ :=
        synthesis_reduceCol_aux c.length c le_rfl hF
          (fun g hg => hcols ⟨c, List.mem_cons_self .., hg⟩)
      simp only [hc_nil, ↓reduceIte] at hcost₁
      have hc_pos : 1 ≤ c.length := List.length_pos_of_ne_nil hc_nil
      let cols' := addCarries carries rest
      have htb_c : totalBits (c :: rest) = c.length + totalBits rest := by
        simp only [totalBits, List.map_cons, List.sum_cons]
      have htb' : totalBits cols' = carries.length + totalBits rest :=
        totalBits_addCarries carries rest
      have hlen' : cols'.length ≤ rest.length + 1 := length_addCarries_le carries rest
      have hcols'_sub : colsSet cols' ⊆ s ∪ ({out} ∪ listSet carries) := fun g hg =>
        (colsSet_addCarries_subset carries rest hg).elim
          (fun h1 => Set.mem_union_right _ (Set.mem_union_right _ h1))
          (fun h2 => Set.mem_union_left _ (hrest_sub h2))
      obtain ⟨bits', cost₂, hval₂, hcost₂, hsyn₂⟩ :=
        synthesis_compressAll_aux N cols'
          (by
            rw [htb_c, List.length_cons] at hN
            omega) (Set.mem_union_left _ hF) hcols'_sub
      refine ⟨out :: bits', cost₁ + cost₂, fun x => ?_, ?_, ?_⟩
      · simp only [bitsListVal, hval₂ x, cols', colsVal_addCarries, colsVal]
        linarith [hval₁ x]
      · simp only [show totalBits (c :: rest) ≠ 0 by omega, ↓reduceIte]
        split_ifs at hcost₂ <;> omega
      · refine (hsyn₁.comp hsyn₂).mono Set.Subset.rfl ?_ le_rfl
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hmem
        · exact Set.mem_union_left _ (Set.mem_union_left _ rfl)
        · exact Set.mem_union_right _ hmem

private theorem bitsListVal_append_replicate_false {n : ℕ} (bits : List (BFun n)) (m : ℕ)
    (x : Fin n → Bool) :
    bitsListVal (bits ++ List.replicate m (fun _ => false)) x = bitsListVal bits x := by
  induction bits with
  | nil =>
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [List.nil_append, List.replicate_succ, bitsListVal, b2n, Bool.false_eq_true,
        ↓reduceIte, zero_add] at ih ⊢
      omega
  | cons b rest ih =>
    simp only [List.cons_append, bitsListVal, ih]

private theorem bitsListVal_take_of_lt {n : ℕ} :
    ∀ (L : ℕ) (bits : List (BFun n)) (x : Fin n → Bool),
      bitsListVal bits x < 2 ^ L → bitsListVal (bits.take L) x = bitsListVal bits x
  | 0, bits, x, hlt => by
    simp only [pow_zero] at hlt
    simp only [List.take_zero, bitsListVal]
    omega
  | L + 1, [], _, _ => rfl
  | L + 1, b :: rest, x, hlt => by
    simp only [bitsListVal, pow_succ] at hlt
    have hrest : bitsListVal rest x < 2 ^ L := by omega
    simp only [List.take_succ_cons, bitsListVal, bitsListVal_take_of_lt L rest x hrest]

private def padTake {n : ℕ} (L : ℕ) (bits : List (BFun n)) : List (BFun n) :=
  bits.take L ++ List.replicate (L - bits.length) (fun _ => false)

private theorem padTake_length {n : ℕ} (L : ℕ) (bits : List (BFun n)) :
    (padTake L bits).length = L := by
  simp only [padTake, List.length_append, List.length_take, List.length_replicate]
  omega

private theorem padTake_subset {n : ℕ} {s : Set (BFun n)} (L : ℕ) (bits : List (BFun n))
    (hF : (fun _ => false) ∈ s) (hbits : listSet bits ⊆ s) :
    listSet (padTake L bits) ⊆ s := by
  intro g hg
  simp only [padTake, listSet, Set.mem_ofPred_eq, List.mem_append, List.mem_replicate] at hg
  rcases hg with htake | ⟨_, rfl⟩
  · exact hbits (List.mem_of_mem_take htake)
  · exact hF

private theorem bitsListVal_padTake {n : ℕ} (L : ℕ) (bits : List (BFun n)) (x : Fin n → Bool)
    (hlt : bitsListVal bits x < 2 ^ L) :
    bitsListVal (padTake L bits) x = bitsListVal bits x := by
  rw [padTake, bitsListVal_append_replicate_false, bitsListVal_take_of_lt L bits x hlt]

/-- Shannon multiplexer tree over `sel` with 1-bit leaf functions from `{false, true, s₀, !s₀}`. -/
private theorem synthesis_muxTree {n : ℕ} :
    ∀ (sel : List (BFun n)) (s₀ : BFun n) (tbl : Bool → ℕ → Bool) {s : Set (BFun n)},
      (fun _ => false) ∈ s → (fun _ => true) ∈ s → s₀ ∈ s → (fun x => !(s₀ x)) ∈ s →
      listSet sel ⊆ s →
      Synthesis B2 s {fun x => tbl (s₀ x) (bitsListVal sel x)} (3 * (2 ^ sel.length - 1))
  | [], s₀, tbl, s, hF, hT, hs₀, hns₀, _ => by
    have hmem : (fun x => tbl (s₀ x) (bitsListVal [] x)) ∈ s := by
      cases h0 : tbl false 0 <;> cases h1 : tbl true 0
      · convert hF using 1
        funext x
        cases s₀ x <;> simp only [bitsListVal, h0, h1]
      · convert hs₀ using 1
        funext x
        cases s₀ x <;> simp only [bitsListVal, h0, h1]
      · convert hns₀ using 1
        funext x
        cases s₀ x <;> simp only [bitsListVal, h0, h1, Bool.not_false, Bool.not_true]
      · convert hT using 1
        funext x
        cases s₀ x <;> simp only [bitsListVal, h0, h1]
    exact (Synthesis.of_mem hmem).mono Set.Subset.rfl Set.Subset.rfl (by simp only [List.length_nil,
      pow_zero, Nat.sub_self, mul_zero, le_rfl])
  | b :: rest, s₀, tbl, s, hF, hT, hs₀, hns₀, hsel => by
    have hb : b ∈ s := hsel (List.mem_cons_self ..)
    have hrest : listSet rest ⊆ s := fun g hg => hsel (List.mem_cons_of_mem b hg)
    let lo : BFun n := fun x => tbl (s₀ x) (2 * bitsListVal rest x)
    let hi : BFun n := fun x => tbl (s₀ x) (1 + 2 * bitsListVal rest x)
    have hlo : Synthesis B2 s {lo} (3 * (2 ^ rest.length - 1)) :=
      synthesis_muxTree rest s₀ (fun a m => tbl a (2 * m)) hF hT hs₀ hns₀ hrest
    have hhi : Synthesis B2 s {hi} (3 * (2 ^ rest.length - 1)) :=
      synthesis_muxTree rest s₀ (fun a m => tbl a (1 + 2 * m)) hF hT hs₀ hns₀ hrest
    have hmux : Synthesis B2 (s ∪ ({lo} ∪ {hi}))
        {fun x => if b x then hi x else lo x} 3 :=
      synthesis_mux (Set.mem_union_left _ hb)
        (Set.mem_union_right _ (Set.mem_union_left _ rfl))
        (Set.mem_union_right _ (Set.mem_union_right _ rfl))
    refine ((hlo.union hhi).trans hmux).mono Set.Subset.rfl ?_ ?_
    · rintro _ rfl
      have heq : (fun x => tbl (s₀ x) (bitsListVal (b :: rest) x)) =
          (fun x => if b x then hi x else lo x) := by
        funext x
        simp only [bitsListVal, b2n, hi, lo]
        cases b x <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add]
      rw [heq]
      exact Set.mem_singleton _
    · have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
      simp only [List.length_cons, pow_succ]
      omega

private theorem exists_b2_of_pos_bound {f a B : ℕ} {g : BitString f → Bool}
    (hpos : 1 ≤ f → complexity B2 (single g) ≤ a) (haB : a ≤ B) :
    ∃ c : Circuit (fullSignature 2 Bool) f 1, c.Computes B2 (single g) ∧ c.size ≤ B + 1 := by
  have hcomp : complexity B2 (single g) ≤ max 1 a := by
    rcases Nat.eq_zero_or_pos f with rfl | hf
    · exact (complexity_zero_arity_le g).trans (le_max_left _ _)
    · exact (hpos hf).trans (le_max_right _ _)
  obtain ⟨c, hc, hs⟩ := complexity_le_iff.mp hcomp
  exact ⟨c, hc, hs.trans (by omega)⟩

/-- **Sharp `B₂` compilation of an arbitrary symmetric Boolean gate (`1 ≤ k`).**
Every `k`-input (`1 ≤ k`) symmetric Boolean function `evalSym h` compiles to strictly fewer than
`8 * k` binary full-basis gates. -/
theorem complexity_evalSym_lt {k : ℕ} (hk : 1 ≤ k) (h : Fin (k + 1) → Bool) :
    complexity (fullInterpretation (k := 2)) (single (evalSym h)) < 8 * k := by
  by_cases hk1 : k = 1
  · subst hk1
    let g1 : Bool → Bool := fun b => h ⟨b2n b, by cases b <;> decide⟩
    have heq : evalSym h = fun y : BitString 1 => g1 (y 0) := funext fun y => by
      simp only [evalSym, g1, BitString.weight_eq_sum_toNat, Fin.sum_univ_one]
      rcases Bool.eq_false_or_eq_true (y 0) with hy | hy <;>
        simp only [hy, Bool.toNat_false, Bool.toNat_true, b2n, Bool.false_eq_true, ↓reduceIte]
    exact heq ▸ ((full_unary (n := 1) (s := inputs 1)
      (show (fun y : BitString 1 => y 0) ∈ inputs 1 from ⟨0, rfl⟩) g1).complexity_le).trans_lt
      (by omega)
  · set L := Nat.clog 2 (k + 1)
    have hL2 : 2 ≤ L :=
      Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega))
    have hpow_le_k : 2 ^ (L - 1) ≤ k :=
      Nat.le_of_lt_succ ((Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega : L - 1 < L))
    let cF : BFun k := fun _ => false
    let cT : BFun k := fun _ => true
    let col0 : List (BFun k) := (List.finRange k).map fun i y => y i
    have htb : totalBits [col0] = k := by
      simp only [totalBits, col0, List.map_cons, List.map_nil, List.length_map,
        List.length_finRange, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨rawBits, cost₁, hval₁, hcost₁, hsyn₁⟩ :=
      synthesis_compressAll_aux (2 * totalBits [col0] + 1) [col0]
        (s := inputs k ∪ ({cF} ∪ {cT})) le_rfl
        (Set.mem_union_right _ (Set.mem_union_left _ rfl)) (by
          rintro g ⟨col, hcol, hg⟩
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_singleton.mp hcol ▸ hg)
          exact Set.mem_union_left _ ⟨i, rfl⟩)
    have hbits_val (y : BitString k) : bitsListVal (padTake L rawBits) y = BitString.weight y := by
      have hcol : colsVal [col0] y = BitString.weight y := by
        rw [colsVal, colsVal, mul_zero, add_zero, BitString.weight_eq_sum_toNat, Fin.sum_univ_def,
          colSum, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun i _ => by
          dsimp only [Function.comp_apply]
          cases y i <;> rfl)
      have hlt : bitsListVal rawBits y < 2 ^ L := by
        rw [hval₁ y, hcol]
        exact (Nat.lt_succ_of_le (BitString.weight_le_length y)).trans_le
          (Nat.le_pow_clog one_lt_two (k + 1))
      rw [bitsListVal_padTake L rawBits y hlt, hval₁ y, hcol]
    have hbits_len : (padTake L rawBits).length = L := padTake_length L rawBits
    cases hbits_eq : padTake L rawBits with
    | nil =>
      rw [hbits_eq, List.length_nil] at hbits_len
      omega
    | cons s₀ rest =>
      let s₁ := inputs k ∪ (({cF} ∪ {cT}) ∪ listSet rawBits)
      have hF₁ : cF ∈ s₁ := Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl))
      have hbits_sub₁ : listSet (padTake L rawBits) ⊆ s₁ :=
        padTake_subset L rawBits hF₁ (fun g hg => Set.mem_union_right _ (Set.mem_union_right _ hg))
      have hs₀_mem : s₀ ∈ s₁ := hbits_sub₁ (hbits_eq ▸ List.mem_cons_self ..)
      let tbl : Bool → ℕ → Bool := fun a m =>
        if hlt : b2n a + 2 * m < k + 1 then h ⟨b2n a + 2 * m, hlt⟩ else false
      have hmux := synthesis_muxTree rest s₀ tbl (s := s₁ ∪ {fun x => !(s₀ x)})
        (Set.mem_union_left _ hF₁)
        (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_left _
          (Set.mem_union_right _ rfl))))
        (Set.mem_union_left _ hs₀_mem) (Set.mem_union_right _ rfl)
        (fun g hg => Set.mem_union_left _ (hbits_sub₁ (hbits_eq ▸ List.mem_cons_of_mem s₀ hg)))
      have htot : Synthesis B2 (inputs k) {evalSym h}
          (2 + cost₁ + (1 + 3 * (2 ^ rest.length - 1))) := by
        refine ((((Synthesis.full_const false).union (Synthesis.full_const true)).comp hsyn₁).trans
          ((full_unary hs₀_mem not).trans hmux)).mono Set.Subset.rfl ?_ le_rfl
        rintro _ rfl
        have heq : evalSym h = fun x => tbl (s₀ x) (bitsListVal rest x) := funext fun x => by
          have hwt : b2n (s₀ x) + 2 * bitsListVal rest x = BitString.weight x := by
            simpa only [hbits_eq, bitsListVal] using hbits_val x
          simp only [tbl, hwt, Nat.lt_succ_of_le (BitString.weight_le_length x), ↓reduceDIte,
            evalSym]
        exact heq ▸ Set.mem_singleton _
      rw [htb, ite_eq_right (by omega : k ≠ 0)] at hcost₁
      rw [hbits_eq, List.length_cons] at hbits_len
      refine htot.complexity_le.trans_lt ?_
      rw [show rest.length = L - 1 by omega]
      omega

/-! ### Bounded-weight integer `LTF` and `ETHR` compilation -/

private theorem colsVal_buildCols {f : ℕ} (u : Fin f → ℕ) (z : Fin f → BFun f) :
    ∀ (B : ℕ) (x : BitString f), (∀ i, u i < 2 ^ B) →
      colsVal ((List.range B).map fun b =>
        ((List.finRange f).filter fun i => (u i).testBit b).map fun i => z i) x =
      ∑ i : Fin f, u i * b2n (z i x) := by
  have hcol (k : ℕ) (x : BitString f) :
      colSum (((List.finRange f).filter fun i => (u i).testBit k).map fun i => z i) x =
        ∑ i : Fin f, ((u i).testBit k).toNat * b2n (z i x) := by
    rw [colSum, List.map_map, ← List.sum_toFinset _ ((List.nodup_finRange f).filter _),
      List.toFinset_filter, List.toFinset_finRange, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases (u i).testBit k <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
      Bool.toNat_true, zero_mul, one_mul, Function.comp_apply]
  have haux (B : ℕ) : ∀ (offset : ℕ) (x : BitString f),
      colsVal ((List.range' offset B).map fun b =>
        ((List.finRange f).filter fun i => (u i).testBit b).map fun i => z i) x =
      ∑ i : Fin f,
        (∑ b ∈ Finset.range B, 2 ^ b * ((u i).testBit (offset + b)).toNat) * b2n (z i x) := by
    induction B with
    | zero =>
      intro offset x
      simp only [List.range'_zero, List.map_nil, colsVal, Finset.range_zero, Finset.sum_empty,
        zero_mul, Finset.sum_const_zero]
    | succ B ih =>
      intro offset x
      rw [List.range'_succ, List.map_cons, colsVal, hcol, ih (offset + 1) x, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ', add_zero, pow_zero, one_mul, add_mul, add_comm, ← mul_assoc,
        Finset.mul_sum]
      refine congrArg (· + _) (congrArg (· * b2n (z i x)) (Finset.sum_congr rfl fun b _ => ?_))
      rw [show offset + 1 + b = offset + (b + 1) by omega, pow_succ', mul_assoc]
  intro B x hu
  rw [List.range_eq_range', haux B 0 x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zero_add, ← Fin.sum_univ_eq_sum_range, Nat.sum_two_pow_mul_testBit (hu i)]

private theorem bitIndices_length_pos {m : ℕ} (hm : m ≠ 0) : 0 < m.bitIndices.length :=
  List.length_pos_of_ne_nil fun hnil => hm
    (by simpa only [hnil, List.map_nil, List.sum_nil] using (Nat.sum_map_two_pow_bitIndices m).symm)

private theorem synthesis_literals {f : ℕ} (w : Fin f → ℤ) :
    Synthesis B2 (inputs f) (Set.range fun i y => if w i < 0 then !(y i) else y i)
      (∑ i : Fin f, (w i).natAbs.bitIndices.length) := by
  refine Synthesis.family _ _ fun i => ?_
  have hi : (fun y : BitString f => y i) ∈ inputs f := ⟨i, rfl⟩
  by_cases h : w i < 0
  · simp only [h, ↓reduceIte]
    exact (full_unary hi not).mono Set.Subset.rfl Set.Subset.rfl
      (bitIndices_length_pos (Int.natAbs_ne_zero.mpr h.ne))
  · simp only [h, ↓reduceIte]
    exact (Synthesis.of_mem hi).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)

private theorem shifted_sum_eq {f : ℕ} (w : Fin f → ℤ) (y : BitString f) :
    (∑ i : Fin f, if y i then w i else 0) +
        ((∑ i : Fin f, if w i < 0 then (w i).natAbs else 0 : ℕ) : ℤ) =
      ((∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i) : ℕ) : ℤ) := by
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hwi : w i < 0
  · have habs : |w i| = -w i := abs_of_neg hwi
    cases y i <;>
      simp only [hwi, ↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, b2n,
        Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, habs] <;> ring
  · have habs : |w i| = w i := abs_of_nonneg (not_lt.mp hwi)
    cases y i <;>
      simp only [hwi, ↓reduceIte, Bool.false_eq_true, b2n, Nat.cast_zero, Nat.cast_one,
        mul_zero, mul_one, habs, add_zero]

private theorem weightedSum_lt_two_pow {f : ℕ} (w : Fin f → ℤ) (y : BitString f) :
    (∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i)) <
      2 ^ (Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1) := by
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_)
    (Nat.lt_pow_succ_log_self one_lt_two _)
  exact (Nat.mul_le_mul_left _ (by unfold b2n; split_ifs <;> omega)).trans_eq (mul_one _)

private theorem synthesis_weightedSumBits {f : ℕ} (w : Fin f → ℤ) (hnonzero : ∃ i, w i ≠ 0) :
    let M := Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1
    let S : BitString f → ℕ := fun y =>
      ∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i)
    ∃ (bits : List (BFun f)) (cost : ℕ),
      bits.length = M ∧
      (∀ y, bitsListVal bits y = S y) ∧
      cost + 1 ≤ 6 * ∑ i : Fin f, (w i).natAbs.bitIndices.length ∧
      Synthesis B2 (inputs f) (({fun _ => false} ∪ {fun _ => true}) ∪ listSet bits) cost := by
  intro M S
  have hu_lt (i : Fin f) : (w i).natAbs < 2 ^ M :=
    lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j : Fin f => (w j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
      (Nat.lt_pow_succ_log_self one_lt_two _)
  let z : Fin f → BFun f := fun i y => if w i < 0 then !(y i) else y i
  let cols : List (List (BFun f)) := (List.range M).map fun b =>
    ((List.finRange f).filter fun i => ((w i).natAbs).testBit b).map fun i => z i
  have htb : totalBits cols = ∑ i : Fin f, (w i).natAbs.bitIndices.length := by
    dsimp only [totalBits, cols]
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    have hcol (b : ℕ) :
        (((List.finRange f).filter fun i => (w i).natAbs.testBit b).map z).length =
          ∑ i : Fin f, ((w i).natAbs.testBit b).toNat := by
      rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange f).filter _),
        List.toFinset_filter, List.toFinset_finRange, Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => by cases (w i).natAbs.testBit b <;> rfl
    simp only [Function.comp_apply, hcol]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Nat.sum_testBit_eq_length_bitIndices (hu_lt i)
  have htb_pos : 0 < totalBits cols := by
    obtain ⟨i, hi⟩ := hnonzero
    rw [htb]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨i, Finset.mem_univ _, bitIndices_length_pos (Int.natAbs_ne_zero.mpr hi)⟩
  obtain ⟨rawBits, cost₁, hval₁, hcost₁, hsyn₁⟩ :=
    synthesis_compressAll_aux (2 * totalBits cols + cols.length) cols
      (s := inputs f ∪ (({fun _ => false} ∪ {fun _ => true}) ∪ Set.range z)) le_rfl
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl))) (by
        rintro g ⟨col, hcol, hg⟩
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hcol
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
        exact Set.mem_union_right _ (Set.mem_union_right _ ⟨i, rfl⟩))
  refine ⟨padTake M rawBits, 2 + (∑ i : Fin f, (w i).natAbs.bitIndices.length) + cost₁,
    padTake_length M rawBits, fun y => ?_, ?_,
    ((((Synthesis.full_const false).union (Synthesis.full_const true)).union
      (synthesis_literals w)).comp hsyn₁).mono Set.Subset.rfl
      (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        (padTake_subset M rawBits
          (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ rfl)))
          Set.subset_union_right)) le_rfl⟩
  · have hraw : bitsListVal rawBits y = S y :=
      (hval₁ y).trans (colsVal_buildCols (fun i => (w i).natAbs) z M y hu_lt)
    rw [bitsListVal_padTake M rawBits y (hraw ▸ weightedSum_lt_two_pow w y), hraw]
  · rw [ite_eq_right htb_pos.ne', htb] at hcost₁
    omega

private theorem complexity_weightedCmp_le {f : ℕ} (w : Fin f → ℤ) (pred : ℕ → Bool)
    (hpred : ∀ (bits : List (BFun f)) {s : Set (BFun f)},
      bits.length = Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 →
      (fun _ => true) ∈ s → listSet bits ⊆ s →
      Synthesis B2 s {fun y => pred (bitsListVal bits y)} bits.length) :
    complexity B2
      (single fun y : BitString f =>
        pred (∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i))) ≤
      6 * (∑ i : Fin f, (w i).natAbs.bitIndices.length) +
        Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 := by
  by_cases hall : ∀ i, w i = 0
  · have hconst :
        (fun y : BitString f =>
          pred (∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i))) =
        fun _ => pred 0 := funext fun y =>
      congrArg pred (Finset.sum_eq_zero fun i _ => by simp only [hall i, Int.natAbs_zero, zero_mul])
    exact hconst ▸
      (Synthesis.full_const (k := 2) (s := inputs f) (pred 0)).complexity_le.trans (by omega)
  · push Not at hall
    obtain ⟨bits, cost₁, hlen, hval, hcost₁, hsyn₁⟩ := synthesis_weightedSumBits w hall
    refine ((hsyn₁.trans (hpred bits
      (s := inputs f ∪ (({fun _ => false} ∪ {fun _ => true}) ∪ listSet bits)) hlen
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
      (fun g hg => Set.mem_union_right _ (Set.mem_union_right _ hg)))).mono
      Set.Subset.rfl ?_ le_rfl).complexity_le.trans (by omega)
    rintro _ rfl
    exact (funext fun y => congrArg pred (hval y).symm : _ = _) ▸ Set.mem_singleton _

/-- Shifted-sum overflow/range bridge for `w : Fin f → ℤ`:
either every input has `θ < ∑ i, if y i then w i else 0`, or every input has
`(∑ i, if y i then w i else 0) < θ`, or there is a shifted natural threshold
`t < 2 ^ (Nat.log 2 (∑ i, (w i).natAbs) + 1)` with `(∑ i, if y i then w i else 0) - θ`
matching the shifted nonnegative sum minus `t`. -/
private theorem shifted_threshold_trichotomy {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) :
    (∀ y : BitString f, θ < ∑ i : Fin f, if y i then w i else 0) ∨
    (∀ y : BitString f, (∑ i : Fin f, if y i then w i else 0) < θ) ∨
    ∃ t : ℕ, t < 2 ^ (Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1) ∧
      ∀ y : BitString f,
        (∑ i : Fin f, if y i then w i else 0) - θ =
          ((∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i) : ℕ) : ℤ) - t := by
  set M := Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1
  set T : ℤ := θ + ((∑ i : Fin f, if w i < 0 then (w i).natAbs else 0 : ℕ) : ℤ)
  by_cases hneg : T < 0
  · exact Or.inl fun y => by
      have hsh := shifted_sum_eq w y
      have hnn : (0 : ℤ) ≤ ((∑ i : Fin f,
          (w i).natAbs * b2n (if w i < 0 then !(y i) else y i) : ℕ) : ℤ) := Nat.cast_nonneg _
      linarith
  · by_cases hbig : ((2 ^ M : ℕ) : ℤ) ≤ T
    · exact Or.inr (Or.inl fun y => by
        have hsh := shifted_sum_eq w y
        have hltZ : ((∑ i : Fin f,
            (w i).natAbs * b2n (if w i < 0 then !(y i) else y i) : ℕ) : ℤ) <
            ((2 ^ M : ℕ) : ℤ) := by
          exact_mod_cast weightedSum_lt_two_pow w y
        linarith)
    · have hTcast : ((T.toNat : ℕ) : ℤ) = T := Int.toNat_of_nonneg (by omega)
      refine Or.inr (Or.inr ⟨T.toNat,
        by exact_mod_cast hTcast.trans_lt (not_le.mp hbig), fun y => ?_⟩)
      have hsh := shifted_sum_eq w y
      linarith

/-- Original sparse `B₂` compilation bound for an arbitrary integer-weight linear threshold gate.
Complementing each negative literal costs one gate covered by a set bit of its magnitude, column
compression costs at most five gates per set bit, and constant comparison costs the bit width
`Nat.log 2 (∑ i, (w i).natAbs) + 1` of the total weight magnitude. -/
theorem complexity_evalLTF_le_popcount {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalLTF w θ)) ≤
      6 * (∑ i : Fin f, (w i).natAbs.bitIndices.length) +
        Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 := by
  rcases shifted_threshold_trichotomy w θ with hgt | hlt | ⟨t, ht, hdiff⟩
  · exact (funext fun y => decide_eq_true (hgt y).le : evalLTF w θ = fun _ => true) ▸
      (Synthesis.full_const (k := 2) (s := inputs f) true).complexity_le.trans (by omega)
  · exact (funext fun y => decide_eq_false (not_le.mpr (hlt y)) : evalLTF w θ = fun _ => false) ▸
      (Synthesis.full_const (k := 2) (s := inputs f) false).complexity_le.trans (by omega)
  · have heq : evalLTF w θ = fun y => decide (t ≤
        ∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i)) := funext fun y => by
      simp only [evalLTF, decide_eq_decide]
      have hd := hdiff y
      omega
    rw [heq]
    exact complexity_weightedCmp_le w (fun m => decide (t ≤ m))
      (fun bits {_} hlen hT hbits => synthesis_cmpGe bits t hT hbits (hlen ▸ ht))

/-- Original sparse `B₂` compilation bound for an arbitrary integer-weight exact threshold gate.
Complementing each negative literal costs one gate covered by a set bit of its magnitude, column
compression costs at most five gates per set bit, and equality comparison costs the bit width
`Nat.log 2 (∑ i, (w i).natAbs) + 1` of the total weight magnitude. -/
theorem complexity_evalETHR_le_popcount {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalETHR w θ)) ≤
      6 * (∑ i : Fin f, (w i).natAbs.bitIndices.length) +
        Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 := by
  rcases shifted_threshold_trichotomy w θ with hgt | hlt | ⟨t, ht, hdiff⟩
  · exact (funext fun y => decide_eq_false (hgt y).ne' : evalETHR w θ = fun _ => false) ▸
      (Synthesis.full_const (k := 2) (s := inputs f) false).complexity_le.trans (by omega)
  · exact (funext fun y => decide_eq_false (hlt y).ne : evalETHR w θ = fun _ => false) ▸
      (Synthesis.full_const (k := 2) (s := inputs f) false).complexity_le.trans (by omega)
  · have heq : evalETHR w θ = fun y => decide (
        (∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i)) = t) :=
      funext fun y => by
        have hd := hdiff y
        simp only [evalETHR, decide_eq_decide]
        omega
    rw [heq]
    exact complexity_weightedCmp_le w (fun m => decide (m = t))
      (fun bits {_} hlen hT hbits => synthesis_cmpEq bits t hT hbits (hlen ▸ ht))

private theorem popcount_cost_lt {f W : ℕ} (hf : 1 ≤ f) {w : Fin f → ℤ}
    (hw : ∀ i, (w i).natAbs ≤ W) :
    6 * (∑ i : Fin f, (w i).natAbs.bitIndices.length) +
      Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 < 8 * f * (Nat.log 2 W + 1) := by
  set B := Nat.log 2 W + 1
  have hB : 1 ≤ B := Nat.succ_pos _
  have hu_lt (i : Fin f) : (w i).natAbs < 2 ^ B :=
    lt_of_le_of_lt (hw i) (Nat.lt_pow_succ_log_self one_lt_two W)
  have hp : (∑ i : Fin f, (w i).natAbs.bitIndices.length) ≤ f * B := by
    calc _ ≤ ∑ _i : Fin f, B := Finset.sum_le_sum fun i _ => by
            rw [← Nat.sum_testBit_eq_length_bitIndices (hu_lt i)]
            exact (Finset.sum_le_sum fun b _ => Bool.toNat_le _).trans_eq
              (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one])
      _ = f * B := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlog : Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 < 2 * f * B := by
    by_cases hS : (∑ i : Fin f, (w i).natAbs) = 0
    · rw [hS, Nat.log_zero_right]
      nlinarith
    · have hsum_lt : (∑ i : Fin f, (w i).natAbs) < 2 ^ (f - 1 + B) := by
        have hsum_le : (∑ i : Fin f, (w i).natAbs) ≤ f * (2 ^ B - 1) :=
          (Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (hu_lt i)).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
        have hlt1 : f * (2 ^ B - 1) < f * 2 ^ B :=
          Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos B) one_pos) (by omega)
        have hfpow : f ≤ 2 ^ (f - 1) := by
          have := Nat.lt_two_pow_self (n := f - 1)
          omega
        calc (∑ i : Fin f, (w i).natAbs) < f * 2 ^ B := lt_of_le_of_lt hsum_le hlt1
          _ ≤ 2 ^ (f - 1) * 2 ^ B := Nat.mul_le_mul_right _ hfpow
          _ = 2 ^ (f - 1 + B) := (pow_add 2 _ _).symm
      have hlt_log := Nat.log_lt_of_lt_pow hS hsum_lt
      have hfsub : f - 1 + 1 = f := Nat.sub_add_cancel hf
      nlinarith
  nlinarith

/-- **Sharp `B₂` compilation of a bounded-weight integer `LTF` gate (`1 ≤ f`).**
Every `f`-input (`1 ≤ f`) integer-weight linear threshold function `evalLTF w θ` with
`∀ i, (w i).natAbs ≤ W` has binary full-basis complexity strictly less than
`8 * f * (Nat.log 2 W + 1)`. -/
theorem complexity_evalLTF_lt {f W : ℕ} (hf : 1 ≤ f) (w : Fin f → ℤ)
    (hw : ∀ i, (w i).natAbs ≤ W) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalLTF w θ)) <
      8 * f * (Nat.log 2 W + 1) :=
  (complexity_evalLTF_le_popcount w θ).trans_lt (popcount_cost_lt hf hw)

/-- **Sharp `B₂` compilation of a bounded-weight integer exact threshold gate (`1 ≤ f`).**
Every `f`-input (`1 ≤ f`) integer-weight exact threshold function `evalETHR w θ` with
`∀ i, (w i).natAbs ≤ W` has binary full-basis complexity strictly less than
`8 * f * (Nat.log 2 W + 1)`. -/
theorem complexity_evalETHR_lt {f W : ℕ} (hf : 1 ≤ f) (w : Fin f → ℤ)
    (hw : ∀ i, (w i).natAbs ≤ W) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalETHR w θ)) <
      8 * f * (Nat.log 2 W + 1) :=
  (complexity_evalETHR_le_popcount w θ).trans_lt (popcount_cost_lt hf hw)

/-! ### Part 1: Real-weight `LTF` compilation and unbounded-depth total-fan-in simulation -/

private theorem factorial_succ_le_two_pow_ltfBitWidth (f : ℕ) :
    (f + 1).factorial ≤ 2 ^ ltfBitWidth f := by
  have hfac : ∀ m, m ≤ f → (m + 1).factorial ≤ (f + 1) ^ m := by
    intro m hm
    induction m with
    | zero => simp only [zero_add, Nat.factorial_one, pow_zero, le_rfl]
    | succ m ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) (ih (by omega))
  have hbase : f + 1 ≤ 2 ^ (Nat.log 2 (f + 1) + 1) :=
    (Nat.lt_pow_succ_log_self one_lt_two (f + 1)).le
  calc (f + 1).factorial ≤ (f + 1) ^ f := hfac f le_rfl
    _ ≤ (2 ^ (Nat.log 2 (f + 1) + 1)) ^ f := Nat.pow_le_pow_left hbase f
    _ = 2 ^ ltfBitWidth f := by rw [← pow_mul, mul_comm, ltfBitWidth]

/-- **Full-basis `B₂` compilation of an arbitrary real-weight `LTF` gate (`1 ≤ f`).**
Every `f`-input (`1 ≤ f`) linear threshold function `ltfEval w θ` with arbitrary real weights
`w : Fin f → ℝ` and threshold `θ : ℝ` has binary full-basis complexity strictly less than
`8 * f * (ltfBitWidth f + 1)` (`= 8 * f * (f * (Nat.log 2 (f + 1) + 1) + 1)`). -/
theorem complexity_ltfEval_lt {f : ℕ} (hf : 1 ≤ f) (w : Fin f → ℝ) (θ : ℝ) :
    complexity (fullInterpretation (k := 2)) (single (ltfEval w θ)) <
      8 * f * (ltfBitWidth f + 1) := by
  obtain ⟨w_int, θ_int, hw, _, heq⟩ := Cslib.SmallWeights.exists_small_real_threshold w θ
  have hfn : ltfEval w θ = evalLTF w_int θ_int := by
    funext x
    have hsumR : (∑ i : Fin f, w i * (x i).toNat) = ∑ i : Fin f, if x i then w i else 0 :=
      Finset.sum_congr rfl fun i _ => by
        cases x i <;>
          simp only [↓reduceIte, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false,
            Nat.cast_one, Nat.cast_zero, mul_one, mul_zero]
    simp only [ltfEval, evalLTF, hsumR, decide_eq_decide]
    exact heq x
  have hw_pow : ∀ i : Fin f, (w_int i).natAbs ≤ 2 ^ ltfBitWidth f := by
    intro i
    have h1 : ((w_int i).natAbs : ℤ) ≤ ((f + 1).factorial : ℤ) := by
      simpa only [Int.abs_eq_natAbs, Cslib.SmallWeights.weightBound] using hw i
    exact (Int.ofNat_le.mp h1).trans (factorial_succ_le_two_pow_ltfBitWidth f)
  rw [hfn]
  have hlt := complexity_evalLTF_lt hf w_int hw_pow θ_int
  rwa [Nat.log_pow one_lt_two (ltfBitWidth f)] at hlt

/-- **Uniform full-basis `B₂` compilation of an arbitrary real-weight `LTF` gate (`∀ f : ℕ`).**
For every `f : ℕ`, `w : Fin f → ℝ`, and `θ : ℝ`, `ltfEval w θ` is computed by a binary full-basis
circuit of at most `max 1 (8 * f * (ltfBitWidth f + 1))` gates. -/
theorem complexity_ltfEval_le {f : ℕ} (w : Fin f → ℝ) (θ : ℝ) :
    complexity (fullInterpretation (k := 2)) (single (ltfEval w θ)) ≤
      max 1 (8 * f * (ltfBitWidth f + 1)) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · exact (complexity_zero_arity_le _).trans (le_max_left _ _)
  · exact (complexity_ltfEval_lt hf w θ).le.trans (le_max_right _ _)

private theorem ltfBitWidth_mono : Monotone ltfBitWidth := by
  intro a b hab
  rw [ltfBitWidth, ltfBitWidth]
  exact Nat.mul_le_mul hab
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hab 1)) 1)

/-- Per-gate `B₂` simulation budget for an arbitrary real-weight threshold operation
`op : WeightedThreshold.Op`. -/
@[expose]
def realLtfGateCost (op : Op) : ℕ :=
  8 * op.arity * (ltfBitWidth op.arity + 1) + 1

/-- `fullInterpretation (k := 2)` simulates every arbitrary real-weight threshold operation of
`WeightedThreshold.interpretation` within `realLtfGateCost op` binary gates. -/
theorem fullInterpretation_simulatesWithCost_weightedThreshold :
    (fullInterpretation (k := 2)).SimulatesWithCost interpretation realLtfGateCost := by
  intro op
  have hinterp : interpretation op = ltfEval op.weight op.threshold :=
    funext (interpretation_eq_ltfEval op)
  rw [hinterp]
  obtain ⟨c, hc, hs⟩ := complexity_le_iff.mp (complexity_ltfEval_le op.weight op.threshold)
  refine ⟨c, hc, hs.trans ?_⟩
  rw [realLtfGateCost]
  omega

private theorem program_cost_realLtf_le_of_fanInAtMost {n g F : ℕ}
    (p : Program signature n g) (hF : p.FanInAtMost F) :
    p.cost realLtfGateCost ≤ 8 * (ltfBitWidth F + 1) * p.cost signature.Arity + g := by
  induction p with
  | empty =>
    simp only [Program.cost_empty, mul_zero, add_zero, le_rfl]
  | gate q line ih =>
    obtain ⟨hq, hline⟩ := hF
    have hq_le := ih hq
    have hbw : ltfBitWidth line.op.arity ≤ ltfBitWidth F := ltfBitWidth_mono hline
    have hgate :
        realLtfGateCost line.op ≤ 8 * (ltfBitWidth F + 1) * signature.Arity line.op + 1 := by
      simp only [realLtfGateCost, signature]
      calc 8 * line.op.arity * (ltfBitWidth line.op.arity + 1) + 1
          ≤ 8 * line.op.arity * (ltfBitWidth F + 1) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hbw 1)) 1
        _ = 8 * (ltfBitWidth F + 1) * line.op.arity + 1 := by ring
    simp only [Program.cost_gate]
    calc q.cost realLtfGateCost + realLtfGateCost line.op
        ≤ (8 * (ltfBitWidth F + 1) * q.cost signature.Arity + _) +
            (8 * (ltfBitWidth F + 1) * signature.Arity line.op + 1) :=
          Nat.add_le_add hq_le hgate
      _ = 8 * (ltfBitWidth F + 1) * (q.cost signature.Arity + signature.Arity line.op) +
            (_ + 1) := by ring

/-- **Unbounded-depth arbitrary real-weight `LTF` circuit compilation.**
Every unbounded-depth real-weight threshold circuit `c : Circuit WeightedThreshold.signature n m`
whose gates have fan-in at most `F` (`c.FanInAtMost F`) compiles to an equivalent binary full-basis
circuit of size at most `8 * (ltfBitWidth F + 1) * c.totalFanIn + c.size`
(`= O(c.totalFanIn * F * log (F + 2) + c.size)` binary gates, completely independent of the real
weights). -/
theorem complexity_le_weightedThreshold_totalFanIn {F n m : ℕ}
    {f : (Fin n → Bool) → Fin m → Bool} (c : Circuit signature n m) (hF : c.FanInAtMost F)
    (hc : c.Computes interpretation f) :
    complexity (fullInterpretation (k := 2)) f ≤
      8 * (ltfBitWidth F + 1) * c.totalFanIn + c.size := by
  obtain ⟨d, hdeval, hdsize⟩ := c.exists_simulationWithCost realLtfGateCost
    fullInterpretation_simulatesWithCost_weightedThreshold
  have hcomp : d.Computes B2 f := fun x => (congrFun hdeval x).trans (hc x)
  have hcost := program_cost_realLtf_le_of_fanInAtMost c.program hF
  exact (complexity_le_of_computes d hcomp).trans (hdsize.trans hcost)

/-! ### Part 2: Unbounded-weight modular threshold (`MOD_{q, ∞}`) and modular range compilation -/

/-- Unbounded-weight modular threshold gate `MOD_{q, ∞}`: outputs `true` iff
`(∑ i, if x i then w i else 0) ≡ θ [ZMOD q]`. -/
@[expose]
def evalMod {f : ℕ} (q : ℕ) (w : Fin f → ℤ) (θ : ℤ) (x : BitString f) : Bool :=
  decide ((∑ i : Fin f, if x i then w i else 0) ≡ θ [ZMOD (q : ℤ)])

/-- Unbounded-weight modular range gate: outputs `true` iff the canonical residue
`(((∑ i, if x i then w i else 0) - θ) % (q : ℤ)).toNat` lies in `[lo, hi)` (for `q ≥ 1`; for
`q = 0`, `Int.emod` is the identity and `.toNat` clamps non-positive values to `0`). -/
@[expose]
def evalModRange {f : ℕ} (q : ℕ) (w : Fin f → ℤ) (θ : ℤ) (lo hi : ℕ) (x : BitString f) : Bool :=
  let r := (((∑ i : Fin f, if x i then w i else 0) - θ) % (q : ℤ)).toNat
  decide (lo ≤ r ∧ r < hi)

/-- For every `q ≥ 1`, `evalMod q w θ` coincides with `evalModRange q w θ 0 1`. -/
theorem evalMod_eq_evalModRange {f : ℕ} {q : ℕ} (hq : 1 ≤ q) (w : Fin f → ℤ) (θ : ℤ) :
    evalMod q w θ = evalModRange q w θ 0 1 := by
  funext x
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  rw [evalMod, evalModRange, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  set S : ℤ := ∑ i : Fin f, if x i then w i else 0
  have hnn : 0 ≤ (S - θ) % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
  constructor
  · intro hmod
    have hdvd : (q : ℤ) ∣ S - θ := by
      obtain ⟨c, hc⟩ := hmod.symm.dvd
      exact ⟨c, hc⟩
    have hrem : (S - θ) % (q : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
    rw [hrem]
    simp only [Int.toNat_zero, zero_le, zero_lt_one, and_self]
  · intro ⟨_, hlt⟩
    have h0 : ((S - θ) % (q : ℤ)).toNat = 0 := by omega
    have hrem : (S - θ) % (q : ℤ) = 0 := by
      have hcast := Int.toNat_of_nonneg hnn
      rw [h0] at hcast
      exact hcast.symm
    exact Int.modEq_iff_dvd.mpr ⟨-((S - θ) / (q : ℤ)), by
      have hdiv := Int.mul_ediv_add_emod (S - θ) (q : ℤ)
      linarith⟩

private theorem toNat_emod_lt {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (z % (q : ℤ)).toNat < q := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hnn : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z hqZ.ne'
  have hlt : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hqZ
  have hZ : (((z % (q : ℤ)).toNat : ℕ) : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg hnn
  exact_mod_cast hZ.trans_lt hlt

/-! #### Carry-safe modular residue synthesis over `fullInterpretation (k := 2)` -/

private theorem const_ha_spec (a kb c : Bool) :
    b2n (xor (xor a kb) c) + 2 * b2n ((a && kb) || (xor a kb && c)) =
      b2n a + b2n kb + b2n c := by
  cases a <;> cases kb <;> cases c <;> decide

private def constBits {n : ℕ} : ℕ → ℕ → List (BFun n)
  | 0, _ => []
  | B + 1, c => (fun _ => decide (c % 2 = 1)) :: constBits B (c / 2)

private theorem constBits_length {n : ℕ} :
    ∀ (B c : ℕ), (constBits (n := n) B c).length = B
  | 0, _ => rfl
  | B + 1, c => by simp only [constBits, List.length_cons, constBits_length B (c / 2)]

private theorem constBits_subset {n : ℕ} {s : Set (BFun n)}
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    ∀ (B c : ℕ), listSet (constBits B c) ⊆ s
  | 0, _ => by simp only [constBits, listSet, List.not_mem_nil, Set.ofPred_false, Set.empty_subset]
  | B + 1, c => by
    intro g hg
    simp only [constBits, listSet, List.mem_cons, Set.mem_ofPred_eq] at hg
    rcases hg with rfl | hrest
    · cases decide (c % 2 = 1)
      · exact hF
      · exact hT
    · exact constBits_subset hF hT B (c / 2) hrest

private theorem bitsListVal_constBits {n : ℕ} :
    ∀ (B c : ℕ) (x : Fin n → Bool), c < 2 ^ B → bitsListVal (constBits B c) x = c
  | 0, c, _, hc => by
    simp only [pow_zero] at hc
    simp only [constBits, bitsListVal]
    omega
  | B + 1, c, x, hc => by
    have hdiv : c / 2 < 2 ^ B := by
      rw [pow_succ] at hc
      omega
    simp only [constBits, bitsListVal, bitsListVal_constBits B (c / 2) x hdiv]
    rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, b2n, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [h1, decide_true, b2n, ↓reduceIte]
      omega

private theorem step_out_subset {n : ℕ} (sm cy cout : BFun n) (out' : List (BFun n)) :
    {cout} ∪ listSet (sm :: out') ⊆ ({sm} ∪ {cy}) ∪ ({cout} ∪ listSet out') := by
  intro g hg
  rcases hg with rfl | hmem
  · exact Set.mem_union_right _ (Set.mem_union_left _ rfl)
  · simp only [listSet, List.mem_cons, Set.mem_ofPred_eq] at hmem
    rcases hmem with rfl | hout'
    · exact Set.mem_union_left _ (Set.mem_union_left _ rfl)
    · exact Set.mem_union_right _ (Set.mem_union_right _ hout')

/-- Add `(if u x then c else 0) + b2n (cin x)` to `acc` (`c < 2 ^ acc.length`) in at most
`5 * acc.length` binary gates, producing `out` (`out.length = acc.length`) and carry `cout`. -/
private theorem synthesis_addGatedConst {n : ℕ} :
    ∀ (acc : List (BFun n)) (c : ℕ) (u cin : BFun n) {s : Set (BFun n)},
      listSet acc ⊆ s → u ∈ s → cin ∈ s → c < 2 ^ acc.length →
      ∃ (out : List (BFun n)) (cout : BFun n),
        out.length = acc.length ∧
        (∀ x, bitsListVal out x + 2 ^ acc.length * b2n (cout x) =
          bitsListVal acc x + (if u x then c else 0) + b2n (cin x)) ∧
        Synthesis B2 s ({cout} ∪ listSet out) (5 * acc.length)
  | [], c, u, cin, s, _, _, hcin, hc => by
    obtain rfl : c = 0 := by
      simp only [List.length_nil, pow_zero] at hc
      omega
    refine ⟨[], cin, rfl, fun x => ?_, ?_⟩
    · simp only [bitsListVal, List.length_nil, pow_zero, one_mul, zero_add, ite_self, add_zero]
    · refine (Synthesis.of_mem hcin).mono Set.Subset.rfl ?_ (by omega)
      rintro _ (rfl | hnil)
      · exact Set.mem_singleton _
      · cases hnil
  | a :: rest, c, u, cin, s, hacc, hu, hcin, hc => by
    have ha : a ∈ s := hacc (List.mem_cons_self ..)
    have hrest : listSet rest ⊆ s := fun g hg => hacc (List.mem_cons_of_mem a hg)
    have hdiv : c / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, pow_succ] at hc
      omega
    obtain ⟨sm, cy, hbit, hstep⟩ : ∃ (sm cy : BFun n),
        (∀ x, b2n (sm x) + 2 * b2n (cy x) =
          b2n (a x) + (if u x then c % 2 else 0) + b2n (cin x)) ∧
        Synthesis B2 s ({sm} ∪ {cy}) 5 := by
      rcases (by omega : c % 2 = 0 ∨ c % 2 = 1) with h0 | h1
      · refine ⟨fun x => xor (a x) (cin x), fun x => a x && cin x, fun x => ?_,
          ((full_bin_mem ha hcin xor).union (full_bin_mem ha hcin and)).mono
            Set.Subset.rfl Set.Subset.rfl (by omega)⟩
        simpa only [h0, ite_self, add_zero] using ha_spec (a x) (cin x)
      · refine ⟨fun x => faSum (a x) (u x) (cin x), fun x => faCarry (a x) (u x) (cin x),
          fun x => ?_, synthesis_fullAdder ha hu hcin⟩
        rw [h1]
        exact fa_spec (a x) (u x) (cin x)
    obtain ⟨out', cout, hlen', hval', hsyn'⟩ :=
      synthesis_addGatedConst rest (c / 2) u cy (s := s ∪ ({sm} ∪ {cy}))
        (fun g hg => Set.mem_union_left _ (hrest hg))
        (Set.mem_union_left _ hu)
        (Set.mem_union_right _ (Set.mem_union_right _ rfl)) hdiv
    refine ⟨sm :: out', cout, by simp only [List.length_cons, hlen'], fun x => ?_,
      (hstep.comp hsyn').mono Set.Subset.rfl (step_out_subset sm cy cout out')
        (by simp only [List.length_cons]; omega)⟩
    have hc_split : (if u x then c else 0) =
        (if u x then c % 2 else 0) + 2 * (if u x then c / 2 else 0) := by
      cases u x <;> simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    simp only [bitsListVal, List.length_cons, pow_succ]
    linarith [hbit x, hval' x]

/-- Add a fixed constant `k < 2 ^ L.length` plus `b2n (cin x)` to `L` in `2 * L.length` binary
gates, producing `out` (`out.length = L.length`) and carry `cout`. -/
private theorem synthesis_addConst {n : ℕ} :
    ∀ (L : List (BFun n)) (k : ℕ) (cin : BFun n) {s : Set (BFun n)},
      listSet L ⊆ s → cin ∈ s → k < 2 ^ L.length →
      ∃ (out : List (BFun n)) (cout : BFun n),
        out.length = L.length ∧
        (∀ x, bitsListVal out x + 2 ^ L.length * b2n (cout x) =
          bitsListVal L x + k + b2n (cin x)) ∧
        Synthesis B2 s ({cout} ∪ listSet out) (2 * L.length)
  | [], k, cin, s, _, hcin, hk => by
    obtain rfl : k = 0 := by
      simp only [List.length_nil, pow_zero] at hk
      omega
    refine ⟨[], cin, rfl, fun x => ?_, ?_⟩
    · simp only [bitsListVal, List.length_nil, pow_zero, one_mul, zero_add, add_zero]
    · refine (Synthesis.of_mem hcin).mono Set.Subset.rfl ?_ (by omega)
      rintro _ (rfl | hnil)
      · exact Set.mem_singleton _
      · cases hnil
  | a :: rest, k, cin, s, hL, hcin, hk => by
    have ha : a ∈ s := hL (List.mem_cons_self ..)
    have hrest : listSet rest ⊆ s := fun g hg => hL (List.mem_cons_of_mem a hg)
    have hdiv : k / 2 < 2 ^ rest.length := by
      simp only [List.length_cons, pow_succ] at hk
      omega
    let kb : Bool := decide (k % 2 = 1)
    let sm : BFun n := fun x => xor (xor (a x) kb) (cin x)
    let cy : BFun n := fun x => (a x && kb) || (xor (a x) kb && cin x)
    have hstep : Synthesis B2 s ({sm} ∪ {cy}) 2 :=
      (full_bin_mem ha hcin (fun av cv => xor (xor av kb) cv)).union
        (full_bin_mem ha hcin (fun av cv => (av && kb) || (xor av kb && cv)))
    obtain ⟨out', cout, hlen', hval', hsyn'⟩ :=
      synthesis_addConst rest (k / 2) cy (s := s ∪ ({sm} ∪ {cy}))
        (fun g hg => Set.mem_union_left _ (hrest hg))
        (Set.mem_union_right _ (Set.mem_union_right _ rfl)) hdiv
    refine ⟨sm :: out', cout, by simp only [List.length_cons, hlen'], fun x => ?_, ?_⟩
    · have hcha := const_ha_spec (a x) kb (cin x)
      have hv := hval' x
      have hk_split : k = b2n kb + 2 * (k / 2) := by
        dsimp only [kb]
        rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h0 | h1
        · simp only [h0, zero_ne_one, decide_false, b2n, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [h1, decide_true, b2n, ↓reduceIte]
          omega
      simp only [bitsListVal, List.length_cons, pow_succ]
      change b2n (sm x) + 2 * b2n (cy x) = b2n (a x) + b2n kb + b2n (cin x) at hcha
      linarith
    · refine (hstep.comp hsyn').mono Set.Subset.rfl (step_out_subset sm cy cout out')
        (by simp only [List.length_cons]; omega)

/-- Bitwise `2`-to-`1` multiplexer across two equal-length bit lists in `3 * lo.length` gates. -/
private theorem synthesis_muxList {n : ℕ} :
    ∀ (lo hi : List (BFun n)) (sel : BFun n) {s : Set (BFun n)},
      lo.length = hi.length → sel ∈ s → listSet lo ⊆ s → listSet hi ⊆ s →
      ∃ out : List (BFun n),
        out.length = lo.length ∧
        (∀ x, bitsListVal out x = if sel x then bitsListVal hi x else bitsListVal lo x) ∧
        Synthesis B2 s (listSet out) (3 * lo.length)
  | [], [], _, _, _, _, _, _ =>
    ⟨[], rfl, fun x => by simp only [bitsListVal, ite_self],
      Synthesis.of_subset (by simp only [listSet, List.not_mem_nil, Set.ofPred_false,
        Set.empty_subset])⟩
  | [], _ :: _, _, _, hlen, _, _, _ => by
    simp only [List.length_nil, List.length_cons] at hlen
    omega
  | _ :: _, [], _, _, hlen, _, _, _ => by
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | a :: lo', b :: hi', sel, s, hlen, hsel, hlo, hhi => by
    have hlen' : lo'.length = hi'.length := by
      simp only [List.length_cons] at hlen
      omega
    have ha : a ∈ s := hlo (List.mem_cons_self ..)
    have hb : b ∈ s := hhi (List.mem_cons_self ..)
    have hlo' : listSet lo' ⊆ s := fun g hg => hlo (List.mem_cons_of_mem a hg)
    have hhi' : listSet hi' ⊆ s := fun g hg => hhi (List.mem_cons_of_mem b hg)
    let m0 : BFun n := fun x => if sel x then b x else a x
    have hm0 : Synthesis B2 s {m0} 3 := synthesis_mux hsel ha hb
    obtain ⟨out', hout_len, hout_val, hout_syn⟩ :=
      synthesis_muxList lo' hi' sel hlen' hsel hlo' hhi'
    refine ⟨m0 :: out', by simp only [List.length_cons, hout_len], fun x => ?_, ?_⟩
    · simp only [bitsListVal, hout_val x, m0]
      cases sel x <;> simp only [↓reduceIte, Bool.false_eq_true]
    · refine (hm0.union hout_syn).mono Set.Subset.rfl ?_
        (by simp only [List.length_cons]; omega)
      intro g hg
      simp only [listSet, List.mem_cons, Set.mem_ofPred_eq] at hg
      rcases hg with rfl | hout'
      · exact Set.mem_union_left _ rfl
      · exact Set.mem_union_right _ hout'

/-- Single modular accumulation step: given `q ≥ 2`, `B = Nat.clog 2 q`, `acc` of length `B` with
`bitsListVal acc x < q`, and `c < q`, synthesizes `acc'` of length `B` with
`bitsListVal acc' x = (bitsListVal acc x + if u x then c else 0) % q` in at most `11 * B` binary
gates. -/
private theorem synthesis_modAddStep {n q c : ℕ} (hq : 2 ≤ q) (hc : c < q)
    (acc : List (BFun n)) (u : BFun n) {s : Set (BFun n)}
    (hF : (fun _ => false) ∈ s) (hacc_len : acc.length = Nat.clog 2 q)
    (hacc_lt : ∀ x, bitsListVal acc x < q) (hacc_sub : listSet acc ⊆ s) (hu : u ∈ s) :
    ∃ acc' : List (BFun n),
      acc'.length = Nat.clog 2 q ∧
      (∀ x, bitsListVal acc' x = (bitsListVal acc x + if u x then c else 0) % q) ∧
      Synthesis B2 s (listSet acc') (11 * Nat.clog 2 q) := by
  set B := Nat.clog 2 q
  have hB_pos : 1 ≤ B :=
    Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega))
  have hq_le : q ≤ 2 ^ B := Nat.le_pow_clog one_lt_two q
  obtain ⟨L, sB, hL_len, hL_val, hL_syn⟩ := synthesis_addGatedConst acc c u (fun _ => false)
    hacc_sub hu hF (hacc_len.symm ▸ lt_of_lt_of_le hc hq_le)
  rw [hacc_len] at hL_len hL_val hL_syn
  by_cases hq_eq : q = 2 ^ B
  · refine ⟨L, hL_len, fun x => ?_, hL_syn.mono Set.Subset.rfl Set.subset_union_right (by omega)⟩
    have hv := hL_val x
    simp only [b2n, Bool.false_eq_true, ↓reduceIte, add_zero] at hv
    rw [← hv, hq_eq, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hL_len ▸ bitsListVal_lt_two_pow L x)]
  · have hq_lt : q < 2 ^ B := lt_of_le_of_ne hq_le hq_eq
    obtain ⟨D, cB, hD_len, hD_val, hD_syn⟩ :=
      synthesis_addConst L (2 ^ B - q) (fun _ => false) (s := s ∪ ({sB} ∪ listSet L))
        (fun g hg => Set.mem_union_right _ (Set.mem_union_right _ hg))
        (Set.mem_union_left _ hF) (hL_len.symm ▸ by omega)
    rw [hL_len] at hD_len hD_val hD_syn
    let ge_q : BFun n := fun x => sB x || cB x
    have hge_syn : Synthesis B2 ((s ∪ ({sB} ∪ listSet L)) ∪ ({cB} ∪ listSet D)) {ge_q} 1 :=
      full_bin_mem (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_left _ rfl)))
        (Set.mem_union_right _ (Set.mem_union_left _ rfl)) or
    obtain ⟨acc', hacc'_len, hacc'_val, hacc'_syn⟩ :=
      synthesis_muxList L D ge_q (s := ((s ∪ ({sB} ∪ listSet L)) ∪ ({cB} ∪ listSet D)) ∪ {ge_q})
        (hL_len.trans hD_len.symm) (Set.mem_union_right _ rfl)
        (fun g hg => Set.mem_union_left _ (Set.mem_union_left _
          (Set.mem_union_right _ (Set.mem_union_right _ hg))))
        (fun g hg => Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_right _ hg)))
    rw [hL_len] at hacc'_len hacc'_syn
    have hcomb := ((hL_syn.comp hD_syn).comp
      (hge_syn.mono (by simp only [Set.union_assoc]; exact Set.Subset.rfl)
        Set.Subset.rfl le_rfl)).trans
      (hacc'_syn.mono (by simp only [Set.union_assoc]; exact Set.Subset.rfl)
        Set.Subset.rfl le_rfl)
    refine ⟨acc', hacc'_len, fun x => ?_, hcomb.mono Set.Subset.rfl Set.Subset.rfl (by omega)⟩
    have hvL := hL_val x
    have hvD := hD_val x
    simp only [b2n, Bool.false_eq_true, ↓reduceIte, add_zero] at hvL hvD
    have hL_bound : bitsListVal L x < 2 ^ B := hL_len ▸ bitsListVal_lt_two_pow L x
    have hD_bound : bitsListVal D x < 2 ^ B := hD_len ▸ bitsListVal_lt_two_pow D x
    have hS_bound : bitsListVal acc x + (if u x then c else 0) < 2 * q := by
      have h1 := hacc_lt x
      cases u x <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
    set S := bitsListVal acc x + if u x then c else 0
    have hsub (h1 : q ≤ S) (h2 : bitsListVal D x = S - q) : bitsListVal D x = S % q := by
      rw [h2, Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    rw [hacc'_val x]
    dsimp only [ge_q]
    rcases Bool.eq_false_or_eq_true (sB x) with hsB | hsB <;>
      rcases Bool.eq_false_or_eq_true (cB x) with hcB | hcB <;>
      simp only [hsB, hcB, Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
        mul_zero, mul_one, add_zero] at hvL hvD ⊢
    · omega
    · exact hsub (by omega) (by omega)
    · exact hsub (by omega) (by omega)
    · rw [hvL, Nat.mod_eq_of_lt (by omega)]

private def linSum {n : ℕ} : List (ℤ × BFun n) → (Fin n → Bool) → ℤ
  | [], _ => 0
  | (wt, u) :: rest, x => (if u x then wt else 0) + linSum rest x

private theorem synthesis_modAccumList {n q : ℕ} (hq : 2 ≤ q) :
    ∀ (ws : List (ℤ × BFun n)) (acc : List (BFun n)) (base : (Fin n → Bool) → ℤ)
      {s : Set (BFun n)},
      (fun _ => false) ∈ s →
      (∀ p ∈ ws, p.2 ∈ s) →
      acc.length = Nat.clog 2 q →
      (∀ x, bitsListVal acc x = (base x % (q : ℤ)).toNat) →
      listSet acc ⊆ s →
      ∃ acc' : List (BFun n),
        acc'.length = Nat.clog 2 q ∧
        (∀ x, bitsListVal acc' x = ((base x + linSum ws x) % (q : ℤ)).toNat) ∧
        Synthesis B2 s (listSet acc') (ws.length * (11 * Nat.clog 2 q))
  | [], acc, base, s, _, _, hlen, hval, hsub =>
    ⟨acc, hlen, fun x => by simp only [linSum, add_zero, hval x],
      (Synthesis.of_subset hsub).mono Set.Subset.rfl Set.Subset.rfl (by omega)⟩
  | (wt, u) :: rest, acc, base, s, hF, hws, hlen, hval, hsub => by
    have hqZ : (0 : ℤ) < (q : ℤ) := by omega
    have hu : u ∈ s := hws (wt, u) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.2 ∈ s := fun p hp => hws p (List.mem_cons_of_mem _ hp)
    let c : ℕ := (wt % (q : ℤ)).toNat
    have hc_lt : c < q := toNat_emod_lt (by omega) wt
    have hacc_lt (x : Fin n → Bool) : bitsListVal acc x < q := by
      rw [hval x]
      exact toNat_emod_lt (by omega) (base x)
    obtain ⟨acc₁, hlen₁, hval₁, hsyn₁⟩ :=
      synthesis_modAddStep hq hc_lt acc u hF hlen hacc_lt hsub hu
    have hval₁_mod (x : Fin n → Bool) :
        bitsListVal acc₁ x = ((base x + if u x then wt else 0) % (q : ℤ)).toNat := by
      rw [hval₁ x, hval x]
      have hbase_nn : 0 ≤ base x % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
      have hwt_nn : 0 ≤ wt % (q : ℤ) := Int.emod_nonneg _ hqZ.ne'
      have hcast_lhs :
          ((((base x % (q : ℤ)).toNat + if u x then c else 0) % q : ℕ) : ℤ) =
            (base x + if u x then wt else 0) % (q : ℤ) := by
        set A : ℕ := (base x % (q : ℤ)).toNat + if u x then c else 0
        rw [Int.natCast_emod A q]
        simp only [A, Nat.cast_add, Int.toNat_of_nonneg hbase_nn]
        cases u x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero, Int.emod_emod]
        · simp only [↓reduceIte, c, Int.toNat_of_nonneg hwt_nn, Int.add_emod_emod,
            Int.emod_add_emod]
      simpa only [Int.toNat_natCast] using congrArg Int.toNat hcast_lhs
    obtain ⟨acc₂, hlen₂, hval₂, hsyn₂⟩ :=
      synthesis_modAccumList hq rest acc₁ (fun x => base x + if u x then wt else 0)
        (s := s ∪ listSet acc₁)
        (Set.mem_union_left _ hF)
        (fun p hp => Set.mem_union_left _ (hrest p hp))
        hlen₁ hval₁_mod Set.subset_union_right
    refine ⟨acc₂, hlen₂, fun x => ?_, ?_⟩
    · rw [hval₂ x, linSum, add_assoc]
    · refine (hsyn₁.trans hsyn₂).mono Set.Subset.rfl Set.Subset.rfl ?_
      simp only [List.length_cons, Nat.succ_mul]
      omega

private theorem linSum_finRange {f : ℕ} (w : Fin f → ℤ) (x : Fin f → Bool) :
    linSum ((List.finRange f).map fun i => (w i, fun y : Fin f → Bool => y i)) x =
      ∑ i : Fin f, if x i then w i else 0 := by
  have haux : ∀ l : List (Fin f),
      linSum (l.map fun i => (w i, fun y : Fin f → Bool => y i)) x =
        (l.map fun i => if x i then w i else 0).sum := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, linSum, List.sum_nil]
    | cons i ls ih => simp only [List.map_cons, linSum, ih, List.sum_cons]
  rw [haux, ← Fin.sum_univ_def]

/-- Synthesize the canonical `⌈log₂ q⌉`-bit modular residue
`(((∑ i, if x i then w i else 0) - θ) % q).toNat` together with `{false, true}` in
`2 + 11 * f * Nat.clog 2 q` binary gates. -/
private theorem synthesis_modResidue {f q : ℕ} (hq : 2 ≤ q) (w : Fin f → ℤ) (θ : ℤ) :
    let B := Nat.clog 2 q
    ∃ acc : List (BFun f),
      acc.length = B ∧
      (∀ x, bitsListVal acc x =
        (((∑ i : Fin f, if x i then w i else 0) - θ) % (q : ℤ)).toNat) ∧
      Synthesis B2 (inputs f) (({fun _ => false} ∪ {fun _ => true}) ∪ listSet acc)
        (2 + 11 * f * B) := by
  intro B
  have hq_le : q ≤ 2 ^ B := Nat.le_pow_clog one_lt_two q
  let cF : BFun f := fun _ => false
  let cT : BFun f := fun _ => true
  have hconsts : Synthesis B2 (inputs f) ({cF} ∪ {cT}) 2 :=
    (Synthesis.full_const false).union (Synthesis.full_const true)
  let r₀ : ℕ := ((-θ) % (q : ℤ)).toNat
  have hr₀_lt : r₀ < 2 ^ B := lt_of_lt_of_le (toNat_emod_lt (by omega) (-θ)) hq_le
  let acc₀ : List (BFun f) := constBits B r₀
  let s₀ : Set (BFun f) := inputs f ∪ ({cF} ∪ {cT})
  have hacc₀_sub : listSet acc₀ ⊆ s₀ :=
    constBits_subset (Set.mem_union_right _ (Set.mem_union_left _ rfl))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl)) B r₀
  let ws : List (ℤ × BFun f) := (List.finRange f).map fun i => (w i, fun y => y i)
  have hws_len : ws.length = f := by simp only [ws, List.length_map, List.length_finRange]
  have hws_in : ∀ p ∈ ws, p.2 ∈ s₀ := by
    intro p hp
    simp only [ws, List.mem_map] at hp
    obtain ⟨i, _, rfl⟩ := hp
    exact Set.mem_union_left _ ⟨i, rfl⟩
  obtain ⟨acc, hlen, hval, hsyn⟩ :=
    synthesis_modAccumList hq ws acc₀ (fun _ => -θ) (s := s₀)
      (Set.mem_union_right _ (Set.mem_union_left _ rfl))
      hws_in (constBits_length B r₀)
      (fun x => bitsListVal_constBits B r₀ x hr₀_lt) hacc₀_sub
  refine ⟨acc, hlen, fun x => ?_, ?_⟩
  · rw [hval x, linSum_finRange]
    congr 2
    ring
  · refine (hconsts.comp hsyn).mono Set.Subset.rfl Set.Subset.rfl ?_
    rw [hws_len]
    ring_nf
    exact le_rfl

/-- **Sharp `B₂` compilation of the unbounded-weight modular threshold gate `MOD_{q, ∞}`
(`1 ≤ f`, `2 ≤ q`).**
For arbitrary integer weights `w : Fin f → ℤ` and threshold `θ : ℤ`, `evalMod q w θ` compiles to
at most `14 * f * Nat.clog 2 q` binary full-basis gates (hence `≤ 14 * f * (Nat.log 2 q + 1)`),
completely independent of the magnitudes of `w` and `θ`. -/
theorem complexity_mod_le {f q : ℕ} (hf : 1 ≤ f) (hq : 2 ≤ q) (w : Fin f → ℤ) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalMod q w θ)) ≤
      14 * f * Nat.clog 2 q := by
  set B := Nat.clog 2 q
  have hB_pos : 1 ≤ B := by
    have h0 : 0 < B := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
    omega
  obtain ⟨acc, hlen, hval, hsyn⟩ := synthesis_modResidue hq w θ
  let s₁ := inputs f ∪ (({fun _ => false} ∪ {fun _ => true}) ∪ listSet acc)
  have hzero : Synthesis B2 s₁ {fun x => decide (bitsListVal acc x = 0)} acc.length :=
    synthesis_cmpEq acc 0
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
      (fun g hg => Set.mem_union_right _ (Set.mem_union_right _ hg))
      (pow_pos (by decide : 0 < 2) acc.length)
  have htot : Synthesis B2 (inputs f) {evalMod q w θ} (2 + 11 * f * B + acc.length) := by
    refine (hsyn.trans hzero).mono Set.Subset.rfl ?_ le_rfl
    rintro _ rfl
    have heq : evalMod q w θ = fun x => decide (bitsListVal acc x = 0) := by
      rw [evalMod_eq_evalModRange (by omega : 1 ≤ q)]
      funext x
      simp only [evalModRange, hval x, decide_eq_decide]
      omega
    rw [heq]
    exact Set.mem_singleton _
  refine htot.complexity_le.trans ?_
  rw [hlen]
  have hfB : 1 ≤ f * B := Nat.mul_pos hf hB_pos
  nlinarith

/-- **Sharp `B₂` compilation of the unbounded-weight modular range gate (`1 ≤ f`, `2 ≤ q`).**
For arbitrary integer weights `w : Fin f → ℤ`, threshold `θ : ℤ`, and bounds `lo, hi : ℕ`,
`evalModRange q w θ lo hi` compiles to at most `16 * f * Nat.clog 2 q` binary full-basis gates. -/
theorem complexity_modRange_le {f q : ℕ} (hf : 1 ≤ f) (hq : 2 ≤ q) (w : Fin f → ℤ) (θ : ℤ)
    (lo hi : ℕ) :
    complexity (fullInterpretation (k := 2)) (single (evalModRange q w θ lo hi)) ≤
      16 * f * Nat.clog 2 q := by
  set B := Nat.clog 2 q
  have hB_pos : 1 ≤ B := by
    have h0 : 0 < B := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
    omega
  have hfB : 1 ≤ f * B := Nat.mul_pos hf hB_pos
  have hq_le : q ≤ 2 ^ B := Nat.le_pow_clog one_lt_two q
  by_cases hempty : hi ≤ lo ∨ q ≤ lo
  · have hfalse : evalModRange q w θ lo hi = fun _ => false := by
      funext x
      simp only [evalModRange, decide_eq_false_iff_not]
      have hr_lt : (((∑ i : Fin f, if x i then w i else 0) - θ) % (q : ℤ)).toNat < q :=
        toNat_emod_lt (by omega) _
      rcases hempty with h1 | h2 <;> omega
    rw [hfalse]
    exact (Synthesis.full_const (k := 2) (s := inputs f) false).complexity_le.trans (by nlinarith)
  · have hlo_lt_q : lo < q := by omega
    obtain ⟨acc, hlen, hval, hsyn⟩ := synthesis_modResidue hq w θ
    let s₁ := inputs f ∪ (({fun _ => false} ∪ {fun _ => true}) ∪ listSet acc)
    have hT_mem : (fun _ => true) ∈ s₁ :=
      Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl))
    have hacc_sub : listSet acc ⊆ s₁ :=
      fun g hg => Set.mem_union_right _ (Set.mem_union_right _ hg)
    have hlo_pow : lo < 2 ^ acc.length := by
      rw [hlen]
      exact lt_of_lt_of_le hlo_lt_q hq_le
    have hcmp_lo := synthesis_cmpGe acc lo hT_mem hacc_sub hlo_pow
    by_cases hhi_ge : q ≤ hi
    · have htot : Synthesis B2 (inputs f) {evalModRange q w θ lo hi}
          (2 + 11 * f * B + acc.length) := by
        refine (hsyn.trans hcmp_lo).mono Set.Subset.rfl ?_ le_rfl
        rintro _ rfl
        have heq : evalModRange q w θ lo hi = fun x => decide (lo ≤ bitsListVal acc x) := by
          funext x
          have hr_lt_q : bitsListVal acc x < q := hval x ▸ toNat_emod_lt (by omega) _
          simp only [evalModRange, ← hval x, decide_eq_decide]
          omega
        exact heq ▸ Set.mem_singleton _
      refine htot.complexity_le.trans ?_
      rw [hlen]
      nlinarith
    · have hhi_pow : hi < 2 ^ acc.length := by
        rw [hlen]
        exact lt_of_lt_of_le (not_le.mp hhi_ge) hq_le
      have hcmp_hi := synthesis_cmpGe acc hi hT_mem hacc_sub hhi_pow
      have hrange : Synthesis B2 s₁ {evalModRange q w θ lo hi}
          (acc.length + acc.length + 1) := by
        refine (hcmp_lo.full_binary hcmp_hi (fun a b => a && !b)).mono Set.Subset.rfl ?_ le_rfl
        rintro _ rfl
        have heq : evalModRange q w θ lo hi =
            fun x => decide (lo ≤ bitsListVal acc x) && !decide (hi ≤ bitsListVal acc x) := by
          funext x
          rw [evalModRange, ← hval x, Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_iff, decide_eq_true_iff, decide_eq_false_iff_not]
          omega
        exact heq ▸ Set.mem_singleton _
      refine (hsyn.trans hrange).complexity_le.trans ?_
      rw [hlen]
      nlinarith

/-! ### Part 3: Unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` circuits -/

/-- Primitive operations of an unbounded-depth circuit over
`B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}`:
constants, arbitrary binary Boolean gates, arbitrary-arity symmetric gates, weight-`W` linear and
exact threshold gates, and unbounded-weight modular threshold gates of modulus `2 ≤ q ≤ Q`. -/
inductive ThresholdModOp (W Q : ℕ) : Type
  | con (b : Bool)
  | bin (op : (Fin 2 → Bool) → Bool)
  | sym (k : ℕ) (h : Fin (k + 1) → Bool)
  | ltf (f : ℕ) (w : Fin f → ℤ) (hw : ∀ i, (w i).natAbs ≤ W) (θ : ℤ)
  | ethr (f : ℕ) (w : Fin f → ℤ) (hw : ∀ i, (w i).natAbs ≤ W) (θ : ℤ)
  | mod (f q : ℕ) (hq2 : 2 ≤ q) (hqQ : q ≤ Q) (w : Fin f → ℤ) (θ : ℤ)

/-- Signature of unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}`
circuits. -/
@[expose]
def thresholdModSignature (W Q : ℕ) : Signature where
  Op := ThresholdModOp W Q
  Arity
    | .con _ => 0
    | .bin _ => 2
    | .sym k _ => k
    | .ltf f _ _ _ => f
    | .ethr f _ _ _ => f
    | .mod f _ _ _ _ _ => f

/-- Standard Boolean semantics of `thresholdModSignature W Q`. -/
@[expose]
def thresholdModInterpretation (W Q : ℕ) : Interpretation (thresholdModSignature W Q) Bool
  | .con b => fun _ => b
  | .bin op => op
  | .sym _ h => evalSym h
  | .ltf _ w _ θ => evalLTF w θ
  | .ethr _ w _ θ => evalETHR w θ
  | .mod _ q _ _ w θ => evalMod q w θ

/-- Joint logarithmic weight/modulus factor `max (Nat.log 2 W + 1) (Nat.clog 2 Q)`. -/
@[expose]
def thresholdModScale (W Q : ℕ) : ℕ :=
  max (Nat.log 2 W + 1) (Nat.clog 2 Q)

/-- Per-gate `B₂` simulation budget for `thresholdModSignature W Q`. -/
@[expose]
def thresholdModGateCost (W Q : ℕ) (op : ThresholdModOp W Q) : ℕ :=
  14 * thresholdModScale W Q * (thresholdModSignature W Q).Arity op + 1

/-- `fullInterpretation (k := 2)` simulates every primitive of `thresholdModInterpretation W Q`
within `thresholdModGateCost W Q op` binary gates. -/
theorem fullInterpretation_simulatesWithCost_thresholdMod (W Q : ℕ) :
    (fullInterpretation (k := 2)).SimulatesWithCost
      (thresholdModInterpretation W Q) (thresholdModGateCost W Q)
  | .con b => by
    obtain ⟨c, hc, hs⟩ := complexity_le_iff.mp
      (Synthesis.full_const (k := 2) (s := inputs 0) b).complexity_le
    exact ⟨c, hc, hs.trans (by simp only [thresholdModGateCost, thresholdModSignature]; omega)⟩
  | .bin fn => by
    obtain ⟨c, hc, hs⟩ := complexity_le_iff.mp
      (Synthesis.full_gate (k := 2) (s := inputs 2) le_rfl fn (fun j x => x j)
        (fun j => ⟨j, rfl⟩)).complexity_le
    exact ⟨c, hc, hs.trans (by simp only [thresholdModGateCost, thresholdModSignature]; omega)⟩
  | .sym k h =>
    exists_b2_of_pos_bound (fun hk => (complexity_evalSym_lt hk h).le) (by
      have hscale : 1 ≤ thresholdModScale W Q :=
        Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _))
      nlinarith)
  | .ltf f w hw θ =>
    exists_b2_of_pos_bound (fun hf => (complexity_evalLTF_lt hf w hw θ).le) (by
      have hW : Nat.log 2 W + 1 ≤ thresholdModScale W Q := le_max_left _ _
      nlinarith)
  | .ethr f w hw θ =>
    exists_b2_of_pos_bound (fun hf => (complexity_evalETHR_lt hf w hw θ).le) (by
      have hW : Nat.log 2 W + 1 ≤ thresholdModScale W Q := le_max_left _ _
      nlinarith)
  | .mod f q hq2 hqQ w θ =>
    exists_b2_of_pos_bound (fun hf => complexity_mod_le hf hq2 w θ) (by
      have hclog : Nat.clog 2 q ≤ thresholdModScale W Q :=
        (Nat.clog_mono_right 2 hqQ).trans (le_max_right _ _)
      nlinarith)

/-- **Unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` circuit
compilation.**
Every unbounded-depth circuit `c` over `thresholdModSignature W Q` compiles to an equivalent
binary full-basis circuit of size at most
`14 * thresholdModScale W Q * c.totalFanIn + c.size`. -/
theorem complexity_le_thresholdMod_totalFanIn {W Q n m : ℕ}
    {f : (Fin n → Bool) → Fin m → Bool} (c : Circuit (thresholdModSignature W Q) n m)
    (hc : c.Computes (thresholdModInterpretation W Q) f) :
    complexity (fullInterpretation (k := 2)) f ≤
      14 * thresholdModScale W Q * c.totalFanIn + c.size := by
  obtain ⟨d, hdeval, hdsize⟩ := c.exists_simulationWithCost (thresholdModGateCost W Q)
    (fullInterpretation_simulatesWithCost_thresholdMod W Q)
  have hcomp : d.Computes B2 f := fun x => (congrFun hdeval x).trans (hc x)
  have hcost : c.program.cost (thresholdModGateCost W Q) =
      14 * thresholdModScale W Q * c.totalFanIn + c.size :=
    program_cost_linear c.program (14 * thresholdModScale W Q)
  exact (complexity_le_of_computes d hcomp).trans (hcost ▸ hdsize)

/-! ### Boundary evaluation witnesses -/

private example :
    evalMod 5 (![(7 : ℤ), -11, 13]) (3 : ℤ) (![true, false, true]) = false := by
  decide

private example :
    evalModRange 5 (![(7 : ℤ), -11, 13]) (3 : ℤ) 1 4 (![false, true, false]) = true := by
  decide

end Cslib.Circuits.Boolean.WeightedThreshold
