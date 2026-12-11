/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF

/-!
# Constant-depth `ACC⁰ ∘ THR` circuits, encodings, and small-weight normal form

This module defines the primary-input pass-through `ACC⁰[m] ∘ THR` circuit model and nonuniform
complexity class [Williams2014Thr] (STOC 2014 / Theory of Computing 2018) on top of
`CslibFrontier/Computability/Circuit/Boolean/ACC0/Threshold.lean` (`IntLTFCode`, `encIntLTFCode`,
`IntLTF`, `RealAccThrCircuit`, and `RealAccThrCircuit.exists_deMorgan_simulation`) and
`Cslib.SmallWeights.exists_small_real_threshold`:

1. **Evaluation and restriction for `IntLTFCode` (`IntLTFCode.eval`, `IntLTFCode.restrictPrefix`,
   `IntLTFCode.eval_ofFn`, `IntLTFCode.eval_restrictPrefix`):** extends `IntLTFCode` from
   `CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold` with direct evaluation on
   `BitString n` (missing trailing weights count as `0`) and prefix hardwiring.
2. **Primary-input pass-through `ACC⁰ ∘ THR` circuits (`ACC0Thr.AccThrCircuit`,
   `ACC0Thr.AccThrCircuit.eval`, `ACC0Thr.AccThrCircuit.encAccThr`):** a list-backed bottom layer
   `thr : List IntLTFCode` reading only primary inputs below a top
   `Circuit Unbounded.extSignature (n + thr.length) o` reading `inputs ++ thrValues`, equipped with
   an injective binary encoding `encAccThr` (reusing `encIntLTFCode`), an explicit embedding
   `toThresholdCircuit` into `Cslib.Circuits.Boolean.AccThrCircuit` (by prefixing `n` unit-weight
   identity threshold gates), and single-layer closure operations `restrictPrefix`, `pi`, and
   `padInputs`. Passing primary inputs directly into `top` lets `ACC0` embed with `thr = []` and
   lets whole-query verification and split-comparator reductions feed primary inputs straight into
   top gates without synthesizing dummy bottom threshold gates.
3. **Real-weight complexity classes (`AC0ModThr`, `ACC0Thr`) and normal form:**
   `AC0ModThr m` allows unrestricted real weights at the bottom layer and constant-depth `AC⁰[m]`
   top circuits. Discretizing via `SmallWeights.exists_small_real_threshold` yields exact
   equivalence with `ACC0Thr.AccThrCircuit` of bit-width
   `ACC0Thr.weightBitWidth n = n * (log₂ (n + 1) + 1)` (`mem_AC0ModThr_iff_exists_accThr`).
   We also prove `AC0Mod_subset_AC0ModThr`, `ACC0_subset_ACC0Thr`, `ACC0Thr_subset_PPoly` (via
   `RealAccThrCircuit.exists_deMorgan_simulation`), and the concrete non-vacuity witness
   `majority_mem_ACC0Thr`.

## Main definitions

* `Cslib.Circuits.Boolean.IntLTFCode.eval`,
  `Cslib.Circuits.Boolean.IntLTFCode.restrictPrefix`.
* `Cslib.Circuits.Boolean.ACC0Thr.weightBitWidth`.
* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.thrValues`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.eval`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.size`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.encAccThr`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.toThresholdCircuit`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.restrictPrefix`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.pi`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.padInputs`.
* `Cslib.Circuits.Boolean.AC0ModThr`, `Cslib.Circuits.Boolean.ACC0Thr`.

## Main results

* `Cslib.Circuits.Boolean.IntLTFCode.eval_ofFn`,
  `Cslib.Circuits.Boolean.IntLTFCode.eval_restrictPrefix`,
  `Cslib.Circuits.Boolean.IntLTFCode.eval_take`.
* `Cslib.Circuits.Boolean.ACC0Thr.factorial_succ_le_two_pow_weightBitWidth`,
  `Cslib.Circuits.Boolean.ACC0Thr.exists_intLTF_eq_ltfEval_bitWidth`.
* `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.eval_toThresholdCircuit`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.eval_restrictPrefix`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.depth_restrictPrefix_le`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.eval_pi_single`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.depth_pi_le`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.eval_padInputs`,
  `Cslib.Circuits.Boolean.ACC0Thr.AccThrCircuit.depth_padInputs_le`.
* `Cslib.Circuits.Boolean.mem_AC0ModThr_iff_exists_accThr`: small-weight integer normal form.
* `Cslib.Circuits.Boolean.ACC0_subset_ACC0Thr`, `Cslib.Circuits.Boolean.ACC0Thr_subset_PPoly`,
  `Cslib.Circuits.Boolean.majority_mem_ACC0Thr`.

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*]
  [Williams2014Thr]
* [S. Muroga, *Threshold Logic and Its Applications*, Section 9.3.2][Muroga1971]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Turing.MultiTapeTM

/-! ### 1. Evaluation and prefix restriction on `IntLTFCode` -/

namespace IntLTFCode

/-- Evaluate `g : IntLTFCode` on an `n`-bit input string `x` (missing trailing weights count as
`0`, ties accept). -/
@[expose] def eval (g : IntLTFCode) {n : ℕ} (x : BitString n) : Bool :=
  decide (g.threshold ≤ ∑ i : Fin n, g.weights.getD i.val 0 * ((x i).toNat : ℤ))

/-- Evaluating `⟨List.ofFn w, θ⟩ : IntLTFCode` agrees identically with `(⟨w, θ⟩ : IntLTF n).eval`.
-/
theorem eval_ofFn {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : BitString n) :
    (⟨List.ofFn w, θ⟩ : IntLTFCode).eval x = (⟨w, θ⟩ : IntLTF n).eval x := by
  simp only [eval, IntLTF.eval]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
    Option.getD_some, List.getElem_ofFn]
  cases x i <;> simp

/-- Restrict the first `pref.length` input bits of `g : IntLTFCode` to the fixed constants in
`pref`, absorbing their weighted sum into the threshold. -/
@[expose] def restrictPrefix (pref : List Bool) (g : IntLTFCode) : IntLTFCode where
  weights := g.weights.drop pref.length
  threshold := g.threshold -
    ∑ i : Fin pref.length, g.weights.getD i.val 0 * ((pref[i.val]'i.isLt).toNat : ℤ)

/-- Restricting a prefix of inputs commutes with `IntLTFCode.eval`. -/
theorem eval_restrictPrefix (pref : List Bool) (g : IntLTFCode) {n : ℕ} (x : BitString n) :
    (g.restrictPrefix pref).eval x =
      g.eval (Fin.append (fun i : Fin pref.length => pref[i.val]'i.isLt) x) := by
  dsimp only [eval, restrictPrefix]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Fin.sum_univ_add]
  have hleft :
      (∑ i : Fin pref.length,
        g.weights.getD (Fin.castAdd n i).val 0 *
          ((Fin.append (fun j : Fin pref.length =>
              pref[j.val]'j.isLt) x (Fin.castAdd n i)).toNat : ℤ)) =
      ∑ i : Fin pref.length, g.weights.getD i.val 0 * ((pref[i.val]'i.isLt).toNat : ℤ) :=
    Finset.sum_congr rfl fun i _ => by simp only [Fin.val_castAdd, Fin.append_left]
  have hright :
      (∑ i : Fin n,
        g.weights.getD (Fin.natAdd pref.length i).val 0 *
          ((Fin.append (fun j : Fin pref.length => pref[j.val]'j.isLt) x
            (Fin.natAdd pref.length i)).toNat : ℤ)) =
      ∑ i : Fin n, (g.weights.drop pref.length).getD i.val 0 * ((x i).toNat : ℤ) :=
    Finset.sum_congr rfl fun i _ => by
      simp only [Fin.val_natAdd, Fin.append_right, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [hleft, hright]
  omega

/-- Truncating weights beyond `n` preserves `eval` on `n`-bit inputs and zeroes higher coordinates
when padded to `m ≥ n` inputs. -/
theorem eval_take (g : IntLTFCode) {n m : ℕ} (hnm : n ≤ m) (x : BitString m) :
    (⟨g.weights.take n, g.threshold⟩ : IntLTFCode).eval x =
      g.eval (fun i : Fin n => x ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩) := by
  dsimp only [eval]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hsum :
      (∑ i : Fin m, (g.weights.take n).getD i.val 0 * ((x i).toNat : ℤ)) =
        ∑ i : Fin n, g.weights.getD i.val 0 * ((x ⟨i.val,
            lt_of_lt_of_le i.isLt hnm⟩).toNat : ℤ) := by
    let p : Fin m → Prop := fun i => i.val < n
    classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
    have hzero :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < n),
          (g.weights.take n).getD i.val 0 * ((x i).toNat : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hge : n ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.1 hi).2
      have hlen : (g.weights.take n).length ≤ i.val := (List.length_take_le n g.weights).trans hge
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun (i : Fin m) hi => (⟨i.val, (Finset.mem_filter.1 hi).2⟩ : Fin n))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hnm⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      fun i hi => ?_
    have hlt : i.val < n := (Finset.mem_filter.1 hi).2
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
  rw [hsum]

end IntLTFCode

namespace ACC0Thr

/-! ### 2. Small-weight bit-width bound from `SmallWeights` -/

/-- Explicit `O(k log (k + 2))` bit-width bound `k * (Nat.log 2 (k + 1) + 1)` covering `(k + 1)!`
for integer-weight realizations of `k`-input real linear threshold gates. -/
@[expose] def weightBitWidth (k : ℕ) : ℕ :=
  k * (Nat.log 2 (k + 1) + 1)

/-- `(k + 1)! ≤ 2 ^ weightBitWidth k` for every `k : ℕ`. -/
theorem factorial_succ_le_two_pow_weightBitWidth (k : ℕ) :
    (k + 1).factorial ≤ 2 ^ weightBitWidth k := by
  have hfac : ∀ m, (m + 1).factorial ≤ (m + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
        _ ≤ (m + 2) * (m + 1) ^ m := Nat.mul_le_mul_left _ ih
        _ ≤ (m + 2) * (m + 2) ^ m :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) m)
        _ = (m + 2) ^ (m + 1) := (pow_succ' _ _).symm
  have hlog : k + 1 ≤ 2 ^ (Nat.log 2 (k + 1) + 1) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (k + 1)).le
  calc (k + 1).factorial ≤ (k + 1) ^ k := hfac k
    _ ≤ (2 ^ (Nat.log 2 (k + 1) + 1)) ^ k := Nat.pow_le_pow_left hlog k
    _ = 2 ^ weightBitWidth k := by rw [← pow_mul, mul_comm, weightBitWidth]

/-- **Small-weight integer realization** (via `SmallWeights.exists_small_real_threshold`): every
real-weight linear threshold gate on `k` Boolean inputs has an equivalent integer-weight `IntLTF k`
whose weights and threshold have `natAbs ≤ 2 ^ weightBitWidth k`. -/
theorem exists_intLTF_eq_ltfEval_bitWidth {k : ℕ} (w : Fin k → ℝ) (θ : ℝ) :
    ∃ (wi : Fin k → ℤ) (θi : ℤ),
      (∀ x : BitString k, (⟨wi, θi⟩ : IntLTF k).eval x = WeightedThreshold.ltfEval w θ x) ∧
      (∀ i : Fin k, (wi i).natAbs ≤ 2 ^ weightBitWidth k) ∧
      θi.natAbs ≤ 2 ^ weightBitWidth k := by
  obtain ⟨wi, θi, hwi, hθi, heq⟩ := SmallWeights.exists_small_real_threshold w θ
  have hbw : SmallWeights.weightBound k ≤ 2 ^ weightBitWidth k :=
    factorial_succ_le_two_pow_weightBitWidth k
  have habs_le {z : ℤ} (hz : |z| ≤ (SmallWeights.weightBound k : ℤ)) :
      z.natAbs ≤ 2 ^ weightBitWidth k := by
    rw [Int.abs_eq_natAbs] at hz
    exact (Int.ofNat_le.mp hz).trans hbw
  refine ⟨wi, θi, fun x => ?_, fun i => habs_le (hwi i), habs_le hθi⟩
  simp only [IntLTF.eval, WeightedThreshold.ltfEval]
  have hsumR : (∑ i : Fin k, w i * ((x i).toNat : ℝ)) = ∑ i : Fin k, if x i then w i else 0 :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  rw [hsumR, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact (heq x).symm

/-! ### 3. Primary-input pass-through `ACC⁰ ∘ THR` circuits (`AccThrCircuit`) -/

/-- A primary-input pass-through `ACC⁰ ∘ THR` circuit on `n` primary inputs with `o` outputs: a
bottom layer `thr` of integer-weight linear threshold gates (`IntLTFCode` from
`CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold`) reading only the primary inputs, below
a top circuit `top` over `Unbounded.extSignature` reading `inputs ++ thrValues`. -/
structure AccThrCircuit (n o : ℕ) where
  /-- Bottom layer of integer-weight linear threshold gates reading the `n` primary inputs. -/
  thr : List IntLTFCode
  /-- Top `AC⁰[m]` circuit reading the `n` primary inputs and `thr.length` LTF outputs. -/
  top : Circuit Unbounded.extSignature (n + thr.length) o

namespace AccThrCircuit

/-- Values of the bottom LTF layer on input `x`. -/
@[expose] def thrValues {n o : ℕ} (C : AccThrCircuit n o) (x : BitString n) :
    BitString C.thr.length :=
  fun j => (C.thr.get j).eval x

/-- Evaluate `C : AccThrCircuit n o` under modulus `m` on input `x`. -/
@[expose] def eval {n o : ℕ} (m : ℕ) (C : AccThrCircuit n o) (x : BitString n) : BitString o :=
  C.top.eval (Unbounded.extInterpretation (modGate m)) (Fin.append x (C.thrValues x))

/-- Gate count of `C`: bottom threshold gates plus top `AC⁰[m]` gates. -/
@[expose] def size {n o : ℕ} (C : AccThrCircuit n o) : ℕ :=
  C.thr.length + C.top.size

/-- Embed `C : ACC0Thr.AccThrCircuit n o` into `Cslib.Circuits.Boolean.AccThrCircuit n o`
(from `CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold`) by realizing the `n`
pass-through primary inputs as `n` unit-weight identity threshold gates `1 * x_i ≥ 1` at the bottom
layer. -/
@[expose] def toThresholdCircuit {n o : ℕ} (C : AccThrCircuit n o) :
    Cslib.Circuits.Boolean.AccThrCircuit n o where
  bottomCount := n + C.thr.length
  bottom := Fin.addCases
    (fun i => ⟨fun j => if j = i then 1 else 0, 1⟩)
    (fun j => ⟨fun i => (C.thr.get j).weights.getD i.val 0, (C.thr.get j).threshold⟩)
  top := C.top

/-- Embedding `C.toThresholdCircuit` preserves evaluation identically for every modulus `m`. -/
theorem eval_toThresholdCircuit (m : ℕ) {n o : ℕ} (C : AccThrCircuit n o) (x : BitString n) :
    C.toThresholdCircuit.eval m x = C.eval m x := by
  dsimp only [Cslib.Circuits.Boolean.AccThrCircuit.eval, toThresholdCircuit, eval]
  congr 1
  funext idx
  cases idx using Fin.addCases with
  | left i =>
    simp only [Fin.addCases_left, Fin.append_left, IntLTF.eval]
    have hsum : (∑ j : Fin n, if x j = true then if j = i then (1 : ℤ) else 0 else 0) =
        if x i = true then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    cases x i <;> decide
  | right j =>
    simp only [Fin.addCases_right, Fin.append_right, thrValues, IntLTF.eval, IntLTFCode.eval]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> simp

/-- Injective binary encoding of `Σ n, AccThrCircuit n o`: unary input arity `n`, framed list of
binary `IntLTFCode` gates (`encList encIntLTFCode`), and `Unbounded.encExtCircuit o` of
`⟨n + thr.length, top⟩`. -/
@[expose] def encAccThr (o : ℕ) : (Σ n, AccThrCircuit n o) ↪ List Bool where
  toFun c :=
    encProd encUnary (encProd (encList encIntLTFCode) (Unbounded.encExtCircuit o))
      (c.1, (c.2.thr, ⟨c.1 + c.2.thr.length, c.2.top⟩))
  inj' := by
    rintro ⟨n₁, ⟨thr₁, top₁⟩⟩ ⟨n₂, ⟨thr₂, top₂⟩⟩ h
    have hp := (encProd encUnary
      (encProd (encList encIntLTFCode) (Unbounded.encExtCircuit o))).injective h
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, htop⟩ := hp
    have htop' : top₁ = top₂ := by
      cases htop
      rfl
    rw [htop']

/-- Unfolding formula for `AccThrCircuit.encAccThr`. -/
@[simp] theorem encAccThr_apply (o : ℕ) (c : Σ n, AccThrCircuit n o) :
    encAccThr o c =
      encProd encUnary (encProd (encList encIntLTFCode) (Unbounded.encExtCircuit o))
        (c.1, (c.2.thr, ⟨c.1 + c.2.thr.length, c.2.top⟩)) :=
  rfl

private def extConst {n : ℕ} : Bool → Circuit Unbounded.extSignature n 1
  | true => Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0
  | false => Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 0)) Fin.elim0

private theorem eval_extConst (g : ∀ k, BooleanFunction k) {n : ℕ} (b : Bool) (x : BitString n)
    (o : Fin 1) : (extConst b).eval (Unbounded.extInterpretation g) x o = b := by
  rw [Subsingleton.elim o 0]
  cases b
  · dsimp only [extConst]
    rw [Circuit.eval_oneGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
    exact decide_eq_false fun ⟨j, _⟩ => j.elim0
  · dsimp only [extConst]
    rw [Circuit.eval_oneGate, Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
    exact decide_eq_true fun j => j.elim0

private theorem depth_extConst {n : ℕ} (b : Bool) : (extConst (n := n) b).depth = 1 := by
  cases b <;> exact Circuit.depth_oneGate _ _

private theorem size_extConst {n : ℕ} (b : Bool) : (extConst (n := n) b).size = 1 := by
  cases b <;> exact Circuit.size_oneGate _ _

/-- Hardwire a fixed prefix `pref` of inputs into `C : AccThrCircuit (pref.length + n) o`,
absorbing the prefix into each bottom LTF's threshold and feeding constant gates into `C.top`. -/
def restrictPrefix {n o : ℕ} (pref : List Bool) (C : AccThrCircuit (pref.length + n) o) :
    AccThrCircuit n o where
  thr := C.thr.map (IntLTFCode.restrictPrefix pref)
  top :=
    let k := (C.thr.map (IntLTFCode.restrictPrefix pref)).length
    let prefC : Circuit Unbounded.extSignature (n + k) pref.length :=
      Circuit.pi fun i : Fin pref.length => extConst (pref[i.val]'i.isLt)
    let xC : Circuit Unbounded.extSignature (n + k) n :=
      Circuit.wiring Unbounded.extSignature fun i : Fin n => Fin.castAdd k i
    let tC : Circuit Unbounded.extSignature (n + k) C.thr.length :=
      Circuit.wiring Unbounded.extSignature fun j : Fin C.thr.length =>
        Fin.natAdd n ⟨j.val, by simp only [k, List.length_map]; exact j.isLt⟩
    C.top.comp ((prefC.append xC).append tC)

/-- Bottom LTF layer of `C.restrictPrefix pref`. -/
theorem thr_restrictPrefix {n o : ℕ} (pref : List Bool)
    (C : AccThrCircuit (pref.length + n) o) :
    (C.restrictPrefix pref).thr = C.thr.map (IntLTFCode.restrictPrefix pref) := by
  rfl

/-- `restrictPrefix` preserves the number of bottom LTF gates. -/
@[simp] theorem thr_length_restrictPrefix {n o : ℕ} (pref : List Bool)
    (C : AccThrCircuit (pref.length + n) o) :
    (C.restrictPrefix pref).thr.length = C.thr.length :=
  List.length_map _

/-- Evaluating `C.restrictPrefix pref` on `x` equals evaluating `C` on `pref ++ x`. -/
theorem eval_restrictPrefix (m : ℕ) {n o : ℕ} (pref : List Bool)
    (C : AccThrCircuit (pref.length + n) o) (x : BitString n) :
    (C.restrictPrefix pref).eval m x =
      C.eval m (Fin.append (fun i : Fin pref.length => pref[i.val]'i.isLt) x) := by
  dsimp only [eval, restrictPrefix]
  rw [Circuit.eval_comp]
  congr 1
  funext idx
  rw [Circuit.eval_append]
  cases idx using Fin.addCases with
  | left p =>
    rw [Fin.append_left, Fin.append_left, Circuit.eval_append]
    cases p using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.append_left, Circuit.eval_pi]
      exact eval_extConst _ _ _ _
    | right i =>
      rw [Fin.append_right, Fin.append_right, Circuit.eval_wiring]
      simp only [Function.comp_apply, Fin.append_left]
  | right j =>
    rw [Fin.append_right, Fin.append_right, Circuit.eval_wiring]
    simp only [Function.comp_apply, Fin.append_right, thrValues, List.get_eq_getElem,
      List.getElem_map]
    exact IntLTFCode.eval_restrictPrefix pref (C.thr[j.val]'j.isLt) x

/-- Hardwiring a prefix increases top-circuit depth by at most `1`. -/
theorem depth_restrictPrefix_le {n o : ℕ} (pref : List Bool)
    (C : AccThrCircuit (pref.length + n) o) :
    (C.restrictPrefix pref).top.depth ≤ C.top.depth + 1 := by
  dsimp only [restrictPrefix]
  refine (Circuit.depth_comp_le _ _).trans ?_
  have hpref : (Circuit.pi fun i : Fin pref.length =>
      extConst (n :=
          n + (C.thr.map (IntLTFCode.restrictPrefix pref)).length) (pref[i.val]'i.isLt)).depth ≤
      1 :=
    Circuit.depth_pi_le _ fun _ => (depth_extConst _).le
  have hfeed :
      (((Circuit.pi fun i : Fin pref.length =>
          extConst (n := n + (C.thr.map (IntLTFCode.restrictPrefix pref)).length)
            (pref[i.val]'i.isLt)).append
        (Circuit.wiring Unbounded.extSignature fun i : Fin n =>
          Fin.castAdd (C.thr.map (IntLTFCode.restrictPrefix pref)).length i)).append
        (Circuit.wiring Unbounded.extSignature fun j : Fin C.thr.length =>
          Fin.natAdd n ⟨j.val, by simp only [List.length_map]; exact j.isLt⟩)).depth ≤ 1 :=
    (Circuit.depth_append_le _ _).trans
      (max_le ((Circuit.depth_append_le _ _).trans
        (max_le hpref (by simp only [Circuit.depth_wiring, zero_le_one])))
        (by simp only [Circuit.depth_wiring, zero_le_one]))
  omega

/-- Hardwiring a prefix adds at most `pref.length` constant gates to the top circuit. -/
theorem size_restrictPrefix_le {n o : ℕ} (pref : List Bool)
    (C : AccThrCircuit (pref.length + n) o) :
    (C.restrictPrefix pref).top.size ≤ C.top.size + pref.length := by
  dsimp only [restrictPrefix]
  rw [Circuit.size_comp, Circuit.size_append, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_wiring, Circuit.size_pi]
  have hsum : ∑ i : Fin pref.length,
      (extConst (n :=
          n + (C.thr.map (IntLTFCode.restrictPrefix pref)).length) (pref[i.val]'i.isLt)).size =
      pref.length := by
    have h1 : ∀ i : Fin pref.length,
        (extConst (n := n + (C.thr.map (IntLTFCode.restrictPrefix pref)).length)
          (pref[i.val]'i.isLt)).size = 1 := fun _ => size_extConst _
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  rw [hsum]
  omega

/-- Parallel composition of two `AccThrCircuit`s sharing `n` primary inputs by concatenating their
bottom LTF layers. -/
@[expose] def append {n o₁ o₂ : ℕ} (C₁ : AccThrCircuit n o₁) (C₂ : AccThrCircuit n o₂) :
    AccThrCircuit n (o₁ + o₂) where
  thr := C₁.thr ++ C₂.thr
  top :=
    let k₁ := C₁.thr.length
    let k₂ := C₂.thr.length
    let w₁ : Fin (n + k₁) → Fin (n + (C₁.thr ++ C₂.thr).length) :=
      Fin.addCases (fun i => Fin.castAdd (C₁.thr ++ C₂.thr).length i)
        (fun j => Fin.natAdd n ⟨j.val, by rw [List.length_append]; omega⟩)
    let w₂ : Fin (n + k₂) → Fin (n + (C₁.thr ++ C₂.thr).length) :=
      Fin.addCases (fun i => Fin.castAdd (C₁.thr ++ C₂.thr).length i)
        (fun j => Fin.natAdd n ⟨k₁ + j.val, by rw [List.length_append]; omega⟩)
    (C₁.top.comp (Circuit.wiring Unbounded.extSignature w₁)).append
      (C₂.top.comp (Circuit.wiring Unbounded.extSignature w₂))

/-- Evaluating `C₁.append C₂` appends the two output vectors. -/
theorem eval_append (m : ℕ) {n o₁ o₂ : ℕ} (C₁ : AccThrCircuit n o₁) (C₂ : AccThrCircuit n o₂)
    (x : BitString n) :
    (C₁.append C₂).eval m x = Fin.append (C₁.eval m x) (C₂.eval m x) := by
  dsimp only [eval, append]
  rw [Circuit.eval_append, Circuit.eval_comp, Circuit.eval_comp]
  congr 1
  · congr 1
    funext idx
    rw [Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases idx using Fin.addCases with
    | left i => simp only [Fin.addCases_left, Fin.append_left]
    | right j =>
      simp only [Fin.addCases_right, Fin.append_right, thrValues, List.get_eq_getElem]
      rw [List.getElem_append_left j.isLt]
  · congr 1
    funext idx
    rw [Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases idx using Fin.addCases with
    | left i => simp only [Fin.addCases_left, Fin.append_left]
    | right j =>
      simp only [Fin.addCases_right, Fin.append_right, thrValues, List.get_eq_getElem]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]

@[simp] theorem thr_length_append {n o₁ o₂ : ℕ} (C₁ : AccThrCircuit n o₁)
    (C₂ : AccThrCircuit n o₂) :
    (C₁.append C₂).thr.length = C₁.thr.length + C₂.thr.length :=
  List.length_append

theorem depth_append_le {n o₁ o₂ : ℕ} (C₁ : AccThrCircuit n o₁) (C₂ : AccThrCircuit n o₂) :
    (C₁.append C₂).top.depth ≤ max C₁.top.depth C₂.top.depth := by
  dsimp only [append]
  refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
  · exact (Circuit.depth_comp_le _ _).trans
      (by simp only [Circuit.depth_wiring, add_zero, le_max_left])
  · exact (Circuit.depth_comp_le _ _).trans
      (by simp only [Circuit.depth_wiring, add_zero, le_max_right])

@[simp] theorem size_append {n o₁ o₂ : ℕ} (C₁ : AccThrCircuit n o₁) (C₂ : AccThrCircuit n o₂) :
    (C₁.append C₂).size = C₁.size + C₂.size := by
  dsimp only [size, append]
  rw [Circuit.size_append, Circuit.size_comp, Circuit.size_comp,
    Circuit.size_wiring, Circuit.size_wiring, List.length_append]
  omega

/-- Cast the output arity of an `AccThrCircuit` along an equality `h : o₁ = o₂`. -/
@[expose] def castOut {n o₁ o₂ : ℕ} (h : o₁ = o₂) (C : AccThrCircuit n o₁) :
    AccThrCircuit n o₂ where
  thr := C.thr
  top := (Circuit.wiring Unbounded.extSignature (Fin.cast h.symm)).comp C.top

theorem eval_castOut (m : ℕ) {n o₁ o₂ : ℕ} (h : o₁ = o₂) (C : AccThrCircuit n o₁)
    (x : BitString n) (j : Fin o₂) :
    (C.castOut h).eval m x j = C.eval m x (Fin.cast h.symm j) := by
  dsimp only [eval, castOut]
  rw [Circuit.eval_comp, Circuit.eval_wiring]
  rfl

@[simp] theorem thr_length_castOut {n o₁ o₂ : ℕ} (h : o₁ = o₂) (C : AccThrCircuit n o₁) :
    (C.castOut h).thr.length = C.thr.length :=
  rfl

theorem depth_castOut_le {n o₁ o₂ : ℕ} (h : o₁ = o₂) (C : AccThrCircuit n o₁) :
    (C.castOut h).top.depth ≤ C.top.depth :=
  (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, zero_add]; exact le_rfl)

@[simp] theorem size_castOut {n o₁ o₂ : ℕ} (h : o₁ = o₂) (C : AccThrCircuit n o₁) :
    (C.castOut h).size = C.size := by
  dsimp only [size, castOut]
  rw [Circuit.size_comp, Circuit.size_wiring, add_zero]

/-- Parallel composition of a `Fin k`-indexed family of `AccThrCircuit`s sharing `n` primary
inputs, concatenating their bottom LTF layers and output vectors. -/
@[expose] def pi {n : ℕ} : ∀ {k : ℕ} {o : Fin k → ℕ}, (∀ i : Fin k, AccThrCircuit n (o i)) →
    AccThrCircuit n (∑ i : Fin k, o i)
  | 0, _, _ =>
    ⟨[], Circuit.wiring Unbounded.extSignature fun j => (Fin.cast Finset.sum_empty j).elim0⟩
  | _ + 1, _, C =>
    ((pi fun i => C i.castSucc).append (C (Fin.last _))).castOut (Fin.sum_univ_castSucc _).symm

/-- Depth of `AccThrCircuit.pi` is bounded by any uniform depth bound `d` on its components. -/
theorem depth_pi_le {n : ℕ} : ∀ {k : ℕ} {o : Fin k → ℕ} (C : ∀ i : Fin k, AccThrCircuit n (o i))
    {d : ℕ}, (∀ i, (C i).top.depth ≤ d) → (pi C).top.depth ≤ d
  | 0, _, _, _, _ => by
    dsimp only [pi]
    rw [Circuit.depth_wiring]
    exact Nat.zero_le _
  | _ + 1, _, C, d, hd => by
    dsimp only [pi]
    refine (depth_castOut_le _ _).trans ((depth_append_le _ _).trans (max_le ?_ (hd _)))
    exact depth_pi_le (fun i => C i.castSucc) fun i => hd i.castSucc

/-- Total size of `AccThrCircuit.pi` is the sum of component sizes. -/
theorem size_pi {n : ℕ} : ∀ {k : ℕ} {o : Fin k → ℕ} (C : ∀ i : Fin k, AccThrCircuit n (o i)),
    (pi C).size = ∑ i : Fin k, (C i).size
  | 0, _, _ => by
    simp only [pi, size, List.length_nil, Circuit.size_wiring, add_zero, Finset.univ_eq_empty,
      Finset.sum_empty]
  | _ + 1, _, C => by
    dsimp only [pi]
    rw [size_castOut, size_append, size_pi (fun i => C i.castSucc), Fin.sum_univ_castSucc]

/-- Total bottom-LTF count of `AccThrCircuit.pi` is the sum of component bottom-LTF counts. -/
theorem thr_length_pi {n : ℕ} : ∀ {k : ℕ} {o : Fin k → ℕ} (C : ∀ i : Fin k, AccThrCircuit n (o i)),
    (pi C).thr.length = ∑ i : Fin k, (C i).thr.length
  | 0, _, _ => by simp only [pi, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
  | _ + 1, _, C => by
    dsimp only [pi]
    rw [thr_length_castOut, thr_length_append, thr_length_pi (fun i => C i.castSucc),
      Fin.sum_univ_castSucc]

/-- Evaluating `AccThrCircuit.pi` on single-output components (`o = fun _ => 1`) recovers each
component's output at index `i`. -/
theorem eval_pi_single (m : ℕ) {n : ℕ} : ∀ {k : ℕ} (C : Fin k → AccThrCircuit n 1)
    (x : BitString n) (i : Fin k),
    (pi C).eval m x (Fin.cast (by simp) i) = (C i).eval m x 0
  | 0, _, _, i => i.elim0
  | k + 1, C, x, i => by
    dsimp only [pi]
    rw [eval_castOut, eval_append]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hcast :
          Fin.cast (Fin.sum_univ_castSucc (fun _ : Fin (k + 1) => 1)).symm.symm
            (Fin.cast (by simp) (Fin.last k)) =
          Fin.natAdd (∑ _ : Fin k, (1 : ℕ)) (0 : Fin 1) := by
        ext
        simp
      rw [hcast, Fin.append_right]
    · have hcast :
          Fin.cast (Fin.sum_univ_castSucc (fun _ : Fin (k + 1) => 1)).symm.symm
            (Fin.cast (by simp) j.castSucc) =
          Fin.castAdd 1 (Fin.cast (by simp) j) := by
        ext
        simp
      rw [hcast, Fin.append_left]
      exact eval_pi_single m (fun l => C l.castSucc) x j

/-- Membership in the bottom LTF layer of `AccThrCircuit.pi`. -/
theorem mem_thr_pi_iff {n : ℕ} : ∀ {k : ℕ} {o : Fin k → ℕ}
    (C : ∀ i : Fin k, AccThrCircuit n (o i)) (g : IntLTFCode),
    g ∈ (pi C).thr ↔ ∃ i : Fin k, g ∈ (C i).thr
  | 0, _, _, _ => by simp only [pi, List.not_mem_nil, IsEmpty.exists_iff]
  | k + 1, _, C, g => by
    dsimp only [pi, castOut, append]
    rw [List.mem_append, mem_thr_pi_iff (fun i => C i.castSucc) g]
    exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩) (fun h => ⟨Fin.last k, h⟩),
      fun ⟨i, hi⟩ => Fin.lastCases (fun h => Or.inr h) (fun j hj => Or.inl ⟨j, hj⟩) i hi⟩

/-- Top-circuit gate count of `AccThrCircuit.pi` is the sum of component top-circuit sizes. -/
theorem top_size_pi {n : ℕ} : ∀ {k : ℕ} {o : Fin k → ℕ}
    (C : ∀ i : Fin k, AccThrCircuit n (o i)),
    (pi C).top.size = ∑ i : Fin k, (C i).top.size
  | 0, _, _ => by
    simp only [pi, Circuit.size_wiring, Finset.univ_eq_empty, Finset.sum_empty]
  | _ + 1, _, C => by
    dsimp only [pi, castOut, append]
    rw [Circuit.size_comp, Circuit.size_wiring, add_zero, Circuit.size_append,
      Circuit.size_comp, Circuit.size_comp, Circuit.size_wiring, Circuit.size_wiring,
      zero_add, zero_add, top_size_pi (fun i => C i.castSucc), Fin.sum_univ_castSucc]

/-- Pad an `AccThrCircuit n o` to `max n n'` inputs by ignoring all inputs at indices `≥ n`
(truncating bottom LTF weights to length `n` so extra inputs carry weight `0`). -/
@[expose] def padInputs {n o : ℕ} (C : AccThrCircuit n o) (n' : ℕ) :
    AccThrCircuit (max n n') o where
  thr := C.thr.map fun g : IntLTFCode => { weights := g.weights.take n, threshold := g.threshold }
  top :=
    let k := (C.thr.map fun g : IntLTFCode =>
      ({ weights := g.weights.take n, threshold := g.threshold } : IntLTFCode)).length
    let w : Fin (n + C.thr.length) → Fin (max n n' + k) :=
      Fin.addCases (fun i => Fin.castAdd k ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left n n')⟩)
        (fun j => Fin.natAdd (max n n') ⟨j.val, by simp only [k, List.length_map]; exact j.isLt⟩)
    C.top.comp (Circuit.wiring Unbounded.extSignature w)

/-- Evaluating `C.padInputs n'` reads only the first `n` bits of the padded input. -/
theorem eval_padInputs (m : ℕ) {n o : ℕ} (C : AccThrCircuit n o) (n' : ℕ)
    (x : BitString (max n n')) :
    (C.padInputs n').eval m x =
      C.eval m fun i : Fin n => x ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left n n')⟩ := by
  dsimp only [eval, padInputs]
  rw [Circuit.eval_comp]
  congr 1
  funext idx
  rw [Circuit.eval_wiring]
  simp only [Function.comp_apply]
  cases idx using Fin.addCases with
  | left i => simp only [Fin.addCases_left, Fin.append_left]
  | right j =>
    simp only [Fin.addCases_right, Fin.append_right, thrValues, List.get_eq_getElem,
      List.getElem_map]
    exact IntLTFCode.eval_take (C.thr[j.val]'j.isLt) (le_max_left n n') x

@[simp] theorem thr_length_padInputs {n o : ℕ} (C : AccThrCircuit n o) (n' : ℕ) :
    (C.padInputs n').thr.length = C.thr.length :=
  List.length_map _

theorem depth_padInputs_le {n o : ℕ} (C : AccThrCircuit n o) (n' : ℕ) :
    (C.padInputs n').top.depth ≤ C.top.depth := by
  dsimp only [padInputs]
  exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, add_zero])

@[simp] theorem size_padInputs {n o : ℕ} (C : AccThrCircuit n o) (n' : ℕ) :
    (C.padInputs n').size = C.size := by
  dsimp only [size, padInputs]
  rw [Circuit.size_comp, Circuit.size_wiring, zero_add, List.length_map]

end AccThrCircuit

end ACC0Thr

/-! ### 4. Real-weight `AC⁰[m] ∘ THR` and `ACC⁰ ∘ THR`, small-weight normal form, and inclusions -/

/-- **Nonuniform `AC⁰[m] ∘ THR`** [Williams2014Thr]: languages decided at every input length `n` by
a polynomially bounded number `k` of unrestricted real-weight linear threshold gates on the primary
inputs below a constant-depth `AC⁰[m]` circuit `U` (`k + U.size ≤ s n`, `U.depth ≤ d`). -/
@[expose] def AC0ModThr (m : ℕ) : Set (Language Bool) :=
  {L | ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ (k : ℕ) (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ)
      (U : Circuit Unbounded.extSignature (n + k) 1),
      k + U.size ≤ s n ∧ U.depth ≤ d ∧
      ∀ x : BitString n, U.eval (Unbounded.extInterpretation (modGate m))
        (Fin.append x fun j => WeightedThreshold.ltfEval (w j) (θ j) x) 0 = L.slice n x}

/-- **Nonuniform `ACC⁰ ∘ THR`** [Williams2014Thr]: `⋃ m ≥ 2, AC0ModThr m`. -/
@[expose] def ACC0Thr : Set (Language Bool) :=
  ⋃ m ≥ 2, AC0ModThr m

/-- Membership characterization of `ACC0Thr`. -/
theorem mem_ACC0Thr_iff {L : Language Bool} :
    L ∈ ACC0Thr ↔ ∃ m ≥ 2, L ∈ AC0ModThr m := by
  simp only [ACC0Thr, Set.mem_iUnion, exists_prop]

/-- Per-slice small-weight integer equivalence between unrestricted real-weight `AC⁰[m] ∘ THR` and
`weightBitWidth`-bounded integer-weight `ACC0Thr.AccThrCircuit`. -/
theorem ACC0Thr.AccThrCircuit.exists_realAccThr_slice_iff (m n d S : ℕ) (f : BooleanFunction n) :
    (∃ (k : ℕ) (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ)
        (U : Circuit Unbounded.extSignature (n + k) 1),
      k + U.size ≤ S ∧ U.depth ≤ d ∧
      ∀ x : BitString n, U.eval (Unbounded.extInterpretation (modGate m))
        (Fin.append x fun j => WeightedThreshold.ltfEval (w j) (θ j) x) 0 = f x) ↔
    ∃ C : ACC0Thr.AccThrCircuit n 1,
      (∀ x, C.eval m x 0 = f x) ∧
      C.top.depth ≤ d ∧
      C.size ≤ S ∧
      ∀ g ∈ C.thr, g.weights.length = n ∧
        (∀ w ∈ g.weights, w.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth n) ∧
        g.threshold.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth n := by
  constructor
  · rintro ⟨k, w, θ, U, hsz, hd, hev⟩
    choose wi θi hwi_eq hwi_bd hθi_bd using
      fun j : Fin k => ACC0Thr.exists_intLTF_eq_ltfEval_bitWidth (w j) (θ j)
    let thrList : List IntLTFCode := List.ofFn fun j : Fin k => ⟨List.ofFn (wi j), θi j⟩
    have hlen : thrList.length = k := List.length_ofFn
    let castIn : Fin (n + k) → Fin (n + thrList.length) :=
      Fin.cast (congrArg (n + ·) hlen.symm)
    let topC : Circuit Unbounded.extSignature (n + thrList.length) 1 :=
      U.comp (Circuit.wiring Unbounded.extSignature castIn)
    refine ⟨⟨thrList, topC⟩, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp only [ACC0Thr.AccThrCircuit.eval, topC]
      rw [Circuit.eval_comp]
      have harg : (Circuit.wiring Unbounded.extSignature castIn).eval
            (Unbounded.extInterpretation (modGate m))
            (Fin.append x (ACC0Thr.AccThrCircuit.thrValues ⟨thrList, topC⟩ x)) =
          Fin.append x fun j => WeightedThreshold.ltfEval (w j) (θ j) x := by
        funext idx
        rw [Circuit.eval_wiring]
        simp only [Function.comp_apply, castIn]
        cases idx using Fin.addCases with
        | left i =>
          have hcast : Fin.cast (congrArg (n + ·) hlen.symm) (Fin.castAdd k i) =
              Fin.castAdd thrList.length i := by
            ext
            simp
          rw [hcast, Fin.append_left, Fin.append_left]
        | right j =>
          have hcast : Fin.cast (congrArg (n + ·) hlen.symm) (Fin.natAdd n j) =
              Fin.natAdd n (Fin.cast hlen.symm j) := by
            ext
            simp
          rw [hcast, Fin.append_right, Fin.append_right, ACC0Thr.AccThrCircuit.thrValues]
          dsimp only [thrList]
          simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
          rw [IntLTFCode.eval_ofFn, hwi_eq j x]
      rw [harg, hev x]
    · dsimp only [topC]
      exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, add_zero]; exact hd)
    · dsimp only [ACC0Thr.AccThrCircuit.size, topC]
      rw [Circuit.size_comp, Circuit.size_wiring, zero_add, hlen]
      exact hsz
    · intro g hg
      rw [List.mem_ofFn] at hg
      obtain ⟨j, rfl⟩ := hg
      refine ⟨List.length_ofFn, fun wi_val hmem => ?_, hθi_bd j⟩
      rw [List.mem_ofFn] at hmem
      obtain ⟨i, rfl⟩ := hmem
      exact hwi_bd j i
  · rintro ⟨C, hev, hd, hsz, _⟩
    refine ⟨C.thr.length,
      fun j i => ((C.thr.get j).weights.getD i.val 0 : ℝ),
      fun j => ((C.thr.get j).threshold : ℝ),
      C.top, hsz, hd, fun x => ?_⟩
    rw [← hev x]
    dsimp only [ACC0Thr.AccThrCircuit.eval]
    congr 2
    funext j
    simp only [WeightedThreshold.ltfEval, ACC0Thr.AccThrCircuit.thrValues, IntLTFCode.eval]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact_mod_cast Iff.rfl

/-- **Small-weight integer normal form for `AC⁰[m] ∘ THR`**: unrestricted real weights at the bottom
layer are equivalent to integer-weight `ACC0Thr.AccThrCircuit`s whose weights and thresholds have
length `n` and magnitude at most `2 ^ ACC0Thr.weightBitWidth n`. -/
theorem mem_AC0ModThr_iff_exists_accThr {m : ℕ} {L : Language Bool} :
    L ∈ AC0ModThr m ↔ ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ C : ACC0Thr.AccThrCircuit n 1,
        (∀ x, C.eval m x 0 = L.slice n x) ∧
        C.top.depth ≤ d ∧
        C.size ≤ s n ∧
        ∀ g ∈ C.thr, g.weights.length = n ∧
          (∀ w ∈ g.weights, w.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth n) ∧
          g.threshold.natAbs ≤ 2 ^ ACC0Thr.weightBitWidth n :=
  exists_congr fun d => exists_congr fun s => and_congr_right fun _ =>
    forall_congr' fun n => ACC0Thr.AccThrCircuit.exists_realAccThr_slice_iff m n d (s n) (L.slice n)

/-- Embed any `Unbounded.extSignature` circuit `C` into real-weight `AC⁰[m] ∘ THR` with zero
bottom threshold gates, preserving exact depth and size. -/
theorem ACC0Thr.AccThrCircuit.exists_realAccThr_of_extCircuit {m n d S : ℕ} {f : BooleanFunction n}
    (C : Circuit Unbounded.extSignature n 1)
    (hCc : C.Computes (Unbounded.extInterpretation (modGate m)) (single f))
    (hCd : C.depth ≤ d) (hCs : C.size ≤ S) :
    ∃ (k : ℕ) (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ)
      (U : Circuit Unbounded.extSignature (n + k) 1),
      k + U.size ≤ S ∧ U.depth ≤ d ∧
      ∀ x : BitString n, U.eval (Unbounded.extInterpretation (modGate m))
        (Fin.append x fun j => WeightedThreshold.ltfEval (w j) (θ j) x) 0 = f x := by
  refine ⟨0, Fin.elim0, Fin.elim0,
    C.comp (Circuit.wiring Unbounded.extSignature (Fin.cast (Nat.add_zero n))),
    by
      rw [zero_add, Circuit.size_comp, Circuit.size_wiring, zero_add]
      exact hCs,
    (Circuit.depth_comp_le _ _).trans (by
      simp only [Circuit.depth_wiring, add_zero]
      exact hCd),
    fun x => ?_⟩
  rw [Circuit.eval_comp, Circuit.eval_wiring]
  have harg :
      (Fin.append x (fun j : Fin 0 => WeightedThreshold.ltfEval (Fin.elim0 j) (Fin.elim0 j) x) ∘
        Fin.cast (Nat.add_zero n)) = x := by
    funext i
    simp only [Function.comp_apply]
    have hcast : Fin.cast (Nat.add_zero n) i = Fin.castAdd 0 i := by
      ext
      rfl
    rw [hcast, Fin.append_left]
  rw [harg, congrFun (hCc x) 0, single_apply]

/-- **`AC⁰[m] ⊆ AC⁰[m] ∘ THR`**: taking zero bottom threshold gates embeds `AC0Mod m` into
`AC0ModThr m`. -/
theorem AC0Mod_subset_AC0ModThr (m : ℕ) : AC0Mod m ⊆ AC0ModThr m := by
  intro L hL
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨d, s, hs, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  exact ACC0Thr.AccThrCircuit.exists_realAccThr_of_extCircuit C hCc hCd hCs

/-- **`ACC⁰ ⊆ ACC⁰ ∘ THR`**. -/
theorem ACC0_subset_ACC0Thr : ACC0 ⊆ ACC0Thr := by
  intro L hL
  obtain ⟨m, hm, hLm⟩ := mem_ACC0_iff.1 hL
  exact mem_ACC0Thr_iff.2 ⟨m, hm, AC0Mod_subset_AC0ModThr m hLm⟩

/-- **Per-slice De Morgan compilation of real-weight `AC⁰[m] ∘ THR`** (via
`RealAccThrCircuit.exists_deMorgan_simulation` from
`CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold`): every real-weight
pass-through `AC⁰[m] ∘ THR` circuit on `n` inputs with total gate count `k + U.size ≤ S` compiles
to an equivalent fan-in-two De Morgan circuit of size polynomial in `n`, `S`, and `m`. -/
theorem ACC0Thr.AccThrCircuit.exists_deMorgan_of_realAccThr {m n k S : ℕ}
    (w : Fin k → Fin n → ℝ) (θ : Fin k → ℝ)
    (U : Circuit Unbounded.extSignature (n + k) 1) (hsz : k + U.size ≤ S) :
    ∃ C : Circuit Boolean.signature n 1,
      (∀ x : BitString n,
        C.eval Boolean.interpretation x 0 =
          U.eval (Unbounded.extInterpretation (modGate m))
            (Fin.append x fun j => WeightedThreshold.ltfEval (w j) (θ j) x) 0) ∧
      C.size ≤ (n + S) * (3430 * (n + 1) ^ 3 * (Nat.log 2 (n + 2) + 1) ^ 2) +
        S * (70 * (max m 1 * (n + S) + 1) ^ 2) := by
  let R : RealAccThrCircuit n 1 :=
    { bottomCount := n + k
      bottom := Fin.addCases
        (fun i => ⟨fun j => if j = i then 1 else 0, 1⟩)
        (fun j => ⟨w j, θ j⟩)
      top := U }
  obtain ⟨C, hCe, hCs, _⟩ := R.exists_deMorgan_simulation m
  refine ⟨C, fun x => ?_, ?_⟩
  · rw [congrFun (congrFun hCe x) 0]
    dsimp only [RealAccThrCircuit.eval, R]
    congr 2
    funext idx
    cases idx using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left, Fin.append_left, RealLTF.eval]
      have hsum : (∑ j : Fin n, if x j = true then if j = i then (1 : ℝ) else 0 else 0) =
          if x i = true then 1 else 0 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum]
      cases x i <;> simp
    | right j =>
      simp only [Fin.addCases_right, Fin.append_right, RealLTF.eval, WeightedThreshold.ltfEval]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp
  · have hRbot : R.bottomCount ≤ n + S := by
      dsimp only [R]
      omega
    have hRsz : R.size ≤ n + S := by
      dsimp only [RealAccThrCircuit.size, R]
      omega
    have hUle : U.size ≤ S := by omega
    refine hCs.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hRbot) ?_)
    exact Nat.mul_le_mul hUle
      (Nat.mul_le_mul_left 70 (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hRsz) 1) 2))

/-- **`ACC⁰ ∘ THR ⊆ P/poly`**: follows directly from
`ACC0Thr.AccThrCircuit.exists_deMorgan_of_realAccThr`. -/
theorem ACC0Thr_subset_PPoly : ACC0Thr ⊆ PPoly := by
  intro L hL
  obtain ⟨m, _, _, s, hs, hC⟩ := mem_ACC0Thr_iff.1 hL
  let T (n : ℕ) : ℕ :=
    (n + s n) * (3430 * (n + 1) ^ 3 * (n + 3) ^ 2) +
      s n * (70 * (max m 1 * (n + s n) + 1) ^ 2)
  have hT_poly : PolynomiallyBounded T := by
    dsimp only [T]
    fun_prop
  obtain ⟨cT, dT, hT_le⟩ := polynomiallyBounded_iff_le.1 hT_poly
  refine mem_PPoly.2 (polynomiallyBounded_iff_le.2 ⟨cT, dT, fun n => ?_⟩)
  obtain ⟨k, w, θ, U, hsz, _, hev⟩ := hC n
  obtain ⟨C, hCe, hCs⟩ := ACC0Thr.AccThrCircuit.exists_deMorgan_of_realAccThr w θ U hsz
  have hlog : Nat.log 2 (n + 2) + 1 ≤ n + 3 :=
    Nat.add_le_add_right (Nat.log_le_self 2 (n + 2)) 1
  have hCT : C.size ≤ T n :=
    hCs.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog 2))) _)
  refine (complexity_le_of_computes C (fun x => funext fun o => ?_)).trans (hCT.trans (hT_le n))
  rw [Subsingleton.elim o 0, single_apply, hCe x, hev x]

/-- **Non-vacuity witness**: `Language.ofSlices majority` belongs to `ACC0Thr` with a single bottom
unit-weight LTF gate and depth-`0` top wiring. -/
theorem majority_mem_ACC0Thr : Language.ofSlices majority ∈ ACC0Thr := by
  refine mem_ACC0Thr_iff.2 ⟨2, le_rfl, 0, fun _ => 1, by fun_prop, fun n => ?_⟩
  refine ⟨1, fun _ _ => (1 : ℝ), fun _ => (((n + 1) / 2 : ℕ) : ℝ),
    Circuit.wiring Unbounded.extSignature fun _ => Fin.natAdd n 0,
    by rw [Circuit.size_wiring, add_zero],
    by rw [Circuit.depth_wiring],
    fun x => ?_⟩
  rw [Circuit.eval_wiring, Language.slice_ofSlices]
  simp only [Function.comp_apply, Fin.append_right, WeightedThreshold.ltfEval, majority,
    threshold_apply, BitString.weight_eq_sum_toNat]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hsum : (∑ i : Fin n, (1 : ℝ) * ((x i).toNat : ℝ)) =
      ((∑ i : Fin n, (x i).toNat : ℕ) : ℝ) := by
    simp only [one_mul, Nat.cast_sum]
  rw [hsum, Nat.cast_le]

end Cslib.Circuits.Boolean
