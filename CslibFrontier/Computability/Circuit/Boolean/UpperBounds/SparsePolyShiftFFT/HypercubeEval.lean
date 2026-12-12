/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UpperBounds.SparsePolyShiftFFT.Basic
import CslibFrontier.Computability.Circuit.Simps
import Mathlib.Tactic.Ring

/-!
# Explicit `B₂` (XOR-linear) butterfly for Boolean-cube multilinear evaluation over `ZMod 2`

Constructs the pure-XOR Boolean butterfly `hypercubeEvalB2 k` over `B₂`
(`Cslib.Circuits.fullSignature 2 Bool`, `Cslib.Circuits.fullInterpretation`) evaluating the
`k`-variate multilinear polynomial `∑_{i < 2 ^ k} c_i ∏_{j : bit_j(i) = 1} x_j` over `ZMod 2` at
all `2 ^ k` points of the Boolean cube `𝔽₂^k` (equivalently, the `ZMod 2` subset-zeta / Möbius
transform).

## Main definitions

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.hypercubePolyEval`: exact submask-sum evaluation of a
  `k`-variate multilinear polynomial over `ZMod 2` at `u ∈ 𝔽₂^k`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.hypercubeEvalB2`: recursive `k * 2 ^ (k - 1)`-gate,
  depth-`≤ k` pure-XOR `B₂` butterfly circuit for `hypercubePolyEval k`.

## Main results

* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_hypercubeEvalB2`: exact correctness of
  `hypercubeEvalB2 k` against `hypercubePolyEval k`.
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.eval_hypercubeEvalB2_involutive`: exact self-inverse
  involutivity (Möbius interpolation over `𝔽₂^k`).
* `Cslib.Circuits.Boolean.SparsePolyShiftFFT.size_hypercubeEvalB2`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.depth_hypercubeEvalB2_le`,
  `Cslib.Circuits.Boolean.SparsePolyShiftFFT.cost_binaryB2Cost_hypercubeEvalB2`: exact gate count
  `k * 2 ^ (k - 1)`, depth bound `≤ k`, and pure-XOR `binaryB2Cost = size`.

## Implementation notes

* Each recursion level splits the `2 ^ (k + 1)`-entry coefficient vector along its top bit via
  `hypercubeStepB2 : (c₀, c₁) ↦ (c₀, c₀ ⊕ c₁)` and recurses in parallel on the two halves, matching
  the subset-zeta butterfly while keeping all gates pure binary XORs.
* `finLo` and `finHi` from `Basic` express lower/upper half indexing without inline `Fin` proof
  plumbing.
-/

public section

namespace Cslib.Circuits.Boolean.SparsePolyShiftFFT

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean.SemiCircuit
open Finset

/-- Exact evaluation of the `k`-variate multilinear polynomial
`∑_{i < 2^k} c_i ∏_{j : bit_j(i) = 1} x_j` over `ZMod 2` at point `u ∈ 𝔽₂^k` (coded by
`Fin (2 ^ k)`): the sum over submasks `i ⊆ u`. -/
@[expose] def hypercubePolyEval (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) : Bool :=
  bitEquiv (∑ i : Fin (2 ^ k),
    if ∀ j : Fin k, i.val.testBit j.val = true → u.val.testBit j.val = true then
      bitEquiv.symm (c i)
    else 0)

/-- One butterfly stage of the Boolean-cube evaluator: maps `(c₀, c₁)` to `(c₀, c₀ ⊕ c₁)` using
`2 ^ k` XOR gates and depth `≤ 1`. -/
private def hypercubeStepB2 (k : ℕ) :
    Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ (k + 1)) :=
  have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
  let lo : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ k) :=
    Circuit.wiring (fullSignature 2 Bool) fun j : Fin (2 ^ k) =>
      Fin.cast h2 (Fin.castAdd (2 ^ k) j)
  let hi : Circuit (fullSignature 2 Bool) (2 ^ (k + 1)) (2 ^ k) :=
    Circuit.pi fun j : Fin (2 ^ k) =>
      xorGate (Fin.cast h2 (Fin.castAdd (2 ^ k) j)) (Fin.cast h2 (Fin.natAdd (2 ^ k) j))
  (Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)).comp (lo.append hi)

/-- Explicit pure-XOR `B₂` circuit for binary-tree Boolean-cube multipoint evaluation over `ZMod 2`
in `k * 2 ^ (k - 1)` XOR gates and depth `≤ k`. -/
def hypercubeEvalB2 : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k) (2 ^ k)
  | 0 => Circuit.wiring (fullSignature 2 Bool) id
  | k + 1 =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    let splitIn := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2)
    let mergeOut := Circuit.wiring (fullSignature 2 Bool) (Fin.cast h2.symm)
    mergeOut.comp ((((hypercubeEvalB2 k).parallel (hypercubeEvalB2 k)).comp splitIn).comp
      (hypercubeStepB2 k))

private theorem eval_hypercubeStepB2_lo (k : ℕ) (c : BitString (2 ^ (k + 1))) (j : Fin (2 ^ k)) :
    (hypercubeStepB2 k).eval fullInterpretation c (finLo j) = c (finLo j) := by
  unfold hypercubeStepB2
  simp only [circuit_simps, finCast_finLo, Fin.append_left]
  rfl

private theorem eval_hypercubeStepB2_hi (k : ℕ) (c : BitString (2 ^ (k + 1))) (j : Fin (2 ^ k)) :
    (hypercubeStepB2 k).eval fullInterpretation c (finHi j) = (c (finLo j) ^^ c (finHi j)) := by
  unfold hypercubeStepB2
  simp only [circuit_simps, finCast_finHi, Fin.append_right, eval_xorGate]
  rfl

private theorem testBit_submask_succ_lo {k : ℕ} (i u' : Fin (2 ^ k)) :
    (∀ j : Fin (k + 1), i.val.testBit j.val = true → u'.val.testBit j.val = true) ↔
      (∀ j : Fin k, i.val.testBit j.val = true → u'.val.testBit j.val = true) := by
  constructor
  · intro h j hj
    exact h j.castSucc hj
  · intro h j hj
    refine Fin.lastCases ?_ (fun j' => h j') j hj
    intro hlast
    rw [Fin.val_last, testBit_self_of_lt i.isLt] at hlast
    exact absurd hlast Bool.false_ne_true

private theorem testBit_submask_succ_hi {k : ℕ} (a u' : Fin (2 ^ k)) {aval : ℕ}
    (ha_lo : ∀ j : Fin k, aval.testBit j.val = a.val.testBit j.val) :
    (∀ j : Fin (k + 1), aval.testBit j.val = true → (2 ^ k + u'.val).testBit j.val = true) ↔
      (∀ j : Fin k, a.val.testBit j.val = true → u'.val.testBit j.val = true) := by
  constructor
  · intro h j hj
    have := h j.castSucc (by simpa [Fin.val_castSucc, ha_lo j] using hj)
    rwa [Fin.val_castSucc, testBit_two_pow_add j.isLt] at this
  · intro h j hj
    refine Fin.lastCases ?_ (fun j' hj' => ?_) j hj
    · rw [Fin.val_last, testBit_self_two_pow_add u'.isLt]
      exact fun _ => rfl
    · rw [Fin.val_castSucc, ha_lo j'] at hj'
      rw [Fin.val_castSucc, testBit_two_pow_add j'.isLt]
      exact h j' hj'

private theorem eval_hypercubeEvalB2_succ_lo (k : ℕ) (c : BitString (2 ^ (k + 1)))
    (u' : Fin (2 ^ k)) :
    (hypercubeEvalB2 (k + 1)).eval fullInterpretation c (finLo u') =
      (hypercubeEvalB2 k).eval fullInterpretation (c ∘ finLo) u' := by
  simp only [hypercubeEvalB2, circuit_simps, Circuit.eval_parallel, finCast_finLo, Fin.append_left]
  congr 1
  funext i
  exact eval_hypercubeStepB2_lo k c i

private theorem eval_hypercubeEvalB2_succ_hi (k : ℕ) (c : BitString (2 ^ (k + 1)))
    (u' : Fin (2 ^ k)) :
    (hypercubeEvalB2 (k + 1)).eval fullInterpretation c (finHi u') =
      (hypercubeEvalB2 k).eval fullInterpretation
        (fun i => (c ∘ finLo) i ^^ (c ∘ finHi) i) u' := by
  simp only [hypercubeEvalB2, circuit_simps, Circuit.eval_parallel, finCast_finHi, Fin.append_right]
  congr 1
  funext i
  exact eval_hypercubeStepB2_hi k c i

/-- **Correctness of `hypercubeEvalB2`:** computes `hypercubePolyEval k` at every point of
`𝔽₂^k`. -/
theorem eval_hypercubeEvalB2 (k : ℕ) (c : BitString (2 ^ k)) (u : Fin (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation c u = hypercubePolyEval k c u := by
  induction k with
  | zero =>
    obtain rfl : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    simp [hypercubeEvalB2, hypercubePolyEval]
  | succ k ih =>
    have h2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := (two_pow_succ_eq k).symm
    -- Split the submask sum into lower (`bit_k = 0`) and upper (`bit_k = 1`) index halves.
    have hsplitSum :
        (∑ i : Fin (2 ^ (k + 1)),
          if ∀ j : Fin (k + 1), i.val.testBit j.val = true → u.val.testBit j.val = true then
            bitEquiv.symm (c i) else 0) =
        (∑ i : Fin (2 ^ k),
          if ∀ j : Fin (k + 1), i.val.testBit j.val = true → u.val.testBit j.val = true then
            bitEquiv.symm (c (finLo i)) else 0) +
        (∑ i : Fin (2 ^ k),
          if ∀ j : Fin (k + 1), (2 ^ k + i.val).testBit j.val = true → u.val.testBit j.val = true
          then bitEquiv.symm (c (finHi i)) else 0) := by
      rw [← Fin.sum_congr' _ h2, Fin.sum_univ_add]
      rfl
    by_cases hu : u.val < 2 ^ k
    · -- Lower half of the hypercube (`bit_k(u) = 0`): upper-half submasks vanish.
      let u' : Fin (2 ^ k) := ⟨u.val, hu⟩
      have hu_eq : u = finLo u' := Fin.ext rfl
      rw [hu_eq, eval_hypercubeEvalB2_succ_lo, ih, hypercubePolyEval, hypercubePolyEval, ← hu_eq,
        hsplitSum]
      have hhi0 :
          (∑ i : Fin (2 ^ k),
            if ∀ j : Fin (k + 1), (2 ^ k + i.val).testBit j.val = true →
                u.val.testBit j.val = true then bitEquiv.symm (c (finHi i)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hall => ?_
        have hlast := hall (Fin.last k) (testBit_self_two_pow_add i.isLt)
        rw [Fin.val_last, testBit_self_of_lt hu] at hlast
        exact Bool.false_ne_true hlast
      rw [hhi0, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u', testBit_submask_succ_lo i u']
      rfl
    · -- Upper half of the hypercube (`bit_k(u) = 1`): both index halves contribute.
      let u' : Fin (2 ^ k) := ⟨u.val - 2 ^ k, by omega⟩
      have huval : u.val = 2 ^ k + u'.val := by
        simp only [u']
        omega
      have hu_eq : u = finHi u' := Fin.ext huval
      rw [hu_eq, eval_hypercubeEvalB2_succ_hi, ih, hypercubePolyEval, hypercubePolyEval, ← hu_eq,
        hsplitSum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlo_iff := testBit_submask_succ_hi i u' (fun _ => rfl)
      have hhi_iff := testBit_submask_succ_hi i u' (fun j => testBit_two_pow_add j.isLt)
      simp only [huval, hlo_iff, hhi_iff]
      split_ifs
      · rw [← Bool.add_eq_xor, map_add]
        rfl
      · simp

private theorem hypercubeEvalB2_xor (k : ℕ) (a b : BitString (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation (fun i => a i ^^ b i) =
      fun u => (hypercubeEvalB2 k).eval fullInterpretation a u ^^
        (hypercubeEvalB2 k).eval fullInterpretation b u := by
  funext u
  rw [eval_hypercubeEvalB2, eval_hypercubeEvalB2, eval_hypercubeEvalB2]
  simp only [hypercubePolyEval, ← Bool.add_eq_xor, ← map_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [map_add]
  · simp

/-- **Involutivity of `hypercubeEvalB2`:** evaluating twice recovers the coefficient vector
(exact Möbius interpolation over `𝔽₂^k`). -/
theorem eval_hypercubeEvalB2_involutive (k : ℕ) (c : BitString (2 ^ k)) :
    (hypercubeEvalB2 k).eval fullInterpretation
      ((hypercubeEvalB2 k).eval fullInterpretation c) = c := by
  induction k with
  | zero => simp [hypercubeEvalB2]
  | succ k ih =>
    let y := (hypercubeEvalB2 (k + 1)).eval fullInterpretation c
    have hy0 : y ∘ finLo = (hypercubeEvalB2 k).eval fullInterpretation (c ∘ finLo) :=
      funext fun i => eval_hypercubeEvalB2_succ_lo k c i
    have hy1 : y ∘ finHi =
        (hypercubeEvalB2 k).eval fullInterpretation
          (fun i => (c ∘ finLo) i ^^ (c ∘ finHi) i) :=
      funext fun i => eval_hypercubeEvalB2_succ_hi k c i
    funext u
    by_cases hu : u.val < 2 ^ k
    · -- Lower half recovers `c ∘ finLo` directly from the inductive hypothesis.
      let u' : Fin (2 ^ k) := ⟨u.val, hu⟩
      have hu_eq : u = finLo u' := Fin.ext rfl
      rw [hu_eq, eval_hypercubeEvalB2_succ_lo]
      change (hypercubeEvalB2 k).eval fullInterpretation (y ∘ finLo) u' = c (finLo u')
      rw [hy0, ih (c ∘ finLo)]
      rfl
    · -- Upper half cancels the `c ∘ finLo` contribution via XOR linearity.
      let u' : Fin (2 ^ k) := ⟨u.val - 2 ^ k, by omega⟩
      have hu_eq : u = finHi u' := Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hu)).symm
      rw [hu_eq, eval_hypercubeEvalB2_succ_hi]
      have harg : (fun i : Fin (2 ^ k) => (y ∘ finLo) i ^^ (y ∘ finHi) i) =
          (hypercubeEvalB2 k).eval fullInterpretation (c ∘ finHi) := by
        funext i
        rw [hy0, hy1, hypercubeEvalB2_xor]
        dsimp only
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      change (hypercubeEvalB2 k).eval fullInterpretation
        (fun i => (y ∘ finLo) i ^^ (y ∘ finHi) i) u' = c (finHi u')
      rw [harg, ih (c ∘ finHi)]
      rfl

private theorem size_hypercubeStepB2 (k : ℕ) : (hypercubeStepB2 k).size = 2 ^ k := by
  simp [hypercubeStepB2, circuit_simps]

private theorem depth_hypercubeStepB2_le (k : ℕ) : (hypercubeStepB2 k).depth ≤ 1 := by
  circuit_bound [hypercubeStepB2, depth_xorGate]

private theorem cost_binaryB2Cost_hypercubeStepB2 (k : ℕ) :
    (hypercubeStepB2 k).program.cost binaryB2Cost = 2 ^ k := by
  simp only [hypercubeStepB2, circuit_simps, cost_binaryB2Cost_xorGate, Nat.zero_add,
    Nat.add_zero, Nat.mul_one]

/-- **Exact gate count of `hypercubeEvalB2`:** `k * 2 ^ (k - 1)` XOR gates. -/
theorem size_hypercubeEvalB2 (k : ℕ) : (hypercubeEvalB2 k).size = k * 2 ^ (k - 1) := by
  fun_induction hypercubeEvalB2 k with
  | case1 => simp
  | case2 k _ splitIn mergeOut ih =>
    simp only [splitIn, mergeOut, circuit_simps, Circuit.size_parallel, size_hypercubeStepB2]
    rw [ih, Nat.add_zero, Nat.zero_add, Nat.succ_eq_add_one]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- **Depth bound of `hypercubeEvalB2`:** at most `k = Nat.log 2 (2 ^ k)`. -/
theorem depth_hypercubeEvalB2_le (k : ℕ) : (hypercubeEvalB2 k).depth ≤ k := by
  fun_induction hypercubeEvalB2 k with
  | case1 => simp
  | case2 k _ _ _ ih =>
    exact depth_wiring_parallel_wiring_comp_le _ _ _ _ _ ih ih (depth_hypercubeStepB2_le k)

/-- **Pure binary-XOR cost of `hypercubeEvalB2`:** every gate has `binaryB2Cost = 1`. -/
theorem cost_binaryB2Cost_hypercubeEvalB2 (k : ℕ) :
    (hypercubeEvalB2 k).program.cost binaryB2Cost = (hypercubeEvalB2 k).size := by
  fun_induction hypercubeEvalB2 k with
  | case1 => simp [circuit_simps]
  | case2 k _ splitIn mergeOut ih =>
    simp only [splitIn, mergeOut, circuit_simps, Circuit.cost_program_parallel,
      Circuit.size_parallel]
    rw [cost_binaryB2Cost_hypercubeStepB2, size_hypercubeStepB2, ih]

end Cslib.Circuits.Boolean.SparsePolyShiftFFT
