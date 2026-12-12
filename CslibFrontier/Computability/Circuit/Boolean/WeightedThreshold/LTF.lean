/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Depth
public import Cslib.Foundations.Data.BitString

/-!
# Linear threshold functions on finite domains

Evaluation, nonzero coordinate support and magnitude ranks for real-weight threshold
functions on arbitrary finite input types. Restriction and counting arguments can import
this module without the depth-two circuit constructor.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.ltfEval`: evaluation with threshold ties accepted.
* `Cslib.Circuits.Boolean.WeightedThreshold.intLtfEval`: computable integer-weight linear threshold
  evaluation on `BitString k` with ties accepted.
* `Cslib.Circuits.Boolean.WeightedThreshold.ltfSupport`: nonzero input coefficients.
* `Cslib.Circuits.Boolean.WeightedThreshold.ltfWeightRank`: number of nonzero coefficients
  with magnitude at least that of the selected coordinate, including ties.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.ltfEval_intCast`: `ltfEval` on integer-cast weights
  and threshold equals `intLtfEval`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_ltfEval_trace_of_wireDepths_le_succ`: every
  wire of depth at most `d + 1` in a `WeightedThreshold` program is a real-weight LTF of the wires
  of depth at most `d`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

/-- Linear threshold function `decide (θ ≤ ∑ i : ι, a i * (w i).toNat)` on `ι → Bool`. -/
noncomputable def ltfEval {ι : Type*} [Fintype ι] (a : ι → ℝ) (θ : ℝ) (w : ι → Bool) : Bool :=
  decide (θ ≤ ∑ i : ι, a i * (w i).toNat)

/-- Evaluating `op : WeightedThreshold.Op` under `WeightedThreshold.interpretation` is `ltfEval`. -/
theorem interpretation_eq_ltfEval (op : Op) (w : Fin op.arity → Bool) :
    interpretation op w = ltfEval op.weight op.threshold w :=
  rfl

/-- Integer-weight linear threshold function `decide (θ ≤ ∑ i, w i * (x i).toNat)` on
`BitString k`, accepting ties to match `ltfEval`. This uses the `.toNat`-product form matching
`ltfEval` and linear-algebraic dot products (`ltfEval_intCast`); for the extensionally equal
`if`-sum form `∑ i, if y i then w i else 0` used by binary carry-chain synthesis, see
`WeightedThreshold.evalLTF` in
`CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.BinaryCompilation`. -/
def intLtfEval {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) : Bool :=
  decide (θ ≤ ∑ i : Fin k, w i * (x i).toNat)

/-- Evaluating real-weight `ltfEval` on integer-cast weights and threshold equals `intLtfEval`. -/
@[simp]
theorem ltfEval_intCast {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    ltfEval (fun i => (w i : ℝ)) (θ : ℝ) x = intLtfEval w θ x := by
  rw [ltfEval, intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hsum :
      (∑ i : Fin k, (w i : ℝ) * ((x i).toNat : ℝ)) =
        ((∑ i : Fin k, w i * ((x i).toNat : ℤ) : ℤ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [hsum, Int.cast_le]

/-- The active coordinate support `{i : ι | a i ≠ 0}` of a weight vector `a : ι → ℝ`. -/
noncomputable def ltfSupport {ι : Type*} [Fintype ι] (a : ι → ℝ) : Finset ι :=
  univ.filter fun i : ι => a i ≠ 0

@[simp]
theorem mem_ltfSupport {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) :
    i ∈ ltfSupport a ↔ a i ≠ 0 := by
  simp [ltfSupport]

/-- The weight rank `k_i = #{j ∈ ltfSupport a | |a i| ≤ |a j|}` of coordinate `i` in `ltfSupport a`
(counting nonzero weights of magnitude at least `|a i|`). -/
noncomputable def ltfWeightRank {ι : Type*} [Fintype ι] (a : ι → ℝ) (i : ι) : ℕ :=
  #{j ∈ ltfSupport a | |a i| ≤ |a j|}

/-- For every `i ∈ ltfSupport a`, `1 ≤ ltfWeightRank a i`. -/
theorem one_le_ltfWeightRank {ι : Type*} [Fintype ι] {a : ι → ℝ} {i : ι}
    (hi : i ∈ ltfSupport a) : 1 ≤ ltfWeightRank a i :=
  card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩

/-- If `|a i| ≤ |a j|`, then `ltfWeightRank a j ≤ ltfWeightRank a i`. -/
theorem ltfWeightRank_le_of_abs_le {ι : Type*} [Fintype ι] (a : ι → ℝ) {i j : ι}
    (hij : |a i| ≤ |a j|) : ltfWeightRank a j ≤ ltfWeightRank a i :=
  card_le_card fun _ hl => mem_filter.mpr ⟨(mem_filter.mp hl).1, hij.trans (mem_filter.mp hl).2⟩

/-- In any real-weight `WeightedThreshold` program, every wire `w` of depth at most `d + 1` is a
real-weight LTF of the wires of depth at most `d`. -/
theorem exists_ltfEval_trace_of_wireDepths_le_succ {n g d : ℕ} (p : Program signature n g)
    {k : ℕ} (good : Fin k → Wire n g)
    (hcov : ∀ u : Wire n g, p.wireDepths u ≤ d → ∃ idx, good idx = u)
    {w : Wire n g} (hw : p.wireDepths w ≤ d + 1) :
    ∃ (bw : Fin k → ℝ) (bθ : ℝ), ∀ x : BitString n,
      ltfEval bw bθ (fun idx => p.trace interpretation x (good idx)) =
        p.trace interpretation x w := by
  classical
  by_cases hle : p.wireDepths w ≤ d
  · obtain ⟨idx₀, hidx₀⟩ := hcov w hle
    refine ⟨fun idx => if idx = idx₀ then (1 : ℝ) else 0, 1, fun x => ?_⟩
    simp only [ltfEval, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hidx₀]
    cases p.trace interpretation x w <;> simp
  · cases hweq : w with
    | input i => exact (hle (hweq ▸ Nat.zero_le d)).elim
    | gate j =>
      let isRep (idx : Fin k) : Prop :=
        ∃ hu : p.wireDepths (good idx) ≤ d, (hcov (good idx) hu).choose = idx
      refine ⟨fun idx => if isRep idx then lineWeight (p.lines j) (good idx) else 0,
        (p.lines j).op.threshold, fun x => ?_⟩
      change ltfEval _ _ _ = p.eval interpretation x j
      rw [eval_gate_eq p x j, ltfEval]
      have hzero (u : Wire n g) (hu : ¬ p.wireDepths u ≤ d) : lineWeight (p.lines j) u = 0 :=
        sum_eq_zero fun s hs => by
          have hlt := (mem_filter.mp hs).2 ▸ p.wireDepths_lines_lt j s
          have hj : p.depths j ≤ d + 1 := by simpa [hweq] using hw
          omega
      congr 2
      have hfilt :
          (∑ idx : Fin k, (if isRep idx then lineWeight (p.lines j) (good idx) else 0) *
              ((p.trace interpretation x (good idx)).toNat : ℝ)) =
            ∑ idx ∈ univ.filter isRep, lineWeight (p.lines j) (good idx) *
              ((p.trace interpretation x (good idx)).toNat : ℝ) := by
        simp only [ite_mul, zero_mul, sum_filter]
      have hinj : Set.InjOn good (univ.filter isRep : Set (Fin k)) := by
        intro idx₁ h₁ idx₂ h₂ heq
        rcases (mem_filter.mp h₁).2 with ⟨hu₁, hch₁⟩
        rcases (mem_filter.mp h₂).2 with ⟨hu₂, hch₂⟩
        rw [← hch₁, ← hch₂]
        simp only [heq]
      have himg : (∑ idx ∈ univ.filter isRep, lineWeight (p.lines j) (good idx) *
            ((p.trace interpretation x (good idx)).toNat : ℝ)) =
          ∑ u : Wire n g, lineWeight (p.lines j) u * ((p.trace interpretation x u).toNat : ℝ) := by
        rw [← sum_image (f := fun u => lineWeight (p.lines j) u *
          ((p.trace interpretation x u).toNat : ℝ)) (g := good) hinj]
        refine sum_subset (subset_univ _) fun u _ hu => ?_
        have hnot : ¬ p.wireDepths u ≤ d := fun hle' => by
          let idx := (hcov u hle').choose
          have hidx : good idx = u := (hcov u hle').choose_spec
          refine hu (mem_image.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, ?_⟩, hidx⟩)
          refine ⟨hidx.symm ▸ hle', ?_⟩
          simp only [idx, hidx]
        rw [hzero u hnot, zero_mul]
      rw [hfilt, himg, ← (Wire.equiv n g).symm.sum_comp (fun u => lineWeight (p.lines j) u *
        ((p.trace interpretation x u).toNat : ℝ)), Fintype.sum_sum_type]
      rfl

end Cslib.Circuits.Boolean.WeightedThreshold
