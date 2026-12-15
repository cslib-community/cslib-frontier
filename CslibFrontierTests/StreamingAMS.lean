/-
Copyright (c) 2026 Samuel Schlesinger, András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, András Z. Salamon
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Streaming.AMS
import CslibFrontier.Computability.Streaming.CountSketch
import CslibFrontier.Computability.Streaming.DistinctElements
import CslibFrontier.Computability.Streaming.Distinctness
import CslibFrontier.Computability.Streaming.FkEstimator
import CslibFrontier.Computability.Streaming.JoinSize
import CslibFrontier.Computability.Streaming.MisraGries
import CslibFrontier.Computability.Streaming.MomentLowerBound
import CslibFrontier.Computability.Streaming.MultiPass
import CslibFrontier.Computability.Streaming.Nondeterministic
import CslibFrontier.Foundations.Data.Code.HammingBound

/-!
# Tests for streaming algorithms, sketches, equijoin sizes, and memory lower bounds

Concrete `decide` runs, tight-bound witnesses, and failure/boundary controls across:
- `AMS`, `Distinctness`, `DistinctElements`, `Frequency` (equijoin), `FkEstimator`,
  `MisraGries`, `CountSketch`, `JoinSize`, `MomentLowerBound`, `MultiPass`, and `Nondeterministic`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.StreamingAMS

open Cslib Cslib.Probability Cslib.Streaming Finset
open scoped BigOperators

section AMSAndDistinctness

private def sgnBit (y : Fin (2 ^ 1)) : ℤ :=
  if y = 0 then 1 else -1

example :
    freqMoment 2 [(0 : Fin 3), 0, 1] = 5 ∧
    freqMoment 1 [(0 : Fin 3), 0, 1] = 3 ∧
    maxFreq [(0 : Fin 3), 0, 1] = 2 ∧
    maxFreq ([] : List (Fin 3)) = 0 := by
  decide

/-- Store-everything distinctness algorithm (`n + 1` bits, within 1 bit of the lower bound). -/
private def distinctAlg (n : ℕ) : Algorithm (Finset (Fin n) × Bool) (Fin n) Bool where
  init := (∅, true)
  update q a := (insert a q.1, q.2 && decide (a ∉ q.1))
  output q := q.2

example :
    (distinctAlg 3).run [0, 1, 2] = true ∧
    (distinctAlg 3).run [0, 1, 0] = false ∧
    (distinctAlg 3).run [] = true := by
  decide

/-- Without independence AMS fails: a constant sign reports `F₁² = 9` instead of `F₂ = 5`. -/
example : (amsSketch (fun (_ : Unit) (_ : Fin 2) => (0 : Fin (2 ^ 1))) sgnBit 1 1
    (fun _ _ => ())).run [0, 0, 1] = 9 := by
  rw [run_amsSketch]
  have hc : (∑ a ∈ [(0 : Fin 2), 0, 1].toFinset, ([(0 : Fin 2), 0, 1].count a : ℝ) *
      sgnBit (0 : Fin (2 ^ 1))) ^ 2 = 9 := by
    have : ∑ a ∈ [(0 : Fin 2), 0, 1].toFinset, ([(0 : Fin 2), 0, 1].count a : ℝ) = 3 := by
      rw [← Nat.cast_sum, List.sum_toFinset_count_eq_length]
      norm_num
    rw [← Finset.sum_mul, this]
    norm_num [sgnBit]
  have : Nonempty (Fin (2 * 1)) := ⟨⟨0, by norm_num⟩⟩
  simp only [medianOfMeans, hc, Fintype.expect_const, median_const]

end AMSAndDistinctness

section DistinctElements

private def fixedHash : Unit → Fin 4 → Fin 4 := fun _ a => 3 * a + 1

private theorem lowest_fixedHash :
    lowest 2 ([(0 : Fin 4), 1, 0, 2].toFinset.image (kmvKey fixedHash ())) =
      {toLex (0, 1), toLex (1, 0)} := by
  decide

/-- Concrete KMV run (`t = 2` estimates `4` vs `F₀ = 3`; `t = 4` is exact `3`). -/
example : freqMoment 0 [(0 : Fin 4), 1, 0, 2] = 3 := by decide

example : (kmvSketch fixedHash 2 1 fun _ => ()).run [0, 1, 0, 2] = 4 := by
  have hcard : (({toLex (0, 1), toLex (1, 0)} : Finset (Fin 4 ×ₗ Fin 4))).card = 2 := by decide
  have hmax : kmvMaxHash (({toLex (0, 1), toLex (1, 0)} : Finset (Fin 4 ×ₗ Fin 4))) = 1 := by
    decide
  rw [run_kmvSketch]
  simp only [lowest_fixedHash, kmvEstimate_of_le_card hcard.ge, hmax, median_const]
  norm_num

example (ω : Fin 3 → Unit) : (kmvSketch fixedHash 4 3 ω).run [0, 1, 0, 2] = 3 := by
  have h3 : [(0 : Fin 4), 1, 0, 2].toFinset.card = 3 := by decide
  rw [run_kmvSketch_of_card_lt (t := 4) (s := [(0 : Fin 4), 1, 0, 2]) ω (by omega), h3,
    Nat.cast_ofNat]

/-- Constant-hash KMV failure: overestimates `F₀ = 8` by a factor of `2` (`16`). -/
example : (kmvSketch (fun (_ : Unit) (_ : Fin 8) => (0 : Fin 8)) 2 1 fun _ => ()).run
    (List.finRange 8) = 16 := by
  have hlow : lowest 2 ((List.finRange 8).toFinset.image
      (kmvKey (fun (_ : Unit) (_ : Fin 8) => (0 : Fin 8)) ())) =
      {toLex (0, 0), toLex (0, 1)} := by decide
  have hcard : (({toLex (0, 0), toLex (0, 1)} : Finset (Fin 8 ×ₗ Fin 8))).card = 2 := by decide
  have hmax : kmvMaxHash (({toLex (0, 0), toLex (0, 1)} : Finset (Fin 8 ×ₗ Fin 8))) = 0 := by
    decide
  rw [run_kmvSketch]
  simp only [hlow, kmvEstimate_of_le_card hcard.ge, hmax, median_const]
  norm_num

/-- Boundary `t = 0`: KMV always answers `0`. -/
example (ω : Fin 1 → Unit) : (kmvSketch fixedHash 0 1 ω).run [0, 1, 0, 2] = 0 := by
  rw [run_kmvSketch]
  simp only [kmvEstimate_of_le_card (Nat.zero_le _), CharP.cast_eq_zero, zero_mul, zero_div,
    median_const]

end DistinctElements

section EquijoinAndJoinSize

private def leftRel : List (ℕ × ℕ) := [(1, 0), (1, 1), (1, 2), (2, 3)]
private def rightRel : List (ℕ × ℕ) := [(1, 4), (1, 5), (3, 6)]
private def leftOpt : List (Option ℕ × ℕ) := [(some 1, 0), (none, 1), (some 1, 2), (none, 3)]
private def rightOpt : List (Option ℕ × ℕ) := [(none, 4), (some 1, 5), (some 2, 6), (none, 7)]

/-- Equijoin counts on total keys, empty/disjoint relations, and SQL-`NULL` vs `=` on optional keys
(`2` vs `6` pairs). -/
example :
    ((leftRel ×ˢ rightRel).filter fun (a, b) => a.1 = b.1).length = 6 ∧
    joinSize [1, 1, 1, 2] [1, 1, 3] = 6 ∧
    ((([] : List (ℕ × ℕ)) ×ˢ rightRel).filter fun (a, b) => a.1 = b.1).length = 0 ∧
    ((leftRel ×ˢ [(3, 7)]).filter fun (a, b) => a.1 = b.1).length = 0 ∧
    ((leftOpt ×ˢ rightOpt).filter fun (a, b) => ∃ c, a.1 = some c ∧ b.1 = some c).length = 2 ∧
    ((leftOpt ×ˢ rightOpt).filter fun (a, b) => a.1 = b.1).length = 6 ∧
    joinSize [(0 : Fin 3), 1, 1] [1, 1, 2] = 4 ∧
    joinSize ([Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 0].filterMap (Sum.getLeft? (α := Fin 3)))
      ([Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 0].filterMap
        (Sum.getRight? (β := Fin 3))) = 2 := by
  decide

/-- Without independence, the join sketch fails: constant sign reports `1 · 1 = 1` on disjoint
relations `[0]` and `[1]` (`joinSize = 0`). -/
example : (joinSketch (fun (_ : Unit) (_ : Fin 2) => ()) (fun _ => (1 : ℤ)) 1 1
    (fun _ _ => ())).run [Sum.inl 0, Sum.inr 1] = 1 ∧
    joinSize ([Sum.inl 0, Sum.inr 1].filterMap (Sum.getLeft? (α := Fin 2)))
      ([Sum.inl 0, Sum.inr 1].filterMap (Sum.getRight? (β := Fin 2))) = 0 := by
  refine ⟨?_, by decide⟩
  have hl : [Sum.inl 0, Sum.inr 1].filterMap (Sum.getLeft? (α := Fin 2) (β := Fin 2)) = [0] := rfl
  have hr : [Sum.inl 0, Sum.inr 1].filterMap (Sum.getRight? (α := Fin 2) (β := Fin 2)) = [1] := rfl
  rw [run_joinSketch, hl, hr]
  have : Nonempty (Fin (2 * 1)) := ⟨⟨0, by norm_num⟩⟩
  simp [medianOfMeans, median_const]

end EquijoinAndJoinSize

section FkEstimator

example :
    suffixCount [(0 : Fin 2), 1, 0] 0 = 2 ∧
    suffixCount [(0 : Fin 2), 1, 0] 1 = 1 ∧
    suffixCount [(0 : Fin 2), 1, 0] 3 = 0 := by
  decide

example : fkBasicEstimate 2 [(0 : Fin 2), 1, 0] 0 = 9 ∧
    fkBasicEstimate 2 [(0 : Fin 2), 1, 0] 1 = 3 := by
  have h0 : suffixCount [(0 : Fin 2), 1, 0] 0 = 2 := by decide
  have h1 : suffixCount [(0 : Fin 2), 1, 0] 1 = 1 := by decide
  simp only [fkBasicEstimate, h0, h1]
  norm_num

/-- `k = 0` boundary: `fkBasicEstimate 0` vanishes while `F₀ = 1`. -/
example : 𝔼 p : Fin 1, fkBasicEstimate 0 [(0 : Fin 2)] p ≠ freqMoment 0 [(0 : Fin 2)] := by
  have hF : freqMoment 0 [(0 : Fin 2)] = 1 := by decide
  simp [fkBasicEstimate, hF]

example : (fkSketch (α := Fin 2) 2 3 1 1 fun _ _ => 0).run [0, 1, 0] = 9 ∧
    let q := (fkSketch (α := Fin 2) 2 3 1 1 fun _ _ => 0).state [0, 1, 0]
    q.positions 0 0 = 0 ∧ q.step = 3 ∧ q.cells 0 0 = (some 0, 2) := by
  have h : suffixCount [(0 : Fin 2), 1, 0] 0 = 2 := by decide
  refine ⟨?_, ?_⟩
  · rw [run_fkSketch]; simp only [Fin.val_zero, h]; norm_num
  · dsimp only; rw [state_fkSketch]; exact ⟨rfl, rfl, by decide⟩

end FkEstimator

section HeavyHitters

private def sgnBit2 (y : Fin (2 ^ 1)) : ℤ :=
  if y = 0 then 1 else -1

/-- Misra–Gries concrete runs, including tight `m / (k + 1)` bound where `[0, 1, 2, 0, 1, 2]`
leaves both counters empty. -/
example :
    (misraGries 1).state [1, 2, 1, 3, 1] = ({1} : Multiset ℕ) ∧
    (misraGries 2).state [0, 1, 2, 0, 1, 2, 0] = ({0} : Multiset ℕ) ∧
    (misraGries 2).state [0, 1, 2, 0, 1, 2] = (0 : Multiset ℕ) := by
  decide

/-- Without independence, Count-Sketch fails: single bucket + constant sign reports `3` vs `2`. -/
example : (countSketch (fun (_ : Unit) (_ : Fin 2) => (0 : Fin 1))
    (fun (_ : Unit) (_ : Fin 2) => (0 : Fin (2 ^ 1))) sgnBit2 1 fun _ => ((), ())).run
      [0, 0, 1] 0 = 3 := by
  have : Nonempty (Fin (2 * 1)) := ⟨⟨0, by norm_num⟩⟩
  rw [Algorithm.run, state_countSketch, output_countSketch]
  simp only [median_const]
  norm_num [sgnBit2]

end HeavyHitters

section MomentLowerBoundAndMultiPass

/-- `k = 1` fails `freqMoment_graphStream_append_eq_two_mul_iff` (`= 2 * 2` even when words agree),
contrasting `k = 2` (`≠ 2 * 2`). -/
example :
    freqMoment 2 (graphStream ![(0 : Fin 3), 2] ++ graphStream ![0, 1]) = 6 ∧
    freqMoment 0 (graphStream ![(0 : Fin 3), 2] ++ graphStream ![0, 1]) = 3 ∧
    freqMoment 1 (graphStream ![(0 : Fin 3), 2] ++ graphStream ![0, 2]) = 4 ∧
    freqMoment 2 (graphStream ![(0 : Fin 3), 2] ++ graphStream ![0, 1]) ≠ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [freqMoment_graphStream_append_eq]; decide
  · rw [freqMoment_graphStream_append_eq]; decide
  · rw [freqMoment_graphStream_append_eq]; decide
  · rw [Ne, show (4 : ℕ) = 2 * 2 by rfl, freqMoment_graphStream_append_eq_two_mul_iff (by norm_num)]
    decide

/-- Zero-length Hamming bound boundary. -/
example : ∃ C : Finset (Fin 0 → Fin 16), 1 ≤ #C :=
  let ⟨C, hC, _⟩ := Code.exists_two_pow_le_card_and_le_two_mul_hammingDist 0
  ⟨C, hC⟩

private def counter : MultiPass ℕ (Fin 3) ℕ where
  init := 0
  update q _ := q + 1
  output := id
  endPass := id

private def counter₁ : Algorithm ℕ (Fin 3) ℕ where
  init := 0
  update q _ := q + 1
  output := id

example : counter.run 2 [0, 1, 2] = 6 ∧ counter.run 0 [0, 1, 2] = 0 := by decide

example : counter₁.toMultiPass.run 1 [0, 1, 2] = counter₁.run [0, 1, 2] := by simp

/-- `SpaceLE` via `Set.encard`, finiteness of reachable states, and bit monotonicity. -/
example : counter₁.SpaceLE 3 2 ∧ (counter₁.reachable 3).Finite ∧
    Randomized.SpaceLE (PMF.pure counter₁) 3 3 := by
  have hsub : counter₁.reachable 3 ⊆ (Finset.range 4 : Set ℕ) := by
    rintro q ⟨s, hs, rfl⟩
    have hst : ∀ (t : List (Fin 3)) (k : ℕ), counter₁.stateFrom k t = k + t.length := by
      intro t
      induction t with
      | nil => simp
      | cons _ t ih =>
        intro k
        rw [Algorithm.stateFrom_cons, ih]
        change k + 1 + t.length = k + (t.length + 1)
        omega
    have hq : counter₁.state s = s.length := by
      simpa [Algorithm.state, counter₁] using hst s 0
    simp only [hq, Finset.mem_coe, Finset.mem_range]
    omega
  have hsp : counter₁.SpaceLE 3 2 :=
    counter₁.spaceLE_iff_encard_le.2 <|
      (Set.encard_le_encard hsub).trans_eq (by rw [Set.encard_coe_eq_coe_finsetCard]; norm_num)
  exact ⟨hsp, hsp.finite_reachable, (Randomized.spaceLE_pure hsp).mono_bits (by omega)⟩

private def acceptAll : Nondeterministic.Algorithm Unit (Fin 3) Bool where
  init := ()
  update _ _ := Set.univ
  endPass _ := Set.univ
  output _ := true

example : Cslib.Communication.Nondeterministic.ecomplexityFun true (fun (_ _ : Unit) => true)
    Set.univ Set.univ ≤ ((2 * 1 - 1) * 0 : ℕ) := by
  refine acceptAll.ecomplexityFun_le_of_spaceLE (m := 0) one_pos
    ⟨fun _ => Fin.elim0, fun _ _ _ _ _ => rfl⟩ (fun _ => []) (fun _ => []) (fun _ _ => le_rfl) id
    true _ fun _ _ => ?_
  simp only [id, true_iff]
  exact ⟨true, ⟨(), acceptAll.mem_passes_succ.2 ⟨(), rfl, acceptAll.mem_pass.2 ⟨(), rfl, trivial⟩⟩,
    rfl⟩, rfl⟩

end MomentLowerBoundAndMultiPass

end CslibFrontierTests.StreamingAMS
