/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Sparse
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Complexity.Classes.EXP.SelfSim
import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy
import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Length-increasing one-one completeness and density of `E` and `EXP`

This module formalizes unconditional structural-complexity theorems for deterministic exponential
time (`E = ⋃_k DTIME(2 ^ (k * n))` and `EXP = ⋃_k DTIME(2 ^ (n ^ k))` on multi-tape Turing
machines), for arbitrary types and encodings `encA : α ↪ List Bool`, `encB : β ↪ List Bool`:

1. **Berman's `≤₁,ₗᵢ`-completeness theorem for `E` [Berman1977] and its `EXP` counterpart
   (adapting [Berman1977]):** every `≤_m^p`-complete language `A` for `E` (resp. `EXP`) is
   complete under **polynomial-time, injective, strictly length-increasing reductions**
   (`Cslib.Complexity.PolyTimeLengthIncreasingOneOneReducible`, `≤₁,ₗᵢ`, with
   `|encB b| < |encA (f b)|` for **all** `b : β` without finite exceptions):
   `Cslib.Complexity.PolyTimeComplete.lengthIncreasingOneOne_of_E` and
   `Cslib.Complexity.PolyTimeComplete.lengthIncreasingOneOne_of_EXP`.
   Note that `≤₁,ₗᵢ` does **not** assert polynomial-time invertibility (and hence does not claim
   `PolyTimeIsomorphic`, which is distinct from `≤₁,ₗᵢ` and remains oracle-dependent for `E`).
   `lengthIncreasingOneOne_of_EXP` adapts the same collision-and-length diagonalization to
   polynomial-exponent padding `2 ^ |w| ^ K`.
2. **Non-sparseness (`≤_m^p`-case) and exponential lower density:**
   - `Cslib.Complexity.PolyTimeHard.not_mem_SPARSE_of_E` and
     `Cslib.Complexity.PolyTimeHard.not_mem_SPARSE_of_EXP`: no `≤_m^p`-hard set for `E` or `EXP`
     under any encoding `encB : β ↪ List Bool` is sparse. These are the `≤_m^p`-cases of the
     strictly stronger `≤ᵖ_{btt}` non-sparseness theorems
     `Cslib.Complexity.PolyTimeBTTHard.not_mem_SPARSE_of_E` and
     `Cslib.Complexity.PolyTimeBTTHard.not_mem_SPARSE_of_EXP` ([Watanabe][Watanabe1987],
     [Buhrman and Homer][BuhrmanHomer1992]), recovering the `≤_m^p` non-sparseness theorem of
     [Berman and Hartmanis][BermanHartmanis1975] (journal version [BermanHartmanis1977]).
   - `Cslib.Complexity.PolyTimeComplete.exponential_density_of_E` and
     `Cslib.Complexity.PolyTimeComplete.exponential_density_of_EXP`: every `≤_m^p`-complete set `A`
     for `E` or `EXP` under any encoding `encA` has exponential lower density
     (`∃ k n₀, ∀ n ≥ n₀, 2 ^ n ≤ Set.ncard {a ∈ A | (encA a).length ≤ (n + 1) ^ k}`), obtained by
     applying `≤₁,ₗᵢ`-completeness to `Set.univ ∈ P ⊆ E ⊆ EXP`.

## Construction

Words carry a delimited machine description `d`, a delimited unary padding marker `m`, and a
payload `b`:
`tagWord d m b = delimit (eDesc d) ++ delimit (List.replicate m false) ++ b`. Using `undelimit`
and `dropDelimited`, a polynomial-time procedure with unary exponential padding `N = G |w|`
simulates the machine `d` on `w` for `N` steps (`Cslib.Complexity.simFramedSelf w N`):

* If `d` halts with an output `y` no longer than `w`, the diagonal language flips `A(y)` (decided
  within `κA N` steps), forcing any poly-time reduction `f` from the diagonal language to `A` to
  strictly increase encoded length on all padded descriptions `tagWord d m₀ b`
  (`|encA (f w)| > |w| > |b|`).
* Otherwise, it searches `j < index b` (which fits below `2 ^ |w| ≤ N` because `|b| + 2 ≤ |w|`)
  for the least earlier payload `word j` with the same encoded image `y` under `d`. If one exists,
  it flips `B(word j)`; otherwise it outputs `B(b)`. Any collision `r b₁ = r b₂` with minimal
  preimage `b₀` forces `M(tagWord d m₀ b₀) = B(b₀)` while `M(tagWord d m₀ b₂) = !B(b₀)`,
  contradicting the reduction. Hence `r b := f (tagWord d m₀ b)` is automatically strictly
  length-increasing, injective, and reduces `B` to `A` on **every** input `b : List Bool` without
  finite exceptions.

## Main results

* `Cslib.Complexity.PolyTimeComplete.lengthIncreasingOneOne_of_E`: Berman's `≤₁,ₗᵢ`-completeness
  theorem for `E`.
* `Cslib.Complexity.PolyTimeComplete.lengthIncreasingOneOne_of_EXP`: the `EXP` counterpart of
  Berman's `≤₁,ₗᵢ`-completeness theorem.
* `Cslib.Complexity.PolyTimeHard.not_mem_SPARSE_of_E`,
  `Cslib.Complexity.PolyTimeHard.not_mem_SPARSE_of_EXP`: no `≤_m^p`-hard problem for `E` or `EXP`
  is sparse (any encoding; `≤_m^p`-case of `PolyTimeBTTHard.not_mem_SPARSE_of_E/_EXP`).
* `Cslib.Complexity.PolyTimeComplete.exponential_density_of_E`,
  `Cslib.Complexity.PolyTimeComplete.exponential_density_of_EXP`: exponential lower density of every
  `≤_m^p`-complete set for `E` or `EXP`.

## References

* [L. Berman, *Polynomial Reducibilities and Complete Sets*][Berman1977]
* [L. Berman, J. Hartmanis, *On Isomorphisms and Density of NP and Other Complete
  Sets*][BermanHartmanis1975]
* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1977]
* [H. Buhrman, S. Homer, *Superpolynomial Circuits, Almost Sparse Oracles and the Exponential
  Hierarchy*][BuhrmanHomer1992]
* [O. Watanabe, *A comparison of polynomial time completeness notions*][Watanabe1987]
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Complexity

open Ladner

/-! ### Part 1: Self-delimiting tagged inputs and universal simulation helpers -/

section Tagging

/-- Tagged word carrying a delimited machine description `d`, a delimited unary threshold marker
`m`, and a payload `b`. -/
private def tagWord (d : Desc) (m : ℕ) (b : List Bool) : List Bool :=
  delimit (eDesc d) ++ delimit (List.replicate m false) ++ b

/-- Extract the payload `b` from a tagged word `w`. -/
private def payloadOf (w : List Bool) : List Bool :=
  dropDelimited (dropDelimited w)

/-- Replace the payload of a tagged word `w` by `b'`, preserving its description and marker. -/
private def retagOf (w b' : List Bool) : List Bool :=
  delimit (undelimit w) ++ delimit (undelimit (dropDelimited w)) ++ b'

/-- Search `List.range N` for the `Ladner.index` of `b` (exact whenever `index b < N`). -/
private def findIdx (b : List Bool) (N : ℕ) : ℕ :=
  ((List.range N).find? fun j => decide (word j = b)).elim 0 id

private theorem undelimit_tagWord (d : Desc) (m : ℕ) (b : List Bool) :
    undelimit (tagWord d m b) = eDesc d := by
  dsimp only [tagWord]
  rw [List.append_assoc, undelimit_delimit_append]

private theorem dropDelimited_tagWord (d : Desc) (m : ℕ) (b : List Bool) :
    dropDelimited (tagWord d m b) = delimit (List.replicate m false) ++ b := by
  dsimp only [tagWord]
  rw [List.append_assoc, dropDelimited_delimit_append]

private theorem payloadOf_tagWord (d : Desc) (m : ℕ) (b : List Bool) :
    payloadOf (tagWord d m b) = b := by
  dsimp only [payloadOf]
  rw [dropDelimited_tagWord, dropDelimited_delimit_append]

private theorem retagOf_tagWord (d : Desc) (m : ℕ) (b b' : List Bool) :
    retagOf (tagWord d m b) b' = tagWord d m b' := by
  dsimp only [retagOf]
  rw [undelimit_tagWord, dropDelimited_tagWord, undelimit_delimit_append]
  rfl

private theorem length_tagWord (d : Desc) (m : ℕ) (b : List Bool) :
    (tagWord d m b).length = 2 * (eDesc d).length + 1 + (2 * m + 1) + b.length := by
  simp only [tagWord, List.length_append, length_delimit, List.length_replicate]

private theorem lt_length_tagWord (d : Desc) (m : ℕ) (b : List Bool) :
    b.length < (tagWord d m b).length := by
  rw [length_tagWord]
  omega

private theorem le_length_tagWord_marker (d : Desc) (m : ℕ) (b : List Bool) :
    m ≤ (tagWord d m b).length := by
  rw [length_tagWord]
  omega

private theorem index_lt_two_pow_length_tagWord (d : Desc) (m : ℕ) (b : List Bool) :
    index b < 2 ^ (tagWord d m b).length := by
  have h1 := index_add_two_le b
  have h2 : b.length + 1 ≤ (tagWord d m b).length := by
    rw [length_tagWord]
    omega
  have h3 : 2 ^ (b.length + 1) ≤ 2 ^ (tagWord d m b).length :=
    Nat.pow_le_pow_right (by norm_num) h2
  omega

private theorem length_word_le_of_le_index {j : ℕ} {b : List Bool} (hj : j ≤ index b) :
    (word j).length ≤ b.length := by
  have h1 := two_pow_length_word_le j
  have h2 := index_add_two_le b
  have hlt : 2 ^ (word j).length < 2 ^ (b.length + 1) := by omega
  have hlt' : (word j).length < b.length + 1 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

private theorem findIdx_eq_index {b : List Bool} {N : ℕ} (hN : index b < N) :
    findIdx b N = index b := by
  dsimp only [findIdx]
  have hf : (List.range N).find? (fun j => decide (word j = b)) = some (index b) := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [word_index], List.mem_range.mpr hN, fun j hj => ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    rintro rfl
    rw [index_word] at hj
    exact lt_irrefl _ hj
  rw [hf]
  rfl

private theorem computableInPolyTime_payloadOf :
    ComputableInPolyTime payloadOf encBits encBits :=
  ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.dropDelimited

private theorem computableInPolyTime_retagOf :
    ComputableInPolyTime (fun p : List Bool × List Bool => retagOf p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold retagOf
  fun_prop

private theorem computableInPolyTime_findIdx :
    ComputableInPolyTime (fun p : List Bool × ℕ => findIdx p.1 p.2)
      (encProd encBits encUnary) encUnary := by
  unfold findIdx
  fun_prop

end Tagging

/-! ### Part 2: Berman (1977) `≤₁,ₗᵢ`-completeness for `E` and `EXP` -/

section LengthIncreasingCompleteness

/-- **Berman collision-and-length diagonal test**: on `(w, N)`, simulates the machine `d` encoded
at the start of `w` for `N` steps. If it halts with output `y` of length `≤ |w|`, flips `A(y)`
(within `κA N` steps); otherwise searches `j < findIdx (payloadOf w) N` for the least earlier
payload `word j` with the same output `y`, flipping `B(word j)` if found and answering
`B(payloadOf w)` otherwise. -/
private noncomputable def bermanCollisionTest (dA dB : Desc) (κA κB : ℕ → ℕ)
    (p : List Bool × ℕ) : Bool :=
  let w := p.1
  let N := p.2
  let res := simFramedSelf w N
  let b := payloadOf w
  if res.2 = true then
    if res.1.length ≤ w.length then
      !decide (universal (dA, res.1, κA N) = ([eBit true], true))
    else
      let idx := findIdx b N
      ((List.range idx).find? fun j =>
          decide (simFramedSelf (retagOf w (word j)) N = (res.1, true))).elim
        (decide (universal (dB, b.map eBit, κB N) = ([eBit true], true)))
        (fun j₀ => !decide (universal (dB, (word j₀).map eBit, κB N) = ([eBit true], true)))
  else
    decide (universal (dB, b.map eBit, κB N) = ([eBit true], true))

private theorem computableInPolyTime_bermanCollisionTest (dA dB : Desc) {κA κB : ℕ → ℕ}
    (hκA : ComputableInPolyTime κA encUnary encUnary)
    (hκB : ComputableInPolyTime κB encUnary encUnary) :
    ComputableInPolyTime (bermanCollisionTest dA dB κA κB) (encProd encBits encUnary) encBool := by
  have hpay := computableInPolyTime_payloadOf
  have hretag := computableInPolyTime_retagOf
  have hsim := computableInPolyTime_simFramedSelf
  have hfind := computableInPolyTime_findIdx
  unfold bermanCollisionTest
  fun_prop

/-- Step 1 of Berman's diagonalization: any reduction `f` from the collision-and-length diagonal
language to `A` strictly lengthens `tagWord d m₀ b` beyond its own length. -/
private theorem bermanCollisionTest_long {α : Type} {encA : α ↪ List Bool}
    {A : Set α} {gA : α → Bool} (hgA : ∀ a, a ∈ A ↔ gA a = true)
    {dA dB d : Desc} {κA κB G : ℕ → ℕ} {m₀ : ℕ} {f : List Bool → α} {b : List Bool}
    (hfA : (bermanCollisionTest dA dB κA κB (tagWord d m₀ b, G (tagWord d m₀ b).length) = true) ↔
      f (tagWord d m₀ b) ∈ A)
    (hsim0 : simFramedSelf (tagWord d m₀ b) (G (tagWord d m₀ b).length) =
      ((encA (f (tagWord d m₀ b))).map eBit, true))
    (hdA : ∀ a : α, (encA a).length ≤ (tagWord d m₀ b).length →
      universal (dA, (encA a).map eBit, κA (G (tagWord d m₀ b).length)) = ([eBit (gA a)], true)) :
    (tagWord d m₀ b).length < (encA (f (tagWord d m₀ b))).length := by
  by_contra! hle
  have hA0 := hdA (f (tagWord d m₀ b)) hle
  have hmem := hfA
  simp only [bermanCollisionTest, hsim0, List.length_map, hle, ↓reduceIte, hA0, hgA] at hmem
  cases hgf : gA (f (tagWord d m₀ b)) <;> simp [hgf, eBit] at hmem

/-- Evaluation of `bermanCollisionTest` at `(tagWord d m₀ b, G |tagWord d m₀ b|)` once the
reduction strictly increases length: it checks for the least earlier colliding payload `word j`. -/
private theorem bermanCollisionTest_eval_tagWord {α : Type} [DecidableEq α] {encA : α ↪ List Bool}
    {gB : List Bool → Bool} {dA dB d : Desc} {κA κB G : ℕ → ℕ} {m₀ : ℕ}
    {r : List Bool → α} {b : List Bool}
    (hsim_at : ∀ {b' : List Bool}, (tagWord d m₀ b').length ≤ (tagWord d m₀ b).length →
      simFramedSelf (tagWord d m₀ b') (G (tagWord d m₀ b).length) = ((encA (r b')).map eBit, true))
    (hfind_at : findIdx b (G (tagWord d m₀ b).length) = index b)
    (hlong : (tagWord d m₀ b).length < (encA (r b)).length)
    (hdB : ∀ y : List Bool, y.length ≤ (tagWord d m₀ b).length →
      universal (dB, y.map eBit, κB (G (tagWord d m₀ b).length)) = ([eBit (gB y)], true)) :
    bermanCollisionTest dA dB κA κB (tagWord d m₀ b, G (tagWord d m₀ b).length) =
      ((List.range (index b)).find? fun j => decide (r (word j) = r b)).elim
        (gB b) (fun j₀ => !(gB (word j₀))) := by
  set w := tagWord d m₀ b
  have hsim0 := hsim_at (b' := b) le_rfl
  have hnotle : ¬ ((encA (r b)).map eBit).length ≤ w.length := by
    rw [List.length_map]
    exact not_le.mpr hlong
  have hfind_pred : ∀ j ∈ List.range (index b),
      decide (simFramedSelf (retagOf w (word j)) (G w.length) = ((encA (r b)).map eBit, true)) =
        decide (r (word j) = r b) := by
    intro j hj
    rw [List.mem_range] at hj
    rw [retagOf_tagWord]
    have hlen_j : (tagWord d m₀ (word j)).length ≤ w.length := by
      dsimp only [w]
      rw [length_tagWord, length_tagWord]
      have := length_word_le_of_le_index hj.le
      omega
    rw [hsim_at hlen_j]
    simp only [Prod.mk.injEq, and_true, (List.map_injective_iff.mpr eBit.injective).eq_iff,
      encA.injective.eq_iff]
  have hfind_eq := List.find?_congr rfl hfind_pred
  have hB_self : decide (universal (dB, b.map eBit, κB (G w.length)) = ([eBit true], true)) =
      gB b := by
    rw [hdB b (lt_length_tagWord d m₀ b).le]
    cases gB b <;> decide
  dsimp only [bermanCollisionTest]
  rw [hsim0, ite_eq_left rfl, ite_eq_right hnotle, payloadOf_tagWord, hfind_at, hfind_eq]
  cases hfind : (List.range (index b)).find? (fun j => decide (r (word j) = r b)) with
  | none => simpa only [Option.elim_none] using hB_self
  | some j₀ =>
    have hj₀ : j₀ < index b := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hB_j₀ : decide (universal (dB, (word j₀).map eBit, κB (G w.length)) =
        ([eBit true], true)) = gB (word j₀) := by
      have hlen_j₀ : (word j₀).length ≤ w.length :=
        (length_word_le_of_le_index hj₀.le).trans (lt_length_tagWord d m₀ b).le
      rw [hdB (word j₀) hlen_j₀]
      cases gB (word j₀) <;> decide
    simpa only [Option.elim_some] using congrArg Bool.not hB_j₀

/-- Step 2 of Berman's diagonalization: collision-flipping forces `r` to be injective. -/
private theorem bermanCollisionTest_injective {α : Type} [DecidableEq α] {A : Set α}
    {gB : List Bool → Bool}
    {r : List Bool → α}
    (hspec : ∀ b : List Bool,
      ((List.range (index b)).find? fun j => decide (r (word j) = r b)).elim
          (gB b) (fun j₀ => !(gB (word j₀))) = true ↔ r b ∈ A) :
    Function.Injective r := by
  intro b₁ b₂ heq
  by_contra hne
  have hex : ∃ j, r (word j) = r b₂ := ⟨index b₂, by rw [word_index]⟩
  set j₀ := Nat.find hex
  have hj₀_eq : r (word j₀) = r b₂ := Nat.find_spec hex
  have hj₀_min : ∀ j < j₀, r (word j) ≠ r b₂ := fun j hj => Nat.find_min hex hj
  have hidx_ne : index b₁ ≠ index b₂ := fun h => hne (by rw [← word_index b₁, h, word_index])
  have hj₀_le₁ : j₀ ≤ index b₁ := Nat.find_min' hex (by rw [word_index, heq])
  have hj₀_le₂ : j₀ ≤ index b₂ := Nat.find_min' hex (by rw [word_index])
  obtain ⟨b_hi, hhi_eq, hj₀_lt⟩ : ∃ b_hi, r b_hi = r b₂ ∧ j₀ < index b_hi := by
    by_cases h : j₀ < index b₂
    · exact ⟨b₂, rfl, h⟩
    · exact ⟨b₁, heq, by omega⟩
  have hnone : ((List.range (index (word j₀))).find? fun j =>
      decide (r (word j) = r (word j₀))) = none := by
    rw [index_word, List.find?_eq_none]
    intro j hj
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq, hj₀_eq]
    exact hj₀_min j hj
  have hmem₀ : r (word j₀) ∈ A ↔ gB (word j₀) = true := by
    rw [← hspec (word j₀), hnone]
    rfl
  have hsome : ((List.range (index b_hi)).find? fun j =>
      decide (r (word j) = r b_hi)) = some j₀ := by
    rw [List.find?_range_eq_some]
    refine ⟨by simp [hj₀_eq, hhi_eq], List.mem_range.mpr hj₀_lt, fun j hj => ?_⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, hhi_eq]
    exact hj₀_min j hj
  have hmem_hi : r b_hi ∈ A ↔ (!gB (word j₀)) = true := by
    rw [← hspec b_hi, hsome]
    rfl
  rw [hhi_eq, ← hj₀_eq, hmem₀] at hmem_hi
  cases hb : gB (word j₀) <;> simp [hb] at hmem_hi

/-- **Unified Berman diagonalization engine**: given deciders `dA` for `A` (under `encA`) and `dB`
for `B` (under `encBits`) running within clocks `κA (G n)` and `κB (G n)` (for monotone
superpolynomial `G` with `2 ^ n ≤ G n` on `n ≥ L`), if the padded collision-diagonal language
reduces to `A` in polynomial time, then `B ≤₁,ₗᵢ A`. -/
private theorem lengthIncreasingOneOne_of_reducible {α : Type} {encA : α ↪ List Bool}
    {A : Set α} {B : Set (List Bool)} {gA : α → Bool} {gB : List Bool → Bool}
    (hgA : ∀ a, a ∈ A ↔ gA a = true) (hgB : ∀ b, b ∈ B ↔ gB b = true)
    (dA dB : Desc) {κA κB G : ℕ → ℕ} {L : ℕ}
    (hG_mono : Monotone G)
    (hG_exp : ∀ n ≥ L, 2 ^ n ≤ G n)
    (hG_superpoly : ∀ t : ℕ → ℕ, PolynomiallyBounded t → ∀ᶠ n in Filter.atTop, t n ≤ G n)
    (hdA : ∀ n ≥ L, ∀ a : α, (encA a).length ≤ n →
      universal (dA, (encA a).map eBit, κA (G n)) = ([eBit (gA a)], true))
    (hdB : ∀ n ≥ L, ∀ b : List Bool, b.length ≤ n →
      universal (dB, b.map eBit, κB (G n)) = ([eBit (gB b)], true))
    (hred : PolyTimeReducible encBits encA
      {w | bermanCollisionTest dA dB κA κB (w, G w.length) = true} A) :
    PolyTimeLengthIncreasingOneOneReducible encBits encA B A := by
  classical
  obtain ⟨f, hf, hfA⟩ := hred
  obtain ⟨t, _, ht, _, _, State, _, tm, htm⟩ := id hf
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  have hrun (x : List Bool) : (tm.runFrom (tm.initCfg x) (t x.length)).Halted ∧
      (tm.runFrom (tm.initCfg x) (t x.length)).output = encA (f x) :=
    (htm x).runFrom_of_le le_rfl
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hG_superpoly t ht)
  let m₀ : ℕ := max M₁ L
  let r : List Bool → α := fun b => f (tagWord d m₀ b)
  have hr_poly : ComputableInPolyTime r encBits encA :=
    hf.comp ((ComputableInPolyTime.const
      (delimit (eDesc d) ++ delimit (List.replicate m₀ false))).bitsAppend ComputableInPolyTime.id')
  have hlen_ge (b : List Bool) : m₀ ≤ (tagWord d m₀ b).length := le_length_tagWord_marker d m₀ b
  have hsim_at {b b' : List Bool} (hle : (tagWord d m₀ b').length ≤ (tagWord d m₀ b).length) :
      simFramedSelf (tagWord d m₀ b') (G (tagWord d m₀ b).length) =
        ((encA (r b')).map eBit, true) := by
    rw [simFramedSelf, undelimit_tagWord, decodeDesc_eDesc]
    have ht_le : t (tagWord d m₀ b').length ≤ G (tagWord d m₀ b).length :=
      (hM₁ _ ((le_max_left M₁ L).trans (hlen_ge b'))).trans (hG_mono hle)
    exact universal_desc_of_halted_map eS tm (t := fun x => t x.length) hrun ht_le
  have hfind_at (b : List Bool) : findIdx b (G (tagWord d m₀ b).length) = index b :=
    findIdx_eq_index ((index_lt_two_pow_length_tagWord d m₀ b).trans_le
      (hG_exp _ ((le_max_right M₁ L).trans (hlen_ge b))))
  have hlong_tag (b : List Bool) : (tagWord d m₀ b).length < (encA (r b)).length :=
    bermanCollisionTest_long hgA (hfA (tagWord d m₀ b)) (hsim_at le_rfl)
      (hdA _ ((le_max_right M₁ L).trans (hlen_ge b)))
  have htest_eval (b : List Bool) :
      bermanCollisionTest dA dB κA κB (tagWord d m₀ b, G (tagWord d m₀ b).length) =
        ((List.range (index b)).find? fun j => decide (r (word j) = r b)).elim
          (gB b) (fun j₀ => !(gB (word j₀))) :=
    bermanCollisionTest_eval_tagWord hsim_at (hfind_at b) (hlong_tag b)
      (hdB _ ((le_max_right M₁ L).trans (hlen_ge b)))
  have hr_inj : Function.Injective r :=
    bermanCollisionTest_injective fun b => by
      simpa only [Set.mem_ofPred_eq, htest_eval b] using hfA (tagWord d m₀ b)
  refine ⟨r, ⟨hr_poly, hr_inj, fun b => (lt_length_tagWord d m₀ b).trans (hlong_tag b)⟩,
    fun b => ?_⟩
  have hnone : ((List.range (index b)).find? fun j => decide (r (word j) = r b)) = none := by
    rw [List.find?_eq_none]
    intro j hj
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq]
    intro heq
    rw [← hr_inj heq, index_word] at hj
    exact lt_irrefl _ hj
  rw [hgB b, ← hfA (tagWord d m₀ b)]
  simp only [Set.mem_ofPred_eq, htest_eval b, hnone, Option.elim_none]

/-- Lift a problem in `E encB` to an equivalent bit-string problem in `E encBits`. -/
private theorem exists_mem_E_encBits_of_mem_E {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hB : B ∈ E encB) : ∃ B' ∈ E encBits, ∀ b, b ∈ B ↔ encB b ∈ B' := by
  obtain ⟨g, d, k, c₁, c₂, hg, hd⟩ := exists_desc_of_mem_E hB
  refine ⟨{w | decide (universal (d, w.map eBit, c₁ * (2 ^ w.length) ^ k + c₂) =
      ([eBit true], true)) = true}, ?_, fun b => ?_⟩
  · exact setOf_mem_E_of_computableInPolyTime_pad
      (Ψ := fun p : List Bool × ℕ =>
        decide (universal (d, p.1.map eBit, c₁ * p.2 ^ k + c₂) = ([eBit true], true)))
      (by fun_prop)
  · simp only [Set.mem_ofPred_eq, hd (encB b).length b le_rfl, decide_eq_true_eq,
      Prod.mk.injEq, and_true, List.cons.injEq, eBit.injective.eq_iff, hg]

/-- Lift a problem in `EXP encB` to an equivalent bit-string problem in `EXP encBits`. -/
private theorem exists_mem_EXP_encBits_of_mem_EXP {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hB : B ∈ EXP encB) : ∃ B' ∈ EXP encBits, ∀ b, b ∈ B ↔ encB b ∈ B' := by
  obtain ⟨g, d, k, c₁, c₂, hg, hd⟩ := exists_desc_of_mem_EXP hB
  refine ⟨{w | decide (universal (d, w.map eBit, c₁ * 2 ^ (w.length + 1) ^ k + c₂) =
      ([eBit true], true)) = true}, ?_, fun b => ?_⟩
  · exact setOf_mem_EXP_of_computableInPolyTime_pad
      (Ψ := fun p : List Bool × ℕ =>
        decide (universal (d, p.1.map eBit, c₁ * p.2 + c₂) = ([eBit true], true)))
      (by fun_prop) (L := fun w => (w.length + 1) ^ k) (by fun_prop)
  · simp only [Set.mem_ofPred_eq,
      hd le_rfl ((encB b).length + 1) (Nat.succ_pos _) b (Nat.le_succ _),
      decide_eq_true_eq, Prod.mk.injEq, and_true, List.cons.injEq, eBit.injective.eq_iff, hg]

/-- Transfer a `≤₁,ₗᵢ`-reduction from a bit-string lift `B'` back along `encB`. -/
private theorem precomp_enc_lengthIncreasingOneOne {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {B' : Set (List Bool)}
    (hiff : ∀ b, b ∈ B ↔ encB b ∈ B')
    (hred : PolyTimeLengthIncreasingOneOneReducible encBits encA B' A) :
    PolyTimeLengthIncreasingOneOneReducible encB encA B A := by
  obtain ⟨r, ⟨hr, hinj, hlen⟩, hrA⟩ := hred
  exact ⟨fun b => r (encB b),
    ⟨hr.comp (ComputableInPolyTime.of_eq fun _ => rfl), hinj.comp encB.injective,
      fun b => hlen (encB b)⟩,
    fun b => (hiff b).trans (hrA (encB b))⟩

/-- **Berman's theorem for `E`** [Berman1977]: every `≤_m^p`-complete language `A` for `E`
(under any encoding `encA`, multi-tape TM `E = ⋃_k DTIME(2 ^ (k * n))`) is `≤₁,ₗᵢ`-complete for `E`
(every `B ∈ E encB` reduces to `A` via an injective, strictly length-increasing polynomial-time
reduction with `|encB b| < |encA (f b)|` on all `b`, without claiming polynomial-time
invertibility). -/
theorem PolyTimeComplete.lengthIncreasingOneOne_of_E
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} (hA : PolyTimeComplete @E encA A)
    {B : Set β} (hB : B ∈ E encB) :
    PolyTimeLengthIncreasingOneOneReducible encB encA B A := by
  obtain ⟨B', hB', hiff⟩ := exists_mem_E_encBits_of_mem_E hB
  obtain ⟨gA, dA, kA, cA₁, cA₂, hgA, hdA⟩ := exists_desc_of_mem_E hA.1
  obtain ⟨gB, dB, kB, cB₁, cB₂, hgB, hdB⟩ := exists_desc_of_mem_E hB'
  exact precomp_enc_lengthIncreasingOneOne hiff <|
    lengthIncreasingOneOne_of_reducible hgA hgB dA dB
      (κA := fun N => cA₁ * N ^ kA + cA₂) (κB := fun N => cB₁ * N ^ kB + cB₂)
      (G := fun n => 2 ^ n) (L := 0)
      (fun _ _ h => Nat.pow_le_pow_right (by norm_num) h)
      (fun _ _ => le_rfl)
      (fun t ht => (PolynomiallyBounded.eventually_lt_two_pow ht).mono fun _ => le_of_lt)
      (fun n _ a ha => hdA n a ha) (fun n _ b hb => hdB n b hb)
      (hA.2 encBits _ (setOf_mem_E_of_computableInPolyTime_pad
        (computableInPolyTime_bermanCollisionTest _ _ (by fun_prop) (by fun_prop))))

/-- **`EXP` counterpart of Berman's theorem**, adapting [Berman1977] (replacing linear-exponential
padding `2 ^ n` with `2 ^ n ^ K` for `K = max kA kB + 1`): every `≤_m^p`-complete language `A` for
`EXP` (under any encoding `encA`, multi-tape TM `EXP = ⋃_k DTIME(2 ^ (n ^ k))`) is
`≤₁,ₗᵢ`-complete for `EXP` (under injective, strictly length-increasing polynomial-time reductions
on all `b`, without claiming polynomial-time invertibility). -/
theorem PolyTimeComplete.lengthIncreasingOneOne_of_EXP
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} (hA : PolyTimeComplete @EXP encA A)
    {B : Set β} (hB : B ∈ EXP encB) :
    PolyTimeLengthIncreasingOneOneReducible encB encA B A := by
  obtain ⟨B', hB', hiff⟩ := exists_mem_EXP_encBits_of_mem_EXP hB
  obtain ⟨gA, dA, kA, cA₁, cA₂, hgA, hdA⟩ := exists_desc_of_mem_EXP hA.1
  obtain ⟨gB, dB, kB, cB₁, cB₂, hgB, hdB⟩ := exists_desc_of_mem_EXP hB'
  let K : ℕ := max kA kB + 1
  exact precomp_enc_lengthIncreasingOneOne hiff <|
    lengthIncreasingOneOne_of_reducible hgA hgB dA dB
      (κA := fun N => cA₁ * N + cA₂) (κB := fun N => cB₁ * N + cB₂)
      (G := fun n => 2 ^ n ^ K) (L := 1)
      (fun _ _ h => Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left h K))
      (fun n _ => Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by positivity) n))
      (fun t ht => (PolynomiallyBounded.eventually_lt_two_pow ht).mono fun n hn =>
        hn.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by positivity) n)))
      (fun n hn a ha => hdA (Nat.le_succ_of_le (le_max_left _ _)) n hn a ha)
      (fun n hn b hb => hdB (Nat.le_succ_of_le (le_max_right _ _)) n hn b hb)
      (hA.2 encBits _ (setOf_mem_EXP_of_computableInPolyTime_pad
        (computableInPolyTime_bermanCollisionTest _ _ (by fun_prop) (by fun_prop))
        (L := fun w => w.length ^ K) (by fun_prop)))

end LengthIncreasingCompleteness

/-! ### Part 3: Non-Sparseness (`≤_m^p`-Case) and Exponential Lower Density -/

section NonSparsenessAndDensity

/-- **No `≤_m^p`-hard problem for `E` is sparse** (any type `β` and encoding `encB`). This is the
`≤_m^p`-case of `Cslib.Complexity.PolyTimeBTTHard.not_mem_SPARSE_of_E` ([Watanabe][Watanabe1987],
[Buhrman and Homer][BuhrmanHomer1992]), recovering the `≤_m^p` non-sparseness theorem of
[Berman and Hartmanis][BermanHartmanis1975] (journal version [BermanHartmanis1977]). -/
theorem PolyTimeHard.not_mem_SPARSE_of_E {β : Type} {encB : β ↪ List Bool} {A : Set β}
    (hA : PolyTimeHard @E encB A) : A ∉ SPARSE encB :=
  PolyTimeBTTHard.not_mem_SPARSE_of_E fun _ enc D hD => (hA enc D hD).polyTimeBTTReducible

/-- **No `≤_m^p`-hard problem for `EXP` is sparse** (any type `β` and encoding `encB`). This is the
`≤_m^p`-case of `Cslib.Complexity.PolyTimeBTTHard.not_mem_SPARSE_of_EXP` ([Watanabe][Watanabe1987],
[Buhrman and Homer][BuhrmanHomer1992]), extending [Berman and Hartmanis][BermanHartmanis1975] via
`E ⊆ EXP`. -/
theorem PolyTimeHard.not_mem_SPARSE_of_EXP {β : Type} {encB : β ↪ List Bool} {A : Set β}
    (hA : PolyTimeHard @EXP encB A) : A ∉ SPARSE encB :=
  PolyTimeBTTHard.not_mem_SPARSE_of_EXP fun _ enc D hD => (hA enc D hD).polyTimeBTTReducible

private theorem exponential_density_of_univ_reducible {α : Type} {encA : α ↪ List Bool}
    {A : Set α} (hred : PolyTimeLengthIncreasingOneOneReducible encBits encA Set.univ A) :
    ∃ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      2 ^ n ≤ Set.ncard {a ∈ A | (encA a).length ≤ (n + 1) ^ k} := by
  classical
  obtain ⟨r, ⟨hr, hinj, -⟩, hrA⟩ := hred
  obtain ⟨c, d, hlen⟩ := hr.polyBounded_length.exists_le
  refine ⟨d + 1, c, fun n hn => ?_⟩
  let img : Finset α := (BitString.wordsOfLength n).image r
  have hsub : (img : Set α) ⊆ {a ∈ A | (encA a).length ≤ (n + 1) ^ (d + 1)} := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hblen : b.length = n := BitString.mem_wordsOfLength.mp hb
    refine ⟨(hrA b).mp trivial, ?_⟩
    have hrle : (encA (r b)).length ≤ c * (n + 1) ^ d := by
      simpa only [encBits_apply, hblen] using hlen b
    have hcn : c ≤ n + 1 := by omega
    calc (encA (r b)).length ≤ c * (n + 1) ^ d := hrle
      _ ≤ (n + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ hcn
      _ = (n + 1) ^ (d + 1) := (pow_succ' (n + 1) d).symm
  have hfin : {a ∈ A | (encA a).length ≤ (n + 1) ^ (d + 1)}.Finite := by
    refine (((Finset.range ((n + 1) ^ (d + 1) + 1)).biUnion
        BitString.wordsOfLength).finite_toSet.preimage encA.injective.injOn).subset ?_
    rintro a ⟨-, ha⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨(encA a).length, Finset.mem_range.mpr (by omega), BitString.mem_wordsOfLength.mpr rfl⟩)
  calc 2 ^ n = (BitString.wordsOfLength n).card := by rw [BitString.card_wordsOfLength]
    _ = img.card := (Finset.card_image_of_injective _ hinj).symm
    _ = Set.ncard (img : Set α) := (Set.ncard_coe_finset img).symm
    _ ≤ Set.ncard {a ∈ A | (encA a).length ≤ (n + 1) ^ (d + 1)} :=
      Set.ncard_le_ncard hsub hfin

/-- **Exponential lower density of every `≤_m^p`-complete set for `E`**: there exist `k, n₀` such
that for all `n ≥ n₀`, `A` contains at least `2 ^ n` instances of encoded length at most
`(n + 1) ^ k`. Direct corollary of `PolyTimeComplete.lengthIncreasingOneOne_of_E` ([Berman1977])
applied to `Set.univ ∈ P ⊆ E`, strengthening non-sparseness
([Berman and Hartmanis][BermanHartmanis1975], [BermanHartmanis1977]). -/
theorem PolyTimeComplete.exponential_density_of_E {α : Type} {encA : α ↪ List Bool}
    {A : Set α} (hA : PolyTimeComplete @E encA A) :
    ∃ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      2 ^ n ≤ Set.ncard {a ∈ A | (encA a).length ≤ (n + 1) ^ k} :=
  exponential_density_of_univ_reducible
    (hA.lengthIncreasingOneOne_of_E (P_subset_E univ_mem_P))

/-- **Exponential lower density of every `≤_m^p`-complete set for `EXP`**: there exist `k, n₀` such
that for all `n ≥ n₀`, `A` contains at least `2 ^ n` instances of encoded length at most
`(n + 1) ^ k`. Direct corollary of `PolyTimeComplete.lengthIncreasingOneOne_of_EXP` (adapting
[Berman1977]) applied to `Set.univ ∈ P ⊆ EXP`. -/
theorem PolyTimeComplete.exponential_density_of_EXP {α : Type} {encA : α ↪ List Bool}
    {A : Set α} (hA : PolyTimeComplete @EXP encA A) :
    ∃ k : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      2 ^ n ≤ Set.ncard {a ∈ A | (encA a).length ≤ (n + 1) ^ k} :=
  exponential_density_of_univ_reducible
    (hA.lengthIncreasingOneOne_of_EXP (P_subset_EXP univ_mem_P))

end NonSparsenessAndDensity

end Cslib.Complexity
