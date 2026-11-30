/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charged Big-O Streaming Folds Over Encoded Lists

Provides a single-pass `ComputableInO` streaming fold (`computableInO_streamListPair`) over inputs
of the form `encPair encS (encList encA) (s₀, l)`, derived directly from the plain
`ComputableInTimeAndSpace` streaming fold `Cslib.Computability.MultiTapeTM.streamFold_encList_pair`
(which uses `Internal.NativeCompiler.frameValueReader`).

Unlike `streamFold_encList_pair`—which gives a separate workspace bound `sF + sMax + lMax`—
`computableInO_streamListPair` returns a `ComputableInO g _ _ T T` certificate that bounds **both**
time and space (including callback space and the charged emitted output length) by the same
cumulative sum `T`.

## Main results

* `Cslib.length_streamEmit_le`: upper bound on emitted output length from per-round emission bounds.
* `Cslib.computableInO_streamListPair`: charged `ComputableInO` single-pass streaming fold over
  `encPair encS (encList encA)`.
-/

public section

namespace Cslib

open _root_.Turing _root_.Turing.MultiTapeTM Finset

/-- Upper bound on the total emitted length of `streamEmit` from per-round bounds. -/
theorem length_streamEmit_le {σ α : Type*} (next : σ × α → σ) (emit : σ × α → List Bool)
    (s : σ) (l : List α) {B : ℕ → ℕ}
    (hB : ∀ j (hj : j < l.length), (emit (streamState s next l j, l[j])).length ≤ B j) :
    (streamEmit next emit s l).length ≤ ∑ j ∈ Finset.range l.length, B j := by
  induction l generalizing s B with
  | nil => simp [streamEmit]
  | cons a l ih =>
    rw [streamEmit, List.length_append, List.length_cons, Finset.sum_range_succ']
    have h0 : (emit (s, a)).length ≤ B 0 := by simpa [streamState] using hB 0 (Nat.succ_pos _)
    have htail : (streamEmit next emit (next (s, a)) l).length ≤
        ∑ j ∈ Finset.range l.length, B (j + 1) :=
      ih (next (s, a)) (B := fun j => B (j + 1)) fun j hj => by
        have := hB (j + 1) (Nat.succ_lt_succ hj)
        simpa [streamState] using this
    omega

/-- **Charged single-pass streaming fold over `encPair encS (encList encA)`**: updates state
`s ↦ next (s, a)`, emits `encE (emit (s, a))` directly to the output tape, and appends
`encF (finish s_end)` at the end.

Unlike `Cslib.Computability.MultiTapeTM.streamFold_encList_pair` (which separates the workspace
bound from cumulative round time), this `ComputableInO` wrapper bounds **both** time and space
(including callback space and the charged emitted output length) by the same sum `T`. -/
theorem computableInO_streamListPair {α σ ε φ ω : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encE : ε ↪ List Bool}
    {encF : φ ↪ List Bool} {encOut : ω ↪ List Bool}
    {next : σ × α → σ} {emit : σ × α → ε} {finish : σ → φ} {g : σ × List α → ω}
    {tN sN tE sE : σ × α → ℕ} {tF sF : σ → ℕ}
    (hnext : ComputableInO next (encPair encS encA) encS tN sN)
    (hemit : ComputableInO emit (encPair encS encA) encE tE sE)
    (hfinish : ComputableInO finish encS encF tF sF)
    (hg : ∀ p : σ × List α,
      encOut (g p) = streamEmit next (fun q => encE (emit q)) p.1 p.2 ++
        encF (finish (streamState p.1 next p.2 p.2.length)))
    {roundCost : σ × List α → ℕ → ℕ} {lMax : σ × List α → ℕ}
    (hcost : ∀ p j (hj : j < p.2.length),
      let st := streamState p.1 next p.2 j
      tN (st, p.2[j]) + sN (st, p.2[j]) + tE (st, p.2[j]) + sE (st, p.2[j]) +
        (encS st).length + (encS (streamState p.1 next p.2 (j + 1))).length +
        (encA p.2[j]).length + 1 ≤ roundCost p j)
    (hS : ∀ p, ∀ j ≤ p.2.length, (encS (streamState p.1 next p.2 j)).length ≤ lMax p)
    (hA : ∀ p j (hj : j < p.2.length), (encA p.2[j]).length ≤ lMax p) :
    let T (p : σ × List α) : ℕ :=
      tF (streamState p.1 next p.2 p.2.length) + sF (streamState p.1 next p.2 p.2.length) +
        (encPair encS (encList encA) p).length +
        (∑ j ∈ Finset.range p.2.length, roundCost p j) + lMax p
    ComputableInO g (encPair encS (encList encA)) encOut T T := by
  intro T
  obtain ⟨cN, hN_ts, -⟩ := hnext
  obtain ⟨cE, hE_ts, hE_len⟩ := hemit
  obtain ⟨cF, hF_ts, hF_len⟩ := hfinish
  let C : ℕ := cN + cE + cF + 2
  obtain ⟨c0, hts⟩ := Cslib.Computability.MultiTapeTM.streamFold_encList_pair
    (encA := encA) (encS := encS) (encE := encE) (encF := encF) (encOut := encOut)
    hN_ts hE_ts hF_ts hg
    (roundCost := fun p j => C * roundCost p j)
    (sMax := fun p => C * ∑ j ∈ Finset.range p.2.length, roundCost p j)
    (lMax := lMax)
    (fun p j hj => by
      have hc := hcost p j hj
      dsimp only at hc ⊢
      have h1 : cN * (tN (streamState p.1 next p.2 j, p.2[j]) + 1) ≤ cN * roundCost p j :=
        Nat.mul_le_mul_left cN (by omega)
      have h2 : cE * (tE (streamState p.1 next p.2 j, p.2[j]) + 1) ≤ cE * roundCost p j :=
        Nat.mul_le_mul_left cE (by omega)
      have h3 : (encS (streamState p.1 next p.2 j)).length +
          (encS (streamState p.1 next p.2 (j + 1))).length +
          (encA p.2[j]).length + 1 ≤ roundCost p j := by omega
      have hC : (cN + cE + 1) * roundCost p j ≤ C * roundCost p j :=
        Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      have hdist : (cN + cE + 1) * roundCost p j =
          cN * roundCost p j + cE * roundCost p j + roundCost p j := by ring
      omega)
    (fun p j hj => by
      have hc := hcost p j hj
      have hmem : roundCost p j ≤ ∑ i ∈ Finset.range p.2.length, roundCost p i :=
        Finset.single_le_sum (f := roundCost p) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hj)
      have h1 : cN * (sN (streamState p.1 next p.2 j, p.2[j]) + 1) ≤ cN * roundCost p j :=
        Nat.mul_le_mul_left cN (by omega)
      have h2 : cE * (sE (streamState p.1 next p.2 j, p.2[j]) + 1) ≤ cE * roundCost p j :=
        Nat.mul_le_mul_left cE (by omega)
      have h3 : (cN + cE) * roundCost p j ≤ C * roundCost p j :=
        Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      have hdist : (cN + cE) * roundCost p j = cN * roundCost p j + cE * roundCost p j := by ring
      have h4 := Nat.mul_le_mul_left C hmem
      omega)
    hS hA
  refine ComputableInO.of_bounds hts (c0 * C + C + 2) (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · have hsum : ∑ j ∈ Finset.range p.2.length, C * roundCost p j =
        C * ∑ j ∈ Finset.range p.2.length, roundCost p j := (Finset.mul_sum ..).symm
    rw [hsum]
    have hC1 : 1 ≤ C := by dsimp only [C]; omega
    have hCF : cF + 1 ≤ C := by dsimp only [C]; omega
    have h1 : cF * tF (streamState p.1 next p.2 p.2.length) ≤
        C * tF (streamState p.1 next p.2 p.2.length) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (encPair encS (encList encA) p).length + lMax p ≤
        C * ((encPair encS (encList encA) p).length + lMax p) :=
      Nat.le_mul_of_pos_left _ hC1
    have hmul := Nat.mul_le_mul_left c0
      (show cF * (tF (streamState p.1 next p.2 p.2.length) + 1) +
          (encPair encS (encList encA) p).length +
          C * ∑ j ∈ Finset.range p.2.length, roundCost p j + lMax p + 1 ≤
          C * (T p + 1) by
        dsimp only [T]; nlinarith only [hCF, h1, h2])
    rw [← Nat.mul_assoc] at hmul
    exact hmul.trans (Nat.mul_le_mul_right _ (by omega))
  · have hC1 : 1 ≤ C := by dsimp only [C]; omega
    have hCF : cF + 1 ≤ C := by dsimp only [C]; omega
    have h1 : cF * sF (streamState p.1 next p.2 p.2.length) ≤
        C * sF (streamState p.1 next p.2 p.2.length) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : lMax p ≤ C * lMax p := Nat.le_mul_of_pos_left _ hC1
    have hmul := Nat.mul_le_mul_left c0
      (show cF * (sF (streamState p.1 next p.2 p.2.length) + 1) +
          C * ∑ j ∈ Finset.range p.2.length, roundCost p j + lMax p + 1 ≤
          C * (T p + 1) by
        dsimp only [T]; nlinarith only [hCF, h1, h2])
    rw [← Nat.mul_assoc] at hmul
    exact hmul.trans (Nat.mul_le_mul_right _ (by omega))
  · rw [hg p, List.length_append]
    have hem : (streamEmit next (fun q => encE (emit q)) p.1 p.2).length ≤
        cE * ∑ j ∈ Finset.range p.2.length, roundCost p j := by
      rw [Finset.mul_sum]
      refine length_streamEmit_le next (fun q => encE (emit q)) p.1 p.2 fun j hj => ?_
      have hc := hcost p j hj
      exact (hE_len (streamState p.1 next p.2 j, p.2[j])).trans
        (Nat.mul_le_mul_left cE (by omega))
    have hfin := hF_len (streamState p.1 next p.2 p.2.length)
    have htot : cE * (∑ j ∈ Finset.range p.2.length, roundCost p j) +
        cF * (sF (streamState p.1 next p.2 p.2.length) + 1) ≤ C * (T p + 1) := by
      have h1 : cE * (∑ j ∈ Finset.range p.2.length, roundCost p j) ≤
          C * (∑ j ∈ Finset.range p.2.length, roundCost p j) :=
        Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      have h2 : cF * (sF (streamState p.1 next p.2 p.2.length) + 1) ≤
          C * (sF (streamState p.1 next p.2 p.2.length) + 1) :=
        Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      dsimp only [T]
      nlinarith only [h1, h2]
    exact (Nat.add_le_add hem hfin).trans
      (htot.trans (Nat.mul_le_mul_right _ (by omega)))

end Cslib
