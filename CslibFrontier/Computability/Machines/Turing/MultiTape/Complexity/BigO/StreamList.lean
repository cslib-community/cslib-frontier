/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold

import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Pass Streaming Folds Over Encoded Lists

Provides a generic single-pass `ComputableInO` streaming fold (`computableInO_streamListPair`) over
inputs of the form `encPair encS (encList encA) (s₀, l)`, built on top of
`Turing.MultiTapeTM.ComputableTidilyInTimeAndSpace.streamFold_pair_sum` and a two-state
unframing `InputReader`. Unlike `ComputableInO.foldl`, which copies the remaining suffix of `l` at
every round (`O(|l| * |encList l|)`), `computableInO_streamListPair` reads each element once from
the input tape and emits outputs directly to the output tape in cumulative time
`O(|input| + ∑_j (stepTime_j + |state_j| + |elem_j|) + finishTime)`.
-/

public section

namespace Cslib

open _root_.Turing _root_.Turing.MultiTapeTM Finset

/-- Two-state input reader that consumes one framed word `frame w` from the input tape and yields
its unframed payload `w`. -/
@[expose] def frameUnwrapReader : InputReader Bool Bool where
  q₀ := false
  step
    | false, true => (some true, none)
    | false, false => (none, none)
    | true, b => (some false, some b)

theorem read_frameUnwrapReader (w rest : List Bool) :
    frameUnwrapReader.read false (frame w ++ rest) = (w, (frame w).length) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [frame_cons, List.cons_append, List.cons_append,
      frameUnwrapReader.read_cons_of_some (q' := true) _ rfl,
      frameUnwrapReader.read_cons_of_some (q' := false) _ rfl, ih]
    simp [frameUnwrapReader, Nat.add_assoc]

theorem encList_eq_flatMap_frame {α : Type*} (encA : α ↪ List Bool) (l : List α) :
    encList encA l = l.flatMap fun a => frame (encA a) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [encList_cons, List.flatMap_cons, ih]

theorem frame_ne_nil (w : List Bool) : frame w ≠ [] := by
  cases w <;> simp [frame]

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

/-- **Single-pass streaming fold over `encPair encS (encList encA)`**: updates state `s ↦ next (s,
a)`, emits `encE (emit (s, a))` directly to the output tape, and appends `encF (finish s_end)` at
the end, in total time `O(|input| + finishTime + ∑_j roundCost_j + lMax)`. -/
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
  obtain ⟨cN, hN_tidy, -⟩ := Internal.NormalForm.inO hnext
  obtain ⟨cE, hE_tidy, hE_len⟩ := Internal.NormalForm.inO hemit
  obtain ⟨cF, hF_tidy, hF_len⟩ := Internal.NormalForm.inO hfinish
  let C : ℕ := cN + cE + cF + 2
  obtain ⟨c0, htidy⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (encA := encA) (encS := encS) (encE := encE) (encF := encF)
    (encIn := encPair encS (encList encA)) (encOut := encOut)
    frameUnwrapReader (fun a => frame (encA a)) (fun a => frame_ne_nil (encA a))
    (fun a rest => read_frameUnwrapReader (encA a) rest)
    Prod.fst Prod.snd
    (fun p => by rw [encPair_apply, encList_eq_flatMap_frame])
    hN_tidy hE_tidy hF_tidy hg
    (roundCost := fun p j => C * roundCost p j)
    (sMax := fun p => C * (∑ j ∈ Finset.range p.2.length, roundCost p j))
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
  obtain ⟨kS, StS, hfinS, tmS, htmS⟩ := htidy
  refine ComputableInO.of_bounds ⟨kS, StS, hfinS, tmS, fun x => (htmS x).computesInTimeAndSpace⟩
    (c0 * C + C + 2) (fun p => ?_) (fun p => ?_) (fun p => ?_)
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
