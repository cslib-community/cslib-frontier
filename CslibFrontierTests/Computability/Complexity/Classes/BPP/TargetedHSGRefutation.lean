/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation

/-!
# Tests for `Classes.BPP.TargetedHSGRefutation`

Strict `module` client checks exercising the Chen–Tell–Williams three-way equivalence,
prefix-density queries and promise instances, concrete targeted-HSG / witness-refuter witnesses
and non-witnesses, and infinitely-often targeted-HSG derandomization.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.TargetedHSGRefutation

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Prefix-density query round-trip, suffix counts, and promise instances -/

example :
    let q : PrefixDensityQuery := ⟨[true, false], [true], 2⟩
    prefixDensityQueryDecoder.decode (encPrefixDensityQuery q) = q :=
  prefixDensityQueryDecoder.decode_enc _

example : encPrefixDensityQuery ⟨[true], [], 0⟩ ≠ encPrefixDensityQuery ⟨[true], [], 1⟩ := by
  intro h
  have := encPrefixDensityQuery.injective h
  cases this

example :
    suffixAcceptCount (fun p : List Bool × List Bool => p.2.headD false) [] [true] 1 = 2 ∧
    suffixAcceptCount (fun p : List Bool × List Bool => p.2.headD false) [] [false] 1 = 0 ∧
    suffixAcceptCount (fun p : List Bool × List Bool => p.2.headD false) [] [] 2 = 2 := by
  decide

example :
    encPrefixDensityQuery ⟨[], [true], 0⟩ ∈
      (prefixDensityPromise (Polynomial.C 2)
        (fun p : List Bool × List Bool => p.2.headD false)).yes ∧
    encPrefixDensityQuery ⟨[], [false], 0⟩ ∈
      (prefixDensityPromise (Polynomial.C 2)
        (fun p : List Bool × List Bool => p.2.headD false)).no := by
  constructor
  · refine ⟨⟨[], [true], 0⟩, rfl, by simp, by simp, ?_⟩
    simp only [Polynomial.eval_C]
    decide
  · refine ⟨⟨[], [false], 0⟩, rfl, by simp, by simp, ?_⟩
    simp only [Polynomial.eval_C]
    decide

example :
    prefixDensityPromise (Polynomial.C 2) (fun _ : List Bool × List Bool => true) ∈
      PromiseBPP encBits :=
  prefixDensityPromise_mem_PromiseBPP (Polynomial.C 2) (ComputableInPolyTime.const true)

/-! ### Concrete targeted-HSG, refuter, and non-witness checks -/

example : IsTargetedHSG 0 (fun _ => true) (fun _ => [[]]) ∧
    IsFrequentlyTargetedHSG 0 (fun _ => true) (fun _ => [[]]) := by
  have h : IsTargetedHSG 0 (fun _ => true) (fun _ => [[]]) :=
    ⟨ComputableInPolyTime.const [[]], fun _ r hr => by simp_all,
      fun _ _ => ⟨[], by simp, rfl⟩⟩
  exact ⟨h, h.isFrequentlyTargetedHSG⟩

example : ¬ IsTargetedHSG 0 (fun _ => true) (fun _ => []) := by
  rintro ⟨_, _, hhit⟩
  have hacc : acceptCount (fun _ : List Bool × List Bool => true) ([] : List Bool) 0 = 1 := by
    decide
  obtain ⟨r, hr, _⟩ := hhit [] (by simp [hacc])
  cases hr

example : IsWitnessRefuter 0 (fun _ => true) (fun _ => []) ∧
    RefutesGenerator 0 Prod.snd (fun _ => true) (fun _ => []) :=
  ⟨⟨ComputableInPolyTime.const [], fun _ _ => ⟨by simp, rfl⟩⟩,
    ⟨ComputableInPolyTime.const [], fun _ _ => ⟨⟨[], by simp, rfl⟩, rfl⟩⟩⟩

/-! ### Main equivalence and infinitely-often endpoints -/

example (h : PromiseBPP encBits ⊆ PromiseP encBits) :
    SingleWitnessRefuterExists ∧ TargetedHSGExists ∧ BPP encBits = P encBits ∧
      PromiseRP encBits ⊆ PromiseP encBits := by
  have hRef := singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP h
  have hHSG := targetedHSGExists_of_singleWitnessRefuterExists hRef
  exact ⟨hRef, hHSG, BPP_eq_P_of_targetedHSGExists hHSG,
    PromiseRP_subset_PromiseP_of_targetedHSGExists hHSG⟩

example : (PromiseBPP encBits ⊆ PromiseP encBits ↔ TargetedHSGExists) ∧
    (TargetedHSGExists ↔ SingleWitnessRefuterExists) :=
  PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation

example (h : FrequentlyTargetedHSGExists) {A : Set (List Bool)} (hA : A ∈ RP encBits) :
    A ∈ InfinitelyOften encBits (P encBits) :=
  RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG h hA

end CslibFrontierTests.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
