/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shannon Entropy Upper Bound for Optimal Binary Huffman Codes

This module connects the optimal binary prefix-free code tree constructed by
`Cslib.Algorithms.Lean.Huffman.huffman` to base-2 Shannon entropy. Using the exact binary Kraft
identity for full binary code trees and comparing against Shannon–Fano codeword lengths
`⌈-log₂(w a)⌉₊` via the binary Kraft theorem, it proves that the expected codeword length of a
Huffman code for any positive finite probability distribution is at most `H(w) + 1`.

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.shannonEntropy`: base-2 Shannon entropy of a real-valued
  weight function over a finite alphabet.

## Main results

* `Cslib.Algorithms.Lean.Huffman.codeTree_leafDepths_kraft_eq_one`: every full binary
  `CodeTree` satisfies the exact binary Kraft identity `∑_{(a, d)} 2^{-d} = 1`.
* `Cslib.Algorithms.Lean.Huffman.huffman_expected_length_le`: for any positive probability
  distribution `w` on a finite nonempty alphabet, the Huffman tree produced by `huffman` has
  expected codeword length at most `shannonEntropy w + 1`.
-/

public section

noncomputable section

namespace Cslib.Algorithms.Lean.Huffman

open Finset Cslib.Algorithms.Lean.Huffman
open scoped BigOperators

/-- Base-2 Shannon entropy `H(w) = ∑_{a : w a > 0} w a * log₂(1 / w a)` of a weight function. -/
@[expose] def shannonEntropy {α : Type*} [Fintype α] (w : α → ℝ) : ℝ :=
  ∑ a : α, if 0 < w a then w a * (-Real.logb 2 (w a)) else 0

/-- Every full binary `CodeTree α` satisfies the exact binary Kraft identity
`∑_{(a, d) ∈ T.leafDepths} 2^{-d} = 1`. -/
theorem codeTree_leafDepths_kraft_eq_one {α : Type*} (T : CodeTree α) :
    (T.leafDepths.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum = 1 := by
  induction T with
  | leaf a => simp [CodeTree.leafDepths]
  | branch l r ihl ihr =>
    simp only [CodeTree.leafDepths, List.map_append, List.sum_append, List.map_map]
    have hshift : ∀ (L : List (α × ℕ)),
        (L.map fun p => (2 : ℝ) ^ (-((p.2 + 1 : ℕ) : ℝ))).sum =
          (1 / 2 : ℝ) * (L.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add]
        congr 1
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have h2 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
          rw [Real.rpow_neg_one]; norm_num
        rw [h2, mul_comm]
    have h1 : (l.leafDepths.map ((fun p : α × ℕ => (2 : ℝ) ^ (-(p.2 : ℝ))) ∘
        fun p => (p.1, p.2 + 1))).sum =
        (1 / 2 : ℝ) * (l.leafDepths.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum :=
      hshift l.leafDepths
    have h2 : (r.leafDepths.map ((fun p : α × ℕ => (2 : ℝ) ^ (-(p.2 : ℝ))) ∘
        fun p => (p.1, p.2 + 1))).sum =
        (1 / 2 : ℝ) * (r.leafDepths.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum :=
      hshift r.leafDepths
    rw [h1, h2, ihl, ihr]
    ring

/-- Shannon entropy upper bound for Huffman codes: for any nonempty finite symbol type `α` and
positive probability weights `w : α → ℝ` summing to `1`, the Huffman tree `T` produced by
`Cslib.Algorithms.Lean.Huffman.huffman` yields codeword lengths `len : α → ℕ` satisfying Kraft's
identity `∑ a, 2^{-len a} = 1` and `∑ a, w a * len a ≤ shannonEntropy w + 1`. -/
theorem huffman_expected_length_le {α : Type} [Fintype α] [Nonempty α]
    (w : α → ℝ) (hw : ∀ a, 0 < w a) (hsum : ∑ a : α, w a = 1) :
    ∃ (T : CodeTree α) (len : α → ℕ),
      huffman w (Finset.univ : Finset α).toList = some T ∧
      (∑ a : α, (2 : ℝ) ^ (-(Nat.cast (len a) : ℝ))) = 1 ∧
      (∑ a : α, w a * (len a : ℝ)) = T.weightedPathLength w ∧
      (∑ a : α, w a * (len a : ℝ)) ≤ shannonEntropy w + 1 := by
  classical
  set syms : List α := (Finset.univ : Finset α).toList
  have hne : syms ≠ [] := by
    intro h0
    obtain ⟨a⟩ := ‹Nonempty α›
    have ha : a ∈ syms := Finset.mem_toList.mpr (Finset.mem_univ a)
    rw [h0] at ha
    exact List.not_mem_nil ha
  have hnodup : syms.Nodup := Finset.nodup_toList _
  obtain ⟨T, hT, hbuild, hperm⟩ := huffman_spec hne (fun a _ => (hw a).le)
  have hnodup_T : T.leaves.Nodup := hperm.nodup_iff.mpr hnodup
  let len : α → ℕ := fun a =>
    match T.leafDepths.find? (fun p => p.1 == a) with
    | some p => p.2
    | none => 0
  have hmem_depths : ∀ a : α, (a, len a) ∈ T.leafDepths := by
    intro a
    have haL : a ∈ T.leaves := hperm.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ a))
    have hex : ∃ d, (a, d) ∈ T.leafDepths := by
      rw [← CodeTree.map_fst_leafDepths] at haL
      obtain ⟨⟨a', d⟩, hmem, ha'⟩ := List.mem_map.mp haL
      dsimp at ha'
      exact ⟨d, ha' ▸ hmem⟩
    cases hfind : T.leafDepths.find? (fun p => p.1 == a) with
    | none =>
      obtain ⟨d, hd⟩ := hex
      exact absurd (List.find?_eq_none.mp hfind (a, d) hd) (by simp)
    | some p =>
      obtain ⟨p1, p2⟩ := p
      have hp1 : p1 = a := by simpa using List.find?_some hfind
      subst hp1
      simpa [len, hfind] using List.mem_of_find?_eq_some hfind
  have hdepths_perm : T.leafDepths.Perm (syms.map fun a => (a, len a)) := by
    have hnd1 : (T.leafDepths.map Prod.fst).Nodup := by
      rw [CodeTree.map_fst_leafDepths]; exact hnodup_T
    have hnd2 : ((syms.map fun a => (a, len a)).map Prod.fst).Nodup := by
      rw [List.map_map]; simpa [Function.comp_def] using hnodup
    have hnd_L1 : T.leafDepths.Nodup := hnd1.of_map Prod.fst
    have hnd_L2 : (syms.map fun a => (a, len a)).Nodup := hnd2.of_map Prod.fst
    rw [List.perm_ext_iff_of_nodup hnd_L1 hnd_L2]
    intro ⟨a, d⟩
    constructor
    · intro hmem
      have hsame : d = len a := by
        have hmem2 := hmem_depths a
        have hinj : ∀ L : List (α × ℕ), (L.map Prod.fst).Nodup →
            ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p = q := by
          intro L
          induction L with
          | nil => intro _ p hp; exact absurd hp List.not_mem_nil
          | cons x xs ih =>
            intro hnd
            simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
            intro p hp q hq hpq
            rcases List.mem_cons.mp hp with rfl | hp' <;>
            rcases List.mem_cons.mp hq with rfl | hq'
            · rfl
            · exact absurd ⟨q, hq', hpq.symm⟩ hnd.1
            · exact absurd ⟨p, hp', hpq⟩ hnd.1
            · exact ih hnd.2 p hp' q hq' hpq
        exact congrArg Prod.snd (hinj T.leafDepths hnd1 (a, d) hmem (a, len a) hmem2 rfl)
      subst hsame
      exact List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
    · intro hmem
      obtain ⟨a', -, heq⟩ := List.mem_map.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hmem_depths a'
  have hkraft : (∑ a : α, (2 : ℝ) ^ (-(Nat.cast (len a) : ℝ))) = 1 := by
    have hsum_list : (syms.map fun a => (2 : ℝ) ^ (-(Nat.cast (len a) : ℝ))).sum =
        ∑ a : α, (2 : ℝ) ^ (-(Nat.cast (len a) : ℝ)) := by
      simp [syms]
    rw [← hsum_list]
    have hmap := (hdepths_perm.map fun p => (2 : ℝ) ^ (-(Nat.cast p.2 : ℝ))).sum_eq
    rw [List.map_map] at hmap
    exact hmap.symm.trans (codeTree_leafDepths_kraft_eq_one T)
  have hwpl_eq : (∑ a : α, w a * (Nat.cast (len a) : ℝ)) = T.weightedPathLength w := by
    rw [CodeTree.weightedPathLength_eq_sum_leafDepths]
    have hmap := (hdepths_perm.map fun p : α × ℕ => p.2 • w p.1).sum_eq
    rw [hmap, List.map_map]
    have hsum_list : (syms.map fun a => w a * (Nat.cast (len a) : ℝ)).sum =
        ∑ a : α, w a * (Nat.cast (len a) : ℝ) := by
      simp [syms]
    rw [← hsum_list]
    congr 1
    refine List.map_congr_left fun a _ => ?_
    simp [nsmul_eq_mul, mul_comm]
  let ℓ : α → ℕ := fun a => ⌈-Real.logb 2 (w a)⌉₊
  have hkraft_SF : (∑ a ∈ (Finset.univ : Finset α), (1 / 2 : ℝ) ^ ℓ a) ≤ 1 := by
    calc (∑ a ∈ (Finset.univ : Finset α), (1 / 2 : ℝ) ^ ℓ a)
        ≤ ∑ a ∈ (Finset.univ : Finset α), w a := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hceil : -Real.logb 2 (w a) ≤ (ℓ a : ℝ) := Nat.le_ceil _
          have h2 : (1 / 2 : ℝ) ^ ℓ a = (2 : ℝ) ^ (-(ℓ a : ℝ)) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
          rw [h2]
          calc (2 : ℝ) ^ (-(ℓ a : ℝ))
              ≤ (2 : ℝ) ^ (Real.logb 2 (w a)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = w a := Real.rpow_logb (by norm_num) (by norm_num) (hw a)
      _ = 1 := hsum
  obtain ⟨code, hinj, hpf, hlen⟩ :=
    (exists_isPrefixFree_iff_kraft_le_one (Finset.univ : Finset α) ℓ).mpr hkraft_SF
  have hopt := hbuild.weightedPathLength_le_of_isPrefixFree hne hnodup (fun a _ => (hw a).le)
    (by simpa [syms] using hinj) (by simpa [syms] using hpf)
  have hSF_le : (syms.map fun a => (code a).length • w a).sum ≤ shannonEntropy w + 1 := by
    have hsum_list : (syms.map fun a => (code a).length • w a).sum =
        ∑ a : α, w a * ((ℓ a : ℝ)) := by
      have h1 : (syms.map fun a => (code a).length • w a) =
          syms.map fun a => w a * (ℓ a : ℝ) := by
        refine List.map_congr_left fun a _ => ?_
        rw [hlen a (Finset.mem_univ a), nsmul_eq_mul, mul_comm]
      rw [h1]
      simp [syms]
    rw [hsum_list, shannonEntropy, ← hsum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hw a, ↓reduceIte]
    have hwa_le : w a ≤ 1 := by
      calc w a ≤ ∑ b : α, w b := Finset.single_le_sum (fun b _ => (hw b).le) (Finset.mem_univ a)
        _ = 1 := hsum
    have hlog_nonneg : 0 ≤ -Real.logb 2 (w a) := by
      have hle : Real.logb 2 (w a) ≤ Real.logb 2 1 :=
        Real.logb_le_logb_of_le (by norm_num) (hw a) hwa_le
      simp only [Real.logb_one] at hle
      linarith
    have hceil_lt : (ℓ a : ℝ) ≤ -Real.logb 2 (w a) + 1 :=
      (Nat.ceil_lt_add_one hlog_nonneg).le
    nlinarith [hw a]
  exact ⟨T, len, hT, hkraft, hwpl_eq, hwpl_eq.le.trans (hopt.trans hSF_le)⟩

end Cslib.Algorithms.Lean.Huffman
